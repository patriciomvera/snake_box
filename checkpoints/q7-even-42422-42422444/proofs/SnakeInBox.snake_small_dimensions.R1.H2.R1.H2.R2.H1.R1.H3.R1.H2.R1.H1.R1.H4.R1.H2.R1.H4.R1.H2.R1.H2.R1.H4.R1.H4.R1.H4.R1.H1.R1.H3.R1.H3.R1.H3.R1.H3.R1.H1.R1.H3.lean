import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s27216 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643981340) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 6051162634893771505672) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 7231889370199221420052) (lf 66526426882121) (lf 66526426882121)) (lf 3490077)) (node (node (lf 106507) (lf 12214845494) (lf 106507) (lf 106507)) (node (lf 9076653869361651925142) (lf 7305649318299359805448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 7305766419586253045782) (lf 1876069) (lf 1876069)) (lf 3408215)) (node (node (lf 10182981046450943836164) (lf 116556688949292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1026937276964839556) (lf 7453151215494289850380) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545428901930) (lf 972885277557686304) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123154631229468)) (node (node (lf 12819095703) (lf 1008926169741606984) (lf 12819095703) (lf 12819095703)) (node (lf 15034056848) (lf 7231916387398939181068) (lf 15034056848) (lf 15034056848)) (node (lf 16577781975) (lf 8560181056392919564330) (lf 16577781975) (lf 16577781975)) (lf 9329164346))) (node (node (node (lf 1597573) (lf 123151745351708) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 6124985639985762959368) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 7453376399873705295892) (lf 16711950553) (lf 16711950553)) (lf 3326251)) (node (node (lf 112159649513604) (lf 1032264) (lf 112159649513604) (lf 112159649513604)) (node (lf 69823216705591) (lf 8560054936911655288840) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 855768595756744730) (lf 61029942616103) (lf 61029942616103)) (lf 3457381)) (node (node (lf 118209782145171) (lf 112158642372660) (lf 118209782145171) (lf 118209782145171)) (node (lf 1035945575395639430) (lf 8559964867118130970636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324303) (lf 7969786163542802956324) (lf 69826438324303) (lf 69826438324303)) (lf 14362402902)) (node (node (lf 12013838499) (lf 9150593979034708475980) (lf 12013838499) (lf 12013838499)) (node (lf 14698569923) (lf 8191246158425383026700) (lf 14698569923) (lf 14698569923)) (node (lf 14093884494345342271550) (lf 8191210153817619808312) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 981901276328181844))) (node (node (node (lf 1409392645) (lf 1080990361923141660) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 6493929528659879837704) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 8191048005539336503318) (lf 53332690034775) (lf 53332690034775)) (lf 3506491)) (node (node (lf 1302663) (lf 14362329174) (lf 1302663) (lf 1302663)) (node (lf 5570617411) (lf 8781478916191355863048) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 8781442897289941483546) (lf 135805726941351) (lf 135805726941351)) (lf 3342703)) (node (node (lf 118759605059720) (lf 9150539923744552026166) (lf 118759605059720) (lf 118759605059720)) (node (lf 99740291179273090748661770) (lf 792710503452639244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192074417) (lf 7305739406784581795878) (lf 132507192074417) (lf 132507192074417)) (lf 1138814)) (node (node (lf 15302172804) (lf 1008922873220038740) (lf 15302172804) (lf 15302172804)) (node (lf 118761551593620) (lf 6272586620770541846548) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178761) (lf 8191237178713918963774) (lf 3178761) (lf 3178761)) (lf 1080983766665396314))) (node (node (node (lf 1105927) (lf 14362001460) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 747672307484590088) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288929) (lf 7231871356900223533078) (lf 6510288929) (lf 6510288929)) (lf 3457353)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (node (lf 55530505183301) (lf 8560199052099731406856) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 792724797103849504) (lf 66527500738633) (lf 66527500738633)) (lf 3408255)) (node (node (lf 18143888187405) (lf 1117021358502264890) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758980293) (lf 6494001588452941152268) (lf 13758980293) (lf 13758980293)) (node (lf 1728691) (lf 8560181054193896308774) (lf 1728691) (lf 1728691)) (lf 119856096297012)) (node (node (lf 1400875) (lf 1080981566769725526) (lf 1400875) (lf 1400875)) (node (lf 135804653068487) (lf 999880487445200916) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 8781560015069509140550) (lf 3293455) (lf 3293455)) (lf 1117024658312331376)))) (node (node (node (node (lf 155655) (lf 8456077340) (lf 155655) (lf 155655)) (node (lf 7449485359) (lf 6789032397843495747592) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 7453277320681902964756) (lf 66526963769417) (lf 66526963769417)) (lf 3277089)) (node (node (lf 1155211) (lf 16643981370) (lf 1155211) (lf 1155211)) (node (lf 1515577) (lf 6494001586253917896712) (lf 1515577) (lf 1515577)) (node (lf 1603336999258325028) (lf 7969876227838769135638) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277145)) (node (node (lf 1237015) (lf 1117015860944044076) (lf 1237015) (lf 1237015)) (node (lf 47834058006599) (lf 8781316788803793485836) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207851638955) (lf 972886377069330464) (lf 129207851638955) (lf 129207851638955)) (lf 1105964)) (node (node (lf 1297054836638056464) (lf 1117015860944044104) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1728595) (lf 8560081960708442816524) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8560118009296671146032) (lf 2039929) (lf 2039929)) (lf 119856096297032))) (node (node (node (lf 1204363) (lf 1117004865827602460) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 7231790284410349322248) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 8781541973183208931348) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244337)) (node (node (lf 253963) (lf 136353133035596) (lf 253963) (lf 253963)) (node (lf 12819292335) (lf 7305703361494888349704) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563847118798918) (lf 6272631660065350516762) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231)) (node (node (lf 12416376981) (lf 117656200593460) (lf 12416376981) (lf 12416376981)) (node (lf 57730333745223) (lf 6272586616372495335436) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192090855) (lf 8560172045895129923620) (lf 132507192090855) (lf 132507192090855)) (lf 15033524320)) (node (node (lf 15235080355) (lf 1035940072937799756) (lf 15235080355) (lf 15235080355)) (node (lf 48933972254741) (lf 8781695091172493295628) (lf 48933972254741) (lf 48933972254741)) (node (lf 991345) (lf 8191237175415384080440) (lf 991345) (lf 991345)) (lf 116557561708628))) (node (node (node (lf 4630814725) (lf 128651317035036) (lf 4630814725) (lf 4630814725)) (node (lf 1387139475112869924) (lf 7453160220494521352200) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 105784551419033653416149022) (lf 855766396733489174) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (node (lf 13624713411) (lf 7969849198544423469064) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 7969822186842263846938) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424627)) (node (node (lf 50031738740763) (lf 1116992771602710582) (lf 50031738740763) (lf 50031738740763)) (node (lf 129207314784459) (lf 891789696731185164) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 8560118003799113007142) (lf 974947) (lf 974947)) (lf 116557561364524)) (node (node (lf 10846928735012479320070) (lf 9150639019429028773972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48934106488855) (lf 7305604288900155785236) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 8560262132181328658494) (lf 3293449) (lf 3293449)) (lf 1026943869403299936))) (node (node (node (lf 581639) (lf 15704342580) (lf 581639) (lf 581639)) (node (lf 101717107859607) (lf 855758700152094728) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 7231889371298733047830) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 10134659219) (lf 15704506474) (lf 10134659219) (lf 10134659219)) (node (lf 97926681079912863791333380) (lf 8781695088973470040072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835916005) (lf 972868784883023904) (lf 136904835916005) (lf 136904835916005)) (lf 112159246352395)) (node (node (lf 2214846487) (lf 963886874261880904) (lf 2214846487) (lf 2214846487)) (node (lf 112713499443340) (lf 7453232280287582666764) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147495) (lf 8781623047872106397734) (lf 8121147495) (lf 8121147495)) (lf 918834388870463542)) (node (node (lf 90068884478223274941366282) (lf 9150666047623862812768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061571270) (lf 6493992585651732906004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 8781650087062056714310) (lf 3162391) (lf 3162391)) (lf 136348771008632)))) (node (node (node (node (lf 286739) (lf 918834384642424860) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 7969624018563054534664) (lf 4228243495) (lf 4228243495)) (node (lf 136903762043093) (lf 7305739396888977145876) (lf 136903762043093) (lf 136903762043093)) (lf 3211559)) (node (node (lf 1155085) (lf 14362001480) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 7305658325498614562824) (lf 16711622839) (lf 16711622839)) (node (lf 128108474179749) (lf 8191246163922941165590) (lf 128108474179749) (lf 128108474179749)) (lf 3539291)) (node (node (lf 10256777044239291965446) (lf 1116992771199516724) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 98531217785703672605851654) (lf 6124994649384040972300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207784521898) (lf 1044953867785797664) (lf 129207784521898) (lf 129207784521898)) (lf 12214255627)) (node (node (lf 1297089471455674384) (lf 126452293746760) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 5839151171) (lf 8781478918390379118604) (lf 5839151171) (lf 5839151171)) (node (lf 136905775325369) (lf 7969876242132420296752) (lf 136905775325369) (lf 136905775325369)) (lf 136348770959432))) (node (node (node (lf 1597587) (lf 1008923970718318620) (lf 1597587) (lf 1597587)) (node (lf 11216124826914795126800) (lf 8191020976244990836744) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066955) (lf 8191327227616722354196) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 647215) (lf 125358553464916) (lf 647215) (lf 647215)) (node (lf 1564849) (lf 8781442887394336833544) (lf 1564849) (lf 1564849)) (node (lf 131407277777095) (lf 6272640667264605274138) (lf 131407277777095) (lf 131407277777095)) (lf 3391851)) (node (node (lf 14564139159) (lf 123153758814260) (lf 14564139159) (lf 14564139159)) (node (lf 48933166948361) (lf 7231817308207136849932) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913796782) (lf 7453250308979743342630) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15435874315)) (node (node (lf 55528894341157) (lf 1117004866230616140) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531272257522401300) (lf 6272568606372032331796) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3187075) (lf 8191246182614638837816) (lf 3187075) (lf 3187075)) (lf 1035945571099918422))) (node (node (node (lf 13221568645) (lf 15033172012) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 8781325793804024987656) (lf 1499191) (lf 1499191)) (node (lf 123710025162911) (lf 999881586956828694) (lf 123710025162911) (lf 123710025162911)) (lf 3195205)) (node (node (lf 2214731785) (lf 136354475212896) (lf 2214731785) (lf 2214731785)) (node (lf 14161600707) (lf 7969876220142187741192) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 8191246166121964421146) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249)) (node (node (lf 86871821664394) (lf 1117004865827602490) (lf 86871821664394) (lf 86871821664394)) (node (lf 1053962173263995018) (lf 1044912086343483404) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 811059) (lf 8781505954281794551846) (lf 811059) (lf 811059)) (lf 125353386082348)) (node (node (lf 127005338427555) (lf 1117009264277127252) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311441748167) (lf 747678904554356756) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244301) (lf 8781541999571487998020) (lf 3244301) (lf 3244301)) (lf 123154631475296))) (node (node (node (lf 1630343) (lf 12214288438) (lf 1630343) (lf 1630343)) (node (lf 105015642841239) (lf 972852292208558088) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772459235) (lf 7305703369191469744150) (lf 15772459235) (lf 15772459235)) (lf 3490125)) (node (node (lf 10403111059) (lf 136347495333932) (lf 10403111059) (lf 10403111059)) (node (lf 125908377247941) (lf 6051198665889813790732) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957033582820) (lf 891809487940616224) (lf 131957033582820) (lf 131957033582820)) (lf 1138716)) (node (node (lf 4228112411) (lf 1117009263874179144) (lf 4228112411) (lf 4228112411)) (node (lf 6375989319) (lf 6789167508031340363788) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 8560081977201117233194) (lf 8523800663) (lf 8523800663)) (lf 1008906381418037302)) (node (node (lf 1053937981793255562) (lf 9150666050922397696102) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9076798002144061472918) (lf 6494001592850987663380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293463) (lf 475164)))) (node (node (node (node (lf 1106053) (lf 117653516009500) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 5534689829625983565832) (lf 11879702695) (lf 11879702695)) (node (lf 16711885015) (lf 7453367392674450538516) (lf 16711885015) (lf 16711885015)) (lf 3326247)) (node (node (lf 81000834017446539126980612) (lf 15435874376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1414164371814629418) (lf 8560036922513145774088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 125909249589412) (lf 738675003700281370) (lf 125909249589412) (lf 125909249589412)) (lf 3318163)) (node (node (lf 12282224791) (lf 123151745351732) (lf 12282224791) (lf 12282224791)) (node (lf 127008023044291) (lf 7305586270103599759372) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574827) (lf 6789167521225479897124) (lf 69826572574827) (lf 69826572574827)) (lf 1105992)) (node (node (lf 2885984291) (lf 136347898544200) (lf 2885984291) (lf 2885984291)) (node (lf 14295916691) (lf 8560172032700990390284) (lf 14295916691) (lf 14295916691)) (node (lf 136905708208312) (lf 7969903263730184568880) (lf 136905708208312) (lf 136905708208312)) (lf 981896878281670732))) (node (node (node (lf 872488965) (lf 119855223881756) (lf 872488965) (lf 872488965)) (node (lf 16174686353) (lf 675614713043927048) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244826) (lf 693636808134836246) (lf 122060489244826) (lf 122060489244826)) (lf 3522869)) (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (node (lf 1597507) (lf 7453313342881852227592) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 6494019610548032061466) (lf 131407143526599) (lf 131407143526599)) (lf 3539307)) (node (node (lf 101165137297544) (lf 1116992771199549494) (lf 101165137297544) (lf 101165137297544)) (node (lf 12101532535098123534344) (lf 8781343810401557757964) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1974385) (lf 7305703377987562766374) (lf 1974385) (lf 1974385)) (lf 16644104312)) (node (node (lf 15302172834) (lf 963886876946251860) (lf 15302172834) (lf 15302172834)) (node (lf 118761551708356) (lf 7453160227091591118868) (lf 118761551708356) (lf 118761551708356)) (node (lf 3252619) (lf 8560262128882793775160) (lf 3252619) (lf 3252619)) (lf 117657073336406))) (node (node (node (lf 11074183301) (lf 16643981356) (lf 11074183301) (lf 11074183301)) (node (lf 30239992635415) (lf 7305604282303086018568) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269340830) (lf 7231862349700968775702) (lf 123160269340830) (lf 123160269340830)) (lf 3260743)) (node (node (lf 1187981) (lf 136354743648356) (lf 1187981) (lf 1187981)) (node (lf 1613893) (lf 7969885227341442498568) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 765702099425329184) (lf 62129454243913) (lf 62129454243913)) (lf 3187075)) (node (node (lf 981871590588432522) (lf 1117010363385823290) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 42336231399437) (lf 7231862344203410636812) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 8560172046994641551398) (lf 2023635) (lf 2023635)) (lf 128652189450284)) (node (node (lf 1035923583015338118) (lf 1035945570495938646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311441649815) (lf 882786895388737556) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 8781695121958818873412) (lf 3162383) (lf 3162383)) (lf 126452897923174))) (node (node (node (lf 9740205138888510980100) (lf 125356540198966) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802505322647) (lf 6125057697579801018376) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007363) (lf 7305739397988488773654) (lf 15504007363) (lf 15504007363)) (lf 3473749)) (node (node (lf 14161240211) (lf 8456306732) (lf 14161240211) (lf 14161240211)) (node (lf 954875284410613892) (lf 6789068428839538032652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925227) (lf 999900278654697504) (lf 1925227) (lf 1925227)) (lf 9328721948)) (node (node (lf 6375858207) (lf 1053959967663112264) (lf 6375858207) (lf 6375858207)) (node (lf 15101173905) (lf 7969759128750899150860) (lf 15101173905) (lf 15101173905)) (node (lf 7986667575) (lf 8781478934883053535274) (lf 7986667575) (lf 7986667575)) (lf 100064618856502)) (node (node (lf 26941055131661) (lf 5460866824533992112136) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106603593) (lf 7453232284685629177876) (lf 48934106603593) (lf 48934106603593)) (lf 3244315) (lf 15033171996))))) (node (node (node (node (node (lf 155653) (lf 1032220) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 6124949611188743929864) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 8560054943508725055508) (lf 53332287332425) (lf 53332287332425)) (lf 3178785)) (node (node (lf 221195) (lf 589882) (lf 221195) (lf 221195)) (node (lf 9076626847213796245654) (lf 7453223270889304653832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731139018789) (lf 8191210135125922136086) (lf 57731139018789) (lf 57731139018789)) (lf 3473751)) (node (node (lf 14295408787) (lf 1117010363385823276) (lf 14295408787) (lf 14295408787)) (node (lf 1630279) (lf 7969660049559096819724) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 1044942872669356064) (lf 131407411962059) (lf 131407411962059)) (lf 128652189450268)) (node (node (lf 14966579351) (lf 119855223881800) (lf 14966579351) (lf 14966579351)) (node (lf 16107798672) (lf 7305703363693911605260) (lf 16107798672) (lf 16107798672)) (node (lf 16577781943) (lf 8560262121186212380714) (lf 16577781943) (lf 16577781943)) (lf 112159246352456))) (node (node (node (lf 1204359) (lf 126450682888220) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 6493920521460625080328) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454570708) (lf 7969885233938512265236) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3522861)) (node (node (lf 253969) (lf 116561923440716) (lf 253969) (lf 253969)) (node (lf 11732412989545260630046) (lf 6789194527430081380360) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273252903) (lf 882790193923620890) (lf 57731273252903) (lf 57731273252903)) (lf 3506533)) (node (node (lf 118209782210711) (lf 116556688949300) (lf 118209782210711) (lf 118209782210711)) (node (lf 48933166964805) (lf 8781325796003048243212) (lf 48933166964805) (lf 48933166964805)) (node (lf 110620845065368920025317422) (lf 8560081973902582349860) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 14630838362)) (node (node (lf 15235063971) (lf 1008918475173527628) (lf 15235063971) (lf 15235063971)) (node (lf 14698569875) (lf 8560181039900245147660) (lf 14698569875) (lf 14698569875)) (node (lf 1040505) (lf 8781505964177399201848) (lf 1040505) (lf 1040505)) (lf 1008922874092453972))) (node (node (node (lf 2483134469) (lf 126452293746716) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 6789077433839769534472) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 738672804677025814) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 1433735) (lf 123159932829786) (lf 1433735) (lf 1433735)) (node (lf 6644359235) (lf 7231979435594699227144) (lf 6644359235) (lf 6644359235)) (node (lf 131407143297191) (lf 7010591495007622332442) (lf 131407143297191) (lf 131407143297191)) (lf 3482023)) (node (node (lf 118759605043336) (lf 9150548930943806783542) (lf 118759605043336) (lf 118759605043336)) (node (lf 99740291233317385855918090) (lf 828739301008474124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194289) (lf 7453313359374526644262) (lf 16175194289) (lf 16175194289)) (lf 100064886702124)) (node (node (lf 1368103) (lf 9150611997831264501844) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 6789095454835348815892) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 7969885257028256448574) (lf 3211529) (lf 3211529)) (lf 1117012563415990362))) (node (node (node (lf 73735) (lf 14630469684) (lf 73735) (lf 73735)) (node (lf 101717107957911) (lf 765686706262507528) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321433) (lf 7305658333195195957270) (lf 15101321433) (lf 15101321433)) (lf 3490121)) (node (node (lf 1543675923) (lf 15436071014) (lf 1543675923) (lf 1543675923)) (node (lf 55531042054213) (lf 8781559980984648679432) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 828753594659684384) (lf 66528037642313) (lf 66528037642313)) (lf 9328361479)) (node (node (lf 1279038238836817932) (lf 136347898544186) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758980237) (lf 6789149493632830849036) (lf 13758980237) (lf 13758980237)) (node (lf 135255098540210) (lf 8560199068592405823526) (lf 135255098540210) (lf 135255098540210)) (lf 131950724382772)) (node (node (lf 32438747504683) (lf 1117010363788755030) (lf 32438747504683) (lf 32438747504683)) (node (lf 122609976533143) (lf 1044916484389994516) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 8560262136579375169606) (lf 3326223) (lf 3326223)) (lf 131950456062064)))) (node (node (node (node (lf 155659) (lf 136347495333916) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 7231754255613330292744) (lf 3154468903) (lf 3154468903)) (node (lf 12691792317210438565960) (lf 8560081965106489327636) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293473)) (node (node (lf 1269899) (lf 1032250) (lf 1269899) (lf 1269899)) (node (lf 66524279136309) (lf 6789149491433807593480) (lf 66524279136309) (lf 66524279136309)) (node (lf 1603338648727093284) (lf 8560172038198548529174) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359067)) (node (node (lf 10256632915856606773254) (lf 123153758814252) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 56630151028807) (lf 5682272791614206427148) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857656139978) (lf 999907975236206624) (lf 130857656139978) (lf 130857656139978)) (lf 1138732)) (node (node (lf 10625756950164884652048) (lf 123153758814280) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5839167571) (lf 7305739392490930634764) (lf 5839167571) (lf 5839167571)) (node (lf 8121032793) (lf 8781478938181588418608) (lf 8121032793) (lf 8121032793)) (lf 123154362794056))) (node (node (node (lf 1335435) (lf 112158642372636) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 7305577260705321746440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558297154224275482) (lf 8191264177221939052564) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260721)) (node (node (lf 385031) (lf 13691240524) (lf 385031) (lf 385031)) (node (lf 12819292319) (lf 7453277314084833198088) (lf 12819292319) (lf 12819292319)) (node (lf 108203214782563847118798886) (lf 6493992588950267789338) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615)) (node (node (lf 14563860629) (lf 1117012562409111604) (lf 14563860629) (lf 14563860629)) (node (lf 48933166964745) (lf 6493947545257412608012) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 8781623046772594769956) (lf 132507192090799) (lf 132507192090799)) (lf 15301927012)) (node (node (lf 12013887651) (lf 9150639015030982262860) (lf 12013887651) (lf 12013887651)) (node (lf 1531272257522516036) (lf 675621310113693716) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 991329) (lf 8560172056890246201400) (lf 991329) (lf 991329)) (lf 981902375571374166))) (node (node (node (lf 9463472261) (lf 131949851967516) (lf 9463472261) (lf 9463472261)) (node (lf 1387139475112869908) (lf 7969669054559328321544) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 105785658228184424395685918) (lf 882787994900365334) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309887)) (node (node (lf 1140957193) (lf 126458870415456) (lf 1140957193) (lf 1140957193)) (node (lf 14161584323) (lf 8191210127429340741640) (lf 14161584323) (lf 14161584323)) (node (lf 8781695141208057757862) (lf 8191183115727181119514) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506547)) (node (node (lf 85231410240267290920763402) (lf 123151745351738) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 129207314768067) (lf 909804095509102604) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 8781478932684030279718) (lf 974931) (lf 974931)) (lf 117656804573228)) (node (node (lf 10847144907794593103878) (lf 1053958869493825620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232641372183) (lf 7969687075554907602964) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 7969885260326791331908) (lf 3326217) (lf 3326217)) (lf 1035951068658057312))) (node (node (node (lf 1122439) (lf 16107044916) (lf 1122439) (lf 1122439)) (node (lf 135802102669479) (lf 882780298318970888) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 7453250300183650320406) (lf 7181475939) (lf 7181475939)) (lf 3293515)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (node (lf 117111747289283) (lf 5534689831825006821388) (lf 117111747289283) (lf 117111747289283)) (node (lf 136905372803303) (lf 1044926379994693664) (lf 136905372803303) (lf 136905372803303)) (lf 117656804573195)) (node (node (lf 4228128799) (lf 1008922871206674504) (lf 4228128799) (lf 4228128799)) (node (lf 5302214727) (lf 8191102043237306908684) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 8560289140584953397286) (lf 8121147479) (lf 8121147479)) (lf 963870385144250422)) (node (node (lf 90068884532267569981440010) (lf 1080987064327864416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8191327264458147414166) (lf 7231862348601457147924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 8781695123058330501190) (lf 3211543) (lf 3211543)) (lf 360476)))) (node (node (node (node (lf 548883) (lf 963870381587218460) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 8190984947447971807240) (lf 7449468967) (lf 7449468967)) (node (lf 14564384981) (lf 8781478922788425629716) (lf 14564384981) (lf 14564384981)) (lf 3227943)) (node (node (lf 42334217805837) (lf 14630469704) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 7453232278088559411208) (lf 16711622839) (lf 16711622839)) (node (lf 127558718603460) (lf 8560181045397803286550) (lf 127558718603460) (lf 127558718603460)) (lf 3162463)) (node (node (lf 84023517546408279781031942) (lf 100064014286900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98531217821732469624815622) (lf 6272568601973985820684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071985919098699946) (lf 1071975465952673824) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 12214951990)) (node (node (lf 1297089471455658000) (lf 1117021358502264904) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14430150867) (lf 7231979437793722482700) (lf 14430150867) (lf 14430150867)) (node (lf 136904835801273) (lf 8191237171017337569328) (lf 136904835801273) (lf 136904835801273)) (lf 9060728904))) (node (node (node (lf 1597603) (lf 1117010363385823260) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795126800) (lf 8559955857719852957704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066907) (lf 8560262109091584475156) (lf 122610245066907) (lf 122610245066907)) (lf 3424565)) (node (node (lf 81605370723245044590002182) (lf 136353669906516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819308721) (lf 7010591485112017682440) (lf 12819308721) (lf 12819308721)) (node (lf 131407277777063) (lf 6789149501329412243482) (lf 131407277777063) (lf 131407277777063)) (lf 3441003)) (node (node (lf 14563844233) (lf 1117021358502264884) (lf 14563844233) (lf 14563844233)) (node (lf 57729259970569) (lf 7305604284502109274124) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436268718) (lf 8781415882289246978086) (lf 131957436268718) (lf 131957436268718)) (lf 15704580202)) (node (node (lf 10773132750418740527108) (lf 8265105231896812109908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119311307530437) (lf 6493929535256949604372) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 8560181064089500958776) (lf 3195139) (lf 3195139)) (lf 1053959969877868630))) (node (node (node (lf 10000375941) (lf 15301640236) (lf 10000375941) (lf 10000375941)) (node (lf 34638441930791) (lf 693629111553441800) (lf 34638441930791) (lf 34638441930791)) (node (lf 123160269373654) (lf 1044917583901622294) (lf 123160269373654) (lf 123160269373654)) (lf 3162439)) (node (node (lf 3288473609) (lf 15033417824) (lf 3288473609) (lf 3288473609)) (node (lf 15235342531) (lf 8560172030501967134728) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 8191327230915257237530) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 981871590588432522) (lf 112158642372666) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8634058123378647646346) (lf 6272631652368769122316) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 679987) (lf 7305793449980110340134) (lf 679987) (lf 679987)) (lf 126452897726508)) (node (node (lf 127005875298467) (lf 981902374967394390) (lf 127005875298467) (lf 127005875298467)) (node (lf 122610110881991) (lf 765693303332274196) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 8560199085085080240196) (lf 3260685) (lf 3260685)) (lf 1117018061242564708))) (node (node (node (lf 1122313) (lf 12214403126) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 999873890375434248) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789635) (lf 7969786155846221561878) (lf 15369789635) (lf 15369789635)) (lf 3375445)) (node (node (lf 12013723795) (lf 136347495383084) (lf 12013723795) (lf 12013723795)) (node (lf 125907840311429) (lf 6124985642184786214924) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 972874282441244704) (lf 136355080093924) (lf 136355080093924)) (lf 9328492572)) (node (node (lf 6375596059) (lf 116556688949320) (lf 6375596059) (lf 6375596059)) (node (lf 7449731143) (lf 7010528436916257636364) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 7010591503803715354666) (lf 8523800631) (lf 8523800631)) (lf 1053942377691824182)) (node (node (lf 128654538793098) (lf 1117019159881777254) (lf 128654538793098) (lf 128654538793098)) (node (lf 9076798001593970114710) (lf 6789149498030877360148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326231) (lf 589852)))) (node (node (node (node (lf 1138821) (lf 136347495383068) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 5682263782215928414216) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 8191237155624174780436) (lf 136904298930389) (lf 136904298930389)) (lf 3162411)) (node (node (lf 79174300680324) (lf 15704342600) (lf 79174300680324) (lf 79174300680324)) (node (lf 1414164371814629402) (lf 8781397851398063046664) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 127558718357668) (lf 747682203089240090) (lf 127558718357668) (lf 127558718357668)) (lf 3514795)) (node (node (lf 14429708439) (lf 136347495497780) (lf 14429708439) (lf 14429708439)) (node (lf 117661100425350) (lf 7453160222693544607756) (lf 117661100425350) (lf 117661100425350)) (node (lf 69826572574823) (lf 7969759141945038684196) (lf 69826572574823) (lf 69826572574823)) (lf 1138760)) (node (node (lf 2886000675) (lf 9150539935839179931724) (lf 2886000675) (lf 2886000675)) (node (lf 14698602707) (lf 8781532961585907662860) (lf 14698602707) (lf 14698602707)) (node (lf 1121531562716496056) (lf 8560262124484747264048) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1026932874287022156))) (node (node (node (lf 1409359877) (lf 1117015860944044060) (lf 1409359877) (lf 1409359877)) (node (lf 131953275027600) (lf 6051207670890045292552) (lf 131953275027600) (lf 131953275027600)) (node (lf 122060489179290) (lf 6272586621870053474326) (lf 122060489179290) (lf 122060489179290)) (lf 3359031)) (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (node (lf 4765294659) (lf 7969822176946659196936) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 6789167515727921758234) (lf 131407143526567) (lf 131407143526567)) (lf 3162479)) (node (node (lf 118757323341960) (lf 100064014434358) (lf 118757323341960) (lf 118757323341960)) (node (lf 1663051) (lf 738667307118886924) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 7969786164642314584102) (lf 62129856913457) (lf 62129856913457)) (lf 16644137080)) (node (node (lf 125355399856260) (lf 8634085149367948017748) (lf 125355399856260) (lf 125355399856260)) (node (lf 118761551708308) (lf 8559964871516177481748) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260675) (lf 8781695115361749106744) (lf 3260675) (lf 3260675)) (lf 1008926172358901850))) (node (node (node (lf 13221666949) (lf 1032236) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 8559982879317617229832) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177982622) (lf 7969732112650693017622) (lf 122610177982622) (lf 122610177982622)) (lf 3293511)) (node (node (lf 11879456905) (lf 15301853284) (lf 11879456905) (lf 11879456905)) (node (lf 42336097181763) (lf 8560181037701221892104) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500755017) (lf 792723697592205344) (lf 66527500755017) (lf 66527500755017)) (lf 3219847)) (node (node (lf 18143888236565) (lf 117656200593466) (lf 18143888236565) (lf 18143888236565)) (node (lf 182524098199620) (lf 7969732107153134878732) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023603) (lf 8781532975879558823974) (lf 2023603) (lf 2023603)) (lf 136348770959404)) (node (node (lf 1035927981061849222) (lf 9150639020528540401750) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122609976631495) (lf 891794094777696276) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 7969903275824812474438) (lf 3211535) (lf 3211535)) (lf 1080992562758418538))) (node (node (node (lf 1188989884648439812) (lf 128655075131446) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968320663) (lf 6272631650169745866760) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007331) (lf 7453313350578433622038) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 7748434236364146507923) (lf 1117004865827602476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026932878448541828) (lf 7010429357724455305228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076604459) (lf 891817184522125344) (lf 61030076604459) (lf 61030076604459)) (lf 112159514787868)) (node (node (lf 10671579287) (lf 1080981565829988424) (lf 10671579287) (lf 10671579287)) (node (lf 16174915729) (lf 8560054939110678544396) (lf 16174915729) (lf 16174915729)) (node (lf 16712130791) (lf 7453340383171314171946) (lf 16712130791) (lf 16712130791)) (lf 100064887291958)) (node (node (lf 24741897609229) (lf 5534653800828964536328) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 8560036929110215540756) (lf 66526426882133) (lf 66526426882133)) (lf 3277083) (lf 15301640220))))) (node (node (node (node (node (lf 286725) (lf 131948911886364) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 6272523563778688778248) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 7231916391796985692180) (lf 66526963769429) (lf 66526963769429)) (lf 3211553)) (node (node (lf 352267) (lf 15033172026) (lf 352267) (lf 352267)) (node (lf 9076653869361651826838) (lf 8781388844198808289288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603338648727339076) (lf 8781505945485701529622) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3490135)) (node (node (lf 14295408773) (lf 117656200593452) (lf 14295408773) (lf 14295408773)) (node (lf 47833655337027) (lf 8191020978444014092300) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962027) (lf 1071964470836232224) (lf 131407411962027) (lf 131407411962027)) (lf 136348770959388)) (node (node (lf 14966841503) (lf 1053965465221333064) (lf 14966841503) (lf 14966841503)) (node (lf 131956429389968) (lf 7969786150348663422988) (lf 131956429389968) (lf 131956429389968)) (node (lf 16577650871) (lf 7231952435987167510576) (lf 16577650871) (lf 16577650871)) (lf 112159514787912))) (node (node (node (lf 1335431) (lf 136347495497756) (lf 1335431) (lf 1335431)) (node (lf 12819226791) (lf 6789068426640514777096) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 8191246162823429537812) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 385041) (lf 125358016593996) (lf 385041) (lf 385041)) (node (lf 11732696719070832476190) (lf 7010555456314998652936) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 61029808365639) (lf 891797393312579610) (lf 61029808365639) (lf 61029808365639)) (lf 3539301)) (node (node (lf 7896026205551422750854) (lf 1008923970718318644) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729259987013) (lf 6051225687487578062860) (lf 57729259987013) (lf 57729259987013)) (node (lf 110621361578709332299202606) (lf 7231952429390097743908) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 14630871130)) (node (node (lf 11476983971) (lf 9150611993433217990732) (lf 11476983971) (lf 11476983971)) (node (lf 8043744303020015894674) (lf 8781559983183671934988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040497) (lf 7305793459875714990136) (lf 1040497) (lf 1040497)) (lf 1026937272333533268))) (node (node (node (lf 4630618117) (lf 1080992560946429980) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 7231799291609604079624) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 747680004065984534) (lf 69825498701911) (lf 69825498701911)) (lf 3162431)) (node (node (lf 1433759) (lf 136354072559706) (lf 1433759) (lf 1433759)) (node (lf 6644392003) (lf 7305766411889671651336) (lf 6644392003) (lf 6644392003)) (node (lf 135805189808295) (lf 7305739400187512029210) (lf 135805189808295) (lf 135805189808295)) (lf 3359091)) (node (node (lf 1269787) (lf 1008906380545622070) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 855760899175350284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145137) (lf 7969822193439333613606) (lf 16175145137) (lf 16175145137)) (lf 9328721964)) (node (node (lf 30239724199971) (lf 9150621005030519259220) (lf 30239724199971) (lf 30239724199971)) (node (lf 52232775721031) (lf 7010456383720266088468) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 8191246185913173721150) (lf 3227913) (lf 3227913)) (lf 1117012563684425818))) (node (node (node (lf 188423) (lf 15033172020) (lf 188423) (lf 188423)) (node (lf 105015777091751) (lf 792708304429383688) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101313240) (lf 7969741119849947774998) (lf 15101313240) (lf 15101313240)) (lf 3162443)) (node (node (lf 1812111379) (lf 131957099724906) (lf 1812111379) (lf 1812111379)) (node (lf 55531042086981) (lf 8560262102494514708488) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960349040712) (lf 882796790993436704) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1105931)) (node (node (lf 1302559) (lf 1117004865827602504) (lf 1302559) (lf 1302559)) (node (lf 112713566560397) (lf 7231871351402665394188) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 8781559997477323096102) (lf 2023543) (lf 2023543)) (lf 136348770959412)) (node (node (lf 58827831877675) (lf 9150639022727563657306) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804653068439) (lf 1071938082556870676) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 8781623065464292442182) (lf 3195157) (lf 3195157)) (lf 131950724497520)))) (node (node (node (node (lf 286731) (lf 8456142876) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 7305541231908302716936) (lf 4228243499) (lf 4228243499)) (node (lf 12691900407449987498056) (lf 8781442893991406600212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3195173)) (node (node (lf 1400971) (lf 13690830920) (lf 1400971) (lf 1400971)) (node (lf 171531867463734) (lf 7010510420318724866056) (lf 171531867463734) (lf 171531867463734)) (node (lf 128108474425541) (lf 8781532967083465801750) (lf 128108474425541) (lf 128108474425541)) (lf 3473755)) (node (node (lf 10256777031044682629126) (lf 1117021358502264876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 56630687899719) (lf 675616912067182604) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 1044943972181000224) (lf 130857656139946) (lf 130857656139946)) (lf 1138740)) (node (node (lf 1297089471455674396) (lf 1117018059967332424) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 6107603027) (lf 8191183108030599725068) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543862660726840) (lf 7305766433879904206896) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 125353386082376))) (node (node (node (lf 1597579) (lf 1117009263874179100) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 7453151213295266594824) (lf 1450033) (lf 1450033)) (node (lf 1558297154224209946) (lf 8560199058696801173524) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309873)) (node (node (lf 385055) (lf 117661971955796) (lf 385055) (lf 385055)) (node (lf 105015575691422) (lf 7969786148149640167432) (lf 105015575691422) (lf 105015575691422)) (node (lf 128108608643271) (lf 6789140494130157486106) (lf 128108608643271) (lf 128108608643271)) (lf 3309929)) (node (node (lf 12416376969) (lf 119855223881780) (lf 12416376969) (lf 12416376969)) (node (lf 57729259986953) (lf 6789095450437302304780) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058031) (lf 6789167522324991524902) (lf 132507192058031) (lf 132507192058031)) (lf 15301959780)) (node (node (lf 15235113123) (lf 1053954471447314508) (lf 15235113123) (lf 15235113123)) (node (lf 1531272257522515988) (lf 6051207677487115059220) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 925793) (lf 8781532985775163473976) (lf 925793) (lf 925793)) (lf 1008923973335646294))) (node (node (node (lf 10000343173) (lf 136347898544156) (lf 10000343173) (lf 10000343173)) (node (lf 1387137825643986964) (lf 8191029983444245594120) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195735) (lf 891795194289324054) (lf 123710025195735) (lf 123710025195735)) (lf 3350935)) (node (node (lf 2214731789) (lf 128657893703776) (lf 2214731789) (lf 2214731789)) (node (lf 15235326147) (lf 7305793433487435923464) (lf 15235326147) (lf 15235326147)) (node (lf 9076843046387410583718) (lf 8560117997202043240474) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3252619)) (node (node (lf 85232590831888008332066826) (lf 136347495497786) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 981896882577490058) (lf 972854491231813644) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 8191210143922015158310) (lf 974899) (lf 974899)) (lf 119856096297004)) (node (node (lf 10847144912193109417990) (lf 9150666041026793046100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 103367511432038939215151174) (lf 8191048004439824875540) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 8191246189211708604484) (lf 3178765) (lf 3178765)) (lf 1117015861950873696))) (node (node (node (lf 1237127) (lf 16643981364) (lf 1237127) (lf 1237127)) (node (lf 135802102669463) (lf 891787497707929608) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181492323) (lf 8191120063133374562326) (lf 7181492323) (lf 7181492323)) (lf 3342667)) (node (node (lf 12013707411) (lf 16107159664) (lf 12013707411) (lf 12013707411)) (node (lf 125907840311491) (lf 5682263784414951669772) (lf 125907840311491) (lf 125907840311491)) (node (lf 136905372803301) (lf 891806189405683744) (lf 136905372803301) (lf 136905372803301)) (lf 123154362793995)) (node (node (lf 6375612447) (lf 1053958868151468104) (lf 6375612447) (lf 6375612447)) (node (lf 6375989323) (lf 8560036924712169029644) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 6789194546121779052586) (lf 8121147447) (lf 8121147447)) (lf 981884783653765174)) (node (node (lf 129204361715875) (lf 1117015861346893920) (lf 129204361715875) (lf 129204361715875)) (node (lf 9076798002144061571222) (lf 8191093040436098662420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 8781695125257353756746) (lf 3227927) (lf 3227927)) (lf 426012)))) (node (node (node (node (lf 548899) (lf 1035927976698888220) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 8559919828922833928200) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930391) (lf 7305766418486741418004) (lf 136904298930391) (lf 136904298930391)) (lf 3260711)) (node (node (lf 80999653353768227677749252) (lf 15033172040) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2039993) (lf 7969741112153366380552) (lf 2039993) (lf 2039993)) (node (lf 127558718603428) (lf 8781541974282720559126) (lf 127558718603428) (lf 127558718603428)) (lf 3211615)) (node (node (lf 12282159251) (lf 136347495383092) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768226848774) (lf 6493929530858903093260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 6789149506826970382372) (lf 1957999) (lf 1957999)) (lf 1105978)) (node (node (lf 1335331) (lf 128651317035080) (lf 1335331) (lf 1335331)) (node (lf 14698586323) (lf 8191210129628363997196) (lf 14698586323) (lf 14698586323)) (node (lf 136905708339416) (lf 7969885249331675054128) (lf 136905708339416) (lf 136905708339416)) (lf 9329164360))) (node (node (node (lf 7158066364012550996100) (lf 117656200593436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369155862660497424) (lf 8781316786604770230280) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610245001371) (lf 8560289130689348747284) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 1187979) (lf 14228111444) (lf 1187979) (lf 1187979)) (node (lf 1515697) (lf 7231952413996934955016) (lf 1515697) (lf 1515697)) (node (lf 135805324288199) (lf 7305658335394219212826) (lf 135805324288199) (lf 135805324288199)) (lf 3457387)) (node (node (lf 14564139157) (lf 131949851967540) (lf 14564139157) (lf 14564139157)) (node (lf 57730333745161) (lf 7969687071156861091852) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957436235950) (lf 6789194543922755797030) (lf 131957436235950) (lf 131957436235950)) (lf 15704612970)) (node (node (lf 10773348923200854310916) (lf 8634040113371674230868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117112149942421) (lf 7231799298206673846292) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 8781541992974418231352) (lf 3219847) (lf 3219847)) (lf 1117010364392734806))) (node (node (node (lf 11074117765) (lf 15704342572) (lf 11074117765) (lf 11074117765)) (node (lf 34638441930775) (lf 6493947543058389352456) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008928926708973726) (lf 6125057705276382412822) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211591)) (node (node (lf 3288604689) (lf 126459138850916) (lf 3288604689) (lf 3288604689)) (node (lf 14161633475) (lf 8781532959386884407304) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 8560262112390119358490) (lf 66527500755045) (lf 66527500755045)) (lf 3473785)) (node (node (lf 119857371897994) (lf 1117009263874179130) (lf 119857371897994) (lf 119857371897994)) (node (lf 1053962173196812426) (lf 6493992581253686394892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1666396739890462770) (lf 7969876236634862157862) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126453166161964)) (node (node (lf 127005875364007) (lf 9150593984532266614870) (lf 127005875364007) (lf 127005875364007)) (node (lf 122610110881943) (lf 828743699054985236) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 8781623064364780814404) (lf 3293453) (lf 3293453)) (lf 1117019160485757030))) (node (node (node (lf 1188959098322862084) (lf 112162400469046) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 105015642742935) (lf 1044909887320227848) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 8191147084731138834454) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 14161207443) (lf 8456192044) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182341) (lf 6272559594774731063308) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549880550) (lf 1044931877552914464) (lf 136355549880550) (lf 136355549880550)) (lf 9328558108)) (node (node (lf 4228112407) (lf 981902372551442504) (lf 4228112407) (lf 4228112407)) (node (lf 7449862223) (lf 7305676342096147333132) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 7305739408983605051434) (lf 7986798679) (lf 7986798679)) (lf 1116992772206690358)) (node (node (lf 128654337392778) (lf 9150666053121420951658) (lf 128654337392778) (lf 128654337392778)) (node (lf 1777753) (lf 7231871355800711905300) (lf 1777753) (lf 1777753)) (lf 3162395) (lf 13690830876)))) (node (node (node (node (lf 1204357) (lf 8456192028) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 666607513789169672) (lf 16040468655) (lf 16040468655)) (node (lf 15101272277) (lf 8560172037099036901396) (lf 15101272277) (lf 15101272277)) (lf 3195179)) (node (node (lf 918813498284261508) (lf 16107044936) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1414162721943142426) (lf 6494019600652427411464) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 765696601867157530) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 14429905047) (lf 8456306740) (lf 14429905047) (lf 14429905047)) (node (lf 126457193447558) (lf 7969669056758351577100) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856897071) (lf 8560054952304818077732) (lf 62129856897071) (lf 62129856897071)) (lf 13691314252)) (node (node (lf 11208532131) (lf 954875279644983372) (lf 11208532131) (lf 11208532131)) (node (lf 14430134467) (lf 7453376395475658784780) (lf 14430134467) (lf 14430134467)) (node (lf 136904768684216) (lf 8781623053369664536624) (lf 136904768684216) (lf 136904768684216)) (lf 1117004867103031372))) (node (node (node (lf 2483101701) (lf 123153758814236) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 6124994647185017716744) (lf 3691421747) (lf 3691421747)) (node (lf 120410617757850) (lf 6789095455934860443670) (lf 120410617757850) (lf 120410617757850)) (lf 3277113)) (node (node (lf 1302667) (lf 131955757547606) (lf 1302667) (lf 1302667)) (node (lf 5033730115) (lf 8191183105831576469512) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 7010528444612839030810) (lf 127008828350631) (lf 127008828350631)) (lf 3285391)) (node (node (lf 118759605059732) (lf 9150503894947532996662) (lf 118759605059732) (lf 118759605059732)) (node (lf 58829979623499) (lf 747674506507845644) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161841) (lf 7010591501604692099110) (lf 7584161841) (lf 7584161841)) (lf 1106046)) (node (node (lf 125355399856260) (lf 8855446078252865290324) (lf 125355399856260) (lf 125355399856260)) (node (lf 972894631594852500) (lf 8781325800401094754324) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3285391) (lf 7305793463174249873470) (lf 3285391) (lf 3285391)) (lf 1008926172627337306))) (node (node (node (lf 13221798021) (lf 589876) (lf 13221798021) (lf 13221798021)) (node (lf 65424633159703) (lf 8781343808202534502408) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 8560027923010472411158) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 1187977) (lf 128658296356966) (lf 1187977) (lf 1187977)) (node (lf 46734143692867) (lf 8781541966586139164680) (lf 46734143692867) (lf 46734143692867)) (node (lf 66528037642341) (lf 855774093314916384) (lf 66528037642341) (lf 66528037642341)) (lf 3416479)) (node (node (lf 18143888236557) (lf 1117012562409111610) (lf 18143888236557) (lf 18143888236557)) (node (lf 1495237412451287052) (lf 8560027917512914272268) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 7969885243834116915238) (lf 1859795) (lf 1859795)) (lf 9329164332)) (node (node (lf 1035927981531652230) (lf 1053959969005453398) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 122609976631447) (lf 909808493555613716) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 8191264204709729747014) (lf 3244303) (lf 3244303)) (lf 1117021359777448042))) (node (node (node (lf 1188989885118226438) (lf 131953610063926) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7010591510958326464662) (lf 6493992579054663139336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442819) (lf 7969822184643240591382) (lf 15772442819) (lf 15772442819)) (lf 3539285)) (node (node (lf 1220629) (lf 112158642372652) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 7231790286609372577804) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545429098570) (lf 1044939574134423584) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 116557561364508)) (node (node (lf 12819095707) (lf 1117010363385823304) (lf 12819095707) (lf 12819095707)) (node (lf 16175079569) (lf 6789194529629104635916) (lf 16175079569) (lf 16175079569)) (node (lf 16712130775) (lf 8781505956480817807402) (lf 16712130775) (lf 16712130775)) (lf 9328721978)) (node (node (lf 26941055082509) (lf 5682227753418909384712) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348809) (lf 8781397857995132813332) (lf 53332287348809) (lf 53332287348809)) (lf 3293467) (lf 15704342556))))) (node (node (node (node (node (lf 548869) (lf 136347495268380) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 6493884492663606050824) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 7305703368091958116372) (lf 66526426865737) (lf 66526426865737)) (lf 3244321)) (node (node (lf 614411) (lf 16107044922) (lf 614411) (lf 614411)) (node (lf 9076653868811560468630) (lf 6272640657369000624136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727339044) (lf 7305793441184017317910) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178841)) (node (node (lf 116558232961156) (lf 1117012562409111596) (lf 116558232961156) (lf 116558232961156)) (node (lf 56629748359235) (lf 8559955859918876213260) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411765419) (lf 909835981346619424) (lf 131407411765419) (lf 131407411765419)) (lf 9329164316)) (node (node (lf 999903581552459926) (lf 1080987063388209224) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16107962512) (lf 8191147079233580695564) (lf 16107962512) (lf 16107962512)) (node (lf 1117028512710705334) (lf 7305739412282139934768) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 116553870278663))) (node (node (node (lf 1597575) (lf 8456306716) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 7010429355525432049672) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 8560181044298291658772) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 647185) (lf 131955086458956) (lf 647185) (lf 647185)) (node (lf 11732696719070564040734) (lf 7231916385199915925512) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029808136231) (lf 972862187813208090) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 10134659209) (lf 1117010363385823284) (lf 10134659209) (lf 10134659209)) (node (lf 40136939708425) (lf 6125012663782550487052) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361574202983892762670) (lf 7305739405685070168100) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 15033491552)) (node (node (lf 12013854883) (lf 9150621000632472748108) (lf 12013854883) (lf 12013854883)) (node (lf 1744981) (lf 8560262104693537964044) (lf 1744981) (lf 1744981)) (node (lf 1040481) (lf 7969876246530466807864) (lf 1040481) (lf 1040481)) (lf 1117009265149542484))) (node (node (node (lf 4630683653) (lf 1117021358502264860) (lf 4630683653) (lf 4630683653)) (node (lf 100067571941522) (lf 7305586267904576503816) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451415) (lf 792716001010778134) (lf 69825364451415) (lf 69825364451415)) (lf 3244351)) (node (node (lf 783713206245867654) (lf 14630764634) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 13356277955) (lf 7453340364479616499720) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 7453313352777456877594) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391859)) (node (node (lf 50031738724379) (lf 1080963974583681078) (lf 50031738724379) (lf 50031738724379)) (node (lf 129206375243971) (lf 882782497342226444) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507124957360) (lf 8191183122324250886182) (lf 132507124957360) (lf 132507124957360)) (lf 116557292929068)) (node (node (lf 56628540203047) (lf 1035944470984310868) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232775720983) (lf 7231817312605183361044) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 8560181067388035842110) (lf 3260681) (lf 3260681)) (lf 119856096591962))) (node (node (node (lf 319495) (lf 15301640244) (lf 319495) (lf 319495)) (node (lf 105015777091735) (lf 828737101985218568) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 7010528442413815775254) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (node (lf 97926090784102505085681668) (lf 8781623031379431981064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404901) (lf 891803990382395424) (lf 132506789404901) (lf 132506789404901)) (lf 9060057099)) (node (node (lf 2214846491) (lf 112158642372680) (lf 2214846491) (lf 2214846491)) (node (lf 13758931085) (lf 7305658327697637818380) (lf 13758931085) (lf 13758931085)) (node (lf 8523817079) (lf 8560262118987189125158) (lf 8523817079) (lf 8523817079)) (lf 9329164340)) (node (node (lf 90067113590792198824411146) (lf 9150639026026098540640) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135804116066455) (lf 6272631656766815633428) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227925) (lf 8560289158177139441734) (lf 3227925) (lf 3227925)) (lf 136348502573176)))) (node (node (node (node (lf 548875) (lf 100060390408220) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 7453115184498247565320) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509781) (lf 7231952420594004721684) (lf 123709622509781) (lf 123709622509781)) (lf 3162407)) (node (node (lf 1663115) (lf 14227767368) (lf 1663115) (lf 1663115)) (node (lf 1515703) (lf 7231871349203642138632) (lf 1515703) (lf 1515703)) (node (lf 125909316706469) (lf 7969885235038023893014) (lf 125909316706469) (lf 125909316706469)) (lf 3490139)) (node (node (lf 10256777044238822162438) (lf 136347898544172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98530627489893313900199942) (lf 6051207673089068548108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857655943338) (lf 1071965570347876384) (lf 130857655943338) (lf 130857655943338)) (lf 12214919222)) (node (node (lf 10625756950164884652048) (lf 1053968763756265544) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6107619411) (lf 8560117989505461846028) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456473) (lf 7305793455477668479024) (lf 136905775456473) (lf 136905775456473)) (lf 128652189450312))) (node (node (node (lf 1335443) (lf 116556688949276) (lf 1335443) (lf 1335443)) (node (lf 1369121227842879504) (lf 7969660047360073564168) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1558295504352788506) (lf 8781559987581718446100) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375413)) (node (node (lf 647199) (lf 123159530176596) (lf 647199) (lf 647199)) (node (lf 1564857) (lf 8560081958509419560968) (lf 1564857) (lf 1564857)) (node (lf 128108608643239) (lf 8560027925209495666714) (lf 128108608643239) (lf 128108608643239)) (lf 3342697)) (node (node (lf 14563860617) (lf 1117015860944044084) (lf 14563860617) (lf 14563860617)) (node (lf 57730333745221) (lf 7010456379322219577356) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411994799) (lf 7010528451209908797478) (lf 131407411994799) (lf 131407411994799)) (lf 15436144742)) (node (node (lf 1351717) (lf 1080976069211586636) (lf 1351717) (lf 1351717)) (node (lf 1531270608053633044) (lf 6124994653782087483412) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 7969885253729721565240) (lf 3162371) (lf 3162371)) (lf 1008923973604081750))) (node (node (node (lf 11074084997) (lf 589868) (lf 11074084997) (lf 11074084997)) (node (lf 1387139475112755220) (lf 8559964864919107715080) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123710025195679) (lf 972859988789952534) (lf 123710025195679) (lf 123710025195679)) (lf 3547567)) (node (node (lf 3288473613) (lf 131956428636256) (lf 3288473613) (lf 3288473613)) (node (lf 13624729795) (lf 7453367386077380771848) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266164902) (lf 8781478926086960513050) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375481)) (node (node (lf 85232590957989897410068490) (lf 8456306746) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1053954476615417994) (lf 999876089398689804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 811091) (lf 8560145025396877279270) (lf 811091) (lf 811091)) (lf 123154631229484)) (node (node (lf 88859811120685952352403462) (lf 1080980467258097748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215151126) (lf 8781343814799604269076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 8560181070686570725444) (lf 3195149) (lf 3195149)) (lf 1117015862219309152))) (node (node (node (lf 1368199) (lf 1032244) (lf 1368199) (lf 1368199)) (node (lf 105015642841255) (lf 909801896485847048) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504023779) (lf 7231916392896497319958) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 14161191059) (lf 16644030584) (lf 14161191059) (lf 14161191059)) (node (lf 125908377182403) (lf 666609712812425228) (lf 125908377182403) (lf 125908377182403)) (node (lf 1117024664621465828) (lf 1044928579017981984) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 1105948)) (node (node (lf 2080595991) (lf 1080980466318344264) (lf 2080595991) (lf 2080595991)) (node (lf 7449731147) (lf 8781397853597086302220) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 7969786166841337839658) (lf 8523800679) (lf 8523800679)) (lf 1008906381149601846)) (node (node (lf 95668988559498) (lf 9150639029324633423974) (lf 95668988559498) (lf 95668988559498)) (node (lf 9076770979996205891734) (lf 6272640663966070390804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 8781695136252470034526) (lf 3277079) (lf 3277079)) (lf 12214255644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992771199516700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702699) (lf 8781280757807751200776) (lf 11879702699) (lf 11879702699)) (node (lf 15101272279) (lf 7305793440084505690132) (lf 15101272279) (lf 15101272279)) (lf 3309863)) (node (node (lf 81000833945388945089052676) (lf 15301640264) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576050203) (lf 8191102041038283653128) (lf 34638576050203) (lf 34638576050203)) (node (lf 1044961022799544484) (lf 8560262110191096102934) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3277151)) (node (node (lf 14429642899) (lf 8456192052) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768159698950) (lf 7231799293808627335180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 7969741127546529169444) (lf 62129856929895) (lf 62129856929895)) (lf 1138746)) (node (node (lf 2617548835) (lf 131949851967560) (lf 2617548835) (lf 2617548835)) (node (lf 14295916739) (lf 7305793435686459179020) (lf 14295916739) (lf 14295916739)) (node (lf 136905708339384) (lf 8781541988576371720240) (lf 136905708339384) (lf 136905708339384)) (lf 954875280248963148))) (node (node (node (lf 1089541) (lf 1117012562409111580) (lf 1089541) (lf 1089541)) (node (lf 16174686383) (lf 5682272789415183171592) (lf 16174686383) (lf 16174686383)) (node (lf 122060489244874) (lf 8781695095570539806740) (lf 122060489244874) (lf 122060489244874)) (lf 3506485)) (node (node (lf 1187975) (lf 119861129461846) (lf 1187975) (lf 1187975)) (node (lf 12752191664) (lf 7305739390291907379208) (lf 12752191664) (lf 12752191664)) (node (lf 128108608413863) (lf 8191102050933888303130) (lf 128108608413863) (lf 128108608413863)) (lf 3506539)) (node (node (lf 14564139145) (lf 136347898544180) (lf 14564139145) (lf 14564139145)) (node (lf 12101532535098123534404) (lf 8191048000041778364428) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407344877742) (lf 7231916401692590342182) (lf 131407344877742) (lf 131407344877742)) (lf 16107233392)) (node (node (lf 11074289796) (lf 9150548947436481200212) (lf 11074289796) (lf 11074289796)) (node (lf 119311307415701) (lf 7305586274501646270484) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 8560199078488010473528) (lf 3227907) (lf 3227907)) (lf 117656804900950))) (node (node (node (lf 13221601413) (lf 16107044908) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 6789095448238279049224) (lf 31339772698647) (lf 31339772698647)) (node (lf 123160269373598) (lf 6493992586751244533782) (lf 123160269373598) (lf 123160269373598)) (lf 3227975)) (node (node (lf 9731940489) (lf 131956697071716) (lf 9731940489) (lf 9731940489)) (node (lf 15235375299) (lf 7453376393276635529224) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 747687700647411744) (lf 57731273498697) (lf 57731273498697)) (lf 3539321)) (node (node (lf 119857170497674) (lf 116556688949306) (lf 119857170497674) (lf 119857170497674)) (node (lf 1679437) (lf 6789140486433576091660) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 8191237165519779430438) (lf 2023651) (lf 2023651)) (lf 128651921014828)) (node (node (lf 819750800901554310) (lf 1008923972731666518) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 135804250415303) (lf 855765297221861396) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326221) (lf 8781650085962545086532) (lf 3326221) (lf 3326221)) (lf 1117019160754192486))) (node (node (node (lf 9740205138888510980100) (lf 123157516910646) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802505322663) (lf 1071931485487104008) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772475619) (lf 7231952421693516349462) (lf 15772475619) (lf 15772475619)) (lf 3424597)) (node (node (lf 12013756563) (lf 136347495497772) (lf 12013756563) (lf 12013756563)) (node (lf 1026937276964839618) (lf 6493920523659648335884) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136355549880548) (lf 891813885987192864) (lf 136355549880548) (lf 136355549880548)) (lf 100064886702108)) (node (node (lf 6375596055) (lf 1008923970718318664) (lf 6375596055) (lf 6375596055)) (node (lf 16175079629) (lf 7453250294686092181516) (lf 16175079629) (lf 16175079629)) (node (lf 7986798647) (lf 7969822195638356869162) (lf 7986798647) (lf 7986798647)) (lf 1116992772475125814)) (node (node (lf 26941055131685) (lf 1117024657439916144) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348821) (lf 7305658332095684329492) (lf 53332287348821) (lf 53332287348821)) (lf 3195163) (lf 14630469660)))) (node (node (node (node (lf 1335429) (lf 119852807815196) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 6051198663690790535176) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 8781532965983954173972) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 112159850864778) (lf 16643981384) (lf 112159850864778) (lf 112159850864778)) (node (lf 1564735) (lf 7969759126551875895304) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 828746997589868570) (lf 61029942616135) (lf 61029942616135)) (lf 3391845)) (node (node (lf 100615985488019) (lf 1117004865827602484) (lf 100615985488019) (lf 100615985488019)) (node (lf 126458200121478) (lf 8191029985643268849676) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438324327) (lf 6789194542823244169252) (lf 69826438324327) (lf 69826438324327)) (lf 14228185172)) (node (node (lf 11476967587) (lf 9150548943038434689100) (lf 11476967587) (lf 11476967587)) (node (lf 14430134419) (lf 7969885229540465754124) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 7969849224932702535736) (lf 69826438225983) (lf 69826438225983)) (lf 112159515197516))) (node (node (node (lf 4630585349) (lf 1053968763756265500) (lf 4630585349) (lf 4630585349)) (node (lf 3959857203) (lf 6272568599774962565128) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 7010456384819777716246) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1433739) (lf 136353804124246) (lf 1433739) (lf 1433739)) (node (lf 5033746499) (lf 8560117987306438590472) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 8191120065332397817882) (lf 135805726941383) (lf 135805726941383)) (lf 3309935)) (node (node (lf 972878684649324680) (lf 918834387998048310) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 99739700883462732043010058) (lf 765688905285763084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194345) (lf 7231952430489609371686) (lf 16175194345) (lf 16175194345)) (lf 1032203)) (node (node (lf 125355399856260) (lf 9150593983432754987092) (lf 125355399856260) (lf 125355399856260)) (node (lf 117112082825364) (lf 6125012668180596998164) (lf 117112082825364) (lf 117112082825364)) (node (lf 3318163) (lf 7969876249829001691198) (lf 3318163) (lf 3318163)) (lf 1053962168901124186))) (node (node (node (lf 7231862348606289805445) (lf 13690830900) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 93696104730989123407855638) (lf 738665108095631368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690018337) (lf 6789149499130388987926) (lf 53332690018337) (lf 53332690018337)) (lf 3408201)) (node (node (lf 1450129) (lf 131956831289446) (lf 1450129) (lf 1450129)) (node (lf 46734412161093) (lf 7969903241739952013320) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 891802890870751264) (lf 62129454227529) (lf 62129454227529)) (lf 3383707)) (node (node (lf 15944730714125) (lf 1117019159478976570) (lf 15944730714125) (lf 15944730714125)) (node (lf 182524098150412) (lf 6272640659568023879692) (lf 182524098150412) (lf 182524098150412)) (node (lf 1859763) (lf 8191246172719034187814) (lf 1859763) (lf 1859763)) (lf 112159514787892)) (node (node (lf 8486322024707295297670) (lf 9150666042126304673878) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211661586583) (lf 972858889278324756) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260687) (lf 8560199086184591867974) (lf 3260687) (lf 3260687)) (lf 128652189614186))) (node (node (node (lf 79174032212100) (lf 136351656640566) (lf 79174032212100) (lf 79174032212100)) (node (lf 9076653869361651925158) (lf 6789140484234552836104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772442787) (lf 8560117995003019984918) (lf 15772442787) (lf 15772442787)) (lf 3359063)) (node (node (lf 46732801187861) (lf 1117009263874179116) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172895966150788) (lf 7305577262904345001996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 891820483057057824) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 119856096296988)) (node (node (lf 14966579355) (lf 117656200593480) (lf 14966579355) (lf 14966579355)) (node (lf 16107962572) (lf 7010555458514021908492) (lf 16107962572) (lf 16107962572)) (node (lf 16712130743) (lf 8560172049193664806954) (lf 16712130743) (lf 16712130743)) (lf 128652189450298)) (node (node (lf 1351104630041640972) (lf 630578716770140168) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526963769431) (lf 6494019607249497178132) (lf 66526963769431) (lf 66526963769431)) (lf 3473693) (lf 16107044892))))))
set_option maxRecDepth 524288 in
private def p27216 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cf61678e149c17013c7054df580de37d279dc229018d186e30d81e89e733b8c03a414b810603940ad814a854b08d42d282a49d0f034c7434f37840e3cd606a822e9dbb05c4033825b1db93cce2d681909e631174797c539070d0c8603883209de7115c22c8eeb873610f2737ceab0c971a643254e5d81a639ba309c21100ce05c477986131cb9185e77586168c8f095c73746138c261b34323466d8c9a19b22fac6d90be93cb604080cf03fa010c04a410b81c6042a795c08b02fe3c42794c465070d24fe0758034927b24f42d1893e9e4f007c700461d8c3a07aa2efc2230a6d02ce2ef80b29e4b036c0634e8d804a007c03f460f8c1e02622f6c2b30505177603180b300c6177436685ed1d193c8e0428ebe9e43096c2de4f1f8ca61702710c0631c413b660378ed89dfb0afc77e4f1d80c63c7203ec06300f93c762e0807c9d2f3a5c0594f1b8416397278bc0df0cad3a6632a86678db6199a32bc08d042e031a1a8c08f06a117a62f486d91e2d17de0598e990219176605985d90bba1b6436685c10cae17dc18748e581be3c6246fc8df11ca147c4764f1980de08640634f178c06064278ac21d1e213c4e76281909e1705c40418f0a9e23037c0634f0f8786116a786c25b1cdd3c2e0738f0984b63afa783c0c9018d3c1601c80989c4308d47108e5c9e07034c1b884a31df117de00380768b6b16d42fb45e38bc602ca780c45d03213bfe031810c9dfb13ec1a24efb82ba062277cc32d0b73018c2dc4ef78bb202ca2e2c5c50d9a18a411a46dd9cbe072a363c6dd0d8e15522eac5d50c2d3bd6031803d00e93bce14b82a29de303441028e6e80f3018c03c4eef82ca3bba737c0631d561a6430b81c9002200147374eab80c617242f88eaa9d2f3a5c0e64eef8b3e0a9a324c6bd0c913bb674d85f88c3f1a6430f465d8c9a1972775c6990bf93ba62d188269c8b3914767460f8c1e02ca773c0551dcb067c0db45db8bb602ca771cec503113b8603180cb012a01dc76fcec30ba13b76073810a9ca701bc72941e7810a079a704c06b009a382276dc61f0bab1a642ea4ed9896e0c7a76bc21903ad063e73b818e9ca7086472945e18bc202ca33ac6dd0ce93b562d388cc9da708fc1254ed1847e0a6a742c5a311d1186e742861a9d9f08fc1244079866600fc03c4e7b84820a8414d45e58bca1b6c2e1461d816639ec30e4ecd8db2186a765c46307dd3b260cd84a7039d3b1e36686129d8b181c761c6cd0b893b060ad81889d0f019c7434ebf80ca02cc74c81128c7f1b7c31f4ea38c3a3a8c11845cf8db6173a731c4870aaa398c34e4ebd8db6187274bce970c253ad60338eb49d2b059c0ae80b3012e183e2ec86d90b9916fe28c88428b63183c30b85b10b7e170432d8e949d77177405945b9816617642ee85b10b72170432b8e959d2a01e275cc6cd0cad3ade30b86990cb53ad60cd81ca9d670afc1e583169d6301942de4eaf809e3802756c06501a602cc2ec85dd0b6216e42e085ed1d5701d4001810a9d53013c7034233846602ca753c22f1d4b173c751c6db0c4d3a86032810a9d3f023c0634e9d9d3202ca2dec5bd01653a6e36685ec9d3317b474bc6cd0bb916f62de85de84671784119862d8b7e18b274ac00706213a4e36c85e89ce701947394e9180ca00f40688e8f80ea39660598e590b8117ee35e85fa9ceb01ac73a45ef809638022dec5bd0bde042a746c1d704a2042a735ce6b0c1d3a2e0b7810a9d1308941414e87807601d2742c5b10c4a08ba741c6d90c1d3a0636d85f69cff173c2dac5b50c0a0622329c6d90ca539f605985f71cf71b6c2ed4e798c06062a73bc0b31cb2180a73ac04b00fd055604581549ce7039c05985d90bb617742d885b50b72180c2fb85ed03160534220810c9ce317bc35e86149cdf042c03a8e6d8bd239ae36c85c09cd31814733c6db0bc939962a2823a9cc71b7c36241c1811a07021aac08f06a939862df86168d631b743584e5f8c2e02cc2df85e0838308840f941b98372007c0e04e5d8336072272dc22f0166189472cc6d90bb1395e05c8e5581760ab2729c19d03ad39460378225033a0762727c8590b46216a726c5a311f1392e0108033036d39260288e0082b3022c0ac4e3d9c7a18fa0d3c1a70352158a723c11d0505391636886318dba18c2721c575061a0f32720c57f0522166271fce19006918ee36f863a9c7b1b7c3174e3b86fa031a364c6c90aa919de36986769c730a6c347c68f0d36190271bc6730d171b7c3454e3589d6165233fc6df0cfd18ce36986329c6708e411b80c69c6308840f74e2f87f20e2c1d54e2d803a00c417c4e2b833e07ba714c3e307b603ea713c2cf0699389604782cf06a9388e1188e218c1e1b6431246458172115a18ec6d90c890c6e038831d0b020c6a70fc6591c3b1af42f74e1b80e20c74256c4ad096a158a70cc1a10346158a1f5c58107d6385e038831c9c2b01c418d4e138afa114a708c57b0b351a4e36c86929c1f13dc2788e0d8af61662705c06b1c13036c03f4e0780d601fa702c21d0a690d36047834c87e30fc42ac83ea9bfb023c1648dfc9c0701c4163831c9c0301ac06e807e9bff01ac18e4dfd86c20d326fdc1a503dd140619e85008d3f1b7434f4df9867a10ba6fbc4c31be9054e07c815287330e5c1cc80349beb069410f81de9be70ff46f8c30d066d) (q (ReplayFast.packedGroup 6 0x16be03381970b5d40fe1b782bf094e0c5a81ec0e70bed40ee8088354a073021c1b6869aa06f08440bc8ebaa06b033c06a89fea06705f40a85031842e38aa817c5a90b46265a3cdc06d205d1e3623584888f071e343c182e30f351e3617282df0f1919de33b86b29f833f04187502f80e20fc2816c20504122ff25afc203040a2d7a815c4fb06813d460238f50a053023411080c68bcb0cc41d485e500ed409e07180e715d917962f28100a04b16cc2e145f780ca17da811c05d006940862c1856283d3080c0cc81f703d1407e1b9849f06213a967528230a03b05ec0788124a0370f4c18f4e9d82d23a740885019843208ea2ffc09306be17fc0b14d7d83ca14646be501788d2121a80ac6a70d39398e2348e62a02715fc2768596a0230e6c21c500f81d60542806c3950771402e1118e2aa01303641c25007852a1662180c2cf1c2d0bde17b80210601401616482f8a00716542ab8494a00313b47f14fff8c7209227fec44d08c93fee1ca83ba9ff30e541df4ff7823a16141f94ff58b0a0a02165c55d092a124c02e82cb05f13fce1c983ba9c7b38f47694ff18b0a04741404fef88e2142a7f6c349086d3fae2c2811d08260fb27f4c47500693f9e23a847300693f961ca84369fc711c424a4fe1833e07c27efc38d085d17fe33785fe9fbb019c32d8eb91cc23f6e75d800d03953f66043836f0d353f5e00e81b69fab0b1c70a4fd380b206f27e8cfa518813f3e15f832d1f853f3603283cb0d96387c0894fcb82c20252151c20705453f2601f80d3066601da7e3c4770a153f1601f83271f870c447e0cf1f00ed363e7df8d950662363a7dfc327065636427decfbd14de032c5a54fbd81a203345074fbb809602727dcc17b01e205427dbc43302a53ed612a8ea09ee302547b8818a9f67036c7d8c0511c0d3ebe0b58f389f5b05d412d8ea09f570e6c22684369f5304941ea81429f4f0b1c7ad4fa582a2055407c84369d4707dc0cc8ea29f470f0c2254fa1897212fc2b14f9f85a60b442b1461d810a083414b861c9f3b096c76e8e7103913e6e34b844a9f333bc417c4f978ce218da7cac1971dea39ac0e44f9380da06040634f9180ee3e3e76f80969cf33a4c73c4f8d8036381a7c5c47109253e260268e069f0f08742a0823a9f0b094c3094f7d84363df27c1c1851e753e0629a853308ee14427bfc2bb061d3df60c28f109ef703a40924f7980ba0be27bbc18100da3cea7bac49d1c2d3dce0c580971ee3173c3024f6f84ae3a2a7b6c66f06b53dae10284a10a76148a7b4c4710a213d9e2f385d09df7059c77d4f6587c60c7a7b1c0750b8e1724304862d032216b411a4ec59d8a062a7b0c18508b53bf676185e71d363bf403b4edb81aa05840208eda9ebf08fc14c4edb83f23b6a7aec03900e93d6e1f18e149eb3043473881ce9eaf0b1c17c4f559c3206ea711c205094214ec71181ca9ea70f2c0894f51875204027a7c2290a693bb60868eed02993d362dd862e9d47080c75181e89e9706dc0d185109e93124417e46858d0a15527a3c0951e8b3adc2e84f0b9d8601f2782c2c705f53c0e06c836701393bfe16382fc9db7025476d81e88c3702140fb81990c353bf608083f902193bde2e4862d045d3bc616682cb0ac53b8603a8e6d1d1518ee31d862e9d9339842e480749d6f3b0c03a42859d8e3c6a13ec27d0ab60a12759ceb70621177603785dc9ce705cc739461b8406186a307c0810c1d1b7603386dc9d2f019c74b4e95819a3a52748c2051e0538861028e208b6301a42d846df82d23a421f5c3eb07d91b6e10382348db3021c77e46d384223c2a366c0691d911b2e1b68eb28d930204770410b82d2042a03fc07100fd1b160388f108d8705a477f46c182d23bc235fc0811e091af602c81b680eb018c03a407b80c601ea03bc06300ed072603381c88133020404c41e9810a07a20a6c0830299053e041814e862701a4189431180d20c4204ac08101290d060438340861f01a4187431780d20c5a18ac0690629073e03381ce8397019c0e541cd80ce0732089c06502250436032810c821f0194087411180ca044219fc087067d0d0e0438342812f020404b41eb810a07aa1a2c08706891aee36986c88d571b4c35545b78d9a16da2f3c6cd0bcd1a6e36c8ef68b5f1b642d746658db21aea327c6d90cc9190e32786428c73193c31c46238c9e188a342c69b0d0919ee34d867a8ce31a6c33846638d36198a300c69b0c011ad636186b48cdf1b0c33746618d861982350c6c30d4116ee36f85ba8d4f1b7c353464d8c9a1b02357c64d0d5d1a6634c86be8d5b1a6435646978d7a1a5a344c6bd0d1118f635e863c8c131af430445b38db616ca328c6db0ca1183636d860c8aab1b2c2aa45bb8d8a155200bc5bb002d16de2db80168b6716cc00b45af8b5e005a79cc0d100c63ce27a1c29702e208341514f1b80ce3c6a745c0e700ca3a2a0a5c16702953b5e0378ed69c6302347184e2b811a38aa7a0c05d1c0d3cfe06e8386814302240504df780de37da0ebc06f03ad0d3e047834e86a7023c1a941df80de077a0edc06f03b5076603781d883bb01bc0ee41ef811a07ba0f8c08d03e107ce04681f29bf702346fd41f5811a07d2092c06d02490276044809c8137022404d409f8112027a0a9c08b02a50546045815082af022c0ab431f80e20c7a71ac57b1c69) (ReplayFast.packedGroup 6 0x111c3ef470d811a022c65d8cb104a632f2380c6910e021c940f2870d0e931bd43a1c08f011a155c288470d811e022c38687be8e031c04047808b0e191c96394825f017e02f404682ad0dfb34bc63382571ae51bc61e786f70de21a4412f80bf017a02343ad87050dfa0ddc3f087250f8a1e543f282ad0fd214cc65487dc8e4b1d6c38280bf011a00ac04581470e4a1f740f28cbb1876095c0eb8cb08e4b0ddc3ad808f00360234015808b1ed21f4c28884770f221f5c27784d70eca06fc0d88cae8dfb097c05f80bd011e0224046808b0f3a024c39281e50fba3da43a186fd0f891d0e3e9879d017e02f4044802d00361e543d382ff055a1fa417282a117251c9612f80bf017a02240468b71162609541568b728dfb051c5858b2d04aa0ab459743cf8de21f3c348904f079e1ebc2d387b88d0315ec2cb43cf87861bdc348825f017e02f4015808b0e4a11541e7857b03be0ab434086f30dfa0a8438081470e0d1bf66d08c8304ae35321e7c6910b32107c3488729078602f439284550dee097c04583cf0dfa1e8c3d08441028e1bce6658c4104ae32da1e7c25f0d221bdc39286f30b2e1ca42cc83f5078602f422a83cf0d031a043de84470fa11a0622084450f8d162e29f8386879f15e4120825f017e02f40448743079e1d246a38255055a35321e7c38b016a023c046808b079e3104636868103ca07e4363858b18ea119c7c385128e9302fc05e825704b60ab46d04743971a2c7c12b8b6a8e5302fc01581d68de70f0c05e84550482022c3a786f30e921d340a3838d0882332c2158c4104aa38e2392c0bd011e022c779843a8def1bdc3b885a70ef51bde37887770d22097c05e808f005a022c37b8725084a051c3af876b0e52106c2cc857b06421dec22d84471fa2334c1e48cd08e531d7c37b87290e851d7e20a90528e531dec0a38425017a0224046808b0ed6116c2238cbf166e079404987730fca1da2392c691011e022c3b6870d887a156437ac4210b311bc66bb8691164a16ac38687a90f2a168c39287d10b4616a4044808b0de21ca41bb879f01262f5437a8b2c8e53023c044801b011a022c3e087630fb6051c1458f4b165a07ec65646f18b4616a4046808b0de21f043b18147051632ea378c3770de20a2c3b346f1811202340458cbb16e2024c37847258b52023404581e50e4a1ca43af828b1976051c37883770f811d7e3b183770ebd1c3659285ab0f52168c3e8869104be023c014801b011a022c5eb843d0aba1444083870c97af168c64e87c70f3e051c05f80890056022c04981d717ad1f96047808d1ed20224016801b0fc932a61508d7c8e4b023c044808d01262ddc19e872497af2cb45858257164d2f560a387c68aab15545e1c67b07552d4e294854696572f545e1815d15f11a4614a873b0d222c962d1875c8fcb0bf41b44799890e1e0635086348ec308f41254691852a1cec34887808e83103c7f946fb8b461d02378c6fb028e1e62348c089011a022c15a87e50d222c94044808b03f607dc5954691855e1bc40a38bd70d221d823f2c2af056a1bc400d802b036e1f940a38b5317ae1a4614b869097af2f5c3ca8724993b0ddc3894b3f88d6121a386c76103ca02fc05e82ad0e1a1a423b0c08d0ec22cfc0ae815f17a52cfe3b08089011a2bd40ad8b3e96a702240468b5302ba33622c5c58b0e0531ae19e84288f2b023c045879497af00a400d8106978b079419e8d7b18d6096c6984bc1875a2d16125867d8c7219f2592cb2903fa32e23f2c089011a022c5928ca903f232aa3cac3950879097e05f80bd04be1e541568029017a04943f2904f0e751f3e3e785a70fd11f9614a870502521a423cac25f0e2e00a405e81250f2a10643f247958e2e02f4014812504be1e543f2c77705421fa23cac29520a51d86044808d01162ca464e816117811c4e2d485a30fc91c363b982a10fbd1c063e382a10ed91bfe1b58fce8b17051c3df425f805202f412f8125082e1c0438b825f025604c42c58147198e1bd638687128b1700a405e825f024a105c6cf86f484bf02f401481251b3e1c5c05f825f0b161bfc15680bd005204946cf876d19861a46044869120a22f5c0af8b448d23022404587948b1702f4014812504be3fcc38b80bf0ec2119421f82ad1aee1ea40a386910b151ea62d187068d23022404581470d221ea41508795978a3282348c147071a101c21586910c8639ec3ca458b8112022c2c58bca998f02240458c9f165a05845e147618b561ca22c5cca702c22cd212fc0bd017e0ab401480bd01fa04946cf87170212162c3b6876104be330e15087c68deb16ac3de458b8e26042438b86f5028e04a438b8127016a023c044808d01160adc3868cc9193e331c5968cbb14ae330c0b580cd041a018c2c585ab199a06443018fd91f0e333a386c28b0e191bd607e86f504be0a8438347018b561c026cfc08f01163baa31dc03900ee3b7c35f425f8ada0904145824b0c76097a6bbc5a30ef53326046808b199235dc14b8d9ea0a715f42cc47818b461e025e2cbc502c22cba828c15b02ba2bea5a6c15f1699413e2be84190b31413610f81a503b1412e2418896a09301e4823ce6d1d4122c610c9042914722c445182e1111d0f362a4854f079906b60d581ad0ac5411604282030bc1410e0ce81d8a0830dac15f83171d320d121c2c0df0709))) (q (q (ReplayFast.packedGroup 6 0x1bb62dd82c100d61bb4231813515791e5e184874a8f071e0c3cb82e10f490f361e684a88ddb16ec16086ed064e01c423187c88ddb16ec16084630dda04d467c47c9826a36c2376c41d0dd91d5e6e082b31b251bb637681351b511bb6068802700320be41ab8367026a31d466586cf171919a655f832515690b0603580710582309403682c30b77302439342c1981202dc037806d05820c9c196832b0b7630cc60e8bfb177630d423186ed070e0e041ab836106ce30b4583836b0eae00e406587cb094e2ef461b45bb85820c9c2ea82c1064e0cac2dd8c3118362f840688a1f06ae0d843e48c2b179a0dac15f8b73084a10dc19f83b30cd232947618ef517d9287e01380190fa7107417c47c981a20d5c1b38b050d9f057463345bb80d601b4161c46302750b060358a2514621f4c2dd86830afa1054517859506460b041618a288b771f4c035806f1442302405b86cf0f9a16ec51984a309c20e1c3e58c410f9116ee3e985bb0d9f01b40358417027516ee1e1806b18322872161c06b00c2009c00c844d0e8237f465282f9143a28b450f835706ce2dcc043836b13f22ff450d42c180d601bc5108211040a289c1598a2284bb129c1098ebb1d720c5c00982c305823afc12e82590b1a16ec36747d380d628c4036813b08c601ac3e98a30983301b40358a1902d202dc1c3806f144201c451580610a8a162c5118a35205a03541b984a7181a0c5c00780130bed303632c8eb91c3a3aec005810c9813117464e4c0188de12525fec0431d292fe62ae855707dd2fc6037806d00d62a2c5218ac11546065c0b48373094e035437287ae97df13dc27a846f09312f8e0418e9497bb01bc0368d3b1b2236746398d2106c20dcc1098d99010e1b7a5eac2111e192f4e2488fd28fcf169c3f34bbd8a86302c1028be3176301840b48e8e8eaf0afc1b580c1093a116422b83c3084a2f5418b44cf80e2309c0378bf70a2a128439784cb899e155c265466b86c62bfa2eac0b707020e1c2c5875700de2fd460f84a704260dcc1ab8539018600942ea8c19057e19ac27c84fb03e230022eac06f17ea151460280d3183e084c1ab80c3004a0d8c57e81ef180207e475a85d50d7d1d5e1ab85450a720d841b38bb10ead2ee6577816915d51d5e0378bf115e601bc5fe8bf9018600940f7850f17de07e427d8756976301b40308bb1177a30345f28c2f1612034c1028169010e0dac01c8e8e976301b4035806106e62ec47de8bdd177230245808169010200e46574bb1894e084c1b980c300da01840128087057e19ac27c84fb03e22ec457a8bff17a600e40658169195f01d4761877a995b32b419a832b1b6532b66d7832d1b7132ae6558333064e36ca655cda5065a36aa654c07100de0c9c01f8d4119ee361c10980d10b8b171403a4ca5804e00647a44c9d8d0632462d58738990b1ecc007831698eb03048074c6d9aea07e46c34c6780723d1404b4b0b82c22c2a599cb33194a057c5a44b3382c2056c5994c4189ce16043df4c3b8692142a5ebc25b04223a725eace99067d2f0615f833e972705bc81e4b738182008c0ac4b37871a0eac339868b1d8210aa597cb25143a27e40ae8a1a964b2c944ff815f14a52c960b0815b13f92c4e0d8848a9617025c7b381009597084c1028ac10a822a8a3efc015000a3f0a3edc2570e1d1f4e0608458852315fc14885968fa30aec7e246918d22405a3e7c07100d62b9c2538ad88f2702dc3c947c780e201b40358a4714a21f16253872e8f2713b41c3478b816e38d41c34683852a1a0c2cc86830f1601b403883f10af615fc39087190e1e1cbc18687c68f17030482984588ef301b40358a4d04b62b2a3b7c76f1bce12846f4476f8946129c6f7468388321dbc3bc878b09da127426983f5083e1a0a3c5c0b7070d1de63b780b7070e13ac397476f852a1f143c5876f0b4e1de23c5c0c1083211643e385970af61edc3c5830d0f251ede3db85a70f591e4e3ec85a70f951e2e3c985a70f151f1e038806f00da36c464882571abd1f162bf85968f8319f476947bf80e201bc38fc46f09991a0e38c872f0d060c3439046838e421c7c395838b05c6390c19b86610d051a162ba86851c85162e05b858a8f7b007c0eb47b98a0e142426342a382d60a8a3d9c2051fb91ebe10286dc8b6316c40e547a985760c8c18747a3832e1e8610981ca877b0084013802d00660e641de479f88ee144a3cec4b720851e46164834c8ef708240678eba8eef069c0eb466b8682148c34c866a8ee7109c0a7477182de039c089476d886a389a3b5c20b039d1da60ba81128ecf05bc073815b1dd91d8e281875d85ae0d3a3adc6b50d191d66013801906ee0bea3aac06d00d604ea3a7c06f03b200ac063474d87261d262c285628e870b8c23584848a97152c2a68bc08e5311c47b4900b0a151c9633886a28e1b1254249805d20091c0e2c283e88e0310747fd46fd80ae028237bcdad15820c9c6da46f3951634fc1938d408de334b46a184fb1a951a467ff86a4879f107c2cc425f8e2e1a4437b83cf0de21ca437984210b321d0c3ac84f904be02fc05e857b0eaa14dc156875d0a3e0a846428da304ae3542379c6910e52097c05f80bd011a1bcc3a4870303ca0ab438382a10df91bce34887290ebe097c05f80bd01161c042128147084216643a182ad08b61bcc38681e50f66) (ReplayFast.packedGroup 6 0x1c546278c8902da2f4c1b38c5b163a00f430747ad864e01c40128d8f19e62f4c5ee479781a6081434d85f70b82000c03a4627887e1e6c3ac806d0c4e0cb438a8c968c4f10fc3cd8759016e0e04038806f00da01846ca8c8f1aba189c0698177040a0d841b38ddb173e40e401c878b8b8201d23acc72107fa1c9a384c25d00e20b0421f879b00da1c246d78c7d0e2b0f2c390470980e20b0421f879b00da0cac63c83c70e41097637682c1087e1e6c38a825d0e120f14390470980e201b4035870884bb02dc1c0843f0f3601c4037806d00d601845568ad914962a541b8817707960974572832509462b441b0836715be284436580cf0f650976375806b00de2a540368a4b00e22b6403084d30b162b9c3e78a710f6203543c5825d0f691c5616086ef887e1192376c2c1087e02dc03886ef056a1bb465646ef856a1bba384ca4714da0f1c22f87ac8ddf10fc05b807100d62adc55d8329157e1bb62a28f288da701b403581408c4f189c6e583351b9d189e19883331bc50b0637682c100da01ac15a81408b77129c3d142c18dda189c377832b064e01bc03682c11a02369c6448d551f7e03440b482051e1a0abc6df430b83361b72160c6ed0c4e1bbc195832d00e201bc03682c1195a34446b38c971b3603440b482051e1a0abc6e442c185821bb431386ef065601b4012830b18e62f4c62d8a2f163a07f4384430b85821bb431386ef06563024012830b19e62f4c06881690e2a3482185c2c10dda189c377832b181201bc01280d3061633a45e981690e2a345a185c6ed0c4e1bbc102830b0b760ddc36946e58f02122a369c6ed058201b403586d302810c2e19580b7004e00641c182fb0a7e139c248872f0dca0c2c2538d130dbe34aa377c6ed0c4e01c4037806d0dde36bc6478d5d1a1203440b482b51b2a0814399cf0d055e370a38ec20b1d691c567898ef48ddf1bb4036806b0282189c19a80710dde343438a82af1b8d1c560368071192605a4068806f17aa3582377c627066216ec3cb87c700e201bc03686ef19fe1f1464346ef8a7e0ddc0618071004a1d64373848d03de1c54384871d0dde1434049873303ca2dd23e3c53f0a8a01c4037806d1a7231c46788d9701a205a41098f0d055e36323cbc62706621bb4038879719fe1f1c15a8d8e8f8f01c40368c8700de1f166a986c104b60abc6de4797816e0e0c36982c08ea707f47a286be8da7008c00c8295020e0bc427b46278dda01b403581410b760b043768465181201c4035802700321b4c3a9862706520cbc56682fb0f96134c24a90030e7211bc26d872e8c4f1d4c038806b0c4e1e5c3738a0d0646282a3cbc0b7070601c4037806b004e006417d86e7141a280c50a853f09ce1f1450b46278ea602dc1c1853900e201bc036806b00c20094040862715222a6451e8a610646151429f8169019a2a3c5448a9b17a608241b98a3114f1189e3a980b7070614e4038806b004e0064012879705f612043e38a6d15b603345e9854515022aa40cb804303fa08140da82310c1a189a3e3c0b707060204036806b00c21f1c5278a75079205a406687d90a862ba41098373094e1f223ecc06b14ea03340368a4f079203040118aaf0faa2a840fc874b089a05646fe8a268fab030c01281ee8f8f02dc1c18019004e0bec29c802517a6151429f84e709da1f1c52a87d50b461f6252ac08100d6018418584a714ee2ac45428169019a0814518c1fd04651e5e038806b14aa151429f8a310f2e2b342538ad48f2f01c403583230f2e2aa252ac07100d62b6c1918ad2946301c403585450a7e28c45538323155128c6048808100e201b40358061040a40d43cb8acd148a29ac56a83c902d20dcc3e4c5f7181a004c18b479780d6024481a807100da00941918045148e29b40b487971ee207f435e8a808f2f0304038806b004600640ae810714b23edc1dc4753816e0e0c29c80c100e201bc036806b00c2009c56c8a4b152a29c40b486e714220204066875315a20aec1928ae50a8a14fc55687cf15ce08141b98ebb0bb6178c75c86670c9a0c5c29183c309f2116c1a7842515be0d6419f475380d602dc1c186e7142201bc54a802700320bec3a98ae50a7e139c3e7872e8ea701ac2698a710f9201bc0358a9500e22b6425180cd010201b4525816901860094102875303f207bc54f47538a7201843a9823318821e5a373c01901411b4e2dd82c10dda1b4c373460f840a065c0fe860e945f02dc00c809a8c1f183c04c830b0ba23b1c0e546e78f960ddc038806b145e2b6456883250dce2b92517c7cb06ee01c40358a2f159a0cbc3738ada945f01ac191832915a61b9e14a8bee8da7302416086ed06ae0d841b386d30dcd289e037806d00d60ca45278a9914ea2b8452d83c9040a05a4043836b20791b9e3e486e70f97009435e47c980e201ac15a8aaf15520ca455646d386ce0d841ab82c10dda3024060807100de01b4035802517a61b9c15782b5201e2a945548a89155a29945208aab140e29541e4836b019a1b4a373c7a500d640d4061807100da018401281ef0dce1f243e58a2f150228ec52f8a8302d2289c1b58e76945f010c7538098944f05a40c847cb80de01ac1028203150d1f26035903500e201bc0368061141a27fc50789fb16be05a41b58e5a8f4b030c035802503de1e9450081f714091e960fc81fd14f5)) (q (ReplayFast.packedGroup 6 0x62c0b0809d1419071e035807100da291c55b81c715b21c9c1608593192116461578ac4899f124c2ae83be858301ac038806d148e071c56c80b70e4e0e0456d82c10786108c39c84e109b61cac39782f10d950b06341825d888a1cf20e3c3c707fa100434187cc826b01c403582c104ba071c2c884cf0baa1d44035866b026a01ac1928714826b01b40358135143228741e58c188bab133c05b83870b22071c160807100de01b40358061156e2a2c5218ab506e219a40bb83cb0576162c2a286f71546129c18b865d0bae1dea267c59104ba133c2ea806b026a28722ebc081040a033c2f145d5899e16440358a66899f17542c881c7058201c4035816d099e2adc55a83710cd20aec3a585d70ef728bc50445d78bae02dc03580610046020406680450bc62b2c108838315660d5c04b815d2066295a3a5c06b00e22adc0368a4307960dc4061865d062e1274253874b1581133e2c8825d00e201ac2678751826a28aa267c2c104ba071c2c884ce8e9714fc29a44cf80da01ac3a584cf026a28623a5c06b064a19aa267c4cf0e8f006401281b6899f0f2c21f80190e8e164c26780a106ee2fba3a3c06b0e2b04d451944cf899e0ad403581351445133e03587a5099e19ae09a8a28899f1d2c267840f09321d1c17187508bab164412e806f00d62a2c09a8a208b230974038806f0baa16446a0813517ed16462ea825d00e2164433587151822008c00c841d020d1c56038806d026a2edc15a82af180e1d6460a466b80e22f6c09a8cf68b23175412e85910cd601c409a8bda8cd717540388cf68b2302dc1c385390e2a00fc19985d5038e097416080710b2232ac2c58545195236d22c8c16d01a202dc1c0807100c204d461385910b1630a41ba80750b8240e434d8c21010219aa3acc25b0d811cce762807487e716041f9472183fa026238ac5d5038e09740388da5026a305a377c49d09e91b2e23784928bab1bbc19382c106e2071c12e80b700e201bc03580610e2a05dc1e585d5195634fc36583870b16151437b8d85094e034c64287968d970f2c39945d5858209740e38327065a1c5409a86cb0baa307238ac06d18ee04d45da46ef858209740e383270dde1c8409a87148e4301b45da83cb0e411c563ac8327038e0b04036871518ed1d6612e80b70e47105c1c0472186e202dc037806d00c22ed45fa838302ee15143738c0515fa02043cb46ef865a0c9c0e3825d00e232ac09a8c1c8c1f183c17c41c784ba009c00c81c705f202dc307c41d0701071e377825d026a071a1b2c06d00d605b40bb8a38838f097437782c1038e0d9430786cb8796105c390460f86ae01b41b38aeb175605b430782b51765183e036806b1432032c01c832d177601bc5d7806100320094307870f17590d9603581c705b20b0403683650796286419685d517750d9616081c705b20d9419685d50d951c3e24881ba8d970d941ab8371016e01bc036806117f62eec1b08367070e05dc6168b07010e0afc365903f186e150c3cb8c0a8d97032c043806f17f6030c03080250caa3ae43338ebb0682082c27c81f118050d96035835706e201bc0368061143228841b2836106ce05dc51689f9057e1c3c51984a30d961954333833f084a109c5b98a1a8e1f02dc1c3806b00de2884030858b0a8a28d4511903f1d721dea1b2c081010e27e41b28a2c8d9f065c0e4459180de01c45fb82050422301c1598c14899f01c4036855d0aae0fca0e3c6ef04ba0b040e3813500e2009c00c8bdb0fa601ac0388a2b087e03041ab836106ce2bfc2678fa51791133e06886ce838f01c4377825d058210fc05b806d07020d8409a8bb7184205dc1b681c7076610dc2c884cf0f75164612e82c1087e1bbc038806d016e0e0409a8bb702ee0d84610836d038e0ecc21b841f0b2216ac3e1459180e2133e2138b731791071e0358071016e0e0409a8a2b06ce2bfc06580390102009c00c82fd099e164c2c887bf00d601c4515806f17ee01b45db829317b61cbc38781c71761133e0358071145602040368bb700de2fdc05b838700c2108c1e18797180e15142a184cf18511bbe038802700321bbc17c835706ce1c8c6088b8b00d601c455b80cb19ee31d43678cc48e47009c00c86ef05f20d84035825d058210fc0368723144a290c55c83cb0eb231d420b8a570876109c3d5475980d6009c00c82f906c22ae41ab80b7070e1d6455f8ca50b16151453f8bf114cd1d6615f806b00da290c0378a8b06e2018425186cb0caa199c19f842718ea295a391c2c106e2009c00c86ef05f20d9c1b0825d016e01bc0368061065a1c8c6db8c7f1a922e3c04381770796032c3ac83870f261e5c6c4479380de35240368c7f004e006417c83611b6e01842a18dbb0426303481f47238dda009c00c86ef05f20d8417e825d058210fc03687930eb20f2c63a8c7b187a10ec21387228f271e4c39c85ab0e4d1d66013801905f21cce1bb841708421c2637587b48ddf09741db86ed80da01ac09c46eb8b4616a43f146278c4e2adc1988da48c4f0cac1918ab484bb097416086ed0e121bbc21f879b00e201bc03687590c4e36546478d5d01a608140bb87328c4f189c2c5843f0f361d6405b8381064e17543d687b106e210fc3cd806f00da00946328d551ad233a41e58bd304121bac36f8d168f63034c1938357087e1e6c0368061004a) (ReplayFast.packedGroup 6 0xf0c1e58191152e11742118ff908a91de606a816901c6030403082050b7a1dec1e183cb0ef21e6e23184588f2701bc035806114de2a4c5678aab158e05a419280d5040a096c570873d032216f422e83730b162b8a3c1c2af07211dee0b480d50bed1d5e0db84988ea7020404280c300d6009451781ef14090c262f583090bb51cf630386031d361a6c184c30902191c2615a83908c1f387c18b45af818602dc11d4307945e1c24085832d064e04d401d875100de0c1c6758ce5167a0b6c01380cb19ae0d5c395875319c10c1e1c882b50e121d4408581350e7a0c1c06580d316810c1e013836106ae038c05b83071d0e1704749870f0eae16bc5a7853908c60e1a013c0b7004e006430747579d0e170c2e7803b0eae0262183c32d0076038c0308b4119ea0c1c16d8cda8b5f0cb401d80e31d0e08142e085c90c5a08c43ab8b5116960b6c04382bf0b5e2cea3abc0e31d0e17047498fad0b86173c196803b00c2008c0128307012e07e40af875705b633f47188cee8eaf33748198c988e7b1c24085832d064e1d441c88d030b261ce639c85a30e791c260858327026a1d441c880610e121e0c3ab8a2f016e0e041ab838700c21e0c19683270f261e6c3bd8b808f3703442a28b9902c2319a3c9c0b707020d5c030878301a20cb401d87930bd638742e785c70dce3bd415a8b8905b62d523c9c0b707020d5c030878301c61b0c7d683050612071415a82af16fd1d5e0b480d10076038c013801908ba118c20e87930eae0be41ab82c10f361c3c7d68b9505662e1a3cdc0d10bd11d5e0b480e30ead1e4e22e816901a21cdc3abc5e90e1e3eb43ab470981a2042c1968327026a00ec3a883910f26107420b8421145e1d44231845d02d204d4071810b00de1c245b28d5702c239e438747098ea2118c22e8169026a042c037802700320be41ab837705822dac1e587088f2705a4068803b07ea038c05b806f07020d5c517879306c21e6c5b68d630f4b1b9c585836b057e17442e685d31d36193c304870f166e0cfa3cdc0b707020d841ab838702d2034401d80e300de164c2c585450f5a1e6c5b086e7161617441d38e9b08460f0c361479b80de1eac068803b0f4a1e6a3d6c37306d635923d5c081010e2da23d2c0c300de009c00c80250412080c5b78d3316160e9c0f88fef05f91e6e068803b00c23a3a3c9c0b707020d5c1c3806f00c235645b2858b0a8a02043738d5b1a6e17341b982090d351e0e0b480d101c63a1c10285c11d863a4c74186c3061a0c247ed477b81a200ec03a816102d2034477143078102065c1838ef5060a4092183c1970102032c77a85c11d263a0c2d7810d060e02b40e5477582c2056c59a475586c6282a3a8c13501fa1d523a5c363013916de2ac8561050d0716020808101c605a437380cd0ba2173474d85b70d360714750473780323c0a395c0c3016e399238ac06d027d1c3e0bb86e98796043216ec3611bfa3fec17c42db8032009438741c783fa0252085c1c7026a01c40858cf705ba33c4517807100da3134071806f19ce00ec030802700322d2404080cb0dd21c542e8809706ae1d1c66f8ef5032e170c2d98e6705b6040467f83a705f11c56038806d189a038c0378ce71d363eb41598cfa8dd301c406080230dd10b7609a80710216071c060802305ba28bc374c15116650b76038806d189a038c0378ce71d0e17042e18e670b9e034c01d806102020e9c38a8cff05be0b7404b86eb169233b47738cdf0b5e021c37483631a0d1c56038802700320be41ab8367012e2d22376c3a70201175e74382051cb10e4609a80fd0dd9042e038806d021605a40b58c79055e320212cc6e71dbe3a1a085c0b70bae0e041ab8387038e04d4068807100de28bc395810b04b22d9c162c161031109662a2853901a200ec03880750b8617242e7862d0dce2e0c1028234821728bc05b85d707020d5c0e3813501a200ec038810b066609645d1410b945e02dc2eb838106ae071c09a80d1007601c4037810b16ce09667a286e6821728bc05b85d707020d5c0e3813501a200ec03880750b86173c37387d5172e0d84068803b00e201b403080750b82170c7498e830b9e1b9c58c8ba3173a2dd407186c302160cd410586eb1d6a096481c8391058a1a122ebc1c7026a034401d87150bad1cae0e3813501a200ec38aceb70c0d175e22e81c70b2303440c841c780e201ac09a8ab714da071c2c880d5056a2aa22c8c45d0b21071e035807100da291c09a81c714da05a4071810d0bd601ac0388a6d016e0e042eb8041008e28341b38acc8baf0d5c2e7806b00e2175c373c1610dcd1bae042819b0b651b9e06680968cd7179c2fc459180d601c40368a4702d2038c0378a910cd6062c3038e9b1f5a1642335c07100d605842ebca2f14190b060b08f72838f071c22e806b00e201b4523813501fa009c00c8a6d02d20b043aa841d0842175c1bb82f90dce2b3450680470f0605840668493031611c4302834f0b9e2b5c1ac80968baf01c40358adb0e72138c39b42c1826a01ac03680fd0582175c09d46698082033458545d780d601c455b86eb051e01ac038859300da291c0378a910bae1dd2160c13500d601c40368a47038e29b422e806f15222adc1bb854515520b042ebc25b0b211756036813a858301ac038806d148e02dc030801902d203540858e9b0c0e)))) (q (q (ReplayFast.packedGroup 6 0x169c41d492f926e169c4974a31979e2f940ae8b08945f0b241a74a2d88de139c24a4a29859e0d3a513c36107720e5c1ca835491ab136c46a487b851621ea4fbc447085124fe04783b907760b2449f49cf8d1e0a724e6c9cf0b4a168c4e649cf939e16a44e849eb93ee27ac2d285a313d127ae4fb89eb0b5227b24fbc5a70b5a16ac4fb4a238cf61a8a510c75b085d287e16b82c909250fa620b83e8930b10142038984930f10142038986943b05ec078815894371b4431886750496154c1d64a1989d211bc50c46cb89d21b2a50cc57b098d25a61ff840912d1285e1cf856294270e347ef8e37075528463b58140941f0c342544a0b85c638ba504c0651d392816147827c9407088c2a349ff834a087c0f8484b8b46212a4bec0c502a10fde201840507ee25f241ec5a3107924c62d1893093fb03347b849fb83063ea230ec1710c391e4e1938792838b03340e249f380ce40da4c7c0d103151fee0bb8fcc8fdb08447ce47e384063b6a3efc2051cb91c860698e2081af022406b404380861c823b9c1730ee51f6606f8e648fab01047e547d382ea3ed236dc0d50db51b661b586d88d9b083c36646c980721b220e3c17f038d1c260bf87088dcf010437347cf852a0f3a3e6c0db203101fe06d807e8d7f032c35f40c3895e030a3e5c2211c551f2614a904e8f8f05fc7db47c5843e37ea3e1c4a70b611efe010834e8f7702ec0f88033069d1ed611180c68f670f4c7ea41ff836207fa3d8c19d03ad17662ec8001001e3f023d6c19d03b51e962af84cc8f43034c2d84793857600fc12b807b0b82194c7418311016207323c1cec903991de62b082828eeb0aec189476b9ef6050a3aac0d9013d1d4e0fb8f368b631f7c2d84751830a115a3a3c19b0ed51cde02c81068e671dd45a68ca68e5715d42b5857113e5138e26f84e28dd71bac4c8851713291bae28d8519131d175e44b84e389c623622dec2e505c6223216dc03905b5035e03580d71e7516ee0cb82110391162e06b8fba8377067c0dd4391872a10e21b2c17f201d0d1e2588e168613141c81d43078422094c74b42db81963d1a12cc0d100e9071e21a8456826b11f41a3850a82171fac3fd81b10fd9030e2ab855d034e018610c81d8804f129c3d040198ea20064013810b026a02dc036806b01860b641938047064a293c1c0858b14a20dcc517806b00da01bc51e872b1482081451c80d506ae0c1c03089fb06d2058474a81c7146e0d945b984351499030e00c806d00d6009c0858135018602dc0378061004a096451e8a39060e29141c0873706ae0d844fd8a4900820dac15f86e70b9a193c19f8341084a13e45b98a371d2a082c0f88a3e84b30cb401d806d016e01bc1c383810a720d5c184873704b231146298b0d0e560b6c0658c47188607f41028ea50e4109660368737016e0e041ab832d0076034412c8b210dce17447618ef50e8e317212cc737016e0e041ab872b05b6162c12c80d1007601bc03680750b82170c74185cf0dce2c442dd8b2284b300ec037806d161e315412c8c56861301b4061806f18c2322c395858b18de32341028e87094e17047418eb50f4631a47158c588033009c1c8810b026a0c24231806d003216f40b5816d055e320a2dec06d18a205e41578c4880330cb4193803b08c601b403780610032312c6228c5318a21cdc3958371161a311c04080cb0b6708147474019865a0c9c231806d01a216cc00c85bd145e2c5a2dec06d00de018439b836116422c4458f8b1b0e560dc404385d71629006603680190142287c58b45b381a200ec22e81610e650c26036806b004e28bc3a989fb00da01ac013810b08c629341b28371147204d402080cd02c2071c527806b004e01b40378a3d0216128c1b883910e8e28ec04b82b51481071e035806d00de28f4030872b148208142ed85cf038e1d1c51d4307818601b40358025010a07bc51f42c1871a0eaa0e2c0410581025e0cb87ae804f1d4409a839102160c1c2d986eb0eaa0b640138357056a01041fa80e300de01ac04b8a61152605a406687a4812f02440358061038a29945379035040a0dac04b816f02ea294c53480232065025e03081c50082024404080e300d6008c2de830904b6173c534809720662c920e2c0410102038c0b480cd038a1b9a3aac0e3018201bc03580610e6e009c50789ff14060d5c043836b057e05a415a8a0701aa08143bd830907860f2c3338a13067e1cf6231842508a91bae2d986eb0ea10c1629484ca838b17442e78e9b06120434058830503891c2621a81588dd70d8401345b3860e1d441c8813502161c243a986eb055e038c03580610eaa0aec19285b3016202bc053837306e21cf43bc8a7514ee29cc231858a8ef3030405b806b004606440c4845d02c2056c0a8838106c627f23aac0e3016e01bc0358061151e29ac553820502d2035439e8191031211740b0875507011bae0858751060e1d4c3848391026a038c037806b00c21e0c3c9836b057e16cc5478a6b154e2b0c102816901aa3c822d9c0e300de01ac03080470ef229845328a69040a05d47d6825b0b7a17ac81a85b30dd6065c5318ee714bd1de602380e300de01ac03081690ef22a945448fad04b608442f585bd0b661bac0668197153a281c7738a7c8ef305a419280e301fa0304037806b00c203543bc8a99151a164c103877b0e7a) (q (ReplayFast.packedGroup 6 0x21b226fc89f11b2137c4754c3381ba3e32618c039012930be073810c985b039c0a64c2b8a5e07b42864c29835a07ba613c32b065a30ca610c1a5096607620dfc491037d307e0b58c3e983b037c1c14c1b8792102a60cc2bf06d60c4260ac03900ed30367248c08981702e41c14c098e8210740a1846502760eec147818301ea049214dc2410535301e0bf81508c372bdc578861b15e917a60b485e91d413016042820303ee396a601c20304692ff623784e909292fee0d2821f03ad2fde167832097eb3f741888bf1801e005436e40c3818622c424c4bef86ea149a5f6c34908792f9611381dc97c303fc3b04bdd823a0502266c4cd0e322b020dfc05d037d1d760e981b6899b11e418c84cc8d2b15743ae843c889311240a68e810d292f5e23b84c897a70aac15b4bcf851e0ada5e6c05d16411a3e1b1900888571a3c21547a1884e32ca024c2050f41005e15e8049002d2d8601d80e502b603440a68b6100ed2f0e1b887a8977b03740358185018d2eee046821f018d2ede1b582bf061d2ed6072816702992ece19883591f21263e22f816d131d2ec607887088bcb00ec2f24baf82ee3d4a5d6c0dd08c60e023dbc4710a191c9e33a865e8d07034c03b425d8e4e16ac3db87270d06097439347e786e6065c5c346838d061f9a5d5c3cb1a8d2e7e2618ac68fbf095c3ef44158afa105206bc18501ad010e06780428fab03343ea46f58afe0a4c37a4b99842a3bba5cac06717ad2e4e0418e72971f01946064b8d84a616ea5c3c4a71d66009a5c2c16916312e0630a85c700ea00140e54b7f81062e4a2cac3770a520d3a20ac4150b292de62a284f496e7016c17c49bb883a0eea4c2c41d08c925b64bc844d130a25b420489ba89a314343e284d096e30224047836896df15642ad80fa96db11cc17784929333278c4cc83f913a12dae24d849508e60be25b4c55f0aae0a025b0ce810b852d7e2608562875f0e341d749b588ea2c6a1cec58507391cae39589b496b706dc0ce8ac096ab11348084b538c721b5c2c64b518a7e3fba5a7c5290a19285e2c08a16969b35b468c81fd16e12c860478b2095732ae46b78b8503f6348255ccab903ee07f45bc4ab996b607e468d4ab789962adc79e44db89b6238a3a4c39b0e91275655b89d48e072ae43814b4b842e08742864b45842e07ba567c471092a2b3c5a0c05d09252cee2738b529537067c0fa41a18abe068454d4b3781760e0259ac0b907012c960178fd69647169c4684b21859200d258fc35308e60b2424c4b1d8b56234a58dc01f006628ea58cc0e302192c5e43785a310d92c562d18404962324cc4784b0f85aa0d32586c41d07812c2e05c845a850f09fc098828695cb08940ec4ae3845214da56fcd1115ca366c64b86c11acd2b6e1a58fee95b3169c44a4ad78b061c642b14a4581c62912569c0f50ac524ce48a81e512652b462c28a16959f11c42888ee509291c661218718959b015c7814acb8306050238cc2450069006600c8718958f089c0ec49ed9b06372414b8cd48f2f019c3cb495f92c2147c4af49898b0a0e7c1228562880b27b42028988958316147234abf92ae3b3c4914abd823a09f255ccff7084527b64cc89d1080627b2202c407080a262a2ecc0690bb1276607680ef0ac515c62b385708c3b066c30e49b58ad227624bcc9b5080e0fec4bc49b592da10044da4ab78b021322372c6e504912ad62b3856d128d0b6e0fe82da9567161c0d64ab183622162557c2c70641137627084dd113922de1c588b692870b9455745718ae215cc4a14aaf85c625921bcc379018d1d6e3ad8df895572aac124478d836228e43c6442d89fa1d6c21646738ce60eb2525c57b14952ab60d8885a95571e043c64aa981661a5c22446bb847a15e435d46638cc61a8a553cfdf154b1d6c27e4aa380e2031a1d2c0330749294e0d88a52953f3e7c1904a239446122a54ec45707d92a6e249805d036d0e761ce85629533399c32a4a97867a290a549c2df1c5d1a367b6868c942711bc24b49c1803e00cc17c49bf867a284a4d9c46f204126264e0840912e525a605a838687ef26241fb8969152526264d98a97131126ce4d989bf080225aa54bc3fb080e25da4eace15099526264c483f913a92a4e4db83fd12e12a361b48a8981b20e1a543c21703e104060808e6903152a161788a2e9507107c540c2950b3929ee19e835a8d0313a43404a799c2a13324fbc38f13ed29d616b84928137014c04d4a738f02405a428c1b110a129c610c854694df160c23d856290f30a2c43c4a6d8b462032535c39507723fec1648a6980b60bea533c46f09ce124a527ca4f0f1929961ca805d00b20efa531c2e30e862f0c3514a1385be284a487c90f101924be498892e94c30f2c5824a5f968a0ec2356c6ad0cb5296e00f8ed694b30a542cb4a579242168c48f4a0f88da147c5074a55893612541798fe894a708f41244a4f8f02093a526c4190afa165241ec293202520ee41e883a949713ac2cb4a4985c225ca487c5a31015242648785a7121129160b485f68eaf00cc0108756948711b428f84fc86bb024c1ae49318b5624c2520c5a3109120f62d5883c947f08f412649a19342169c4d84a3d8ce20d723dfc7bf069e00cc3abc2d705921d5a51dc2f9093128e63c0824c946f015405045538aa60eba51ac5ab1467168c469483b909a) (ReplayFast.packedGroup 6 0x6d406e89f8836b06640d784c315fe12cc583849d019200f419680770dfe17042e18b011d9a037c3068af703ee07a40da84f9198a120a569c275024a03cc5694d2f840607dc6284d2b844a00bc07b8d2b0ac62b442c081de9a5700bc11284bb03b134863298e931a36094413a811115d5346e6fb8df515fe12742598315065a2c1a5ffc7c7030a08845ff82ac9a330acc57c4bffa09a160c13784bd0ac5196e1e1821301ba196c57f81b317fe345a0d9c06b0c22185475e860d1c3a0444086825704b6000c073902715f6022c754817d20522bc40638af5043606cc57b4d178f46344e7548af08cb70f0c06e8213094e0dcc32d903f03ce0c5c5808afd05720d8402882f90e820e0232dc6590cb63874730810d1a2300440e54d0d896e385a684c06b1e49341e19584631605340e05c80b704d9340606f8af699ff2c0467ecdfd15f933ee0b582070d3506f657b80730512050c06482591dea00dc0028af1199e12443d78af3033a06f267cc32d06223c7c03e4cf782d6021410680b30c923d0c67ac15115d933be042820d1d75099e131826704c627e405380b1023a04643c18aff06e2319e3cd8b048f0709447ea831f1c2a2bf424e85831f3e00fc139878315e5098e09782628c273cf4580426d840a082c57b8f1715e9098e08e826315f609c413c8cf315fe0dcc65f82291611099e0a1826715f6098e13180dd18cd098e08e811900da0944581861313f2050c134826d04c62bcc6778aff19e73e7c70a4cef814e02c4195836b06e62c04584808f018e088c57a819b039239ac03e4613823a045408c806d04a22f7c57f836b06e20dcc5808b051612023c063822704462bcc57a86130e122bb2676cef1204533ae0378ef500ea2bc401b819d007e00d47788afc99d309a45754ce582d204bc5754ce1817614d2610c201040608141048af515e630845844cdf825e2c0a66ec1f715e9214e57a8af115ee07dc4294a619f06298265fc371197e2c1266dc7a9195933667578af08f7b1ef470346ad893e2bf42418325203e1ab42724a5b94b6381a66bc7b115e1335654f8afe99a73a2c5764cd180ce178c36e866d002a0d12185c0850615333e0b2816d02d22c146548aea8c8f191c5758cc904a62bec665808315da3336078903299971a6c36e85c1000a0962664c1cd1d2e3a0c000878a998f129c1b98eb91d8e0c4400a8026998b0d8451741f381aa05b40f94cc3830a01ac06e902904523e0c0478b29160e14fc7c04cbf86d62c040478bbc997b0d8457e41f38a7612841028cbd010a003457a81cb044218640f9864d09f2148a65ec2050dba025c0cd8af10f962bd265dc0710a761284102902915ea066c38e8e230c323a0c0fb864d0b822bc429184f914520d8457e8fc91d5227e265cc17902e22c1421a8aec996f01f44fc4cb19e1a2baa657cbfb15e932ae65589f9025e2c0c1918cad9c922bf2655c18106562c0c654c3d50f35329e096813113f20cac5814ca581a22bba64fc19b193e328e0138afe993f066c10981cb17ff12745f3cdff1793008470041e7894e0aec1b98316836706640fb81b303ce38f47684b2b965a2caa485c3d707a2158a1f0c3db07c2069a484c9090b4616ac4854a0194022ffc57a81fd17cd28065e48a0115ee034c30d4c9d87ce158a64cc7191fe9048e091858507d910a61c7842896370a5c0f542ff806606a458d82fe99272e7c2618033064132460108e1699170dd434d4c8980ba0bfa31dc0cb0c75321602981069907016c0834c8186ea1b7a5ebc52917ad31fe2fb8b8f18bb004c1874a8194b22a0462e4c6d969614ac2a34c5d8afa15647098459166a05fc5f64be9884210642294bcb8e1a0bda59ec01f18b92a062318a8096531bec59e4a3181fe28c23bfc1e5011e0224046808b01262ddc594833d028e1dfa399c73317952dc61788b70954b06dc5164429867a2a942144bc983f607e45f4479f811e02343cf4b8b8ab6157c263435f81260d7a59ec73b09a60a4412f4b3382be2cf253ecc6d1715281e5998bc8940329f450081f7140d29f60fc81fb14f91e962ad87a489072bc42418afc98fb05740c546bb871e0cf435d86b309f931ee0818117082604fa63cc08d011e3da263bc5a312391afe76f86be926b168c49a4c7581c605dc0864c73833a2e7a638cf19099131be2d188b498d724a42d1892698d321444644c67851e050a392c35f0e4a122a2a8c5510491319606880768d0f194c3434c618b4620ba62ec03305f9316e78f8bb698b3173c3734a219e3e01ea2a7c0ff123d1406216833d0a02153c510442d867a10b214ec23f03ca0a7262bc0eb0e1110c61e98f3c85ab0b54218835498ab014c0504c5385e20ee2587c39b161d314677b8ef4989f0e4c2c2811d07dd04060718169020131360948ff298970e4c7f54c4780b60ee214cc2a104820a62622c38f18d5310608e813e969f11dc5a74b2d98822cb40af8c9e988714a47e34c4182c22cb2593c16102b62c9a3e1c3730f8530de11181f0890b0b842424b478946129c61b4b319662057c0ad8b4696632cc40b08ca297932f2457f4bbf977e2bca61fc0dd17bf38545e8c0211c0d2f2e5818bcb02ba2f7a5e4cbdb02ba2f225a1c37316852efe5df815d17a12e1e57e8af315fe0dcc0cb8b4385760c8c5c34b2d9686056c5964c3d803a381a61ac8d91562))) (q (q (ReplayFast.packedGroup 6 0xb562a18b08823f046401240e7804a031406080bd007a00fc5788afd033a07640eb858304e6047c676402595d6039c58482d5004a1b7c57742d589820f6c16a8afe87b72c1c3de825115de039c5848aeb02ca031479381d91216160c25e8af701aa082429d83db0fda044411a862d0be10f6e584820915de09440b2826504c22bec2b186db0c4a0c74153859f160a0f6c67942d589821ef41288aef01ce2c24575816506e614f44858af701aa082416a82a315f609943f6453d81723a32260c7bd01ce2c24575860f018a3c9c25b81d8804b2bac0b280c513f22bbc0688025160628240888e1d0b8e01f403a8335065600f45838aff0f3a2bc2073c53d0172007c7038aef15d604ec012c9f901a2296c584853d033a06945788af5007a01d42e085c91d2618b40128afb01ce1d4c260402582ca05f401290270219296e4fc80d102ca1bfc36f8a5b0002000c01e8eb115e208241078be595ee40c457a4a5b8dbe03440b28a5b00ea002c8234a5b80c6059406886df1dc23a3c576821502fa2bea504c9f90786031458183c707922c1457f817f17ca324c5768aef160e2c24068879d0dbe3b8401e8af08fdb042409e8af9078602e45048aff07962c140c28afb0fda344a504c0b917bd1ef605c80c50f79183e57f837304a23abc578860f15f6296c1478af88a7b03140ec84b3173e2bfc29e8a0897cb060c0c28aeb01ce2bba29ecb07018a075c128811915d62f941e58b05030a05fc57d8aed15de3a2c07385f1121618b429e8af697cb03140eb811915d62c1c12881d9093a059408885f31c3a19742e38be513f20cb403d800706252f9606281d70232242c09b8bd2941303140ec84b3160e2e7c57f81d704a212740b28b030652046457583c9022217cc70e865d0b8e0c4c3ba800715fa01ec72489f889832c1c2608af68a7b14f436d46ff86e60dd41b78aff160a10c458046df84a203140eb8bfb033a2bd45788085041e1b7c6408f2713f11b7e1288bfb15ea083c04280c503ae0674578801f03ba02e470389f901ce1b7c5838373096e2bfa260c0b91f0d0b560b2821506e60a8c1e58b0502fe2bb481380831d610a8e5c78a09010a061e0078af5062e127482640e78546039c58489f901a22bec0b280c500c6061c1288e5315e200f45f281d717f601d424e84c10986065457a85c11d86069c57f820d19de3b3437f837116022c1416a817f09f22c6c576418781ce2c244fc80d102ca061c578803d1dc201d457685c102fe3a4c582811107860f2c6498afe830f039c58489f901a22bec6398aff065a061c03e8b050b8205fc530ce9319a50a8e0738b0913f2034457d8165018a2bdc10381a904a23aac325862d054608d429c87c50a6a2bd4261829715fe2bb40c3817f160906a64fc8afb040e03443d88af1007a31440fb8af5034a37dc6fa81f115fe127428386ff1601039e4fc80d115f605940628d5b01ce2bb40bf8b050b3e298457b853b03521b6c12886290f623b0c77a8af094c327e406880e715da05fc6ad8b0506ea29841288e5315e21b7c5b4cbfb010a2bd2530cafb160a03440b28b691d5506a60688e6f054d061e06881650172031419683cb06e2176410a820716122bdc2a1823a81cf356c0b289f90106039c57f849f06e63be2073c109028a061c0418d5b0a2a27e40738033035206740d283e115e20c8426286df034e0dbc5308b0081cf039c6ad80c513f235841b78b011ac635626b2c53b0469358e1678165018a030459489f90f6209448248afd00ba380c5908719097a2b4470a4d6181ce020c0b280c50bb9356e06289f9014a083c10a820915ea2bec57b81a5030205f45758aed20623566578803d1dc2354612881d69a9b018c10984a11a6f1b743c5c69b000a1e2a65dc0711652031c8148201044a086c57a8af315ee066c69b81cb01a618643268f6b09f632ec5804c81830a2bbc6408b0494c3143416a4025834a2bd40ce8af1005600946a684c3036a298457f4d4d878600cc1908aff07960f245828b031a0306143cd4cad840634025dec18102492e6610188e515ed242e06d821903b2381c583804f00a2284c147805115fa013c241802115d62bbc30682191652094409e8897064a2bfc26186c51c2a12f458483c307a6242c0888b0504de17c457d8b698c962e62356cafd05761ab2307c22501ba2bbc0b48c331c92381c5de8afd003e2c1415d81d9079612743078110839309540cb8211039218547638e1d1d76002c75047ed84aa2bbc0b48a5b15e6065c10881c90fda18545768e1d02220f0c1e58b0502fe1e6a52dccad01ba0a7c084828914b62da46a682b70f9b15143e64d4d85b206bc5838497064a412a52dc28914b60ada69dc3331a73385c1638afc9a6f2ca42508f3b161134ce24e821f15ea021410c8af7044e2c24032820101764114677869b0d323ae43018d330a4a149c29c853b09f62c1c58084b715fe0c5c15d8cbd070534ce062859f160a279e22c845d03222bba4b6c297029d073e0ba806504b6003475d8ebf1d8e00440e7400d801600347ac4771810a066c3d745218402086410d8af315f6066c12d8405839e39c43b84403961202ec1b9837506de2bfc5828b0107a62c0c20184770a19100e1e98e251fe611341c38e35080a14844b6899313ce100c4e44d3183ee213a306c16902d62bac13a8afa836b) (ReplayFast.packedGroup 6 0x14ec7248ea90d59183e03580dd00162c1c59480c715fe3c6410e8af3168e132c44c42d581ba072457f806b00163abc57882d515ee3ecc6198afd018e3c6415d8323043a2bcc3f38b0885ab392416a44e595de065c06a806b0016009c30a8ec70c1218a429e823515ea3cbc814845d06132bec0b5819085ab08b47578af101ba072457f806b00162bf415d832305aa2c0404780c7061213945848b87044a0ada272c22d19860ada184cc2115de0354578812d15d605a41e484e306e62c24111830889c72e3c18742d583922bfc57e832318422bbc06a808706d60b5457c812d15d605a41e48c7e85ab2bfc57e832318422bbc06a8eaf15e20374035800b05aa2eec184cd3115e90b5657f836b010e01a45778af3170e2c246618afb02d6397c5c641c99792385c0e48af3096e0b52153c00b0402082415342d5960e2ca4035800b01ba39247548bbb1e32284c2418852854f342457b41c995de38541f18aeb02d20f0c70b849d00d6002c06e811b16120d1c6618b0715f62ca412d80c70222088c2f88af502cb39843a3411b95de2bac0b4865a818301dc0038310804b127429a4011826e2be2005c1c915ee00444fc802515e602e408d800b0182345c16a400b80162c1c00889f9004a2bcc05c8bd109c5046e00889f9004a2bcc0b286151c3a192408d8aeb09ca2c0c09b8af906123dbc12b8b0515da3a84088817d01c20f0c1e58afb04fa2bfc108831f1c2a0a9c01982d10b3e091c7d08b0889cb18640058b07002227e40128af30172392470384e50042138a08dc00b160e009457986131606183c24e84a315fe046c18f4613802204bc4fc460f8c3200444fc8e4909cb00444fc81c915ee382c357800b160e2bf4241832f09ca14e406044e3893a128c6ff8afe8613061436f8afa83930094579820500162c1c00889f902ca02e47248e071d522bf4241802115e2065c24d8897064a0cbc57f8b031c2a04bc6ff83c315d612740d981ca818300444fc80b91c0e008400e8ea900162c1c724848315fa030405e83871816295444b88d7065e138c2108b0280172bbc0128af303922bdc10280d50015072605c80c51cc9002e0128af30c262c142dd81c90106002c576817b02fa2bac57d860f04b60c22309c61303062baa309c17f15da061457d802515e6096c76e83099ce20c222ddc3710c262bfa184cafb004a2bcc00889f91d5e16ec57841c9802227e47578af1004a2bcc03381650166178470e8e6106122bac0e48b05030a05fc57d8edd15d90c260128af303022bec0968af904a61b3a0e4c01113f23abc5788aef004a2bcc03381650c1e409c0be8afb03920c245ca460f802227e40128af302ca3a84086825706130f1c57c8137160500460128af300ce05940088b0706122bec0c0817d030a2bbc5758aed204e2c1406880830dba2bfc309860f1c3a3dbc3618af907860acc7ea8af715fa08143cec03f1d1d183e0088b0706122bec0c28b0502fa2bbc06886dd15fe184c5768083004a2bcc03381650c1e02ca309c37506da2c243098b008c1f009457980c5040a183a36ec30915f605f45768083030a2c140c08aeb00222c1c0128af302ca03141b883cb0f2e183a184c011160e009457981650172084436e8aeb02f6060c5768b0515de020c068830915ee15143ce86030fd91e760128af300ce059481c869b16020dd41b88b0915fe184e167834686131b745758aef01a205ec576808303062c140088b0702ca02e4184819108ba0e1c0128af30422019c0b285390a7e1b6c5848c8b0c490c2636e8aeb15de03440bd8aed0106060c582802515e6084403381650c0a180c3048ebd0d362e043098371093a2c241848afe8dbb00945798011160e05940628bd501a6183e3ec8af68023329400845958a860e1a008c011004a2bcc0b2859515fe128c1968bf504222bec3078e6d00f916562ca8b01010e0094579879d160a00440b28d4d1612282403c8ef500ea2bf457880051c06127436e87af04162f92504c02515e6019c0b280b90b82171c81c8609040a2bdc2a18aef0fdb3c041c34595859e009457984d3018a0c0479e831b093a165457e803f066601dc2e08e830e3a2bd43f68e250736242e0d681f08fdb11dc28384c88b2b3cf41808361166a28a43a084771795004605c80a70c262c243ce8b0506e20db457f8b01059e0044199830115fa0d8459a8595070500463098b09014e1e74582837115fe004478e479d804a2bcc0b28183030a2bac5ea8afa8c27029c058802515e605941ba8b05030606146588afa80233a0c74980b1004a2bcc3ce849d0e3a072c0e68af5032a00443f68aeb04b62bec0c28aef160a1b0c1b683c30c251fb60628183160a0db43e9cb010f7b141c0f8479d9d263b34053802515e605943ce8afb06122c140c18bd515d51e760c0817d030a2bbc5759027160a1b0c1b683c317ee2c02184c0a7016200945798165087e0db458082cf17ee32c40bd8aed20760c2427c8af503362c6a374c0d515dd1b7e0c1817f15d6409c3e9460f82ca06040be818515d6409c3748b048a7b080c0fb8f34898308246b243db95fa380c57f411f81a6081c073cc5103ee1f1457a4025804a039c4fc81190f79039e073802515de03440318183160a060457d81650172031403a85c91d8618b408f81d717f6067457a8af10ea633bc57b83750476)) (q (ReplayFast.packedGroup 6 0x2c0a08bc031022e3852183c031060e0dcc7ad8afe860f019c37484ad016603c4576808301ea03cc10580310bc239841a28afb095a019c0788aed0106082c75d80311eb62bfc2538cc7060e329c57c43458176088457a819b193e009c4fc834515fd12b607887af15d90d160058cbb07c62c1c256832081672bbc2818aff068a2c2401880b306ea3d6c58240b381e22bb40b3850315fe00c47ba84c515e603c45768083041600a4011800b018e0324059861d15f5140e1a28b090052008c00580c7019202cc57d84c515e603c457680830416129c1b98aef02ce18721a2c0290046002c06380c901662bec2628af300ce03c4576808301ea03cc10580310ec613e42818b010dba17ec36785630a0a0ab457a82510242066c78d86111d8e3af43338ebb03d605241a245fb801602cc2fd8afa8dbb002c07980f501662bec3b18503160212747d086dd15fd140e28185fb0ac51d8e01480230016031c0598afb01ea03cc0188ae30a6612747d08aff0dba2c041bd834e8dbb00a4011800b018e03240598afb098a2bcc0788aed04160dac36e8b050ec61ebe0b38aee8ec732ac5fa46dd810605cc30ece9704a20ab21a2c4f908ee0d1419082bf15fd17ee13c82ac818332944fc40b3816617ec060852701e22bb40b884c515e6020c07a80f3041600bc005861d093a3e8457f86df15ea07c436e84f90a0e2c145808371084e334236fc17104160384018819b052e0c2c38e814f06d618442128b011d7a0d5427c81ea8dbb07c428285070ac610f43b1461d8052008c00580c7016617ec060852701e22bb40b884c515e603d407980e1006200bc367861d16021b740f8835515ea10944b6461d8062030436f862b15fe149c0788aed0106082c0b884c515e6019c07980f50052008c00580c70d9e178c33682bf0a6e019c00584f9068a10943b185630a0a18723b1c3e508b51b7e060852701e22bb4041820b02e213145798067006203cc07a80290046002c06386cf0bc619b405985fb01c200bc58286df1602109c3b9829715ea07c428284f90ac60d1415f8aff07ce0c8236fcaed0dba10e41aa46dd80ce13e4283861d8c3a2bd2367c6cf160a0dc41b68aff16021abe19086af19391b3e005862b15fe1b3c1b58b008d9f14d41bd837d0ec6158c1f284588c570f8c19040b3806203cc07a80c101e22bb40b880830416131457980670a4e02cc0148023001618ac30a802f1e222bdc11a85390d9e2bfc1b58b010a6a127438e87bd15e91b3e7d08e168a4f008c014800b1e0d0306011802900163c1c5848527022e131457980f115da020c0b886cf00620c8457f84a701820c1c57c40c1898a2bcc253806701e22bb4041820b02e23aec7618eb9025a329c06089f88d9f03cc078837506e60dbc5828aff160238a45fb452796121314579806701e200c424e86dd0b021b3c29383731c2a2bfa293c4f9093a2c2457681710106082c2f080b30d321824293859f160a05c400589e68d9f03c45768171098a2bcc105802f0d9d1b7624e8b0901e22bb40b884c515e603d4079820b005e158c23b86cf83e22bd418580f301e200c41ba8373160a2bfc7148e14898b04543d744bd897a13142b1420b840200bc367820b03ad12ee06e89f9065a01f2105ca0916121f9c57f86df0d9e0384014800b04a2091452a849d09761b7456880f507462bac22d8b050ff62c04283820b15e929563678201005e0762504c6df0d9e0804017851514123f1c0ec4a098d9e080401781d70dbe083c57a850904122bdc10a8afb0a2a1f9c57f86cf01620294100802f048a09dc2b183a303b212742638a0909ca27e2504c7d119f91f9e367802f0fce09145048afb04ea2954584820f1c622bd252ac03109860c841cf8d2b01f5282612286df0d9e00c410a820d16122bd4261850515a20c82429cb9f16111f9e36782010f5f00bc0eb46df8d9e1b7c584820f13fe2bd236fc6cf016202941008031003a008c014802f0016031c0f88af50406083457b8afb1a1227e40ec849d096612ec26181b5160e2bfc5788e5304a22b5c13a8cf901f22bac0038ee115d91b7625d8b5e8d9f008c579800b04d9082e5cc820b15e51abe281903a880b084c1e584a708091ab61b9836f15fe2c0404786c48cb703840a890268c93085c3ec461380160874684801b00fd183e0d98b0489cb2bbc06f81b3160a05b4005806b1866139458483751c0e00847d98afd1d5e2bc42a2849d0f9a2bcc0cb82130c1e2bfc3628f3f1c2a086c22e83c303962bec30a859f1f35183e0d98b051686009c5818619025e197457583cb03cd139610e80c685ab1864741865d0b820c44003807a8467413457941b383922bfc57780dd05aa2c0c6728463070e06cc577854515ee035429f8b0904120dcc7578af10a720374034806b001613945798bbb15ea02140fb823289cb151457b853f161208247578af101ba13920d9c0dd05aa2c0c231838700d6002c5838b29018e06cc11b8af683672c1c0d980dd05aa2c0c2318387045a151a0d9c06b01ba002c59480c704020b54581846315de33940e48aff044e088c5798af508b2128c38e83c307aa06cc57542d581ba072457f8aef00d6002c16a8b0716520ca4063860f15ee03543098cc3044e088c57d8af315ea05ac251871d0c2a3b1c304862903223cc4601461395ee2c1c06e8aff1612) (ReplayFast.packedGroup 6 0x2bfc1e5806115da03e407b820b01c200bc5d785f30cba149c75f8085010e003c57a8b01062e12744ff81df0a1209dc2b1411795f6004457f80e1012e2bac08b8baf0be6197474d800d15e605dc1e5806504160a9475f8cef030d0a963748af70432149a08bc00d15e6045c57b86e904a2025c575817700222bfc1e5843f00c22bb407c802f03b6075c1f98d32801b025c575800d04b6101457d400d860e2bdc0088aff073e2c2425382a5012e2bac0bb83cb04160384293800d1d7d10161838af7012e2bac12b8d18854b004457f809715d6038410b821b15ea2bec12d82a5175d0e7e1838af7012e2bac0bb801115fe0f2c10580e1043a149c2fb8345805e021404387d315e90c1e04b8aeb02ee004457f83cb041603843748307161217dc0178085010e2bd45808507186d0c1e374809715d605dc0088aff0796082c0a7c4a701f73f745f8831680c3018407d8b09004600a4059c00b1e29018604b8aeb00c22bcc0a7825b15f6094457b80b300160ab20a7caf701660184579801115fe025c575814f15f60c1c65f89f90d822bba183caf70dd212b20a7c0b300c22bcc04b8aeb004600a400580c701ba27e43ac8aee81671ba407d8b0900c22bcc04b814516de2bac0b7801115fe0384005822904462bec57a825b052e02cc256814f06e21094582845b08ae0e7c76540fb80c22bcc04b8aeb02de004457f820b094e0dcc183834515ee1ba407d825b097a2bea1a2c30700222bfc0308af3094e025c575816f01c2002c10b821b15ea2bec0cd8521052e096c20283c307921b345828b030c223a0439e814e860f149c0088aff06e60184579809715d605bc041806504161784730830715ee1314013878b13f10c1e04b8aeb00c22bcc07d825715f2096c1598afa81f7004425d8afe80c300bc18380fb0dd2018457b40fb828a0c1c07d802f01ea12b2122c46308a903ee0088aff012e008c014802f00160dcc1b88b09160a089c0ef80c7048a03ec1d1839f16150c1e0a2801115fe025c0118029005e002c18382250a4e075c128824501f60e8c1cf84ad06e2031c5858b04860f0c1c58383450dd22bdc27280c0868b127457d8307160e12bc259834500222bfc58484bb86e612b604b8aeb010605bc070820b1d610d160088aff16120dcc04b8aeb02de020c032820b01c200c40058251022e2bdc3748bfb0bb6178c57a8e810cba0a5c0a784250a1a0d5458082bf0ee60c5c7878b04860f05140088aff012e2bac01180290016134c18382270a4e031c25d80df01ba2bbc2e08af71d263a2c12881a8860f2dbc5c584c70aba03ea008c09715d60044087c16915dd004604b8aeb021e0d14579825715f2096c57d801105662bda008c09715d600444fc8307093a082c07080310dd22e0470e84ac897b086c1108af715ea1ba41854345868a0c1c0878251012e2bac032802f098612dc76b8bfb03ae2c245838af715ea089429d86e915f605d4822862d180500460878251012e2bac018801d005e072470380bb03ae385418d8af3073e0fb412b8010868b12f41a28afa897b0c1c0878251012e2bac018802f04b62bcc2618bfb097a075a1a2c34513f20c1c01880230052002c06e80c7205208a425ec4031c290d1625e80a7015e0c1c24e809715d6082c070803100fa38541e1810d1c3a2e0457984c3096e2c2458386ff068912f601880e1015e025c57585c11d2612b6086831d87863852090c09715d6008c014800b1efa037c57d8f1904b62bca087c01d021e38044fc410f82422bdc0188e15073e0f0c70b809715d6038408783d3160a05dc0898e1d0dd2127404b8aeb04162e0457984bd098603dc5848aed06ea2dfa087c12115ee1ba40188e17093a38541058b03021e38742e38b8115e612dc583833500f9043e04b8aeb01c20f0c0874121812e2bac07080310242086410d821715e62bec57a8e151c2e0f0c24e8769054b39c43a341218052002c3624117843200bc6a840f584a2076a059c5fd0c96096c7a140978416038401880f101e603d45768083016612b404b8b09043a08a4111822715ee2bec57a8af30dd20a5c0338121022e2bfc3158b050d5e2c043b9836d1cf9045e05980971612087457b822715e603c4576822915f6088c57a82970dd212b410581171e36094c57c812d13f2329c03e85c10b920c7431682a4822f02cc04b8b09044e2bcc03380f115da08a457d822315ea0a5c0cd821d15ee1ba425680830416038401886111d8e3af47408ebb03d6053c1b584f9022d048605980971612089c579822315ea066c10e8af70dd208a457d80f115da03d4079820b093a3e8457f86df0c2e072a04bc0b3012e2bdc10b821915ea2bcc09086110a06127438e450382421844059809715ee0864579821715ea066c65183078062385a090c0f115da02cc04b8af704362bec10b8af5052e0864579819b095a082c07080311d7a3a040f5814f09f213ec08bc42506aa2c0204bc0f501e600c4017809715e6045c57f84bd064204840ed41178166025c57982250dd2045c4fc8373045a0adc0788aed095a020c105802f04d2076c24e8ca70b71045e05980bb1879025e37484ad016603c4576808300620c1c5828375022e27e42628aff1eea1ba405d80971a25131637484a7012e336208bc4ad00ce03c4576808304161784730811715fe1e2c0134345866a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec4278813588e2126203dcaef1606048401e84f91612034403a85c70d1201ec57f832b06e600f463285c11d9a3b0c068806300e6002c2ea813515ee0acc32b8afb15ea05ac6774135801608240f487c315ea2eec579412189f22c2406480df01ba2bdc4fc82091dea17042e38ecd0d1207a457a807b15fe045e19587c3046501ee7018e17063e0c0457e813507863fbc198837f09de11742c4840c804b045c06e89f900f62bdc583853f004a048457982050dd204dc24e84b115fe06a4581859309ee061c2d8832715fa1244578819703963a0c2e08ef4830f16ec5828011030d06a658384b115fe127408b80dd13f201ec57b853f02422bcc1028aef0dd206a45c080490c1202bc0ef4137822e2c1c29f8ce0822f2c1c005811700f62bdc1028b07004a2bbc374853f026e2c0c2c9838709ea118c24e84b1160a2bfc2dd816d01f60f2c0c3c13115d504de583802500f62bdc09b89f915de0a24374853f035201f42e38609030d077e2308190830f1ba400583870e36006422e80c704520c2209bce01026e3ec40108b03025a2bf41a38aeb03662bfc1f883230792224208bc18715e5009657c807b15ee2c1c29f800b022e02d405b80bb01ba2bbc4fc812115e6077c1058aeb050a2bd4146802502da32a45824025840a1ba40128afd007e3d8a012c2050dd209447ca8af1033e003402e8b21006a2c041638aff06d60094664428d95ee2be457789f915e6082c575820500c61ba4006800b13f6049458284190b7605b43778646850b01ec57b8af9160e045c57780dd13f214fc0908af304162bac0ef820500c61ba4006800b010a0a1412889fb024a2c1420c85bb02da3014747864715e200fc24e8afd092213ba142c07b15ee3c6c39086150c7a16a4146420b84ae1b020efc11701ba050a090c0bb0509045e57c8af70a7e002c0908b030416045c063808d15ea077c5798285896614d20efcaf91606082c29f81df004a1c720efc2050dd2077a105c6e9040208a4111822715f62bd457982531e36077e7638e830c52170411781f715e23abc4fc807d03530cc41958afd15fe05961638346824314fc1c3838315ee1ba40058463160a2bbc2dd816d03522bcc0338121093a077c0b2822904462bec57a8253050a33ba0b2c53102ca031a0efc06b00da27e43ef8aea8353002c0c3c22709661d3a090c6e90016019c10287710c8e2bd44fc808d044601ac063407b960e14fc00580df030e127427284b3096227e45798aff00c60e0c1c382b515f201ec5818463160a2bbc2dd816d01a21f4457e8361160204840438aeb199601b4136407b865601ec57e836116020dac16a871d0c922bd203dc03f0576002c3c9807b15d6170403686531e2a01841884187960e14fc702416598f21f9420d84ee824303445ea82b115f5045e035871482270564576410f865a407a053c00b00de17243168b29018e3c641138af716121ba4260409788be0642008caef13f2025c0088af70a8616ba04bc06100163c5404b4061805a023c5948b01160e0dac1a38afe80230044005806f00c22bca04bcaef13f22bdc00880a7015e002c04b8af3021e2bec08b8251022611742318e3b0bd2064429a80030c0e130c2598ec315fe309c632411384a22bbc4fc8011015e002c22c845702260f0c2c2839b15da04442f8864b1e8630a457a411793f2004405380b103521ec45838af1096631446fa8cdc8227002c08b8458821f2bbc4fc809715e6002c008810f08b2044c08bc1c716020dac57f84c307c20762089c00b08b20f0c00880a7001a409c36182ad1c3a09bc13b85c719d5043e08482c2812f004400580618d821d6412882ad15f5008e304849d17010046113822915e61d6457d400d801600a40118031012e2bac0088aff00c22bb4006837306e20dac5848b05160210d41a681c715de0de4113821d04522bcc57b8afb03661d644fc400d80c22bb404b8aeb04160384011800d160a077c089810f16120d147958aef0ef62bda087c01115fe045c57984a70226149c0ef809715d6082c08780fa8227077c08b8af300222bfc04b8aeb0416061c08982a51612129c0e78afb04422bd438e86190cba40fc0f38cfe8227077c08b8af3001a2c140088aff012e2bac07080a30dd22bdc090821d042e044c5848af50be2129c0b242a583be045c579809715d6082c070822904462bec57a817504b63c8a0c3c1df022e2bcc0068b0500c22bb404b8aeb0416038421a8b01010e061c1528b0904522bec0ba8f08854b061c0308aed001a2c1421a8b01084a077c08b8af300222bfc04b8aeb0416129c0e7904115f613ec1108af4830f077c0068b05012e2bac07080a30dd22bdc090821d042e044c5848af50bd6199c0c341df812e2bac0088aff07922c0c0068b050786002c3cd411795de045c0068b05043e2bd41138b09010a082c10c8af70dd2025c5758065044a2bec0ba85e30cda061c34d860301c2002c2fb817507863c0422a418780c22bb40088aff084a10d436c8b00822f0034582852700c22bb40088aff012e2bac10580e1004600a4017800b15de031c0b480dd13f2045c1e183c91606118c22a84351602021c2ee4117801a2c140308aed00222bfc04b8aeb041603842fb85d9010e0c9c5808afd086a37f2006c02f001a2bcc08b82251aa200345798117044a025c57581770022) (q (ReplayFast.packedGroup 6 0x89c584807b0dd2019c4fc8195160e14ec0378af11d4602cc27c84fb0c522c047618cc51f922bf2037c07b022e089c5848195160e019c4fc806f0dd200340ce80a7179a2bf47e485c90c5a1302053c19d00f6019c4fc8117043e2bd41138b09017e01bc0068b0109f6029c7e48afd00ba00d416382cd15fe144c196889a832b045c10f8af5010a089457d82271612080403d806713f2065c57f84b71db2385c18082d31602144c1b784fb032a1eb4128839d04e62bac0ba8eac832b065457a4197822e087c57a8085044a2bec1138b09040201ec374806713f2018c1b98197034e2c0466282c906c237f427c87b705f632e402e85e115e2187c0f441a7822e087c57a8227161213ec0cb807b0dd208b430d819d037d065e03389f915fa0c9c0d38117043e2bd403d81970f5a34c4578419780ce27e408b821f15ea089457d819715dd069e08b822716120dcc10f807b0dd2019c4fc849d095e07440d38b0103521f4457e41a983222d3c66241a796122bd403389f9067613ec289889b064e2bf40df819595e207dc42a411780de002c74f8b0100de002c19d8bbb018e2bd45948025161213ec59480250a1e1cd2059c203022d01ee57b807b160e15140598af30476085c57a821b15f6003400582b515f205447c28aec83230d841c140c180ce27e412c8aee816701ec58382191cc901ee594819100f62ca400584a109462c2457f821d154501ee03d872f00f601c4037806d09a61e9405980c10b0617b2060c07b00de2bcc0368aeb01821f6c57c40c180f60acc059c06713f201bc579806d194a2bec108812080f701ec5848b2909a6019c4fc800b0166065457984cb0cae031c57a80c10436021438e8afb1d8e3a0c2e0807d00ce27e4199833515fa2c0c3d986ff13e62c120cacb2900163c62059cb29016606460d48af281eb069c0ec40b380f62c2403389f90016084c32b8af501821c7474185c101662bfc1b9807e8167019c4fc8d3b00ce32da03fc32d0b6101ee59480b280d72b4c57d406783222bfc03d8b0700ce2bcc251807e80cf019c584807b160e2ca4035800b044e03d20c8c0dd00ce2c243098af700f62c1c5948aef00d6002c0638201044e088c1148af315ea2bec0cd8be7093a072c76386290ea6344a033c07b160e019c24e849f17ce2bfa08bc1f70461019e03d8b0700ce2bfc03fce4915fa0c9472480dd00f62c1c7548483112e284c44c406780f62c1c594800b00ce2bcc03f8af701b63c6203fc06715e601fc0e48b0480ff01ec583853b16520a9c577806b001601fc57d822501eb0374063407f86ea167c36d85250cca1892033c07b160e2ca41538aef03922c140b6807f15f603d457b86e90a76019c36d40f583922c1403f8afb0b3e2bbc0b6837500f62c1c59482a700d6002c06d865715ea1c7430a86190d2e19342928bef0a7213ec1c38b0108ba3e8c79e407f86ea01ec5838b2915de002c0f98af704363422033c06700f62c1c594806b001a18a43128ec71fb2072c3d18b01032a2bc4167804f006901ee0c88aeb09a63abc0128b0903662c1407a8af71f6613942a2807f15fa2bfc1e5811707e22c0c09e832300f61bac4bd411783222bac0d98b0501ea2bdc03f8aff0796134c01284e50a8a13d45848419118222ec28d88bc81eb03d426980251612064406e8e0700423854686811681eb308437484d3004a2c240c88aeb15de06cc582837502d22bfc70083cb003e01445c78afd03ce0aec5798317093a03d4151419199be134c0128b09041603740d98b0506ea08cc7578af107862bbc035800b08be098403f8af70322182c301862d0d2614f42258af50b3e40a457d407f89ca324403f426195de082c0d98b0508be134c0128b0906ea08cc1e18aff1c02014457e87a90646196430486890322103457b858909ca2de20c8c6e9032108ce577816d0c1d082e61f8aff001a002c0928263025e2c0c57781b3160a05b422f83c504162bdc37481910c0e3ae466d420b89a600945848eaf15e23ecc3e68b8683bf05b457741a9801623920cbc0d104a2018c006800b032e2bdc67b80df0432002c3568f1900c22c220cbc1e1045a061e57a860d04a22bdc374800d0016065c0d4818704d209ac1308aeb19d6196c8234187832e061c57d41a995f62bd40458aed052e1c5a0cbc07304ea099409c418795ee0944374806300e600340058cf704ce04e209bc0bb20862bc42e4862d026e2bec0cb8aeb04d2061a0cbc5c1026e2bec05d904315e217243168e9302ea061c128826b04c204441e183c919a9061e6fa8af50ea62bba09bc0bb20862bc406482651bea34bc57a412d8dd23c2a090caeb02ea32c208dc32b06620f6a03dc4f916062c24578807b093a1e7c08d89f9007a048457f837306560ad457b86e9009201dc57985c11d9a194c0f4831515ea0f246748bfa82432c0c08d89f908ee127400584b715e61e8c74185c102422bdc5a586c482431ba477a411b9c0203742728fb115de008457b812d15fa08243748aeb036605a45828375078e2e3c3d48aff096e385408bc11b15e501ee5788b03161201ec2a28af704121ba408b89f91c0203747d88aef004204b457e8dff15d62bfc0b483c906e60c8c15d84e2822f151457b86e91612082429c84f916063a8c57a811715fe0484180850a824311f470b407b96062bc4090807b13f2) (ReplayFast.packedGroup 6 0x3c575806713f2001c000801115fe032403a806b00062bf47018fd5093a0f0c5c08e1d0d85008e01180070176335c03389f900c22bdc00380c901cd008e000825100462bcc0078aeb000e019c4fc80df15de1b0457b402384a2004457f80af001e2bac00380c900ce27e401e8af101be2bbc77a80231d56061c2e090270c5a0694749811107863b645838853000e037c57b8aef00222bfc29d83750db62c145ff8afa807b001c05d801115fe0674007806703b2130c58486ff027500460078aeb00ce0dcc1b8800b80222c22000c06f001600045798049001e2bac00380c900ce27e40318e8f000600f47588af104a201b2024c00d010640cc5764001801e2bac00380c900c22bdc00085c70b9218243168aef046a05a47994001800e032403389f900ea01bc000804880df003c5dc404980c22bdc0078aeb000e032403389f900c61a6c75d8e8f0f2e17047638005078601f40e5830d093a0c7c57f400b800e032403389f9001e2bac57d817500162f54579400b8016019c4fc8049007a2bc4036c19d000e02ec0eb4049801e2bac57d817500ce27e4031800701920124747406b80ce27e401f80c08093002c0078aeb15f60124579825b0e2101265b4800b80162bea011cea11cda3bd2005c02301062bb4006800b02a1008e128800f15d605d400380c900ce27e40318ebb1d36003c575800d00163a2c67a400f800e037c024800f15fe0f645818af700d62bcc102806713f2001c064806f00da008c08d406f80ce27e457b812d0c0e01b6024800f15fe0f8c58283d91606001c0648aef02da025a007caf700d62bcc1028049078601bc2e086531d06003c03681cb002a0c4a007c06f0b822bdc0358af3040a01241e1806713f20cac581806d07aa003c582406f80ce27e457b806b15e601241e18007019201bc58283d516060cac03e406f840a0dc40ef8007019202ca035c049000e02ec08e806b15fe0f7c1f3877680d7012408e8007019202ec03389f900d6170477a8cd680d7012408e8af70786001c06480bb00ce27e4329806b194e04c43d88bb716062bc45808ef5026e127418a877506e62bf45848cc5036a141c57a406b8ca6012408e8af70786019c4fc806b160a0dc4037820904062c2468d8af480df001c05d800f093a0772007c3710ca6001c064806713f2018c18b800f03be1a6a035c067001a27ea024c007019202ec05b80b500ce27e4006800b024a099c0248aff00c22bdc0358af304ea09ec1398afb00de2bc40ce8ced15fa1f4424e904280df019c08f89f880d7012457f806d00c22bdc102806713f2012457f800d001604941338251000e03243e885b1039a332403f8afd194e3a0c0548b0715f217040de8aee80c3037c0034049801a002c0928007019202dc03389f901be1e0c57b8e15063e09b410384790b0601ac57940078092001c57f807100f601bc579820500ce27e43748063001601840128b29018e088c57a8085014e3aec1858ec3093a3f2469c40a780c2001c57f80710016009459480c70452029a030c00715fe018424e831f022e03ec1f18bb880c301845808b09000e2bfc0058071022e029c8148af509f601bc579819b009201ec102800d0e3a184430c8ebd0cce19340f585230a720e0c1ab8343084a0524089411780c22c04043811700f601bc57982050dd20184580808700ce27e40318049000e2bfc24e8e030f3a2bf208bc04900f601bc579820500ce27e437480631a6d029e57d816b15dd01860038aff06021274037800b000e2bfc0388e9f00f608b4584806104562bec167808f00922bcc10286e9001a3cf418d83c3039e2bac1ef81ad006a00dc0308afb000e2bfc79e804900f61ba40378af3040a0f0c0e78aeb07c62c142cf817900ce27e4031873f1d1d01860038aff059e0124038806713f201ec0378af30dd2002c8148af51c2a0c0424e81a90e3a1dc457e8e83007e1704341833116060f642188aeb02ee2c12024c00715fe01840248b0906de0c0458040498016001c57f807100c22c241b78b011d3e01ec0378af3040a1ba403389f90092048457d902908063cf2030c0a7160a01ec0378af3040a1ba403389f90092048457d800715fe01c40308f82814f01ec0378af3040a1ba403389f90092048457d800715fe01c4005837506da2c2458082291d3d0126057800715fe019c4fc807b0dd200340058267024a0f641f18b03160a0dd45848025066a04b4303809715dd001e006800b014e02bc02480070786099c09240fb83be2c12053c06f15e601b403389f900f6081405386e90b620cac5818ccf15dd029e0378af300da01ec102806713f21ba4006800b0092001c1e1812504a23322036c4a7014d001e024806d01f60dac1b88b01000e2c1207dc07b00de2bcc10286e9016703ec0a780a789460094584400780ce27e40058e9f000e0c9c6838cbd0701001e03d806f15e6081403389f90dd21f0c58480250446128c57a871d0c323a0c32e85c10626001c341404980f601bc579820500ce27e43748aeb009212740538b09004a01fc1b88010814f019c4fc807b00de2bcc57582050dd2002c3e18373029e0cac1e183cb18ce2c0a024c07b00de2bcc102806713f21ba403180491612129c1b987311a6d0126575807b00de2bcc03389f9004a128c196873100923a44008c011160901be08b821f15ea))) (q (q (ReplayFast.packedGroup 6 0x1d7453c426f84e6299c516805d0b062ca4269828f099a074c757826f16da31ec01a426f945a0a3c2c18b2914ce017426984cd08de0be416583191fee2cd4287845704de1d22139ca67145a01741768b29097a0a3c08e8ff104e60aac1bd80c6806700cc0f741df83be11ec0ef88968a2704f420181408a1f0e0406f82b68a170e54284c23501d610f2270c5a309c114161ca85628a070e6426144bb8a0612ea270c8a109c2236a281cc47077513be0c280c684b70e2c07f825b075909a62078268866f113419b444383ae110c223897689cb33147f244e397f62ada26fc5a3127513560f284d4835b06b40fa44dd9f3e386a056c23d0159135619e838f028e273c217444188822172268c89d0b52227a220c1b1109d006600c8440873f00641cf43cd80320f32152c0190549074600c81d084630064118428380320a0a139c01904e5019e00c8066899b0064266406b803201aa267c0191d3d132e00c8cec898f00645e644c580323c52261c01915ad130600c8fe686f300641bc44bd80321c6225dc019127d12de00c86568967006481444af803238ea256c0191f0512ae00c8f7c890b00647884483803238ca063c019018d00d600c8034873300641cc447f8d621aa223ec47709a111ee26a8898874b00bc1d24163828e024c0b142eb81fe0efc00040a181421bf402a813484bb25c44a1898c83270bac1dc418d85760b9a051c1930146063200cc73900321f2412e401980320a2439c84210da511e6212814c8497154c12544618d3a1a9431f86230c7200f2225c0930e49090644f88d909ae2382110c2210481111617884ce888327641da81d0885716ac44a441b98d22192202c11d0279100e0268e0087fb137c26e85d711ad0fce5878f3c87df27a44c389bc83ef07dc5ab43eb98020bf21f3c17901fe096a1f0c7130fc10f7e28b88e887b7168c41543cf8b4616a44d743cd87460e8401a43c781de1cda1dfc73719061262149c2930afe0f3a0bac30d140d05c60b8816f02d205d46504171877e059c0b88c48877f307c61c427f8f8a070413f439f811a1ed21cec0b9070d0d96221844112fd0d4e722858c868b37646bf84fb1ba50d0e556886e866f0e6c1f643178ede35aa18ac9df0b4a278a12cc03b04b1021604282031d750c4e3e383650775045e1c78147022d0c2e2a087b686130fe47178727066d0c1e26b846909090b5e1fe838f08821a12166c3f502790b0e1c98413077105560bf8154854f0e4c20982a685672d4c76942a78772380c10542a58726008c209820b04620b1c1dc42a386620c8c515412388a2048a14dc40711410a5e4178407104d0a360188021020d0a1670b8bf8850728b423782ef13b2074213bc2770c0d0a06215829a84e702fc38c827284f7245c40e80ff12ad09de74d81cc84eb38b464142738b0a3a2464c426d81963d72134c3930771099e2078ffc84cb157c07a4261893204d434a4211889a0982106c211041a34b2131cb2311dd09861cd90111f720faa12dc67d0499094616f80108483156c2b0890a81e703cc5de4235813a10f2119c5710af22522118c103020a00d20e7c167039d04fe2b7813e8453059c5b0422586d62f02111c0df0b29087e23d8c2a8427032c60a420b8826313a102c3c5178507fe0ad8bb483e70a3c5e941eb8b1207aa071c0e31df907ae2b3872a83cf090c53741df89c223520eec2c705a20efa0ebc975130611144c041d180b238fa0e7c0cd18f907360b78c2e839707e461841c98446141c7f041bd96aa0e020dac5590ef106ce2ab855f153d06a611281dc834f198c6f941a583b222c423a8494833715ec50c871f1802089c3d84197817211620cac57b200d061e274829082f303fc1d84177890e1e0408f41599af22e440fc8d8a829f053c4f8851f13e9053e28c851b13dd05262c083ee827f11b428f84aa826f144428582230a6904b65928736824313b424a411f847e093207ac2810506089407a411b9a5a0a5c69e4117867a1d6c27e4067823a392c033871916b5044e12086c6822306c434f86310aa2121a07dc2d901fa1e32073c8eb0183168c47640b78b5202ce2d288ee816316244f540af847e1b92056c4d50d2102a62ba867f0d4e0f3204ec15102ae05fc21b400386de000a04bc097013a2292053c09103f22d3204ec8a3012e0b7c44b40978b7a228a041c37108be0f141878687081501fe07285e480fb018c2d9407b81d60562029c053013901d62d589a280e311fc006406f85ae0d4a036c4ed200201747c5406b8a56031a033c059009e04fa003c00717122d740fb8b7a80c30cf43468c448093037c1c3403d847e06c414e81e503fe057c12640258726314a011c4131fe5004607f87c10761003e6b3825b192d00361a485108017157c2ab827e800f001c6b881fb1a45001e0fe81f91a39000e15e902a8003000c128800b15e600040038cad195d000e0078aeb00ce27e40008007019200340308af70412081c0018b0915f62bfc012832d00fa40cc53085c0801700046818006800700041038afb04062bd41048b09040a2bcc05880ad000e032405a806713f200342618df704de09dc54f83c319d634842e040018002019c0058b0115de004457f800f15d627e40118af3000617047498e831e7a0c041e1849d1a221b0a005c00f15d6019c1b7836d0015000e577802315e6) (ReplayFast.packedGroup 6 0x140c26185050cb6074c1d9827d08c90c2e63c854505372f4c15b82a9095d028618580a1026a31e47f184f904ea13d44e08e2d0536160c1e6840900a2183423e852f03de30742d1885b1402200c43780ff11690c2e7f189b506160adc718853f0f6d10265aa8c0b02a10a6e23884f513821a0c297879103de14420bcc28f020b149c082828b043d04160bc810518dd05e60bc84070536137a18cc0ff063105e6260829b081228b43468179063203fc40882df101d0c662a58a1b0b1905e60bc86d10b1a15342b48319102905e633a81790fdd13062ca829b853624c414d8a6d053615b434684c10b1a1b4433a885f10ba2a4c16f88610d2e3eac3ab86288983101c63b429b8d1a0a6c2d1856d0b1a1b443188be110050a6e2d1829a881316a42b38105098210222ffc4171ff913062d489350b52212c346856d17c218e436b858d080e40ba082ca35020a04a610f828b0a4d0416094810504bf036c7d88e07083a17fa082c129183a097c6048545020a040c2608494825304a40a4ca2d018104a60a4841d06fa04a47d88e070bff04141e04129883a04a43df857904be302407e81050206130424c82d90d26168c40188ab118e17fc42d46938b46222a2ffc1470bfd0ace2328f61056d087e2d1886e829316a42c484f50706126c06e82d9181203f4453887d10d61ffc42b87611f2e0d7a094c5a90d1a162463c81351fc60bbc17a8985083a07547248c0901fa0ed43498a2d043e2ad460583830d4e04a40a4826710d60acc2d184d108022782159c2b3110d1a4e27a853f0d221edc1338ab282931a4c0a48b0a8d4f0ab415b469f85b20d7a160c2c11071186635f826c879b38b44e082f9079a186234bc2c102f2218a349c4b11c4e3fba348c53f1bfa3fba346c4d31fc609ba185cb4506151a1e4cd809311fd1a1626984e307f90a862d388c885030a840a382808d071e447f7467f8c22389c621467d936a07d2332c951067a25721f6cab90e1612ba0a9c153143a0fb2331c8011152024c42c4501828e1402306c60d09ed196e7f78f3d08f90e361c688b68caf03140f74509869e142230ec9b7138a0c344b8425d8c3a0972326c09312a109f6585845b095a09f2325ca6b0af1191e6468c95064e294230dc64b0c8e186a325cdbd15860cac6df464995962842323c33106462b1231ecd051a1e0c9c53b462b9392271428f89d08c3f257c4b145e1939217844aa461d8c3a187c4e14629882e0842312c81d12a6024c47a461f85be0b8c4d2461d85c20b8c4cd450b94d6142a30dcac9064e370a30cc34b046901d64d085a300e9185e51a82628c2b21642ff88a88907114424146138bc6239a294ca07165e0c9c59880010a5205745e3452997b20c9c5ed42fd80620bf2271c5291886138c5a746118a5211f2007cdc9001e2b7a251c5a311b512865488323151d127e24f84a1094636d224fcd41093e352a307c0c1016702cc475450d8a6a1432306cf3d09623fba2fec8cb0b4e238a2fdce8511cd17de44a85ab113d17ce45085a3113d17b63c787850efa1d1437c877f0f11171668a8b6303f634b2221c4431529034e06985c48bd325e44ed89c907f2264a221cd55064e35721b2c39d1caa0e1a1a2c5ed068a0c9c2f441d78886075c1b2898a8be322742d288a08bdb2b8455084fb15d117a66f58ddf09f636022f2c5ad1289178e454833d118917762ee8da68bc3079447f45bf8a2e16fa2eecabb064e36ba2ecc2e31446282a184c2df061109ce4c38272866f161420b811d066d09ce139896e8baf130425e874c8bab108c6a2456b86ea2e4a224c46d02250a160658448848311bc14241df83be0902119c56b0465072e06581ca85ff067417f452588e61492079c27101e516f60318e8e80fb034c03e4449808a2eca116c1730891038e01d80e2833713a40cd41a584320692053c22d014d16ee06a8cfa85ff007c17f4017810e005a139c58904e516e62d183fb8b7225fc1fd89728b73100420389b88b6705045de85b1828603a40a045af977e2c9c5998c9a8b2b168c48945938b46210a18cc0ff14bd09be18c826e8af3142c7fd45678b46251a18cc3190181154e2098393032613861188022863328d42708a2d0632299c269846f081e154c54285670af10a760a3829c8af3048c29385a310de200c44588e91156231c42d84d51181159e1ca8b250469156e45588c7178a216a2a9ca6709a62db45168b2908de160400c874086330c64060455195b2228226ac23d09a9150611f825a87cf08fc1f3431989a613842378a2d146a392c18c453d9daa23a229dc86f0a57169c43245278b462202292c2ed0925136e237871f058e29e2207c2f1092510262c489cc8247048c060c5a901810fbe06280b9047509ce20483ee83ab0e640d0c2311375048e0d084e109b609bc1be84d316da2ca42c18a67145a11bc02e81d5018e09cc1c9840f0245136e27081a109b609ba290c37d1f25136e5168e4b08de134c18cc37706311336238898888f74134563850c88af07645638a7085570a3c155827d823209f20eac5830a5a0754264437b81fe249218cc4931ef21252012c41300490a16239828483430684137c5a309b622820d0c4e114ce28b402e846f0b062ca4269826f03422db453c81d30a05068618c8a2d09a60b2c0d089b28633299c516805d08de160c26982ed04e7)) (q (ReplayFast.packedGroup 6 0x231413088e68187069406182ff03b1097e20e825f05f6121213acbd304ea2f3a1bdc0b306fa098a185c0b306ee098a171c28d0a1102ce17180b285e700f446c82e38dea098a150c92b101623c448f891510d224cc280426384c628cc2d58262846308c423a840e851711fc27f42738b06299c2738a2d09b601743ae417782ee27aa131c17704c508c629282310889074e0ce847a82ef00f4144837b2026046615088da815b0bb417984bc807b074c171886d08560b8c0e98289007a046413e8ab109020f04056817708d60ddc12e84890d3a1a9431f86230c7210a208cc2e309020ff201ec27d016604642c183cf15621204056803d02ef17a4139403d967e1a9401e830b02ee0fb44aa417788d605dc14583e6861720cc202882c84e7258442389db0a822722056c41d130a0ddc28980ad061504660598ab1090206e408c84f306ee097417b8d28823310741bb8513023209ca1e0c4d303be160c5a783c1188510ae0e982e304c510a62148800807b190c31c8623104a23dc4c9803d129910a642c8889007a239a204c0ff11650f9e47f80ff100d0f362c18b4f0f8a2f5a171c6f505c50f0679e87b887632304471840911d10dee21483cc854b0e4c0f382a485c710ac720857f0f9e1f241fa829109a60f04171882112ee24644a5854112d50b8e45782e309161a8c33d82e314160ec41bd8830878339042bf87cf0f920fd414884d30b4e0f9c4b9891d078225fa1f3c8b505c6176441a895b07ce24a2215c4810836169c1a144298b5a1694469440989ae1012183c57509ae1d0c80a8a0e834f0b840d38306851706c4145440587160fe453143ed8bb2256219bcf3d1faa0da217dc119028100367f68c3b001a2fb40cb817f073d090e4cf830d134d074e37d82fb051228d40e9827d0485074e4c281d3083a144c185c11908b50bee51a84810372025c17d83370487048c12142fb883a0c2c17d43c18bb2253c2a088268487168c4378aad114222d42ec88c083a70f0415385530486074c56043c18782025a1e7cc431e7a18421e6c2a911d90f062098eaf17b90efe06285368767046409c439783be11dc271430b869215e217dc41d144e15e2132c26513090b966e384a71a9d0a0e2d18b1d05060ddc060428389020a0a154c5a7119d0a2e2308b3e850706e404b4261888e10a210fc85f051621d204bc097146902b620e850b0e01025e00384a3000e098405682890506087c13e80970b46200c4458aad07f60f9c45a4283930a1074289811d023203d4535845a84fb047420b851284eb0aa40634273930a1074153864b08b509c643c886684cb1074133900d1c921922130c129015908ce1e1823283270e5c0c942498506299a11cc4070631044611e823f10e102b600380ad024609c42d18265043e2ab411c88fd02221b442d583cf1346092459f9017135a26a42c182608473168c58e8007015a09c42d18265043e2ab4091827302221b442d4823904931a9431c8249049e153407e858d07ea0eec1cb83c105f60144604423982462cfc80b848b090e0b64170854904d216341fa83b90ab2265c11c8261132109ce556812304e61a9431c8ecf11e909ce24582e111f10996437812304ca26744158319080e259a132c123155a09cc31a86a104ca122a139cecf04f6093a138c5a3000e236a130cc430c2219fc1338f3c815b001c05682610b1209bc23b868484c3001c2c485a310b6236c455888110de2ab413082e10be5098624587250d4a098431c8a5284cb0b9452440ad800e168c46d88e3110221bc55680ac84c320340498920848315a41a940a198f204d426680a08473168c4ee8401132907ce20e83b8822b11c43c88510820b157413240b18a362122050c2f505de175a005c2710af1001e05080b1000e0284082800b145a0a9c18540a18016045408280a107da28b460e400b800e04541fa81050b12002c1fb811d048216a4139823904c1002e0038105022a16e4147800a822b045400383f5014204140f982750616082c02f8a290af109d6147827508de0f3424c41158b12001c08a8b1484c312647d8827c822b0414050800707ea0a3c2898fb9022a04741598695077e09847248142829327641df40078292001a005c11d0766105c7048140800f04140508007001628d41f6c2a701be0e0c3df854501ea0694155400b800e307400580070a8a126a005c00b018105e6517843c801705e44e08007020a08dc0ec82b10016151424a43cd83e610745178513023a03d2003c149000d09d60f9841d054e03d41598271945e4032003c105000e02843df82a703e628d407ac41d130a15e422d405f8726104c2c2811d1539001e0038a34806b392409c4007820a001c24c855f0aae15740bc80f5022a09c400384990aae1574082855f02f203d450e80a10936162427a847503ea11cc08e81f3179e0c84154875506fa017c01a812b07d9017e1e68e06806b017c01a85ed0b4614a43834271800e041405084990abe155c2ae86951f720a3c07a400784e2028434685890b4627040fa86fd09ea001c42d427184ea04141be8fb1051e0adc09c82a904e209e47cc83cd803614821d9c41708090c2e2d185ab085610044eb427d87ea0fdc13a828f1881028651a81351fc604140508589051e09f2050c1790b120284082427d88e20bd463c82ef097a1d3418584f50b06) (ReplayFast.packedGroup 6 0x16ec0678d491a7a34b404c8d1500863cb41ab815d1c5a068e8198cb2813312440dd4039951603c46a2803908c6068c6a086f3065a016c6a4853f06fe0d5c02180991a2a07e424881bb1a59068e0788d450f660f4c69f81b506663522078c331066a0cac69f8d4902ca350205cc16d02d203c46a38c5f1a8a0cc419580b91a7d0216671808502ce05a46598fb918bd02e67d38d40810b037c69a80d916c6037454580151a96170c2e780b9039208bc0d18ec300c6338c06485b104c234b404281cb007a05743848cb284c30d5c00a8d4b0a0e1eea0e4c63b008607e468a81c91a5908be0d180151a9603741678f3d068e098413c837d09a102e66a180b9045e350205cc1a31a8a170432980151a960374545806301b22d8c0408ce301be34d405c836b176e30642dd83c3078a127469e8d471e9e0df422c422f8346171c30480dd1516338c117845d0b2108be6a280151a96037411782799a8a338c0a0889507c6117c6a3422f863e06d444884bf0b3622541ff889e8347338c07880c901b22d8c0a98bf30b8e182405c818902ba065e8078cb282a7171c30482c481e305b40b581691a8e34f462f83d51a01005606e8a8b01b22d8c01c80c9002a054c379807702a635041b981a31a8e037c69a820901ba2a2c03180d916c6020467180c90b8203c434d81671965054e0a98d450346351c23183d3032d07461628bf28347338c0b680d916c603741ba80c901be34d4104837a82a7005469f80df1a6a082406e8a8b00c603645b180390102338c064833118ca17040a98d4706ea05b434d41538192037406c8b6319c6005469f8a8b00720cc463285c70c1203c477d8cb281e7059c0c440f18b82037c69a820901ba2a2c03180d916c6020467180c901e216ec34d8d3d02d2333462f40f1817202ec05a837306de35046a1876d086a0de4322401993b2074200ac0df1a6a082406e8a8b00c603645b180390102338c06480151a820dcc0a98d45065631942e085c90ca616ec34d862d1a7a05b40b381691a8e32cc62f80191a2a07f4117401981ba050c07880b500320f0c1f283dd061e0ae40e8401981e2037405c80b50ed603cc13c84cb1de2068c70c801908660e920a9c0151a820dcc06f8d350412037406c8b630192054c1ad837b81022a2c01c85bc86b7338c0b68d4708c6065a0a9cce302a605b40b48d4707aa317a0a9c0151a820dcc06f8d350412037454580d916c600e4040835a802b037c69a820901ba2a2c06c8b630072020467180c9002a1ecc6a3837502da16f200acfd507860b1c18d8e0301be34d4104851501ba2a2c06c8b630072020467181531f4e317c1bd836f1a860d846fe8cc5002a1094226847719660dfc264876709ce29a45f9437b82d20d6e06485bc82a703745458ce31a8a0f0c06f8d350412018c06c8b630102032405c8d4708be0dd40b6818f155205742128153196509c6014828304e10c460c18458861719d41d589c9128211244aa430592b2004449340fb8e8203ec13442d58aee15bc4a44027878a0c8c10286590d12103200ac435069900161b984a705aa009c00a800514420c4217fc42508a508b6213822c85fb0f9c47842f388de13a42bd8a790f62089c70a8a18833f124429f87b71c56067c06286bd02a214a214dc02f09da17ca135c91d1d9e253a0cec19d1c960d320cecb1f1bfa04d2047c82f1202024c4ce402f85e611c47c5829b005e26145e5402f85e63e2c7f18791053611c45e58b3707020e541c880dd05f600bc0ce84c701d603c43d8826b027100be1798fe305363e2c3c884711796023c1c88b35005e131c0788a04811f0bcc7c582c908e23f8c3c88bcb072a0a6c1c882fb06360c1459a808f0b0e107c01784ba811f0bcc7c584710f222f2c14d8391166a023c017c02f02a1023e17984711f162f2c164808f09c10bee2b18e1901ee131a179c34f198a29d214dcf8b011e11c414d82f308b22f2c2098f8b08e22f2c0478fe30f223fec14d82f301fa2a040d782d90676143c4978289049e18d4337835b00e90bce63684ae85373e2c3c8844f166909d62d388c082eb238444f880102ea22fa131ceaf1c921262130c57d0b3506d6258831e830f0fec4cc40cf819e02120a7ce930ca60f2c1b88c5d0e1d047646d83b11169045e00e82fc820f220c446889111361fcc08b8892817f1ff43f887f70fd61fd45e287ee8167189c2ee405f85e2126a01ecd4106e2351a014c0b3007a017c08e814f18f2061c37d80bf0a6600a400d81070112022c3b287dd0fc21c143f487a70a3228c20a7c11d016a2dc41c1411d803600ac552405f8166022c05f80bd016a023c144874f029e04743e4827d157a06d402f8261087a1d420a7c14f007a02cc14490130df61cea0bbc0070e75053e059803d18f202f404781770dea03d4060814e807b02cc01e872c829f00a400d8107017e14dc044808b0eca1fa43d3814f14621c1202fc0bd0f2a017a130c02d1c2e1c0a12fc8e111ce11b40d241d9905a18742f0868716e904162ab810483ab10740ea839905de0ee2059c1d901660bcc003826304c20a2412f812d053608dc70583b30909097e1be8275046e097a179c26306ee098606080b283b302cc01e84a28167098c144827d05e6076413980b283b30bcc059826305120c2c1bd8275046e097c06182ab0909069645f88ef1152)))) (q (q (q (ReplayFast.packedGroup 6 0x10d412283c307aa2e1462f403d9a8201a40138bf3002a351c01e816d0032176c58c820118be05ec26740339a820054019809b15162eb41c08d4700a6037204dc02717e6034404d85c70c1203840b0875516c5038600a838108ba118c0c5816d1a8d026e013825917e500ce6a0802717e632cc072815b02ce00cc545803b01a2038430386051d863a0403b814d01361bca070cd4100662a2c068802717e632cc0b38ec0806732cc00a8bad0702351c01980dd9f762d8a05ac02717e6056c0728d45016a3d4454580b91a7d03660138bf306ae0d8c065c6e716c501ee00a84cf004e2fcc2fc814b00f634d425b821b023501ee0b3807a81730b2402882dc816b009c5f9809701a2263c03f8d471a7e3e9c6fe8d41084a0cac114409b884a37f204bc027059901ee06a818880a71174671808106e201a40138bf3002a05b40668161031e062c1008607099e3a6c0bd8c5f07962c62019c02717e60104040837100d21174072817302be338c06681cf13fa063c30282011d0205340a5842503c60d340198d2c808b081454c8f5080330f141e580191a89009e03d812b00a6317c01380451a8238541f1846480f701146a080b502560b441dc828c80a704ac08480151f12050201fc03f18c9011600a804501362d8a022c12b1a8a02d469f83230606009c22e804518be0f2444883f1089a114403d8ce301b232ca022c045016a02440658368808b04ac6a280b51a7e0c8c00a805316c6025c6a18359008a317c0938a8b050a084c08185c1078a193c6a3822519c6060c05c4045812e350c1b5801500a62d8c05a8d3f06b2011415d812b1a8a0c8c013845d07923dfc32a86590ca21a2417482830819025e00a805316c60c0c0958d45004e11740658c5f0792025c01e8ce301b2315c65940d984ee073a065c12b1a8a02d469f8323024e2a2c10985c10ca608146a38bb10195025e00a805316c604ac6a280b51a7e0c8c013845d07923dfc32c865d0d12172c2068213012e3abc54540b582563514013845d01b235045668b63016a350c07080dd1516084c08185c7078a0f243048d4718be060c67181cf032d038606c8d410256351419580ee816b03646a0812b1a8a3924545832b1c922a2c1648361159a2d8c06c8d410426171c3048689016a0e9c5b940b582563514013845d1836102c62f83c501d2351c38480b519650366070812b004e3f543af8c83076a04341bb8c5301b104360708c83076a380c7ea858100b60054782838309ce09245948d4881c30384075cacd16c5038616380e918be03ac659816f01c2009c22e831d021a3a6c30380b48257009c0998a8b02562d8c22e846319c6351c0b685910c0e3b0c136412b802a026a077ce49151503b66a582091a69032e659802708ba0cc410985c70c1202d60e78ce28107084c0658f8e80870804063402799c600540138133151603440418d3f007e02d4021828d083204ac62f81691c2a35043798077112217041e585f50c9e351c1c0835708b22fa40bf8425196630b4112815d1a860d8c5b140b58bee03bc013804319c604ac62f816902662a2c21180831a7e0ccc3798d4907a614fc2a280b51a8e352c69a80ed06ea082454580d1190a0dec5b140ef802a0e1a06cc4f707fa3522013c0831a7e351406c8a8b066217dc013905301dd009e6a390530b1235140418d3f19c6117c0b280271c6a0c7c6a04165810634fc00a845f004e350479e8d43057a0db479f8a8b007e0cc4068807703ae1704212864f067e054e1ab838081df11640c185128107020c0218c8281bb016c00a8e068107010c07480eb1c5a317c659816f01060f0c0e68e9b0c0e338c1b38b6302ba03340c440838086045c71680e918be03ac07780dd1a82016c0418d45084604cc545815313b212342cb41538b1e352419688910796351c229843d17da3312041c01507922244195808281bb016c0218eff190603b4701846f142e27642bd83f70ba9036600a8f888087010c067c0150701020e7038a8a808700541ab80cf1a8a064c0218d4101060d9c02d83b506c20bc47018b6306360e1c6218e351eaa381c68a8a8b01b2151469a81fd0c31036654580d91a91020e1dc85590ac20e4c6794043819e064c6a280431a7e0ee4806839301b9010e67180cf1a8a0e9c1b3836116c6350c15f8043024e2a2c195810301060f0c1888d4682070cac0a9404386c2350c1b583670f562d8c03480cf1a8a0d5c62f83c919c6317c00a810302823d047d98d151a6a010c2e885cd1d3616ec0e681a31a79054e62d8212819f0d5c1db8d3f02662a2c01f83a7002a04ac2098c5f19c605a406880cf06661bcc6a48f3d036a0e1c6a18d4b0a8a021c1b78d35041216f206ece151a820c8c44883c9078a317c6a3818308a9036619a826f113d033e068803f00ee17042e18e930ca206341738d410572004c70a83c307b21b0c62f40c9845232ca05cc15d084a01ec65940b587ae0f4426e408582c239e45c2403982d200660978c5e802b036406e8b63151609b400a8d4b01ba2a2c67180d916c6037c69a80c9017602d42e085c31d86193c2e78085017203c46a2815317e600e46a380cf003234fc1998d490a7e12c41a383010a620ae46a184f906b20db41a04019876e380c1638fd502ca016c25f84b907d60f4400c40cf9516018c0408d410de600f419683b700b6) (ReplayFast.packedGroup 6 0x38742e38e9b0c0e02940048d3f000605b400a80791a921fb401ac5450a7e03b2004c027006a00cc6a1800306da05b4043802717e63924545803b01a20024659817b007216f201ec17b0073022c00a804280132a2c068802717e600240198d43000605b421385b503fd00260138bf302c203aa001cd47007200cc6a1800306d635041b78d4b001235140138bf3007a34fc1d4801303060f8c7b28e15036a384401883bd1a9225c409181248027009c09e40099a8a009c01e8d3f065e35240da83e30279000e0048d4b0072351400180f11516004c7248d3e802700246a580391a8a000c0788a8b1a8e0c8c1978d411a9217bc0da8b6307860f8c0298c5e800700246a580031a7a05ac01c8d451a8e00cc6a18087004e2fcc00a8041151600ec0688c650096171c1068609073e00fc0bf8b631966056c03f8012808300246a580031a7a00e46a38027002a01ec0328041041a018c1cf40658072351c0348d4100ca317c1f18d45004e2fcc7d38e151a7e0ef41d4878680f7351c01c8027019a03545b18d3501121314031c183027901060018d3d02d600cc6a18087002a1a6c301803f1cea2d8a01fc16b004e0742004c0031a7a05ac0198d43010e009c5f98215001234fc01f8b630082033403d80ef0097018c025407b804e2fcc01f8b6302c203340048d3f000634f410a816b007235146a380331a86021c03d8a8b00c60cac75d8d4101c63e9c62f407b807e2d8c0138bf302c203340048d3f000634f410a816b0072351c0198d43010e04f47d38d4100d2176c2e78eaf01221f52025ce5918c900fe0048013959a34fa004c0031a7a08540b580391a8a00cc6a18087004e2fcc1d48013151600fc004810b06b219a201fc0331a86021c01c8d45000634f40b5821500262a2c0138bf30bde2d8c066835918b2176a009c0630662034472c803e800700e40138143004e2fcc01c8d45002634fc1d48d470066350c00a80031a96035c2568b6301160d6433480e51965000e0138bf3002634fc0238d47030a00542598d2d0066350c10780030956022c0448cb316562d8c371835917c5000e0198d431a5a13ec69f802717e634d47578d15033207a43f1862116c619b400183570b15004e0778d47030a00542598d2d007235140198d43010e009c5f980d100260cac0788d411a963f547d3820f0786291462f401381a2009c5f9803b1a8e061400a84b31a5a31942e185cf159a2d8c0b080950396171469a801304361f646a4403d9f4e04f201cc04b1a8e00cc6a1803d1a820dac0348087004e2fcc00a846307020e1c1ab807b1a7e1bcc19280391a92151429f8d351a96035410485db0b9e1b9c085407b9a8e118c00a8381070e0d5c02580331a8600f46a082bf06d6009c5f9836716c6058437385cd0c9e0d04081803315160cb46a485450a7e0374378805d0131012e6a3802717e60054025807b151600ec06880770b86173c231838106ae0d9c065407b821e012e08680331a8600f46a0836b057e012c69f846300f618142e1802717e6011c0348087002a01dc54580390bb608040428089018e05fc7608cb2810b012c0138bf31a7e011c0198d43007a35041b582bf08c601ec2e180771516020e097809b16c501ee33380331a8600541c0835705fe0cfa025c03d1a8200cc6a1802717e60f0c1ea8bb70172317a01ec027002a0f4c23183871c2a406c0ee8a4b084500ce0258033010a10c46a34033816a2d8c671802717e6058403d8d3f008e012c0198357007a2a2c3798082810b338c0b680b516c6009c5f980cd0096005479e83c307b2038462f85eb010a173c22e80d9070102d61b180b48173387c5c240b599c6012c00a80330e463cf204bc42506a901ee067804b80f62d8c084804b002a1d2a03dcd45004e2fcc0208ce3019a058405c8d4700f632cc21a8dfd1a7e0ea45d88c5f020211740e3407b99c602e46a3802717e605846a280e502ce025c0c1807b0bce3d4405a8d3f0c0a37f4740847880f7181c03d410f802a3ec205cc109004e2fcc0208d45002a03340b6816108be3dcc0c583570172181c69f8eb9040a35041678f3d1c4e08441c0410d81a20334545810b8bde2d8a064c02717e605ec0648ce28213009c0a140f398b601da048c7f30122171468a81fd1a6a085c0798d4902123924545832d1a82380c516810a821334540fe8d350122171410b80150475040e097809a81e70054732401381de009c5f980410106084c36483570b82170c2e386531cce18240798d3500ba009c5f981030212352c0868f051a82043c15c80130dda3222086cd4b09a6123c3db8cc51a8604346a082c713aa380a086c2bf021d04262a1838508ba028c6714103a06234d2079c05d03f23b9469640e1804e2fcc1e183d918ea317a06eca8b1a2a0b6c69a40cf819e0d840198ce2819f033c164831b06023cf4013801506c228a41f9847705f606441c08a2d0e820bda067c3611e7a00540de8e268137009c5f98161019a317c0b4809b06ae39fc373409b98be014c0b4802717e6026c69f8359038a1174067409b8786317c0138fd5027a35045d68baa80a705a40138bf3019a00545c280850bd611742e781530dcd00f60138bf306c603645b185d10ba6173c04080cd1d3618240298cb3007a04bc79e8c5f07862e12029c0cd004e2fcc0b080f2807b009c5f9803d02fe)) (q (ReplayFast.packedGroup 6 0xcc00b853f00560ddc00f803304de120c1a88009002e2b8c2d180071c96385c228837d018e089c54d8ea90086055404f846300f227b447485f3056e101c025808f054e31342ad888080f318944a7804b174d00ce021802b09060ddc00f800906fa027c035843f11c201e4150854708c6177c57182b70512239c236807b09fe1acc35b86330ce222247698ecf01fa06bc4548ff3093600cc34f82fc80f711b4041888880f3007c015837700860024470848306fa027c035843f02aa01e4144802911de0adc16a829f15c6168403f86e108da1ac427f84fd0106199203cc4d30a7e007c1bb843f00d6010c0158483054205541a8800911c20df404f8451018e118c03f846d00f201ec041c1e511f6201c4838147085901fe4d589e512c2211c4868093028e2ce203cc46d09fe1acc35c86330d56190c03c807b90361994479864d174901e64778ecf1da63d7c09f81af01fa0a7c0e18ff30cfa08aa004c45109ce11bc2c084af0a5a00242a3402b86ee01e4021801b005606dc0bb4079817a116a035c06b017a116c035801b00562a94021801b00560ddc00f8079036e001a03cc7d70fd2147c3ee40778432030a035c06b046e1214039c46303060ad4289406d846e0ddc0038e0b090a118c15a8aca80d7145403580178a8e0ddc0038eaf0922007c1a88a9b035e139c23184d300da0adc1448017018a060c2289043055604ec07e80bf0b4601cc7268891127624744c18995129e13544b3407383d621bc127862f0c7218fc36b858d080224144ee89d3053a256a00bc54706ee007c273800709223abc0368a9b08c6116c257822b002e1eb2036c463030a0abc22d8269025a050a035c5150a8e139c27688e1003e01a2030c96112a22564030895c80d323bc28f88e680cb21a428f8936809f168c0c3403b9c2e380c01d404588da0a2c254403b85a6126201bc56f0aea278a017c4730931007e1bb806b084a00ec0228b3b00d207ac238802f00ca0174249806d09a6074c027805900aa00dc00e801f063e13e429c845d0a7e1edc7f787cb053601cc1fa8463056e0a24098858d0da21b543308bcf03de067c2c38247018a08042b18151071205c42c980770c8e18f405186051d0230b466080d314b901de0b8807700f2129418688130226206203cccb50672357c6738c6301a215aa03bc077094e0ce40698cf080ef028c305869900ee148c2538f39067101de1ba83731b8a3ebc19c407388ca04ec0a1844f051e0492035c471005e019402e849300420d345a8406988e200bc032805d092614fc017806d008a2cec470847100ca017424984d3009e0154010801d00760c7c7f7834d14ca00c40cf8067905a20cc414802d0611019601784710932015c02d806d008a2cec003801f092a007401d831f0a7e1edc031c80100a6195c0a840538082281a018c96511ee2094049897100620bac48d402f805e14fc01784711fde014c348834d1c961262029c7b71dca014c2388adb083a28ea029c02f0a7e1edc7f7837d08ca00ec63c80530696113c06381ed00c6075417c406388e23b9424c40538a7e1edc238869108b612640628e2a805f3f8c01787288097012c5d1832b1429012e1948335141900be022854718f20df4035847118da124c0178bcb0f2213bc0be8390808b15140228fe3005e1f2c2a187b6808b150c7f74031803a00c45928a3a807711c401d8499092614fc3db8fef033a2d547158b2512f900ee238803b092a17fc348403b88e21244022844d04ce0e6c01d4045892211c46368e2b0229010e27684148083238445f830d113d009e0138880807f0d0c46d403d83e22a1c501403b886e124c1b0870c80730c5c2cf82e4806b0a3c13e403389f20d44003803309da04842ab8a588067201c41b81e5067a198c5bb402d90660c3441240278b4e21da00ac01511bd00663658bfd033601747ab4017851e019a00ac51b0a322372009cdd917520d646f6400981760874638400399c6004c00a802717e6002469f80470066350c001836d02da021c54580d10b79004e00980331a8617bc04140139a8a009c5f980331a86000c0048d3f002e32cc7dc8012802f03940ad84271ea219ac0ff4015802a005c1e1802d151600645ef8d4080330064001402d80e6005c1e180091a7e00cc01683330de6352418f84b1096a352c7e38cf3042a083c69e82211a5900b60048073002e0f0c10080271a7e000c00a80351a82385401680c7007204e201ac02717e6011c05280770b8208040198d4306da0c0c3e8814f093a317c01d8d35006a150c29a40359a96127c28e8d49006a227201cc0331a8605ec3d080c8802f02940138bf3001234fc02380331a8600e462f80171516042401e8d410de603ca01ec201002a0f6470a831f112200b41998f931a9234f425882151a95005e01c8c5f004e2fcc00b80e5007a32ca00bc03918be00ec69a8e0b1a2a02ac05280091a7e000c0b680331a86009c5f98015007e34b4106820f033234f46a580171eee088c304808b01121174593818a807f00e462f803b1a6a08040048d3f0006009c5f9808d007e352c10a8d3d03021b146a08041008a04bc6a24041804e2fcc0b0810a807f00cc6a1800306da009c5f984c5044605ec22e8cb302b608b201dc015040e080c1048d3d1a5a352c0468f768073009c5f98b8500722a2c029810a8073) (ReplayFast.packedGroup 6 0x2b72003c59d0a72383c019801f1c1a16748298037007a382c06d81351c0e3e1c003804d182500f68298e0d006e16642ab8e4109323aa401cce57056d00de007831f016500ce70680110bf900c62958011a0a60042016c13d02864074018401f81fa00b401988b50066005c00f4033806e03fc0198802806f21bc019c0170a5603fc2d387f8806317bc399402d8b3215641dd401f8b4e22ba005c98508b603d4513800a803b00542d384ed107a0fd4440886f047a0a5420f8597116a155c24a81af04b6200a00ac8ed002a0aa200dc4d7034d00665b88230802f1d7c008401581ce004e3e482950023108437a84650c923804289801d03060492007c5f3001e10842a8400f90ba22842f98e4110e608f42b982950f9206542ce88911132134c2f884ed112e15442208e6307160e3c4478265112500261cb83fc800b13a40048a67000a0bbc00c400989d628b429282f2800f237c00a83de800b0bcc6004001800a17fc009801f001e13b400384e711c2134c0028377002e0024008861d113e0c34121892701fe1d54481809305c60002008c00f09da139c00388e10036007c1bb84d3002e0c7c0098755115200dc00880290b0e06b40ec806911ce11b425486a90cea2a4c45f4011806e00c4016862b00ca187c28f82df13320042018c9c90bd221a41288960805b11b402284a90bc22c4435482df01fe18c433a824a8037003c2768007113d005e0168847109a201c01c81e51035004e00784e7000e13b447084d3000a0ddc1cd83950026019c41240138026003c27684e7000e00141cd80170aba12641d0839506ee28ec02b805b007a15842ac8cf300a61f1c7d280050736003c273800709da23842b0855919e6004c2ae83a1072a0ddc01b80171476126402b801f1c920e8c4da805b00a61f1c031846507ea0b641c484d302f605f409c85b703b20a24185865f006237c41824017800a0e541bb83c7146e0ddc0028007001e13b40258491074200f42b0839b0ab233cc1ca84e711c2134c00b804f028a1f1c29f85451d5e019c028801b00860bf402c8b971736129c5b2401b80aa006c01980470cc60002023c2fd008e01645c18b67141a2d240b6807c80b31a1c049854e80a3014402a8ba11a16058461240558c3a0b7c12140519aae375c2538dcc809f118c21d404b872a15740184017801e12442b080050736156467983950aba139c00384ed11c2134c1bb84650f8e3abc018852900cd004e0028377001e139c1ca8077002626d40ed8ae5179d004e1bb800f09ce00141ca8077002d003e0078a1f0079003e1bb80050026007c21b8235003a2c940078b6a808718544004013872a0b2a003c01314ce00241bb8007035e007c2c48005164a392c01e8fab046a0e240f5804f009609bc2d1858d0da219d43188abf04d60eac1d682df04f60d4c490403d86ee007c1a7401386ee001c24784910012007c0028e2d05961c3404e8178801300141ca81f3000a00241bb801f001f118c0054009800a007c2724005803e0014009800f0012134c02180290079010e00f800509a6004c007800910d221ec01eca4110d2168c4e58239132900260048377001e001c0d78013000a139c269803d0086012e01481288087168c0218921123a245c4968923028e26fa021c319138e09044ab400980120fd4232403d801e004c630800506ee003c00984e7007a19e433786b507b6010c2d18a7b1071010e16f8827103e2a5c411403d807a0f6c16f8ee8807b168c14b82c0801f004c00284e709da0ddc00f88e1007a010c4238829104a20b441b800f05be290c35b867114f5010e00284ed007a004c1bb84e711c2007c02188e71166012c16f889e8097147c2368613118a290c553804b0d6e057c51e404b867a0ebc33b8a4280870ddc00284ed115100f600284ed11dd00e62b7851f008900ce019836d06ea3782019cddd06de37a200dc081010e28dc5ce40178f5a39445e7401380122612007c847106e0cf44144005802e001420e83770aae124c4e0803b001d00161bb8017083a001424a84930076392c17c400588ea005c002800f883a0ddc0db8b6a800b005c2af8475003a010c24d805908de115c00d805502ae012c1438475003e00f42378457002e105c0d9837700de119c210800f0012014415a854300261fcc5038b2f0b5e001408340138a52004c400826f0b260d1401c884880271bdc019821f04de004a028c06f08ea00f423784570366151c15b85150262014429480be80a3119c083404b801e0abc158813906fa3ddc2a34043802e1084237837700ba001c02b8473083a2dcc00e84170366055c0ba403b9682125200bc00908c9003e0048377001e005c24a849b0abe155c02889851f3100ce4238833101620dc41486bb102d003e007801786fa3aa2007c4ed0012098c2ab84e7007615741f4846706ee001c470801f00d20692004c01709da003c273806b003e0ddc004825e8057151415b4017802e00242a3807308b5005e004845b003e0efc5168a6705b206bc1bb800f00d610fc23185431c6a0acc150806105123b3c31a88a911ce178c7b6400f86ee001c004802b003e005c585845b018a06140c184631d52003c1df806d0a8d003e1bb80071c96007c137846f04e61ec44ea8543001e168c45084011181005e27380090056007c2a28017077e116a004c02b0906))) (q (q (ReplayFast.packedGroup 6 0x3a005c0010f92008a001c0030602002a001c001000615fc00bc38701be00e2001c001002e0e741bf80070b2e13c41b483870176037c67082b7005e0ab4014801b0096025c00184990aba04147dc803307aa1162001c2b7001204b45928e51003e05440018b2d0031006e23880450269006600c80118022201200cca7d02b200c425385bf1081005e347800a801f349c692800f14fd005600080130a7500462d2880880172a341bf4009806e000601280110c2e002c00a8477016e009400880530c2e005c000858303ce158c1e783e1009e022c0d040018022185c01380150c1e00045a78c43004200240f0833b011a006401a806300ce01e402e8077121e024414c801b06b9006600080510c6a18bc350863f091600ec035806e8017005c20e89850112002a008c6170c1e000400c838f004e005401280170022310c1e780210676160c01580350c5e1a2c4fb842f00ca051c036402b871e019c03c890f00ee111c14040118c2e183c0008019071e009c2fd8021162e0004028846b004a005c0158029002201a47a68034805700040288377149e00ec03140198c2e009400b80610032009400b807f004a005c635800100a206c4013811f0c6e180402c816306ee01f200cc025002e015200ac015012600aa00ac02b004a005c27a801900be00540d98aaf092d006627a802b004a005c725832100320056042804309ea009400b8015008200b46f5401980320092015c1df010a00840288469090e1a9431c802b004e185a012c6170c1e0ddc307800103720084013808105ee2fac62a808316b1008e023837e803f01ec6074017804a01c4028801f002e393c02d80090bf62c5c11e80fb0c2d007e011802500e2014400b804d04d20b64727802700a2008424586a30d4a19c431c80730e4a0d7c00f8a3f00ad01ce49e8a3f14ad0136484807500e620ec01d844a804700940388051002e0b0c01182d901fa01341bb8909125e01cc5898069147101ce49781b1121101c604a804d804a183a01ac069049900962088006802f0b0c2098017006a312c189802505ea0bbc026834f010e02f4779404d802e16141c980a11c3206da025c27f035607d200bc293002e00d44f5401780460b0c10582d9002e0ddc039892f1212014401481b10b4e012c03680af1556134c0ef83cd0bf500be725802e806300c441f402b804201447278b17009a093411e802a802b005428d8070809b06c43cc804c80f728940078c10804f023c009802700f5023e07e8c0d1619013e027808f01ee301a021c0430029025600280938002185a048ca57000200ec028400f864e003a019c4390065023e21e8032811b0d24019408b869600ca044c44f006500ae014802a810f0a941534069847e08f4034406b927a0a64035405180a22362025c0510095007e028801e804f0144013401180a20042020c0510081021602888e081070144331408180a2097203fc05112b101f6028899e80f70144400407980a2245203bc051122101ce02888d080e30144477406f80a226c2036c05112c501ae028895080d3014449c406780a224da032c0511099018e02888a880c30144481405d80a223c202dc05110fd0166028883280af014440b405580a20c52017c2ed005d014e1ca803280a316ac1418a3309460004060404f886e00ca026c1b1049d012e49b823f12c5011e54483368013134c00440459c561432021c4d9001d00ee170800e806700ec4628007084200cc461403b8b46231a018c0b1108900860228c34803b2d3401881f716f900162768291149a001400082951506001c021859700420fd42ab85650076124c16c82f906c22b3c2fe801d0a7a011c088846d071a1552010c0211c962db42928b6a803b000429c8865003a2182023c001115e14e400e88ac808b168c01f404389da165c2ac85570242124c01d8e4b164a06dc77282f900e2331411a4037883e001a019c5a7118d00c65a680a703f6347a015c27110fd009e204886c803f247c405809311e1006e3388640802f0b1c53440118ae208cc4f1400d84ea22e2003c295000e00c44374007800e00542ce84ed002204642cc855900221674019801f0aae414c720801709a6009c11e800d10a229cc126400d847a003c2d384691182234c00d82d71156003446340178b32156400b859d09da3834829800f00560ee408e402b8b3200cc0088559002e003c82985a71172233418383b9115d005e01b90531c82167400b85b3005500f620d85a7007d00de0038014802f3ecc00b4007800e00dc7d98e41002d00de29c90531c8216cc50883ef056d005e15b8e571f61001e0038e410b4a005c2f2402d99c20e0a003c5ad000e169429c85f10b3215641dc88d30066007c2ce84d320a6230445a8465061a0fe41c5843f015219ca003ce410b3200cc29c8007006e17c42ac90530a360ee420188c1116a200c1fc802c806f14e42f88033003e38342ce90531c8200f401b851b0a2e0c7c2f88037008a011c0218253094e186c5de80e9182e0a8c61140479bea13c43db88e8808b17c40228043009e01340258047191d013e18688c0809b17c40238a4680970cc41958c87008f09540d4861a808b095c2538c8f148e0cc4643404388861284198832b1aa500f67068ce1002e0e1a01bc31f006e37946ea832715cd00de01b8dd106562b5201bc3230662) (ReplayFast.packedGroup 2 0xe0008013002e00041bf800312d20d841b3839d005215fc1488049056e002c340848d015a04dc2b181c1001e03e40a8400b856e002408b8b3d02a238c4005400f8012002c248848d003a052459580108017002408b8b3d190606fc595801d0021000e79f80490002000c34082b70372002c1b28029007a)) (q (ReplayFast.packedGroup 1 0x43e48001000600140098001002a001c1fa8009001a002c2d388af110a106c2a087f880170054401888b047e000400a800707ea002401f825b1169) (ReplayFast.packedGroup 0 0x1052a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27216 : (runProg 6 (evenMask 217) (s27216,get4 s27216 0) p27216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h96 h100 h103 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s27216 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4919 u20 20) u78 78) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,Z6717,Z1129,Z1129⟩,⟨Z2250,Z7110,Z2250,Z2250⟩,Z3456⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1390,Z6799,Z1390,Z1390⟩,⟨Z2560,Z7258,Z2560,Z2560⟩,Z3718⟩,⟨⟨(R Z462 u12 12),(R (R Z5276 u86 86) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1764 u100 100),Z6895,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7464 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4096 u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z5680 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6984,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z3058 121),Z7671,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4995 u78 78) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),Z6735,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2287 76),Z7152,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3525⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1566,Z6827,Z1566,Z1566⟩,⟨Z2620,(R Z7298 u80 80),Z2620,Z2620⟩,Z3780⟩,⟨⟨Z535,(R (R Z5372 u90 90) u127 127),Z535,Z535⟩,⟨(R Z1817 u103 103),Z6915,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2839,Z7518,Z2839,Z2839⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z5736,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2126 121),Z7019,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3237 u61 61),Z7738,(R Z3237 u61 61),(R Z3237 u61 61)⟩,Z4560⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5048 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),Z6753,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,Z7185,Z2402,Z2402⟩,Z3595⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1674 1),Z6847,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,Z7352,Z2657,Z2657⟩,Z3825⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5471,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1894,(R Z6935 u80 80),Z1894,Z1894⟩,⟨Z2911,Z7590,Z2911,Z2911⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5773 u127 127),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7056,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3351,Z7773,Z3351,Z3351⟩,Z4640⟩⟩,⟨⟨⟨Z88,(R (R (R Z5079 u20 20) u84 84) u90 90),Z88,Z88⟩,⟨Z1369,(R Z6780 u80 80),Z1369,Z1369⟩,⟨(R u64 Z2473 64),Z7219,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3656⟩,⟨⟨Z387,(R (R Z5185 u20 20) u84 84),Z387,Z387⟩,⟨Z1724,Z6872,Z1724,Z1724⟩,⟨Z2680,(R Z7412 u80 80),Z2680,Z2680⟩,Z3882⟩,⟨⟨Z663,(R Z5582 u93 93),Z663,Z663⟩,⟨(R u104 Z1951 104),Z6960,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2963 121),Z7616,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4284 u90 90)⟩,⟨⟨Z1023,(R Z5815 u127 127),Z1023,Z1023⟩,⟨Z2232,(R Z7079 u80 80),Z2232,Z2232⟩,⟨Z3388,Z7822,Z3388,Z3388⟩,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4936 u78 78) u86 86) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1139 7),Z6721,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,Z7122,Z2259,Z2259⟩,Z3472⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1394,Z6807,Z1394,Z1394⟩,⟨(R (R Z2585 u54 54) u58 58),Z7268,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3729⟩,⟨⟨Z493,(R Z5296 u86 86),Z493,Z493⟩,⟨Z1770,Z6900,Z1770,Z1770⟩,⟨Z2764,(R Z7470 u80 80),Z2764,Z2764⟩,(R (R (R Z4122 u20 20) u84 84) u86 86)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5691 u100 100),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z2083,Z6990,Z2083,Z2083⟩,⟨Z3071,Z7695,Z3071,Z3071⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5010 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),Z6740,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7157,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u7 Z308 7),(R (R Z5146 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u96 Z1584 96),Z6832,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2634,Z7308,Z2634,Z2634⟩,Z3786⟩,⟨⟨(R u76 Z575 76),(R (R Z5389 u90 90) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1826,Z6920,Z1826,Z1826⟩,⟨Z2852,Z7544,Z2852,Z2852⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5746 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2151,Z7036,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7745,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,(R Z4588 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5053 u78 78) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6758,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2423,(R Z7193 u80 80),Z2423,Z2423⟩,Z3610⟩,⟨⟨Z334,(R (R Z5172 u20 20) u84 84),Z334,Z334⟩,⟨(R u65 Z1692 65),Z6852,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,Z7358,Z2661,Z2661⟩,Z3837⟩,⟨⟨Z615,(R Z5508 u127 127),Z615,Z615⟩,⟨Z1905,(R Z6939 u80 80),Z1905,Z1905⟩,⟨(R u57 Z2939 57),Z7595,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4216 u86 86)⟩,⟨⟨(R Z938 u20 20),Z5784,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2198,Z7061,Z2198,Z2198⟩,⟨Z3357,Z7792,Z3357,Z3357⟩,Z4650⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1375,(R Z6784 u80 80),Z1375,Z1375⟩,⟨(R u57 Z2509 57),Z7230,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1735,Z6883,Z1735,Z1735⟩,⟨Z2694,(R Z7419 u80 80),Z2694,Z2694⟩,Z3931⟩,⟨⟨(R u7 Z710 7),(R Z5663 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6965,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7629,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4328⟩,⟨⟨Z1046,Z5850,Z1046,Z1046⟩,⟨Z2236,Z7084,Z2236,Z2236⟩,⟨Z3422,Z7831,Z3422,Z3422⟩,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4955 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z6727,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2271,Z7130,Z2271,Z2271⟩,Z3500⟩,⟨⟨Z247,(R (R (R Z5129 u20 20) u84 84) u100 100),Z247,Z247⟩,⟨(R u96 Z1427 96),Z6811,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2602,Z7275,Z2602,Z2602⟩,Z3741⟩,⟨⟨(R Z518 u12 12),(R Z5325 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1788,Z6904,Z1788,Z1788⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7484 u80 80),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5701 u100 100) u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u57 Z2097 57),Z7000,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3107,Z7708,Z3107,Z3107⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5022 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1205 u20 20),Z6745,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2332,Z7167,Z2332,Z2332⟩,Z3564⟩,⟨⟨(R u7 Z316 7),(R (R Z5151 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6838,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2645,Z7320,Z2645,Z2645⟩,Z3803⟩,⟨⟨(R u76 Z582 76),(R (R Z5402 u90 90) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1833,Z6924,Z1833,Z1833⟩,⟨(R Z2874 u103 103),Z7572,(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z882,(R Z5752 u127 127),Z882,Z882⟩,⟨(R (R Z2162 u46 46) u58 58),Z7041,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3318,Z7751,Z3318,Z3318⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,Z6763,Z1341,Z1341⟩,⟨Z2434,(R Z7199 u80 80),Z2434,Z2434⟩,Z3633⟩,⟨⟨(R u7 Z339 7),(R (R Z5176 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1700 65),Z6859,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z7380,Z2665,Z2665⟩,Z3859⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5540 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1921 u103 103),(R Z6944 u80 80),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u57 Z2946 57),Z7604,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4230 u86 86)⟩,⟨⟨Z956,(R Z5788 u127 127),Z956,Z956⟩,⟨Z2217,(R Z7069 u80 80),Z2217,Z2217⟩,⟨Z3375,Z7802,Z3375,Z3375⟩,(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1379,(R Z6789 u80 80),Z1379,Z1379⟩,⟨(R u121 Z2538 121),Z7241,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3677⟩,⟨⟨(R u65 Z424 65),(R (R Z5206 u86 86) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1755,Z6887,Z1755,Z1755⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7437 u80 80),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5670 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1995 7),Z6972,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z7641,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4344⟩,⟨⟨(R Z1072 u86 86),Z5866,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2240,Z7096,Z2240,Z2240⟩,Z3428,(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4970 u78 78) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1161 71),Z6731,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2278 76),Z7146,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3506⟩,⟨⟨Z270,(R (R (R Z5133 u20 20) u84 84) u100 100),Z270,Z270⟩,⟨(R (R Z1469 u30 30) u61 61),Z6816,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7293 u80 80),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3756⟩,⟨⟨(R u76 Z525 76),(R (R Z5356 u90 90) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1805,Z6910,Z1805,Z1805⟩,⟨Z2827,Z7502,Z2827,Z2827⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨(R u1 Z817 1),(R (R Z5707 u100 100) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2119 121),Z7014,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7719,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5035 u78 78) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1228 96),(R Z6749 u80 80),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7173 u80 80),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z320 71),(R (R Z5158 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1659,Z6842,Z1659,Z1659⟩,⟨Z2651,Z7332,Z2651,Z2651⟩,Z3809⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5429 u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1843 u40 40),Z6931,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2878,Z7581,Z2878,Z2878⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5760 u127 127),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7047,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3322,Z7764,Z3322,Z3322⟩,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5071 u20 20) u84 84) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,Z6772,Z1355,Z1355⟩,⟨(R (R Z2452 u103 103) u127 127),Z7207,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3647⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5181 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1712,Z6865,Z1712,Z1712⟩,⟨Z2672,(R Z7399 u80 80),Z2672,Z2672⟩,Z3866⟩,⟨⟨(R Z651 u93 93),(R Z5557 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1931,Z6951,Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z7610,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4240 u86 86)⟩,⟨⟨(R Z966 u84 84),(R Z5810 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2224,(R Z7074 u80 80),Z2224,Z2224⟩,⟨Z3382,Z7817,Z3382,Z3382⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5096 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1386,Z6793,Z1386,Z1386⟩,⟨(R u121 Z2547 121),Z7250,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5257 u86 86) u100 100) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1760 u100 100),Z6891,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2719,(R Z7450 u80 80),Z2719,Z2719⟩,(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z5676 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z2071 104),Z6978,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3034 57),Z7651,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4366 u127 127)⟩,⟨⟨Z1079,Z6713,Z1079,Z1079⟩,⟨Z2244,Z7101,Z2244,Z2244⟩,Z3445,(R (R (R Z4914 u20 20) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),Z6718,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,Z7116,Z2253,Z2253⟩,Z3469⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1391,Z6800,Z1391,Z1391⟩,⟨Z2576,Z7262,Z2576,Z2576⟩,Z3721⟩,⟨⟨(R u76 Z470 76),(R Z5283 u86 86),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1765,Z6897,Z1765,Z1765⟩,⟨Z2757,(R Z7466 u80 80),Z2757,Z2757⟩,(R Z4108 u78 78)⟩,⟨⟨(R u71 Z749 71),(R (R Z5686 u100 100) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6985,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z3059 121),Z7683,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4997 u78 78) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1171 71),Z6737,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2289 u100 100),Z7154,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3534⟩,⟨⟨(R u7 Z304 7),(R (R Z5138 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1574 u32 32),Z6829,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2623,(R Z7299 u80 80),Z2623,Z2623⟩,Z3782⟩,⟨⟨Z538,(R (R Z5381 u90 90) u127 127),Z538,Z538⟩,⟨Z1820,Z6916,Z1820,Z1820⟩,⟨Z2848,Z7520,Z2848,Z2848⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5737 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2128 121),Z7020,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7740,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4564⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5050 u78 78) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),Z6754,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,(R Z7188 u80 80),Z2404,Z2404⟩,Z3596⟩,⟨⟨(R u71 Z328 71),(R (R Z5165 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1675 1),Z6848,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2658,Z7353,Z2658,Z2658⟩,Z3830⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5479,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1895,(R Z6936 u80 80),Z1895,Z1895⟩,⟨(R u104 Z2914 104),Z7591,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4196 u86 86)⟩,⟨⟨Z917,Z5777,Z917,Z917⟩,⟨Z2189,Z7058,Z2189,Z2189⟩,⟨Z3352,Z7778,Z3352,Z3352⟩,Z4642⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1370,(R Z6781 u80 80),Z1370,Z1370⟩,⟨(R u104 Z2485 104),Z7220,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3658⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1726,Z6873,Z1726,Z1726⟩,⟨Z2683,(R Z7413 u80 80),Z2683,Z2683⟩,(R Z3898 u78 78)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5586 u93 93) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u104 Z1954 104),Z6961,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7621,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4304 u90 90)⟩,⟨⟨Z1025,(R Z5816 u127 127),Z1025,Z1025⟩,⟨Z2233,(R Z7080 u80 80),Z2233,Z2233⟩,⟨Z3390,Z7828,Z3390,Z3390⟩,(R Z4726 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4950 u78 78) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),Z6723,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2264 u12 12),Z7126,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3473⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1398,Z6808,Z1398,Z1398⟩,⟨(R (R Z2586 u54 54) u58 58),Z7270,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R Z514 u12 12),(R (R Z5297 u86 86) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1771,Z6901,Z1771,Z1771⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7471 u80 80),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R (R Z4124 u20 20) u84 84) u86 86)⟩,⟨⟨(R Z780 u12 12),(R (R Z5692 u100 100) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u57 Z2086 57),Z6994,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3088 64),Z7696,(R u64 Z3088 64),(R u64 Z3088 64)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5011 u78 78) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,Z6741,Z1177,Z1177⟩,⟨(R (R Z2318 u46 46) u61 61),Z7160,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3548⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u96 Z1585 96),Z6833,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2635,Z7309,Z2635,Z2635⟩,Z3787⟩,⟨⟨(R u76 Z576 76),(R Z5395 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1827,Z6921,Z1827,Z1827⟩,⟨Z2855,Z7563,Z2855,Z2855⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5748,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7038 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7746,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5055 u78 78) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6760,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2426,(R Z7194 u80 80),Z2426,Z2426⟩,Z3611⟩,⟨⟨(R u7 Z335 7),(R (R Z5173 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1694 65),Z6853,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2662,Z7359,Z2662,Z2662⟩,Z3840⟩,⟨⟨Z620,(R (R Z5525 u93 93) u100 100),Z620,Z620⟩,⟨Z1914,(R Z6940 u80 80),Z1914,Z1914⟩,⟨(R u57 Z2940 57),Z7596,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4218 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z5785 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2207,Z7064,Z2207,Z2207⟩,⟨Z3359,Z7799,Z3359,Z3359⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5085 u20 20) u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1376,(R Z6785 u80 80),Z1376,Z1376⟩,⟨(R u57 Z2512 57),Z7232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩,⟨⟨(R u65 Z418 65),(R (R Z5190 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1743,Z6884,Z1743,Z1743⟩,⟨Z2697,(R Z7421 u80 80),Z2697,Z2697⟩,Z3939⟩,⟨⟨(R u7 Z713 7),(R Z5665 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1990 7),Z6968,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z7630,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4336⟩,⟨⟨Z1049,(R Z5851 u127 127),Z1049,Z1049⟩,⟨Z2237,Z7087,Z2237,Z2237⟩,⟨Z3424,Z7832,Z3424,Z3424⟩,(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4957 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),Z6728,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2272 76),Z7136,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3501⟩,⟨⟨Z267,(R (R (R Z5130 u20 20) u84 84) u100 100),Z267,Z267⟩,⟨(R u76 Z1430 76),Z6812,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7276,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3750⟩,⟨⟨Z519,(R (R Z5326 u90 90) u127 127),Z519,Z519⟩,⟨Z1789,Z6905,Z1789,Z1789⟩,⟨(R Z2771 u125 125),(R Z7485 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5703 u100 100),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u121 Z2112 121),Z7001,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3117,Z7709,Z3117,Z3117⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5027 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1206 u32 32),Z6746,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2334,Z7168,Z2334,Z2334⟩,Z3566⟩,⟨⟨(R u7 Z317 7),(R (R Z5155 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1637 96),Z6839,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2646,Z7322,Z2646,Z2646⟩,Z3805⟩,⟨⟨(R u76 Z587 76),(R Z5413 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1834,Z6925,Z1834,Z1834⟩,⟨(R (R Z2875 u103 103) u127 127),Z7577,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,(R (R Z4174 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),Z5754,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2164,Z7042,Z2164,Z2164⟩,⟨Z3319,Z7752,Z3319,Z3319⟩,Z4608⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1346,(R Z6764 u80 80),Z1346,Z1346⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z7200 u80 80),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3642⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1701 65),Z6861,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,Z7392,Z2666,Z2666⟩,Z3861⟩,⟨⟨(R Z647 u78 78),(R (R Z5541 u93 93) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1922,Z6947,Z1922,Z1922⟩,⟨(R u57 Z2947 57),Z7605,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4234 u86 86)⟩,⟨⟨Z958,(R Z5795 u127 127),Z958,Z958⟩,⟨Z2220,(R Z7070 u80 80),Z2220,Z2220⟩,⟨Z3376,Z7806,Z3376,Z3376⟩,Z4688⟩⟩,⟨⟨⟨Z141,(R (R (R Z5090 u20 20) u84 84) u100 100),Z141,Z141⟩,⟨Z1381,(R Z6790 u80 80),Z1381,Z1381⟩,⟨(R u121 Z2541 121),Z7244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩,⟨⟨(R u65 Z427 65),(R (R Z5233 u86 86) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1757,Z6888,Z1757,Z1757⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7440 u80 80),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R u7 Z720 7),(R (R Z5671 u100 100) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1996 7),Z6973,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z7643,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4356⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z5868 u127 127),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2241,Z7097,Z2241,Z2241⟩,Z3430,(R (R (R (R Z4909 u20 20) u78 78) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4977 u78 78) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),Z6732,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,Z7149,Z2280,Z2280⟩,Z3517⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z5134 u20 20) u84 84) u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6817,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7294 u80 80),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3763⟩,⟨⟨(R u76 Z526 76),(R (R Z5361 u90 90) u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6911,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2830,Z7508,Z2830,Z2830⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R u1 Z823 1),Z5715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2121 121),Z7015,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3121 u122 122),Z7728,(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4530⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5040 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1231 u84 84) u86 86),Z6750,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7176,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u71 Z321 71),(R (R Z5160 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1663 1),Z6844,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z7333,Z2652,Z2652⟩,Z3818⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5453 u100 100) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1871,(R Z6932 u80 80),Z1871,Z1871⟩,⟨Z2885,Z7584,Z2885,Z2885⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5770,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7051,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3323,Z7768,Z3323,Z3323⟩,Z4622⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5072 u20 20) u84 84) u86 86) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,Z6777,Z1358,Z1358⟩,⟨(R (R Z2453 u103 103) u127 127),Z7211,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3649⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1713,Z6867,Z1713,Z1713⟩,⟨Z2674,(R Z7400 u80 80),Z2674,Z2674⟩,Z3868⟩,⟨⟨Z653,(R (R Z5558 u93 93) u127 127),Z653,Z653⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6955,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z7611,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4248 u86 86)⟩,⟨⟨(R Z967 u84 84),Z5812,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2226,(R Z7075 u80 80),Z2226,Z2226⟩,⟨Z3384,Z7819,Z3384,Z3384⟩,Z4712⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5098 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1387,Z6794,Z1387,Z1387⟩,⟨(R u121 Z2548 121),Z7251,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨Z436,(R Z5266 u86 86),Z436,Z436⟩,⟨(R Z1761 u100 100),Z6892,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2735,(R Z7454 u80 80),Z2735,Z2735⟩,(R Z4080 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5677 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z2072 104),Z6980,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3046 121),Z7654,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4368 u127 127)⟩,⟨⟨Z1082,Z6714,Z1082,Z1082⟩,⟨Z2245,Z7105,Z2245,Z2245⟩,Z3446,(R (R (R Z4915 u20 20) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4934 u78 78) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),Z6719,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,Z7120,Z2254,Z2254⟩,Z3470⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1392,Z6805,Z1392,Z1392⟩,⟨(R (R Z2581 u54 54) u58 58),Z7264,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u76 Z481 76),(R (R Z5284 u86 86) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1767,Z6898,Z1767,Z1767⟩,⟨Z2758,(R Z7467 u80 80),Z2758,Z2758⟩,(R Z4116 u78 78)⟩,⟨⟨(R u71 Z751 71),(R Z5689 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6988,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z3060 121),Z7689,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5000 u78 78) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1172 71),Z6738,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z7155,Z2295,Z2295⟩,Z3545⟩,⟨⟨(R u7 Z305 7),(R (R Z5142 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1577 u32 32),Z6830,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2625,(R Z7300 u80 80),Z2625,Z2625⟩,Z3783⟩,⟨⟨Z545,(R Z5383 u90 90),Z545,Z545⟩,⟨Z1821,Z6918,Z1821,Z1821⟩,⟨Z2850,Z7523,Z2850,Z2850⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z5741,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2131,Z7026,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7741,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5051 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1277 121),Z6756,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,(R Z7189 u80 80),Z2407,Z2407⟩,Z3606⟩,⟨⟨(R u71 Z330 71),(R (R Z5170 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1678 1),Z6849,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2659,Z7355,Z2659,Z2659⟩,Z3833⟩,⟨⟨Z599,(R Z5493 u127 127),Z599,Z599⟩,⟨Z1897,(R Z6937 u80 80),Z1897,Z1897⟩,⟨(R u104 Z2923 104),Z7593,(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R (R Z4208 u86 86) u100 100)⟩,⟨⟨Z928,Z5781,Z928,Z928⟩,⟨Z2194,Z7059,Z2194,Z2194⟩,⟨Z3353,Z7779,Z3353,Z3353⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1372,(R Z6782 u80 80),Z1372,Z1372⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7223,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3661⟩,⟨⟨(R u1 Z392 1),(R (R Z5187 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1729,Z6879,Z1729,Z1729⟩,⟨(R Z2689 u20 20),(R Z7415 u80 80),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨Z705,(R Z5661 u100 100),Z705,Z705⟩,⟨Z1957,Z6963,Z1957,Z1957⟩,⟨Z3018,Z7622,Z3018,Z3018⟩,(R Z4308 u90 90)⟩,⟨⟨Z1032,Z5833,Z1032,Z1032⟩,⟨Z2234,(R Z7081 u80 80),Z2234,Z2234⟩,⟨Z3413,Z7829,Z3413,Z3413⟩,(R Z4728 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),Z6724,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2267 u12 12),Z7127,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3489⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z6809,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2589,Z7271,Z2589,Z2589⟩,Z3738⟩,⟨⟨(R Z515 u12 12),(R Z5308 u86 86),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1773,(R Z6902 u80 80),Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7472 u80 80),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5696 u100 100),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u57 Z2089 57),Z6998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3095 u58 58),Z7698,(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5019 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z6742,Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u61 61),Z7161,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u7 Z314 7),(R (R Z5148 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6835,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2642,Z7310,Z2642,Z2642⟩,Z3799⟩,⟨⟨(R u76 Z580 76),(R (R Z5396 u90 90) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1828,Z6922,Z1828,Z1828⟩,⟨Z2858,Z7568,Z2858,Z2858⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5749 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7039,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7747,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5056 u78 78) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6761,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2428,(R Z7195 u80 80),Z2428,Z2428⟩,Z3613⟩,⟨⟨(R u7 Z336 7),(R (R Z5174 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1695 65),Z6856,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2663,Z7360,Z2663,Z2663⟩,Z3854⟩,⟨⟨Z621,(R (R Z5530 u93 93) u100 100),Z621,Z621⟩,⟨(R Z1919 u103 103),(R Z6942 u80 80),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2941 57),Z7602,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4224 u86 86)⟩,⟨⟨(R Z942 u20 20),Z5786,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2210,Z7065,Z2210,Z2210⟩,⟨Z3372,Z7800,Z3372,Z3372⟩,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1377,(R Z6786 u80 80),Z1377,Z1377⟩,⟨(R u57 Z2518 57),Z7235,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1744,Z6885,Z1744,Z1744⟩,⟨Z2703,(R Z7427 u80 80),Z2703,Z2703⟩,Z3947⟩,⟨⟨(R u7 Z714 7),(R Z5668 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1992 7),Z6969,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7633,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4340⟩,⟨⟨Z1062,(R Z5852 u127 127),Z1062,Z1062⟩,⟨Z2238,Z7092,Z2238,Z2238⟩,⟨Z3425,Z7842,Z3425,Z3425⟩,(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4961 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),Z6729,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2274,Z7138,Z2274,Z2274⟩,Z3503⟩,⟨⟨Z268,(R (R (R Z5131 u20 20) u84 84) u100 100),Z268,Z268⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6814,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7277,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3752⟩,⟨⟨(R u76 Z522 76),(R (R Z5338 u90 90) u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1790,Z6906,Z1790,Z1790⟩,⟨Z2825,Z7491,Z2825,Z2825⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩,⟨⟨Z811,(R (R Z5704 u100 100) u127 127),Z811,Z811⟩,⟨(R u121 Z2115 121),Z7006,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7714,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩,(R (R Z4512 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5028 u78 78) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6747,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2336,Z7170,Z2336,Z2336⟩,Z3568⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z6840,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2647,Z7325,Z2647,Z2647⟩,Z3806⟩,⟨⟨(R u76 Z588 76),(R (R Z5416 u90 90) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1838,Z6928,Z1838,Z1838⟩,⟨(R (R Z2876 u103 103) u127 127),Z7578,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),Z5757,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2171,Z7045,Z2171,Z2171⟩,⟨Z3320,Z7753,Z3320,Z3320⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5069 u20 20) u84 84) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1347,Z6768,Z1347,Z1347⟩,⟨(R Z2449 u103 103),Z7202,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3644⟩,⟨⟨(R u7 Z342 7),(R (R Z5178 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1703 65),Z6862,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z7393,Z2668,Z2668⟩,Z3862⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5549 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1923 u103 103),Z6948,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7608,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4236 u86 86)⟩,⟨⟨Z961,Z5800,Z961,Z961⟩,⟨Z2222,(R Z7072 u80 80),Z2222,Z2222⟩,⟨Z3378,Z7814,Z3378,Z3378⟩,Z4702⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5091 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1384,(R Z6791 u80 80),Z1384,Z1384⟩,⟨(R u121 Z2542 121),Z7245,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5234 u86 86) u93 93) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1758,Z6889,Z1758,Z1758⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7442 u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5672 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1997 7),Z6975,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z7645,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4362⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z5869,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2242,Z7099,Z2242,Z2242⟩,Z3441,(R (R (R Z4910 u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),(R Z6733 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2281 76),Z7150,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3519⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5135 u20 20) u84 84) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6818,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,(R Z7295 u80 80),Z2613,Z2613⟩,Z3775⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6913,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2832,Z7510,Z2832,Z2832⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5716 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2123 121),Z7016,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3123 u122 122) u128 128),Z7729,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5041 u78 78) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1239 57),Z6751,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7178,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3585⟩,⟨⟨(R u71 Z324 71),(R (R Z5162 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1666 1),Z6845,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z7334,Z2655,Z2655⟩,Z3823⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5462,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1879,(R Z6933 u80 80),Z1879,Z1879⟩,⟨(R u64 Z2896 64),Z7588,(R u64 Z2896 64),(R u64 Z2896 64)⟩,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5771,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2186 u122 122),Z7052,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3324,Z7769,Z3324,Z3324⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1361,Z6778,Z1361,Z1361⟩,⟨Z2454,Z7213,Z2454,Z2454⟩,Z3651⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5183 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1714,Z6868,Z1714,Z1714⟩,⟨Z2677,(R Z7402 u80 80),Z2677,Z2677⟩,Z3875⟩,⟨⟨Z654,(R Z5564 u93 93),Z654,Z654⟩,⟨(R (R Z1949 u46 46) u54 54),Z6957,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7614,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4252 u86 86) u127 127)⟩,⟨⟨(R Z968 u84 84),(R Z5813 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2228,(R Z7076 u80 80),Z2228,Z2228⟩,⟨Z3385,Z7820,Z3385,Z3385⟩,Z4716⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5099 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1388,Z6795,Z1388,Z1388⟩,⟨(R u121 Z2550 121),Z7253,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3715⟩,⟨⟨Z440,(R (R Z5267 u86 86) u127 127),Z440,Z440⟩,⟨(R Z1762 u100 100),Z6893,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7459 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4084 u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z5678 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z2076 104),Z6982,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3047 121),Z7659,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z1088,Z6715,Z1088,Z1088⟩,⟨Z2247,Z7106,Z2247,Z2247⟩,Z3447,(R (R (R Z4917 u20 20) u78 78) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4935 u78 78) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),Z6720,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,Z7121,Z2256,Z2256⟩,Z3471⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1393,Z6806,Z1393,Z1393⟩,⟨(R (R Z2582 u54 54) u58 58),Z7265,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3725⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5290 u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1768,Z6899,Z1768,Z1768⟩,⟨Z2761,(R Z7468 u80 80),Z2761,Z2761⟩,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R Z754 u80 80),(R Z5690 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6989,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R Z3069 u127 127),Z7690,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5001 u78 78) u100 100) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1174 71),Z6739,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z7156,Z2310,Z2310⟩,Z3546⟩,⟨⟨(R u7 Z306 7),(R (R Z5145 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1578 u32 32),Z6831,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2632,(R Z7303 u80 80),Z2632,Z2632⟩,Z3784⟩,⟨⟨(R u76 Z574 76),(R Z5388 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1822,Z6919,Z1822,Z1822⟩,⟨Z2851,Z7524,Z2851,Z2851⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z5745,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2136,Z7032,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7744,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5052 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6757,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2413,(R Z7191 u80 80),Z2413,Z2413⟩,Z3609⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R (R Z5171 u20 20) u84 84) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u65 Z1689 65),Z6850,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,Z7356,Z2660,Z2660⟩,Z3835⟩,⟨⟨Z609,(R Z5507 u127 127),Z609,Z609⟩,⟨Z1903,(R Z6938 u80 80),Z1903,Z1903⟩,⟨(R (R Z2926 u118 118) u128 128),Z7594,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R Z4214 u86 86)⟩,⟨⟨Z935,(R Z5782 u127 127),Z935,Z935⟩,⟨Z2196,Z7060,Z2196,Z2196⟩,⟨Z3355,Z7780,Z3355,Z3355⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1373,(R Z6783 u80 80),Z1373,Z1373⟩,⟨Z2507,Z7229,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u1 Z398 1),(R (R Z5188 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1734,Z6880,Z1734,Z1734⟩,⟨Z2693,(R Z7416 u80 80),Z2693,Z2693⟩,(R Z3907 u86 86)⟩,⟨⟨(R u7 Z707 7),(R (R Z5662 u100 100) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z1963 104),Z6964,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3019 57),Z7628,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4312 u90 90) u127 127)⟩,⟨⟨Z1044,Z5848,Z1044,Z1044⟩,⟨Z2235,Z7083,Z2235,Z2235⟩,⟨Z3415,Z7830,Z3415,Z3415⟩,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4954 u78 78) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),Z6725,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2269,Z7129,Z2269,Z2269⟩,Z3498⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6810,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2596,Z7274,Z2596,Z2596⟩,Z3739⟩,⟨⟨(R Z517 u12 12),(R (R Z5312 u86 86) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1787,Z6903,Z1787,Z1787⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7473 u80 80),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R Z782 u32 32),(R Z5698 u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u57 Z2095 57),Z6999,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3105,Z7705,Z3105,Z3105⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5020 u78 78) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6744,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7162,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R u7 Z315 7),(R (R Z5150 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6837,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2643,Z7318,Z2643,Z2643⟩,Z3800⟩,⟨⟨(R u76 Z581 76),(R Z5401 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1832,Z6923,Z1832,Z1832⟩,⟨Z2864,Z7569,Z2864,Z2864⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z864,(R Z5751 u127 127),Z864,Z864⟩,⟨(R (R Z2161 u46 46) u58 58),Z7040,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,Z7750,Z3317,Z3317⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5061 u20 20) u84 84) u86 86) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6762,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2431,(R Z7198 u80 80),Z2431,Z2431⟩,Z3620⟩,⟨⟨(R u7 Z337 7),(R (R Z5175 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1698 65),Z6857,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2664,Z7361,Z2664,Z2664⟩,Z3858⟩,⟨⟨Z625,(R (R (R Z5531 u93 93) u100 100) u127 127),Z625,Z625⟩,⟨(R Z1920 u103 103),(R Z6943 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u57 Z2945 57),Z7603,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4228 u86 86)⟩,⟨⟨Z943,(R Z5787 u127 127),Z943,Z943⟩,⟨Z2212,Z7067,Z2212,Z2212⟩,⟨Z3373,Z7801,Z3373,Z3373⟩,Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1378,(R Z6787 u80 80),Z1378,Z1378⟩,⟨(R u121 Z2535 121),Z7240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1746,(R Z6886 u80 80),Z1746,Z1746⟩,⟨(R Z2713 u100 100),(R Z7432 u80 80),(R Z2713 u100 100),(R Z2713 u100 100)⟩,(R (R (R Z4050 u20 20) u78 78) u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5669 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1993 7),Z6970,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z7639,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4342⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z5864,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2239,Z7095,Z2239,Z2239⟩,⟨Z3427,Z7852,Z3427,Z3427⟩,(R (R (R Z4906 u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4964 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1158 71),Z6730,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2275 76),Z7145,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3505⟩,⟨⟨Z269,(R (R (R Z5132 u20 20) u84 84) u100 100),Z269,Z269⟩,⟨Z1461,Z6815,Z1461,Z1461⟩,⟨(R Z2610 u122 122),Z7288,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3754⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1791,Z6909,Z1791,Z1791⟩,⟨Z2826,Z7497,Z2826,Z2826⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5706 u100 100) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2117 121),Z7009,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7717,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,Z4514⟩⟩,⟨⟨⟨Z35,(R Z5034 u78 78),Z35,Z35⟩,⟨(R u96 Z1217 96),Z6748,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7172,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3569⟩,⟨⟨(R u71 Z319 71),(R (R Z5157 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6841,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2649,Z7329,Z2649,Z2649⟩,Z3808⟩,⟨⟨(R u76 Z592 76),(R (R Z5417 u90 90) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1839 u40 40),Z6929,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2877 u103 103) u127 127),Z7580,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z5759,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2177,Z7046,Z2177,Z2177⟩,⟨Z3321,Z7757,Z3321,Z3321⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5070 u20 20) u84 84) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1349,Z6769,Z1349,Z1349⟩,⟨(R (R Z2451 u103 103) u127 127),Z7204,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3645⟩,⟨⟨(R u71 Z361 71),(R (R Z5180 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1704 65),Z6863,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R Z7398 u80 80),Z2669,Z2669⟩,Z3864⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5550 u93 93) u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1924,Z6949,Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z7609,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4238 u86 86)⟩,⟨⟨(R Z964 u84 84),(R Z5801 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2223,(R Z7073 u80 80),Z2223,Z2223⟩,⟨Z3380,Z7816,Z3380,Z3380⟩,Z4704⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5095 u20 20) u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1385,(R Z6792 u80 80),Z1385,Z1385⟩,⟨(R u121 Z2544 121),Z7249,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3710⟩,⟨⟨(R u65 Z430 65),(R (R Z5256 u86 86) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1759 u100 100),Z6890,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7446 u80 80),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,(R Z4064 u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z5673 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z2070 104),Z6976,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3033 57),Z7648,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4364⟩,⟨⟨Z1077,(R Z5872 u127 127),Z1077,Z1077⟩,⟨Z2243,Z7100,Z2243,Z2243⟩,Z3443,(R (R (R Z4913 u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4994 u78 78) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),Z6734,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2284 76),Z7151,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3524⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1553,Z6825,Z1553,Z1553⟩,⟨Z2619,(R Z7297 u80 80),Z2619,Z2619⟩,Z3776⟩,⟨⟨Z531,(R Z5371 u90 90),Z531,Z531⟩,⟨(R (R Z1816 u100 100) u103 103),Z6914,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2836,Z7512,Z2836,Z2836⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z5723,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2125 121),Z7018,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,Z7737,Z3231,Z3231⟩,(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5047 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1242 57),Z6752,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,Z7179,Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u71 Z325 71),(R (R Z5163 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1672 1),Z6846,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,Z7340,Z2656,Z2656⟩,Z3824⟩,⟨⟨(R u76 Z596 76),(R Z5463 u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1893,(R Z6934 u80 80),Z1893,Z1893⟩,⟨(R u104 Z2910 104),Z7589,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5772,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7055,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3326,Z7772,Z3326,Z3326⟩,Z4636⟩⟩,⟨⟨⟨Z87,(R (R (R Z5077 u20 20) u84 84) u90 90),Z87,Z87⟩,⟨Z1364,(R Z6779 u80 80),Z1364,Z1364⟩,⟨Z2461,Z7217,Z2461,Z2461⟩,Z3653⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5184 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1723,Z6870,Z1723,Z1723⟩,⟨Z2678,(R Z7404 u80 80),Z2678,Z2678⟩,Z3881⟩,⟨⟨Z657,(R Z5579 u93 93),Z657,Z657⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6959,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7615,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4272 u90 90)⟩,⟨⟨Z969,Z5814,Z969,Z969⟩,⟨Z2230,(R Z7078 u80 80),Z2230,Z2230⟩,⟨Z3386,Z7821,Z3386,Z3386⟩,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5100 u20 20) u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1389,Z6796,Z1389,Z1389⟩,⟨(R u121 Z2551 121),Z7255,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3716⟩,⟨⟨Z459,(R Z5275 u86 86),Z459,Z459⟩,⟨Z1763,Z6894,Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7461 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4092 u78 78)⟩,⟨⟨(R u71 Z746 71),(R (R Z5679 u100 100) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6983,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z3048 121),Z7665,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4408 u93 93)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z6716 u80 80),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2248,Z7107,Z2248,Z2248⟩,Z3455,(R (R (R Z4918 u20 20) u78 78) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27216 ok27216)
