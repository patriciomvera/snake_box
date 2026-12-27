import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s32335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 945863679390810148) (lf 57349)) (node (lf 1269903) (lf 8855391997673941401616) (lf 1269903) (lf 1269903)) (node (lf 35738222010417) (lf 119859653066816) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 936853737799548978) (lf 1925283) (lf 1925283))) (node (node (lf 9740061028098951421958) (lf 3285391) (lf 936857579513495600) (lf 9740061028098951421958)) (node (lf 26940786663461) (lf 1080977167783411736) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241689613) (lf 74773166424072) (lf 6241689613) (lf 6241689613)) (node (lf 1974385) (lf 1044943972181205062) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 1080953531236483100) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 35737416622121) (lf 9298167905236374257692) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933397) (lf 81370236092436) (lf 5704933397) (lf 5704933397)) (node (lf 9298289549712696230074) (lf 8560117987306438590472) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3825410057) (lf 1008923975214694486) (lf 3825410057) (lf 3825410057)) (node (lf 31339772813337) (lf 123156980039726) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869909) (lf 122606686961702) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 6936723450620822208532) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3195205) (lf 990883183661023270) (lf 1335435)) (node (lf 6509830169) (lf 92362466721816) (lf 6509830169) (lf 6509830169)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 909832140437930040) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 3539325) (lf 7231970454783723536440) (lf 11476770955)) (node (lf 31339370061833) (lf 92369446043676) (lf 31339370061833) (lf 31339370061833)) (node (lf 8191291231262545068174) (lf 1004413776705437704) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023667) (lf 1044957723055947856) (lf 2023667) (lf 2023667))) (node (node (lf 1204243) (lf 100066497314868) (lf 1204243) (lf 1204243)) (node (lf 63225878454323) (lf 7822239234749645635624) (lf 63225878454323) (lf 63225878454323)) (node (lf 990909030104334484) (lf 882786897200971796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072797) (lf 747674506507878412) (lf 2072797) (lf 2072797))) (node (node (lf 14698373275) (lf 1008885487810838544) (lf 14698373275) (lf 14698373275)) (node (lf 32439015923739) (lf 954868679756480564) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 1004418176765280294) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522833) (lf 8117396136133673811988) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 8117477210822571278374) (lf 9463472261)) (node (lf 1368227) (lf 1080959575597105176) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 138553498501216) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582760) (lf 1004418178241675324) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731940491) (lf 927831143100301328) (lf 7453367414664683094076) (lf 9731940491)) (node (lf 10994520702000933650442) (lf 954848888547082268) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085573265) (lf 860278797688422412) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023667) (lf 8559919828922833928200) (lf 2023667) (lf 2023667))) (node (node (lf 29139004497941) (lf 1135007172595253302) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 123156577386536) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510256153) (lf 1044957719029415956) (lf 6510256153) (lf 6510256153)) (node (lf 2105567) (lf 936825693676109836) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 783705503489703952) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 1008922871206674484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 105015306240048) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 801731996492808228) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 891813885987192880) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 12885426200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 122604673818632) (lf 120410416439435) (lf 120410416439435)) (node (lf 2072817) (lf 1004418178778546244) (lf 2072817) (lf 2072817))) (node (node (lf 13892722831) (lf 117658683621400) (lf 8560226106682844512324) (lf 13892722831)) (node (lf 12617859212) (lf 116558702215196) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222074355730) (lf 1004411577950584844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753999036600) (lf 6936723444023752441864) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 116558702747780) (lf 13826023502) (lf 116558702747780) (lf 116558702747780)) (node (lf 93694038668630720082395158) (lf 954858784151732270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139083) (lf 108858027065380) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969249) (lf 7674755338759085572108) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615890572) (lf 102264245534736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 131953610063926) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564843680) (lf 115455096930352) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457327) (lf 120952453464100) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 990902974870536228) (lf 155655)) (node (lf 1564823) (lf 756690501989793816) (lf 1564823) (lf 1564823)) (node (lf 96718788228421268019740704) (lf 7896134310629814681664) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258181) (lf 990896933328093234) (lf 7047258181) (lf 7047258181))) (node (node (lf 756683911430455428) (lf 3506545) (lf 990902974870536240) (lf 756683911430455428)) (node (lf 31339370061863) (lf 1008922871206674456) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929465358) (lf 860288693024784392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 1004417079669555274) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697059469) (lf 819747502097350696) (lf 114908697059469) (lf 114908697059469)) (node (lf 62126769446959) (lf 95668786282536) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820741) (lf 860280997248581652) (lf 6241820741) (lf 6241820741)) (node (lf 14020102025499227422780) (lf 7674728314962298044424) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1946378251) (lf 1008926174237950042) (lf 1946378251) (lf 1946378251)) (node (lf 35737953542185) (lf 8855446057362144362542) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 1004403883113906214) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 846758097833033748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7231952430489609371686) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 11274616856) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 119860995244116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 990896933730746424) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3506559) (lf 7453367412465659838520) (lf 11476885643)) (node (lf 101716168335497) (lf 8264898035527627112476) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 990896930509520904) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 1044950569250971730) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 113260637044788) (lf 10134659219) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 7600896320263237877800) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839052823) (lf 1004411578487455764) (lf 5839052823) (lf 5839052823)) (node (lf 1056891) (lf 882782497342259212) (lf 1056891) (lf 1056891))) (node (node (lf 51129237020685) (lf 85771570872336) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 13825065012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218709) (lf 1044926379995160614) (lf 139103322218709) (lf 139103322218709)) (node (lf 3424537) (lf 7453331363877431509012) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3195219) (lf 936842186350526506) (lf 13221601413)) (node (lf 10773132748219717271556) (lf 119852807651352) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 963883583311200390) (lf 8265105228598277226574) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958123) (lf 1044957721713770556) (lf 1958123) (lf 1958123))) (node (node (lf 10537279629) (lf 1008895936393117712) (lf 7674755365147364638780) (lf 10537279629)) (node (lf 90068884532267569981440010) (lf 100066027552796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159329751184) (lf 122604942131212) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880279) (lf 6936642379230459625480) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 1008908582051905594) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538930286629) (lf 7896161319033439420456) (lf 33538930286629) (lf 33538930286629)) (node (lf 189121772027928) (lf 12818186276) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056415) (lf 7305739392490930634764) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 7822203192758487072784) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 1080981565829988404) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 107764957872176) (lf 1827035) (lf 1827035)) (node (lf 3260709) (lf 909818389160312868) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 990893079265738800) (lf 11208351879)) (node (lf 127005338443943) (lf 1008911876090232856) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 122609640030271) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 1044942878508122180) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 138549404860440) (lf 8117504252211544850506) (lf 13892706439)) (node (lf 26941189316623) (lf 131951865233436) (lf 26941189316623) (lf 26941189316623)) (node (lf 120410819158163) (lf 936825694683004940) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389615675) (lf 828737101985349640) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 14631067738) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 100067235512366) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 122609103093796) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050865) (lf 8117504218126684389388) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 8265006115321614434320) (lf 221207) (lf 221207)) (node (lf 16980091037) (lf 105565599039546) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 127556167467056) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 846777889042399268) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1044956066809085988) (lf 1204357)) (node (lf 8191210140627507527822) (lf 927827290380009496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 8855392024062220468288) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 860290895269298232) (lf 7047274567) (lf 7047274567))) (node (node (lf 92368641532038) (lf 3187075) (lf 1044949469739221040) (lf 92368641532038)) (node (lf 57728185999399) (lf 1080981565829988376) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 1004406080123928584) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248952553) (lf 1004423676739420234) (lf 17248952553) (lf 17248952553))) (node (node (lf 114909770817677) (lf 963862690173468712) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695639569) (lf 819747494782468136) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832804051) (lf 801722103908155412) (lf 14832804051) (lf 14832804051)) (node (lf 2072827) (lf 8117504215927661133832) (lf 2072827) (lf 2072827))) (node (node (lf 10537361555) (lf 1135039058432458864) (lf 10537361555) (lf 10537361555)) (node (lf 11511056563710483300376) (lf 12214255668) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510321693) (lf 882796792805621798) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 936830091722620948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 7453331373773036159014) (lf 2483101701)) (node (lf 15100813457) (lf 981877083783626776) (lf 15100813457) (lf 15100813457)) (node (lf 116561454579844) (lf 119861129461846) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282160193960349040680) (lf 882810542942093372) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1155085) (lf 734172510832263184) (lf 8560172056890246201400) (lf 1155085)) (node (lf 101166412513416) (lf 7084333436405832597532) (lf 101166412513416) (lf 101166412513416)) (node (lf 62128917192783) (lf 1044909887320743944) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 1044957723861254236) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 138549404860468) (lf 12013723795) (lf 12013723795)) (node (lf 133603213598867) (lf 105564391079976) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951430) (lf 936853735786283028) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007727) (lf 1044912086343516172) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 756683905725431824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001394393243) (lf 15033172020) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520916) (lf 882810541734133802) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3440925) (lf 8560136008302017871892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3178841) (lf 7674728333653995716650) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 12214255640) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 8043744303011894837332) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 909834889686761540) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 92369915805720) (lf 8560280145480326545468) (lf 3154255887)) (node (lf 12550758539) (lf 8264979100320919928860) (lf 12550758539) (lf 12550758539)) (node (lf 131956429430928) (lf 828739303625916428) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577650871) (lf 846751500763168776) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371454885892) (lf 12886237248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363464596172608782356) (lf 9298122875837170237480) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 67626206978123) (lf 105015708942372) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023615) (lf 8560117989505461846028) (lf 2023615) (lf 2023615))) (node (node (lf 121506572181645) (lf 9664102416) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221977629) (lf 1080987063388209204) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 108858027065392) (lf 6510321745) (lf 6510321745)) (node (lf 3211559) (lf 846770192460890148) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 909830483788398640) (lf 13356032135)) (node (lf 127005875364007) (lf 14227767320) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787979) (lf 860268901815189512) (lf 6241787979) (lf 6241787979)) (node (lf 16175194319) (lf 909835982755938374) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854093) (lf 837759151358033948) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 8043735265026314502172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 1004418175020449804) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599019) (lf 936823494652854280) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 16107462768) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 7822257252446690033710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 115455096930340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105569) (lf 828743699055018004) (lf 2105569) (lf 2105569))) (node (node (lf 778255) (lf 117657408552976) (lf 778255) (lf 778255)) (node (lf 516155) (lf 123157785346106) (lf 516155) (lf 516155)) (node (lf 942115) (lf 1004406082942500914) (lf 942115) (lf 942115)) (node (lf 3227955) (lf 1044936275599491108) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 846767993437683750) (lf 1204359)) (node (lf 4362346525) (lf 1008892084880637976) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 9298167925027583557696) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1004410481391730744) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3416479) (lf 7674674294856513683506) (lf 5033271307)) (node (lf 57727649128485) (lf 1135030259721961496) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532717255) (lf 891817738707189768) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 990906280049344592) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 1134999476013858856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11216124835161333628944) (lf 963862685005807656) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14295916693) (lf 1004403881905946644) (lf 14295916693) (lf 14295916693)) (node (lf 16980598973) (lf 666609713886167052) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627475) (lf 79168327057424) (lf 12550627475) (lf 12550627475)) (node (lf 12953526441) (lf 12482723892) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 1004413778718703654) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375377) (lf 7305739396888977145876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 7453367402570055188518) (lf 4630618117)) (node (lf 303139) (lf 95661001654296) (lf 303139) (lf 303139)) (node (lf 12027664488512300269574) (lf 123159932829786) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 1004411581171810364) (lf 16175145191) (lf 16175145191))) (node (node (lf 1946296333) (lf 837759150552727568) (lf 8560199078488010473528) (lf 1946296333)) (node (lf 127555698237576) (lf 819740897712701468) (lf 127555698237576) (lf 127555698237576)) (node (lf 6510223377) (lf 1004384090159480844) (lf 6510223377) (lf 6510223377)) (node (lf 2072789) (lf 6936606350433440595976) (lf 2072789) (lf 2072789))) (node (node (lf 14161436819) (lf 927841589735833654) (lf 14161436819) (lf 14161436819)) (node (lf 1089973376418857106) (lf 113260972589096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 990873288258060308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 828739301008605196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736230924) (lf 7822176171160722800656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 1008919572671742004) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763703452) (lf 1004411579963850794) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3359007) (lf 7748542319452104507412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 936846584397054000) (lf 2617368583)) (node (lf 30239724199943) (lf 864793387331960856) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829979639883) (lf 8265123247394833252438) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 936856481008582724) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 286744) (lf 7748542345840383574084) (lf 5301985295)) (node (lf 12684976269) (lf 8265006121918684200988) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222141603906) (lf 882782499154460684) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105577) (lf 1044909887320260616) (lf 2105577) (lf 2105577))) (node (node (lf 954848892909928580) (lf 1008911880586788928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 819750793317351470) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 107764957872164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445859000902036996286) (lf 8117450174931155845132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 7084369458605781860368) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11658900736126696718364) (lf 105565330604086) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1153045214564942032) (lf 114354578513968) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 107756703318052) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541666230281) (lf 3211625) (lf 909834881834975280) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 16107044888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738765) (lf 74773166325768) (lf 6241738765) (lf 6241738765)) (node (lf 16040911055) (lf 990900782491205702) (lf 16040911055) (lf 16040911055))) (node (node (lf 44533509398541) (lf 927831143905607708) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071961176664260774) (lf 8043744272225569259548) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 1044940126306500620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 6936804508817045258248) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214797333) (lf 1080977171206242382) (lf 2214797333) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 8855301942174068244526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 127556167467044) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 945837291111481364) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 138548129792016) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 9298167921729048674362) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 891817741525762098) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 990895278289027108) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 990899676335603748) (lf 155653)) (node (lf 1564827) (lf 9298113855443775946768) (lf 1564827) (lf 1564827)) (node (lf 96716463925156082222497824) (lf 123158187999296) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990851) (lf 936846585403932722) (lf 1990851) (lf 1990851))) (node (node (lf 9740061028098951421956) (lf 3375473) (lf 990900775847247920) (lf 9740061028098951421956)) (node (lf 31338833174565) (lf 1135020364117164056) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249052440094292082700) (lf 122604673695752) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 70926084153393) (lf 1044957722384859206) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 82209907429036952849072136) (lf 1134996726765027356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 26941189333009) (lf 783718697629237288) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995625029) (lf 122605478903828) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072701) (lf 7674692286165279014920) (lf 2072701) (lf 2072701))) (node (node (lf 84626873552489231146975240) (lf 1008923977362178134) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 131953073193006) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369947) (lf 860285396503117862) (lf 8389369947) (lf 8389369947)) (node (lf 3285391) (lf 6936741465019331723284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1044926379994775590) (lf 1597579)) (node (lf 4362346513) (lf 819747494782369816) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 131955220676686) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 909828286174543928) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3359103) (lf 7305757431078695960632) (lf 13624254603)) (node (lf 57728186064937) (lf 7600815248872875294748) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125297806) (lf 936823495659749384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056435) (lf 990907373118521426) (lf 2056435) (lf 2056435))) (node (node (lf 3422724115) (lf 102265520603188) (lf 3422724115) (lf 3422724115)) (node (lf 32439284424723) (lf 8264961092519480180776) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 1004410478975811604) (lf 1761367) (lf 1761367)) (node (lf 2072765) (lf 76969035464716) (lf 2072765) (lf 2072765))) (node (node (lf 8043618171440365453450) (lf 1080943082922508304) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67623924949035) (lf 963875879145439284) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766869) (lf 990896932522786854) (lf 139103053766869) (lf 139103053766869)) (node (lf 3277077) (lf 8560117993903508357140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 8560199068592405823526) (lf 10000343173)) (node (lf 1400995) (lf 100059182432280) (lf 1400995) (lf 1400995)) (node (lf 118211393151111) (lf 138554572243056) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 990896933999181884) (lf 1925227) (lf 1925227))) (node (node (lf 10537246859) (lf 954852740864573456) (lf 7674728343549600366652) (lf 10537246859)) (node (lf 10994736881380318601250) (lf 1080949679992504348) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 132505178595473) (lf 1004393985764278284) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023655) (lf 666607514057605128) (lf 2023655) (lf 2023655))) (node (node (lf 46731190542357) (lf 864793393975787578) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 131952670539816) (lf 33538661834789) (lf 33538661834789)) (node (lf 189122443133012) (lf 105014500835364) (lf 189122443133012) (lf 189122443133012)) (node (lf 2105535) (lf 990868890009862156) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730843) (lf 6715398548333900709904) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 1080980466318344244) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 105015708942384) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 828753594659684388) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 909828284765110320) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 954868679756480536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509461643) (lf 105013293342740) (lf 129206509461643) (lf 129206509461643)) (node (lf 16913400042) (lf 990899682979577924) (lf 16913400042) (lf 16913400042))) (node (node (lf 11745222795) (lf 117660831105048) (lf 8117513256112264724548) (lf 11745222795)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 909832137485139980) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 7674593206973476683784) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 1008901980485484590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 122608834625572) (lf 121510733373595) (lf 121510733373595)) (node (lf 8657969217) (lf 7748542315054057996300) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 7822257235954015617040) (lf 270363) (lf 270363)) (node (lf 12953559197) (lf 138550679928886) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 122609640030256) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 127550328537124) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 1044946171204288548) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 783712100156669976) (lf 1826967) (lf 1826967)) (node (lf 106115557171361) (lf 8265069192104676802624) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258149) (lf 1004423675128807474) (lf 7047258149) (lf 7047258149))) (node (node (lf 79174032212100) (lf 3539313) (lf 1044946171204288560) (lf 79174032212100)) (node (lf 26940786663433) (lf 1080980466318344216) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 828737104602660872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 945866978798223434) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114908697059465) (lf 837761900606865448) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695688721) (lf 7600842277067709333544) (lf 62125695688721) (lf 62125695688721)) (node (lf 6241820693) (lf 105013292957716) (lf 6241820693) (lf 6241820693)) (node (lf 14020102025499227422780) (lf 8560172030501967134728) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3959660571) (lf 1080983768276009050) (lf 3959660571) (lf 3959660571)) (node (lf 35737953542169) (lf 9298167915131978907694) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057749) (lf 860290894061338662) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211529) (lf 882786895388868628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3211591) (lf 7674674288259443916838) (lf 1089541)) (node (lf 12953329821) (lf 927833887449874456) (lf 12953329821) (lf 12953329821)) (node (lf 14228693186) (lf 123159530176596) (lf 14228693186) (lf 14228693186)) (node (lf 1908841) (lf 1044940129259290680) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3539327) (lf 7674728341350577111096) (lf 13624369291)) (node (lf 128105521160359) (lf 8855193845887406506012) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510223439) (lf 990866691188293640) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 1044957723190165586) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 119857706909748) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 7822257249148155150376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 909832138022010900) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056887) (lf 909804095509135372) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569877) (lf 7822122127965194256400) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648939) (lf 14227767348) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890928797) (lf 860288695306485802) (lf 123709890928797) (lf 123709890928797)) (node (lf 3522841) (lf 7674692292762348781588) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 6936777505910978658346) (lf 13221666949)) (node (lf 10773348927599102173218) (lf 123151745187864) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1035941177349128326) (lf 8855401038958056620110) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056427) (lf 891820491177246788) (lf 2056427) (lf 2056427))) (node (node (lf 10537246853) (lf 1080953530431176720) (lf 8117477222917199183932) (lf 10537246853)) (node (lf 12550791339) (lf 7084387479601361141788) (lf 12550791339) (lf 12550791339)) (node (lf 131955422773392) (lf 860285394758287372) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880247) (lf 747672307484622856) (lf 16577880247) (lf 16577880247))) (node (node (lf 83417800140907063963435012) (lf 1080966176089964602) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 8265096200508301541416) (lf 33538930286613) (lf 33538930286613)) (node (lf 189122443132952) (lf 14965669924) (lf 189122443132952) (lf 189122443132952)) (node (lf 2056383) (lf 7453313345080875483148) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682637) (lf 8264925050528321617936) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 1008926169741606964) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 107758515421232) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 936839987327189028) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 1044936275599491120) (lf 13355835527)) (node (lf 100616656707719) (lf 1080969471201902616) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 860264503768612872) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1044942872669577284) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 756694358065217564) (lf 8560226109981379395658) (lf 13892968591)) (node (lf 25841409253391) (lf 138548935098396) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953375891) (lf 1004417075508805644) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332411) (lf 846751500763267080) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 14631329882) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669491) (lf 7822239238048180518958) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 114362027737124) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050849) (lf 8560226075896518934540) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 8855301925681393827856) (lf 221199) (lf 221199)) (node (lf 1135012671898730652) (lf 7822284280641524072506) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 860288695843356722) (lf 942183) (lf 942183)) (node (lf 3326257) (lf 882806686598234148) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 765703199339659302) (lf 1335429)) (node (lf 1318945) (lf 954848888546885656) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151776) (lf 8265105220901695832128) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 1004406083345154104) (lf 7047274535) (lf 7047274535))) (node (node (lf 92368641532036) (lf 3219847) (lf 1044950569250865200) (lf 92368641532036)) (node (lf 57727112241161) (lf 1008926169741606936) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 882810539452432392) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145169) (lf 1044946177043005514) (lf 16175145169) (lf 16175145169))) (node (node (lf 114909770817673) (lf 981877088682983464) (lf 114909770817673) (lf 114909770817673)) (node (lf 62126769446929) (lf 864783491727261736) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785941) (lf 1004400583371014164) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599005) (lf 8560226073697495678984) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361547) (lf 702640708586242064) (lf 10537361547) (lf 10537361547)) (node (lf 106115288719529) (lf 954863182198259764) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 1044916484390125588) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 7674692302657953431590) (lf 4630585349)) (node (lf 15101075617) (lf 1008898681950502936) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760168) (lf 882808887433527356) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 15944059559947) (lf 756694357259911184) (lf 8117459206319666413624) (lf 15944059559947)) (node (lf 127555698237606) (lf 95667980976156) (lf 127555698237606) (lf 127555698237606)) (node (lf 53331750412305) (lf 1044957718224109576) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072819) (lf 5460866824533992112136) (lf 2072819) (lf 2072819))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 837769598262853778) (lf 8265006128515753967656) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999917328870719638) (lf 936830092729516052) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007711) (lf 7231871351402665394188) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 7084306408210998558736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 16107044916) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008927827197329564) (lf 882798991828877354) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3473693) (lf 7674728321559367811092) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 828760191729549360) (lf 1543577607)) (node (lf 1368103) (lf 1008906378532012056) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 8855401042256591503444) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 10939170840) (lf 7453376426261984362564) (lf 5301739535)) (node (lf 15772115115) (lf 9297996768450533867548) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 860290892316508172) (lf 1728595) (lf 1728595)) (node (lf 2023657) (lf 882780298319003656) (lf 2023657) (lf 2023657))) (node (node (lf 117108525670547) (lf 927847087293972544) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363464596172608667668) (lf 8855419032465845207080) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 51133398212635) (lf 122607894986788) (lf 51133398212635) (lf 51133398212635)) (node (lf 1958111) (lf 7674692288364302270476) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730837) (lf 954842291477315600) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311925) (lf 1135030259721961524) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095471648) (lf 122608834625584) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309863) (lf 97859890708516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 936852081955274800) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 14362001432) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436432397) (lf 666607518017028104) (lf 5436432397) (lf 5436432397)) (node (lf 16175194287) (lf 1004413780866187334) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175854089) (lf 864780749122306076) (lf 26939175854089) (lf 26939175854089)) (node (lf 96218744414351) (lf 8265096193911231774748) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 990896930777956364) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 990866690986606600) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 16912769148) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 122609640030244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105537) (lf 846758097832935444) (lf 2105537) (lf 2105537))) (node (node (lf 86441664369572614215221262) (lf 119856431841296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 131953878499386) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 882810542271004722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309875) (lf 882808885621522468) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 891803990382477350) (lf 1335431)) (node (lf 6509830173) (lf 1080949679992307736) (lf 6509830173) (lf 6509830173)) (node (lf 614467) (lf 116562057658446) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 891817741928415288) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3441021) (lf 8117396152626348228658) (lf 5033517067)) (node (lf 31338833158153) (lf 6420223628153316507676) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 891787499385962504) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896979) (lf 990906273606893648) (lf 7986896979) (lf 7986896979))) (node (node (lf 936836693155233932) (lf 864786796906020910) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1466419) (lf 1008898681950601256) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 860290892853379092) (lf 14832804037) (lf 14832804037)) (node (lf 2105597) (lf 6789068428839538032652) (lf 2105597) (lf 2105597))) (node (node (lf 14698111123) (lf 864770297587499024) (lf 14698111123) (lf 14698111123)) (node (lf 105565532897448) (lf 954865381221548084) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369885) (lf 1004417077253636134) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 7453313349478921994260) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 7674728331454972461094) (lf 2483200005)) (node (lf 319523) (lf 864786790262095896) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 131956025983066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404841) (lf 909832140706365500) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1946263557) (lf 864780748316999696) (lf 8117504242315940200504) (lf 1946263557)) (node (lf 1400875) (lf 837755296490618908) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 105012755988492) (lf 7583965201) (lf 7583965201)) (node (lf 16913416404) (lf 7231754255613330292744) (lf 16913416404) (lf 16913416404))) (node (node (lf 7748434236364146507923) (lf 981884785264377910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 116559507521576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272597) (lf 1004423673115541524) (lf 6510272597) (lf 6510272597)) (node (lf 2105595) (lf 846753699786522636) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 8264898028930557345808) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 1080977167783411764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232471708) (lf 909832139498405930) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3408159) (lf 8117477200926966628372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 1044932977064558640) (lf 4764852231)) (node (lf 56628540203047) (lf 12482723864) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081278475) (lf 9298140915524447191126) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517099) (lf 1004417079266902084) (lf 16980517099) (lf 16980517099))) (node (node (lf 9731956875) (lf 1335320) (lf 8117477227315245695044) (lf 9731956875)) (node (lf 1548459) (lf 8855301932278463594524) (lf 1548459) (lf 1548459)) (node (lf 102157552558725185994768402) (lf 1004410478438940684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105529) (lf 747672308155727880) (lf 2105529) (lf 2105529))) (node (node (lf 116558702747794) (lf 1080969474624847936) (lf 116558702747794) (lf 116558702747794)) (node (lf 65424633258023) (lf 837765192095268910) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 107758515421220) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 8560172032700990390284) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939732) (lf 100065222246416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559227) (lf 8265006136212335362102) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714698912) (lf 114362027737136) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244331) (lf 108856349163556) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3260777) (lf 936856480001851440) (lf 9739988966106397196292)) (node (lf 8486322021408760414342) (lf 16912449560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241787973) (lf 122604673597448) (lf 6241787973) (lf 6241787973)) (node (lf 16040911023) (lf 990900776048754758) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398537) (lf 963877533110681628) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176664260750) (lf 8265105201110486532124) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 1044912086343999500) (lf 1744981) (lf 1744981)) (node (lf 16846250203) (lf 7231952413996934955016) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 1135020366734786638) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 113261375242286) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 127550328922148) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 990873288056274964) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 7896134284241535614992) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 113262583201856) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1004411580500721714) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 1044938474622779428) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 1044942872669356068) (lf 286725)) (node (lf 1826971) (lf 8265105194513416765456) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 131954281152576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 945860937054306354) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454791) (lf 3457393) (lf 1044943972181000240) (lf 92918464454791)) (node (lf 22542605918217) (lf 963886874261880856) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 860285394489851912) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 936859785985917002) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82209907429036952849055752) (lf 783718705078321192) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 62125695688745) (lf 6862972514117985091624) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995624981) (lf 860278798225293332) (lf 51132995624981) (lf 51132995624981)) (node (lf 1711438235534573660) (lf 8117414143935113560072) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1269787) (lf 1080981569252753494) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 138550143057966) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 1004400584578973734) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 801722100888240148) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3293509) (lf 6936777503711955402790) (lf 1335443)) (node (lf 6509830161) (lf 837761893560287256) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 138552290541646) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 936853738202202168) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3383707) (lf 8560136028093227171896) (lf 11476787339)) (node (lf 57727649128457) (lf 7822176177757792567324) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125265038) (lf 945830694914506760) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990867) (lf 1004423677276291154) (lf 1990867) (lf 1990867))) (node (node (lf 5570207763) (lf 105564055535668) (lf 5570207763) (lf 5570207763)) (node (lf 63225878470707) (lf 7084387486198430908456) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151175) (lf 891817739512496148) (lf 5839151175) (lf 5839151175)) (node (lf 16980353213) (lf 828739301008506892) (lf 16980353213) (lf 16980353213))) (node (node (lf 1286173) (lf 702640710196887568) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 1008911876090232884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733455517) (lf 1004423674323501094) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293461) (lf 7231970434992514236436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 8560226090190170095654) (lf 13221568645)) (node (lf 1466531) (lf 105557411659800) (lf 1466531) (lf 1466531)) (node (lf 127007486173319) (lf 7896161339924160348238) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960491) (lf 990895278490615868) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321394720901) (lf 963859940119330832) (lf 8117450201319434911804) (lf 86321394720901)) (node (lf 10994736874783047434250) (lf 1134992876326256668) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353681) (lf 860280996711710732) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023639) (lf 666607514862911496) (lf 2023639) (lf 2023639))) (node (node (lf 46732801155093) (lf 12483584058) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 138549740404776) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549291054145634328) (lf 122606686879780) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056439) (lf 1044912086343614476) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 7084333429808762830864) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026805) (lf 1135023662652096564) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 105015977410608) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 846767993437601828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 936849882931986480) (lf 11208302727)) (node (lf 100617059377319) (lf 963875879145439256) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 105015977697340) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 990899676537126980) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 123156241842200) (lf 8560235113882099269700) (lf 13892706443)) (node (lf 26941189349415) (lf 119857237147676) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092925651) (lf 909804096918732812) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615723) (lf 8560036922513145774088) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691192343) (lf 14362632278) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1080959575597154350) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 111063492804644) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657838145) (lf 8117477196528920117260) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 105562780467216) (lf 270351) (lf 270351)) (node (lf 16980123837) (lf 8265105215404137693238) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 120959097602096) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 882803388063301668) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1044949469739221028) (lf 1106053)) (node (lf 1564815) (lf 864776894657298456) (lf 1564815) (lf 1564815)) (node (lf 869299194305118368) (lf 7896161332227578953792) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6778560549) (lf 1044940128856637490) (lf 6778560549) (lf 6778560549))) (node (node (lf 756683911430455428) (lf 3252619) (lf 945870276460675120) (lf 756683911430455428)) (node (lf 57727649128487) (lf 981902372551442456) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644899552838074382) (lf 1004403881100640264) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194345) (lf 990902981514461258) (lf 16175194345) (lf 16175194345))) (node (node (lf 88520417976457) (lf 864783498371137576) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416572945) (lf 8264925063722461151272) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704818709) (lf 122605479002132) (lf 5704818709) (lf 5704818709)) (node (lf 1711436586065559612) (lf 7674755336560062316552) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 6107144219) (lf 1080987066810892384) (lf 6107144219) (lf 6107144219)) (node (lf 31339638497305) (lf 837769590141796404) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555767837) (lf 1004406082137194534) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260681) (lf 891794094777827348) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3227975) (lf 8560118003799113007142) (lf 872488965)) (node (lf 15100813469) (lf 954855485616750616) (lf 15100813469) (lf 15100813469)) (node (lf 13222035588) (lf 131955623329876) (lf 13222035588) (lf 13222035588)) (node (lf 1621357445551800420) (lf 1044936275599810616) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624500363) (lf 102265520676922) (lf 7748515317645549535288) (lf 13624500363)) (node (lf 128104447402121) (lf 9297915703657241051164) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965263) (lf 1004423672310235144) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 1044956072647655516) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 123156241842228) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 8043618178033072422952) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 909808494965243924) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056863) (lf 936825693676011532) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 8264843985735028801552) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648923) (lf 14362001460) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218653) (lf 1004403883382341674) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375389) (lf 7748479269057321205780) (lf 3375389) (lf 3375389)))) (node (node (node (lf 882786900221427845) (lf 3293523) (lf 7674692304856976687146) (lf 882786900221427845)) (node (lf 10773348921001831055364) (lf 131948911951896) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575395639430) (lf 9298122896727891165262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925323) (lf 891820484734795844) (lf 1925323) (lf 1925323))) (node (node (lf 702640716170477700) (lf 1134996725959720976) (lf 8117504244514963456060) (lf 702640716170477700)) (node (lf 11745452171) (lf 102265050841116) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898670224) (lf 1004400582834143244) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781975) (lf 74770012209160) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 1135009371618508858) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 9298113868637915480104) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 105015306240036) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 7674674273965792755724) (lf 2023663) (lf 2023663))) (node (node (lf 121508719763613) (lf 8855220860888101011472) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860085) (lf 1080983764853276724) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 122608700391472) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 1044926379994693668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 882808885621522480) (lf 11208417415)) (node (lf 127005875314855) (lf 1135012667535654936) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 630578720997998600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1044957722250641476) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 89620667072540) (lf 8560280153176907939914) (lf 7600842263877932630150)) (node (lf 61026049810471) (lf 7896134290838605381660) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 945860934504169484) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 882780298319101960) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 15033720928) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 8855256906177794457646) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407790235) (lf 114355585286180) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050817) (lf 8560280119092047478796) (lf 17249050817) (lf 17249050817))) (node (node (lf 778267) (lf 113259361976336) (lf 778267) (lf 778267)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1004403883919212594) (lf 843843) (lf 843843)) (node (lf 3162419) (lf 936849882931986468) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 801731996492890150) (lf 1597573)) (node (lf 2214830105) (lf 963856087935844376) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 9298122889031309770816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 882810542673657912) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3375485) (lf 1044956066809086000) (lf 1138699)) (node (lf 31339370061861) (lf 1135026961187029016) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967751) (lf 882780300131205128) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248952529) (lf 1044957722653294666) (lf 17248952529) (lf 17248952529))) (node (node (lf 720655664502898824) (lf 1008898686447255592) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11215908654132681310224) (lf 11274715176) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916741) (lf 860288693830090772) (lf 14295916741) (lf 14295916741)) (node (lf 16980598973) (lf 8560280116893024223240) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550643867) (lf 756683904919994384) (lf 12550643867) (lf 12550643867)) (node (lf 12953526455) (lf 1008906378532012084) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 1004411579695415334) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 7674647256766074994708) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 8117414160427787976742) (lf 1409392645)) (node (lf 1008911880453062800) (lf 1080956277062172696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 47834057990151) (lf 131955757547606) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621357445551800360) (lf 1004410481660166204) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1946263563) (lf 89619861766160) (lf 7674755362948341383224) (lf 1946263563)) (node (lf 127554691580040) (lf 8855220867485170778140) (lf 127554691580040) (lf 127554691580040)) (node (lf 62127843434513) (lf 860268902083624972) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990869) (lf 630578717038575624) (lf 1990869) (lf 1990869))) (node (node (lf 12013756563) (lf 864791194952532022) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322978) (lf 8855301938875533361192) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553951382) (lf 945837291984273428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974959) (lf 7674593209172499939340) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 92368640737296) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 16912449588) (lf 138001260109979) (lf 138001260109979)) (node (lf 9298167940976811344028) (lf 1004410480452206634) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3490077) (lf 7748515297854340235284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 846774590507466800) (lf 2617319431)) (node (lf 30239724216359) (lf 1080963973643681816) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181295691) (lf 8265123246295321624660) (lf 7181295691) (lf 7181295691)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723147) (lf 100066497314840) (lf 7674737355146901635140) (lf 5301723147)) (node (lf 102816082649227) (lf 105563585773596) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 1004406080392364044) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023609) (lf 936823494652755976) (lf 2023609) (lf 2023609))) (node (node (lf 117108525670533) (lf 963875884313002048) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 8855446054063609479208) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 105015977410596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1958079) (lf 7453367388276404027404) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730829) (lf 1008885487811067920) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 102266795671606) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474257) (lf 111063492804656) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326247) (lf 101158828245028) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1044938474622779440) (lf 1122313)) (node (lf 6715398561535624495238) (lf 14630469656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241738821) (lf 1004384089891045384) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 1004417079401119814) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175837705) (lf 10940022812) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384938639) (lf 8855392004271011168284) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 990868890211549196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980598971) (lf 1044909887320358920) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 981897979403911246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 7822284274044454305838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 120959097602084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 882786895388770324) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 123154966773776) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 138550948364346) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 882803389875388466) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 909830483788398628) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 909818389160394790) (lf 1597575)) (node (lf 2214797329) (lf 1134992876326060056) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 117661569302606) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 891813887665029176) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3473789) (lf 7674692309255023198258) (lf 9597722763)) (node (lf 57728185999397) (lf 756690502795198492) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 1004411577682149384) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332435) (lf 1004423677142073424) (lf 8255332435) (lf 8255332435))) (node (node (lf 936836693155233928) (lf 11678277678) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 32439284441139) (lf 1080956277062271016) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832803989) (lf 1004406080929234964) (lf 14832803989) (lf 14832803989)) (node (lf 17249050845) (lf 6936642381429482881036) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550627467) (lf 9663873040) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1135009369000722484) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 945860936248999974) (lf 123709890978005) (lf 123709890978005)) (node (lf 3457297) (lf 7674674278363839266836) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 8560172046994641551398) (lf 4630683653)) (node (lf 352291) (lf 11677319192) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 138553095848026) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 909830485197799484) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887580933094851559428) (lf 10939924496) (lf 8560226100085774745656) (lf 9887580933094851559428)) (node (lf 32438747488267) (lf 864776894657495068) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192721) (lf 76972189581324) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 7674476113383164837896) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 1220629) (lf 1220629)) (node (lf 33538930286643) (lf 117659019165736) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839167513) (lf 1044940126843371540) (lf 5839167513) (lf 5839167513)) (node (lf 2105591) (lf 882782497342357516) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186389) (lf 8855193839290336739344) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 963886874261880884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 909820589593149482) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 8117513229723985657876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 846777889042399280) (lf 2617434119)) (node (lf 88858040197222780681601030) (lf 981886979388424216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 8855446079352376918102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974507) (lf 945863686705791044) (lf 1974507) (lf 1974507))) (node (node (lf 9731956871) (lf 1597464) (lf 8560199085085080240196) (lf 9731956871)) (node (lf 1400973) (lf 9298023790048298139676) (lf 1400973) (lf 1400973)) (node (lf 102158438002440724053245970) (lf 891817738975625228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1908921) (lf 6567788562548890320904) (lf 1908921) (lf 1908921))) (node (node (lf 116558232961156) (lf 1135012670153392192) (lf 116558232961156) (lf 116558232961156)) (node (lf 65424633258007) (lf 864786790262145070) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139091) (lf 122608700391460) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067553) (lf 7453376395475658784780) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939724) (lf 7822239221555506102288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 8855301946572114755638) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564941984) (lf 114355585286192) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309867) (lf 111055640854564) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 990899676335603760) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 963883575726948376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436383245) (lf 1004393985495842824) (lf 5436383245) (lf 5436383245)) (node (lf 16040714415) (lf 1004423676470984774) (lf 16040714415) (lf 16040714415))) (node (node (lf 82208726765350394861289480) (lf 981874339434151964) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1071961176664227982) (lf 8265123215508996046876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 1044957718492545036) (lf 6241820755) (lf 6241820755)) (node (lf 16846250171) (lf 7674674271766769500168) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677893641) (lf 963886881576763476) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558581) (lf 116559910174766) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 127558314950692) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 747678905225494548) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 7896161305839299887120) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 116561118134336) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 909832140035276850) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 909834881834975268) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 936859778536783908) (lf 90119)) (node (lf 1237135) (lf 8855446040869469945872) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 138551351017536) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1089999768120737954) (lf 1004418177570586674) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 92918464454789) (lf 3482023) (lf 936859778536783920) (lf 92918464454789)) (node (lf 57727112241189) (lf 981901273039798296) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 1004400582565707784) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 936859779543466058) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 79724190736521) (lf 92369915904040) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622097) (lf 7084333443002902364200) (lf 35737416622097) (lf 35737416622097)) (node (lf 46734814781461) (lf 1004393986301149204) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711438235534573628) (lf 8560136001704948105224) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 1946378259) (lf 1135024764781297750) (lf 1946378259) (lf 1946378259)) (node (lf 31339772715033) (lf 8855392014166615818286) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 860288695038050342) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 828743699055116308) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3342661) (lf 6936804525309719674918) (lf 1597587)) (node (lf 6510092321) (lf 864783491727163416) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1004418177973239864) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3473791) (lf 7305793459875714990136) (lf 13624270987)) (node (lf 57728185999369) (lf 8043537106642709839900) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 1004418174752014344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990835) (lf 1044950575089516626) (lf 1990835) (lf 1990835))) (node (node (lf 5570453523) (lf 1335348) (lf 5570453523) (lf 5570453523)) (node (lf 92484965266054652776169490) (lf 102265856147496) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7986667591) (lf 891794096455729172) (lf 7986667591) (lf 7986667591)) (node (lf 16980353213) (lf 846753699786424332) (lf 16980353213) (lf 16980353213))) (node (node (lf 33537050976269) (lf 7084252365015470014480) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 1080969471201902644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 1044940128051331110) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326229) (lf 7305757411287486660628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 846770192460939306) (lf 10000375941)) (node (lf 29139809902597) (lf 426008) (lf 29139809902597) (lf 29139809902597)) (node (lf 1035945575865442498) (lf 8265096221399022469198) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7181262891) (lf 1044940129527726140) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940485) (lf 981874338628845584) (lf 7674737350748855124028) (lf 9731940485)) (node (lf 10994736881380117200906) (lf 7084369465202851627036) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131956429430990) (lf 105012756086796) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023607) (lf 6789068426640514777096) (lf 2023607) (lf 2023607))) (node (node (lf 29139004465157) (lf 927843788759089210) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 8265069178910537269288) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549291054145634328) (lf 105014769303588) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056431) (lf 7231952416195958210572) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 95667175669776) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026781) (lf 1008923970718318644) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 103360468844592) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 882796790993436708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 945857082320945200) (lf 13355786375)) (node (lf 96218610196615) (lf 981890277923356696) (lf 96218610196615) (lf 96218610196615)) (node (lf 981897982089117834) (lf 107764958093380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 1004423676336767044) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 131952334995480) (lf 8560280149878373056580) (lf 11745222791)) (node (lf 26941189349391) (lf 123155772080156) (lf 26941189349391) (lf 26941189349391)) (node (lf 118211795902611) (lf 1004413776973873164) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615707) (lf 801715503818473480) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 14362894422) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957927) (lf 7084369475098456277038) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 111057050353700) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 8560199054298754662412) (lf 2105597) (lf 2105597))) (node (node (lf 778273) (lf 7822284257551779889168) (lf 778273) (lf 778273)) (node (lf 139101174472861) (lf 9298167919530025418806) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 122610311200816) (lf 942181) (lf 942181)) (node (lf 3211569) (lf 936846584397053988) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 990907372917112868) (lf 1138821)) (node (lf 1826959) (lf 10469212184) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151800) (lf 8265096213702441074752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1044957721042681906) (lf 1892455) (lf 1892455))) (node (node (lf 92368171745412) (lf 3449251) (lf 990906273405468720) (lf 92368171745412)) (node (lf 31338833174537) (lf 1008923970718318616) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 860290892048072712) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 990902975072010314) (lf 16175194321) (lf 16175194321))) (node (node (lf 114908697043081) (lf 11275624488) (lf 114908697043081) (lf 114908697043081)) (node (lf 62126769446953) (lf 8855220874082240544808) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995510293) (lf 860285395295158292) (lf 51132995510293) (lf 51132995510293)) (node (lf 1711438235534327868) (lf 8560199052099731406856) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 6107389979) (lf 1135030262339436640) (lf 6107389979) (lf 6107389979)) (node (lf 35737953443865) (lf 864791188308672564) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389402717) (lf 882810541465698342) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 909808493555744788) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 7305757421183091310630) (lf 1409359877)) (node (lf 12953329809) (lf 963862685005709336) (lf 12953329809) (lf 12953329809)) (node (lf 116561454579844) (lf 138552693194836) (lf 116561454579844) (lf 116561454579844)) (node (lf 13282160193960349040680) (lf 1044957721445335096) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7453250302387237781643) (lf 89619861536784) (lf 8117450199120411656248) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 783712100559470620) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465169) (lf 1044940126038065160) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 1044956066809110620) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 131952334995508) (lf 14161191059) (lf 14161191059)) (node (lf 133602945163411) (lf 8264979106917989695528) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804116066455) (lf 1004413777510744084) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007735) (lf 990868890009763852) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 6420223621556246741008) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 14630469684) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053717661) (lf 860290894329774122) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 8117414150532183326740) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3342675) (lf 8117414162626811232298) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 138546787024920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 9298167932724164952142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925291) (lf 1004411581708681284) (lf 1925291) (lf 1925291))) (node (node (lf 1171471) (lf 89620666875928) (lf 8560226102284798001212) (lf 1171471)) (node (lf 15772016811) (lf 7822257242551085383708) (lf 15772016811) (lf 15772016811)) (node (lf 1080987069898670224) (lf 860288693293219852) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 828737101985251336) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840614172431630340) (lf 12885426211) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 8265105207707556298792) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 122607492284452) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 8117396131735627300876) (lf 2023647) (lf 2023647))) (node (node (lf 103914386137229) (lf 864770297587728400) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860061) (lf 1135026961187029044) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 108864469516336) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 93461709930532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 891816085010481200) (lf 13355901063)) (node (lf 127004935774343) (lf 13825064984) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436432453) (lf 1004379691844468744) (lf 5436432453) (lf 5436432453)) (node (lf 16175194343) (lf 909835989198389318) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 819744752848519196) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 8265069172313467502620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361344659) (lf 945832893937762316) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599027) (lf 909801896485978120) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 102266258800686) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 115461539381284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 81367081975828) (lf 2105585) (lf 2105585))) (node (node (lf 188431) (lf 116557896908816) (lf 188431) (lf 188431)) (node (lf 532543) (lf 117660227125306) (lf 532543) (lf 532543)) (node (lf 942187) (lf 860290894866645042) (lf 942187) (lf 942187)) (node (lf 3195187) (lf 990893079265738788) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 828753594659766310) (lf 1138823)) (node (lf 2214830097) (lf 981870486713761816) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 882806688410271800) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3391869) (lf 6936804531906789441586) (lf 2885787659)) (node (lf 26940786647049) (lf 1080987063388209176) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858267791) (lf 1004410478170505224) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731804368) (lf 945870277333106768) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7674566190327676371080) (lf 1080956280485314600) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11216124826914795094032) (lf 954855485616848936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112149942421) (lf 828743701672427540) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599005) (lf 666609713080860684) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698127515) (lf 783705503086870544) (lf 14698127515) (lf 14698127515)) (node (lf 12416639145) (lf 1080963973643681844) (lf 12416639145) (lf 12416639145)) (node (lf 6241820701) (lf 909832139229970470) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 7231952420594004721684) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 8560136018197622521894) (lf 2483134469)) (node (lf 1335331) (lf 1134999473395925016) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511682) (lf 138552827412566) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621357445551783976) (lf 891817742196850748) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 15944059559941) (lf 819744752043212816) (lf 8117477220718175928376) (lf 15944059559941)) (node (lf 1044936279962468488) (lf 9297942725255005323292) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7584096337) (lf 666609717040283660) (lf 7584096337) (lf 7584096337)) (node (lf 16980533461) (lf 630578717843881992) (lf 16980533461) (lf 16980533461))) (node (node (lf 14161240211) (lf 12215148598) (lf 14161240211) (lf 14161240211)) (node (lf 1089971177395601554) (lf 9298023796645367906344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553853078) (lf 1004418175557320724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 909407) (lf 8560036924712169029644) (lf 909407) (lf 909407))) (node (node (lf 85837127663780156267462668) (lf 7600815242275805528080) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001260044443) (lf 981897974504865844) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135030266232520860) (lf 891817740988891178) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522845) (lf 8117450179329202356244) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3293529) (lf 882803388063301680) (lf 4764803079)) (node (lf 25841275035655) (lf 1135007169977434136) (lf 25841275035655) (lf 25841275035655)) (node (lf 7181393995) (lf 8855446078252865290324) (lf 7181393995) (lf 7181393995)) (node (lf 16846250155) (lf 936856487451033668) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 105564055535640) (lf 7674755369545411149892) (lf 5301723143)) (node (lf 8633913991695749628042) (lf 7822284264148849655836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 882810539720867852) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577798329) (lf 990866690986508296) (lf 16577798329) (lf 16577798329))) (node (node (lf 85771907383428) (lf 981890282822516800) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772796967) (lf 9298167911833444024360) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 122608163455012) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1827007) (lf 7674728317161321299980) (lf 1827007) (lf 1827007))) (node (node (lf 6936696433977169445004) (lf 1080943082922737680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570810909) (lf 7822257256844736544822) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 122609103093808) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162411) (lf 103358119936036) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 891820483057057840) (lf 13745036271623)) (node (lf 8486322024707362447522) (lf 15033171992) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5033730061) (lf 105012487553032) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 1004418178912763974) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361882121) (lf 13087506460) (lf 44531361882121) (lf 44531361882121)) (node (lf 855780147877691534) (lf 9298113862040845713436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 1004423672578670604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315739) (lf 7674647250169005228040) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301653) (lf 1008919577168183374) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 8265006131814288850990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 122610311200804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 936830091722522644) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 131951059927056) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 9298113878533520130106) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1004410480989077554) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 936852081955274788) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 936839987327270950) (lf 1204363)) (node (lf 4362346521) (lf 783718697226534936) (lf 4362346521) (lf 4362346521)) (node (lf 1614019) (lf 119860592590926) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1004411580903374904) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3506557) (lf 7674728338052042227762) (lf 10403029131)) (node (lf 57727112224777) (lf 7084306414808068325404) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 909832137216704520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7718199347) (lf 1044949469739343952) (lf 7718199347) (lf 7718199347))) (node (node (lf 936836693155217544) (lf 1008901984982138926) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 63225610018867) (lf 100066832859176) (lf 63225610018867) (lf 63225610018867)) (node (lf 14295802005) (lf 882810540257738772) (lf 14295802005) (lf 14295802005)) (node (lf 17249050813) (lf 7231790286609372577804) (lf 17249050813) (lf 17249050813))) (node (node (lf 14698111115) (lf 954842291477086224) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 12885426228) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 945847187588923430) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490065) (lf 7748461254658811691028) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 7674755353052736733222) (lf 4630814725)) (node (lf 417827) (lf 1008901980485435416) (lf 417827) (lf 417827)) (node (lf 98531217821735768159698950) (lf 131956428636256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145129) (lf 945860937725395004) (lf 16175145129) (lf 16175145129))) (node (node (lf 86321394720907) (lf 13087408144) (lf 8560280143281303289912) (lf 86321394720907)) (node (lf 58827831894059) (lf 10469408796) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353743) (lf 122604942032908) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986667575) (lf 8117197971152999383048) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 1080963977066709046) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579237) (lf 119858042454056) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510272537) (lf 1044916484390510612) (lf 6510272537) (lf 6510272537)) (node (lf 2105583) (lf 909804095509233676) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 9297915697060171284496) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 981901273039798324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 945849386612178986) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 91262686642212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 882806686598234160) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 1135009369000722456) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 129207314800843) (lf 9298167937122211463254) (lf 129207314800843) (lf 129207314800843)) (node (lf 2072811) (lf 945863680263340100) (lf 2072811) (lf 2072811))) (node (node (lf 11745239183) (lf 113260637044760) (lf 8117504248913009967172) (lf 11745239183)) (node (lf 1548429) (lf 113260167282716) (lf 1548429) (lf 1548429)) (node (lf 102158438020455122562727954) (lf 891789698409218060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248886969) (lf 6789149491433807593480) (lf 17248886969) (lf 17248886969))) (node (node (lf 954848892909928580) (lf 13825761358) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633159703) (lf 11677368366) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 108864469516324) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 8117459182130410602508) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414155484147122316) (lf 8855256889685120040976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091067) (lf 123157516910646) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005126304) (lf 122609505796144) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359023) (lf 114354578391076) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061028098481635332) (lf 3342697) (lf 1044942872669356080) (lf 9740061028098481635332)) (node (lf 1384489) (lf 1008919572671741976) (lf 1384489) (lf 1384489)) (node (lf 6241787917) (lf 105012487651336) (lf 6241787917) (lf 6241787917)) (node (lf 8855513644349823500462) (lf 1044943978019749958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907356971112272592904) (lf 1008895937198424092) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8781505959233624260750) (lf 9298140883638609985564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 105013292859412) (lf 5704933445) (lf 5704933445)) (node (lf 16846119099) (lf 8117396129536604045320) (lf 16846119099) (lf 16846119099))) (node (node (lf 3825410069) (lf 1008922875703066708) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 119858445107246) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555816989) (lf 105014500917286) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 6789149498030877360148) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 8265096187314162008080) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 909824987639660594) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 936856480001851428) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p32335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441e122910689431734250449f8b9a127a252c5cd09490dce1fd837286ef0fec1bb437987f60de21e0c3f907810eee1fc83ba87730fe41dc427b848209ea13bc24104ed09f6120827c866709141994337848a0cda27cc42509f113ce21284f284eb090413a444d8842113229cc5cb0a7114de2e585368a6b172c29a437187f60dc21bac3fb06e9440e07191028677091419d4335848a0cd219cc24506710b5e12182d6889f1084227444b8842112a223c421088d1126210844888d3108c234446b884611aa27bc42509ed14c62e585308a67172c299440f87ee103a206c3f7081917762e385dc8aef17242bb45738b9215ca2b8c5c90ae115d62e485748bb7171c2ed45d98b8e17622efc5c70bbd4806210920089e3109427851af845646ba89bc5cb226d45ae122916aa2870fec8a15213809210b2908c04b1095483e3398696a41b3dbc0be8ecc8f53223c3d442fb84ea09ec31082faa41704bc0af520985ee039c06f80888f771eec0f95207807a10a23fdc88f0ff548160348210a407067c0ad520180e2189c22751ff81ce038c0144429882e10a28fec5a90bb947868fe91e114520e1458f51e1871e47828feca6117b20e1c59851fb87fa037c0b051f9833e036c10847b7903a1eda8fbc6f507753de67bc90011eea1414801442f808a10ba8fac66f0cda181a8f9c065008602228f8c417007a053c8dc8428a3df064c06181d6a3db108c32c8606877b0fe41de51eb825e13da8f4d1e523cf019413d44f18b92172c27851e58c4a18843ac500f85960eea194c23f065113d6212812f09e93dee37a83bc9ef3403c7bc85031ef5403e2878507201d10463b68410a3c7109427a51e194a20e0c53051df8c22015c319807f23bb21f43c7c8630f1d476e120861d04ed476606882f0877f0fe41df51d787f21bd41df51d5832a07728e9c2290192046a17ec3fd05f947461fb822b0819473e3048632858308f404b82c0a39b0be48e5c67b0cee181a8e4c5250a9110563bc8414a38f182421450db88fe11f423990daa38b3e1c0be8ee8a3871d1439d86e0a3830fe435186a7078146fe1fc86a30d4e0eea8dec23d01360b1a412c863104946ee899814e8f4b218c3d251b9904e1e9e40887a6a36f17d42fb8700a213189c88446ef8c3a1bba8dac74b0e8e1d141388379040e0bfa8d9c7790466104a8d8c0df023546be1f391ad8eda104a8d5c75f080946a62df8761097a174a8d3c22f082543d606480c321ea01a401451a58fae1f0a8d1c6ef0ece1d628d0c4210b9a172c227519f846246222f0c7790bc11b7e36b86df0eb11fb604d82c4823f22443f64119823e07e408c49c5860a0c3c4e245e18b8e08cc2f0519d81c2045a8cdc6070d66198a8ccc13909f10d8e1f98362a32f1e2c410519586ce4422197c02922220cbc1ba51938146119a8c8c5cb222600a40c88210a31f204c3efc8a50fbd46360fd820d022d462e2df85d303621ebe43386f191321eba377c6f10dde181a8c4c0df0239461e7ef901f050a3bc213cc24104f146160518468a2130904884518387ee1dcc1ca8414a3030fdc20a517f83d604028bec18d0ab11a2e33483050d1545ee334825505e1128e2e680eb094545e6051846aa2eb16fc11391750ba645de40c886d90de21b28bac227081145ce376818f074d45c61fc86fd0cda1d628b7c5c70b5617728b6c5c907f21bfc3ac516b8d6204e419b516981be459e117811483c31a84361860683bf077c0fa81e0a2cb182c12751638c2a017c21e5161850a457e126915d80fa456e3e2878b91261e2a8acc10f0119455e0238156a2ab011c8a9c1cf02ad454637a8758a29f0a7c126514d8efa207a8a5c2990499452611c803704a1451e0e985b8a28b0acc04851438da205cc1ba51418d02132a89fc017001e022a89ec1d102b144ee348868d0eb144e635786ff067144de36881730a6944d60a891338f921e8e44087a2a26307cc42d88990f7544be36986d90eb144b60fc81f705fa1d341bb41618ce60bf20adc6f30ae5024e0b0801102b50246049800d012144ae2e385e0a24f108c8935129a246055a893c659015a11a2892c6fd0775448e09581290421128e33e84a2a2430ff417d511d8b9a19f425350f58376071406182110252090406680290376071487a510180de00a243cc24522011f562e684a28f131e243ea48358fa620c643188309053224441a477d8efa20a2002c0050002184c130484b883e44723ebc8910fad1e0e3c1884a9057184421d47818f0221e23f7c78110551f463e888930fdd447e44987d0a23b147c21742f787fa0bda216c41f0859446e3e888930fb11f3e44887ce8fb722343ed51198c2618ca082c105222f21ac3cec8870f39445611480c503b1444e0b68171005144460b7816b0051443e2e480e101ba00a427485730ae21954234441387ee104a886c6f3032e15ca885c0d1060e040a884c07104f5101e1f78406a20f04b419b5105810a021c01451038e861cfc16682faa20304b43538336a16f44048578477216d440623c848121510076120801d0bf209f287fc1f904020772126c239049943f687c90fb987e12e44fb50f9896e12b461050f780d243d60368210a1e7012421850f1808e057a7dec4ff0a123ef2759d0f11d6600b40188f169d6743c476180371d6543c6017803500763ad2877c2270809) (ReplayFast.packedGroup 6 0x4b863de8844a5bf066c10852d58726460439e873f25a94b7692681b4a5b71ed440552d983161ba492781b4a2eb21ac3989174a433164c90c52d7859a4482969c26505f20bdc3a692d2a5ab099417e92d3840e0dda968c25506fe405a942c3db25094986165921d81d6487209fc13f24c149f6116927ca59f0b4c1df52cd8086471c01452cb84020472964c623089948be113922ea58f3c4c76a82871dc54a262e9911725114b1642d8866a587101c0da92c18f6a206295fd26d08514af633380d30f4116b63b585aca5771dd489552b98ce249e2942d2850596104c0fa81f925014ade3a39250a56b1ddc8d352338ed648ca959c1910326441293fc18b24fd4ac60c88193005149fe1e7927ea35b08bc8d652af90b620f2956c19523ad4aae0c8815303b54aa67a18f3d08ea3cfa953c45310761222952c2cb05c14a8e3648758a543114c94fc66b09114a763558758a53708ac94cc77708254a5e33582eea52b18cc949c7810f894a0e0ca9282a113019c045507da0fa120423c9078a0fb41f423b9088a523034433487a0a51f0f543af8406a51b085c945d28724b70f3c92d528981a20c1c08052878b261d742e9528585961cec39f83bf04024942345c86b110a1e7443287df06220344334868b11320a4c081528385964a069288747077d49fe37483a8a4fb1dd42ef527b8ebe49da93cc7770d2d49de20392758e1649ce4408814a4e303848e9526f83d648da936c7cd104d49ae3ef8798a4d31bb42298558a4cf0364245526589521762931c6ff0aed49860c381b2a4bf0b7c08c525d818e0304014525b8dd2164c3ae91e8a4b32204384522d8cce48b292bc30701a248da92ac047019948de203923702010cc637c819906620f0291dc669061248ea929c0df24a30b2c890523ba476222c344523f8eb6166c0c686e708a61c2c91f85588f771bc43dd524f8e1649363db88a0a497037c8e9524980ca09e2923d1e90ba545fe8bf81b48b5b08b42d685dea48b08b48955243832e15d2920c627089948fe408889ea47b1d3429b523b843248e63b18406a46f1e7c40c523581be4482919c5ad244548c63b28406a43f037c90f522f8eca101c8bbd1770ba548b60698488a45741f423e8f42a45306d43d785d29117206c445522784621772912c2312255488e11685dca443174c4368888a43f19cc890521d8cfa448290dc66b05e147f63c18822a3f311dc7ff51e98e1647664408866a39b0a4c7f1441587ee10528e3c06100c60842082c4bd020a46a2439c1f310e51e8608086890f42222a8d5c6710949462e00b8088a2fb1b9c447517b81a6040a8bac8850d11459633982f8901b2034438516182721ac419c5159801a00640af514b91021c3a896c0b1023143d602390f4a21f036c887432f87f60cba17dc24105f5442e1fe91cca1df09048f4500f8436462a4e2c03122c122ae182917a91530fbc8ba48a78b8e47f2452c5c923f1228e01991c691330fd48ec489787fa403a449c31113891bbe12086ee91230fbc8d547ed8c8e1fb2447c5c122f922360fd912c90571064415488784724592437c04122b1218e305914a864f08fc193424984720922204c3ef08110bbe1fa82ee858708f416142c7847a0b1a164c23d05910b1611e82c488bb106c22e485f8446442a2e9c5bf0ba510de20c8436887b106421e436587e60d92131c23b04c5097e11d825e84c308ec130425d84760972178c3f505e10d861f98360874b0fc41d2424f8472093a125c2390495094611c8250865708fc195481d87de43ba202c3ef0809100e1f7840289bb107426e4439883210e221dc419087510fe20c843e89b3107426c44e1883a138226dc41d09b5155e2e085568ab317042ac44898b8a12222aac5c10aa91ef640e87bc9037207440d480d903a20323ffc81d0ffd1eae40e87aa8f4320743d041f390de07ca3dac86f0f69210e4378842902321bc42f479f90de1e7a005c81100151fae40887ea8f9b20443e6479190221e423c2c8630f09215e43188568f2f218c3cb484d90c62132442c8871109210644388408fc3221c3f047f5911e1fd2440c899112d216e44c885a9073226441c4805913220123e0c8a50f811e1e452878690b3229442c483b914a20ea401c8a510051fde45287f690ab220442a480f9102203a400c881100120de44688368fd322343f448539126214a3f3c8930fcd17ce44885f28ef722443bd48479122211a39cc8a70e7121d6455873890e722a439c47c191461ce22f9c8730be51efe43a85f283e71efc0f947bd8f8207ca3dcc7bd03e51e1e3dc81f280171e1c00547858f0a002a3bfc77f00151dee3bd800aa433086c2df85d310ce226444b92178dd21c221d3c3f1074d0ea61f883a8891b1714246448b8b8a122a26fc41d09bd3ef62868fbca407172490151f787f247da217c41f085d056e2e4815a88230fdc2084415846610528f3c24123cd43ce20f90f2a3db090c8f64f7b87f23dea8f5c42523d546563139194a35308948d451bd8c8e46f290ac22f2361464e2119192a3331ac48cc5179884645e28b7c22d22dd44e61229138a2e70fc48b95185884646128b1c41922c505861fe8160a24b0fe4892510d8b4e443217cc3fd05f10bfe1fe82fe894f1734253456f8b9215ba218c41f086110ae20f842a88db108c23644678846119a232c42308c9)) (q (ReplayFast.packedGroup 6 0x38fa9e3c03f0e461c847088e430a1210a49368c8f278b0aa49b04e0584fe4d8413f83fb07ee381414c829f18fd37e69df939b1bf238349e2827f053e4d8464253c5807e4ee412653c3a57e093a9e0c03f2772093a9dfc3f907f60ff49dec335066617dc00c827c9bf30fe41fd8df8a6c70fe41fd93631be537e69b18df8a777028416b53b98f8a1e049bf53b7a7360fec1fe860f0c2209f40328c98a76b18449c4c031271149b6018926ca7670fe41fe93b18cb202b416b53afa52618c29d6c77b0f86093a8c6c5f508d10cee660918d08560cec21653ab8f0620ba9d4c60b252b4a5444353a781ea457a9d2d15b04994e863059389a52a09328a0c5c501b207ca702c39b1c5536ee3c78d3182fa01fa64fc123068e4e2219dc4fb27360fe41fd83fd001a003c008802b00960114024827504fa09fc2fa85f70c1e187419d93a1193e39fc64c8d251abe37e4654c60b02460d1c12687cb0f4a05f40a74c9f993e34f46988c7119fe182c02b824d0f861f2c3e2877d0f1e1e0421d807d0c6212140779140993f0fe41fd833b09f6327c63b8c8502460d1c12487cb0f4a05440d4851b1951327e1fc83fb06760ff416b939d08d6327c23c8099274a08e402b841907f20fec19d8dbb0efa1dec21e81250246148c27c8e04a74b146c6ba53a187f20ff416b8cf9196a33746658c6b19764e841a3805708d2221c242882b8f861df441553a3812e049c9cf824c9b771f0c9a9824d068e182c7064c9f9a5639bc6dd8c9f1aca37f420c823d012e015c1a38123273e4d4a9d0ccf9196a33746658ce318d632ec6628419047e0d1c09180570136221c9cfc7850f954636254820d0eaa4e6c252874303f610b40228049231a44ac987d30f184212bc4fa539d8e96080c28a851b0ae54e6e1fd83fd2733189c038827ca72f00ec1a6817b27114e563269178a727022c9c8c01701994e2e0c0807ea3d74afc1284da78c2210da6d1c55b22f13676033844c9b2f146c8794d8f87f20fec09c86b10675362e32686629a87130c08e4cc19982350a6c1cba7060e2d925cec3c7173935fe28e81d10125341600f815c99834d946c18d7f068e0d0c6828d8b1982361e1fc83f726d2024a660c1d3039e368c66084812422363a6bfcd870dba35fc13f8da70c164e2c6c7803f110e1f2c412842909f6143427f85091a0a36746d1812f0d4a47ac2ad8d9708ee33049c7c1d121e14e363528ac58e421aea55dcabd15760f24562538b9afe4dc415a5389829e44cc44353878c22015c21e538580764e0e0a79133049d4e063a187510dc14dfe30891cea6fb1a7c09384dca6d72d7c1848bb29b0f4dac6c3537b8a324de6097815ca6ef14340a7537594964dce524857d149d4dae1fd83f726cf2e445238385173d35fe1fc83fb1afe4d8c6c14d7f9a860fec1fb936707f64dac1fb8b8f16220ff46bf8b58a6e30114216536b87f60fdc1cd936aa6df1a948f5536ba6d60fdc6c38383a6de0e0c1c38a44a6df28841c28b12a6db0fec1fb839aa6d7350c9b28d8307f60fdc9b3c33f26cd4da635c83eaa6cf0e6c6c34d7f860235fa9b2c3f907f64d8e3538334a6c30fec1fe935f80ca09d297dc66925f54aee25f92baa357130c8d5535d87a622421f8c3f10dd21f029add35b173e0f245cc535b879a0f4c5f45359879205a435f831d06fa0d8c44887f7102548de3b18223062648da9abcabf176a0f3c5cc526da4da09329aac24304820be294ec6af25394b5e01491ff25ad4d4e01d8248a6a302e410b81b4a69f448417e82cf04d2181a262c231098a4aea9a6c64f0cc54a7e06c929ea3d315f4373875d04364a1c1eb91e8a20308440999100a697068437f8572a693036c06e8028a68f16ac9a2c771244502d605a818903694d0e0c586e9074d475e1ef91d6a6831b3c1bc533f8ee24cf6265912aa6770f8c2095339845e4cde1cc9328a66b164c0da53338ff6201a96cc59b25b14cc63e687bea65f0a6c7f1532d8b264b62995c60d085147668ec870ea6531dcc8c052d9879e4b62993d32726523fc414b906aa6530a9414f8fd4a64f3ba478082991d9d28768898536826f15f450e4133826e04cc1084aff8b1e16442bd8afea64b0114047532389c614c2990c58f0b22287298fc4a7098d4c762c785910b122bda98dc21f07a61d7c1c58404a6330fe40ca8210a62f16842ef5315832a0efa989c67d01d61292973c16925cd4c464028814a55b0f849565231844e48c2987c4ab097227b27bdc1951ef545d62cd875b043612dc9439175248d4c3610b875b01724a428bfc2170f3e1ed48bf52bd81a6085c2599287222f445c08047fd8ec2089495e47b982d21afc0f987fd06c503ce271853481e3062c1f8821701e606bc07880f50f721ea40c140f38f621eb43d4878701e6060a97ad2f503360cca985c2dd077d4ba633e92e8a6130bdc1038378a5eb45ac97a8334a60f1de42ee530587c646ca981c1e903054c060a0821503654bfe10d84b7250d4bf6373870aa5f70c2c34452f9a5b606ca97bc3db23654bd63578572a5e7010c04552f1908221aa0c8c19102a607628b9c31d22e54bbe18e83a68fff05a43ff52ed825a0cca43ac1730a6d1ffe2e183f10d7e0c741b187ff10e9491e3ae9246a5d710942118570a5d303ac17e52e78d7e0d8a972c8650ba54b8e04588458032055a3d5c7ab1089) (ReplayFast.packedGroup 6 0x4bc5eb815f0a1207446ba4d8787f22e346aa93651a9a32ec6af8d47073e00741fe8bbfa7262d6a5c7c54f177d2e3616f8cba96d7073c6c34b5983aa2ae639283ea909b32ec4268b5915720fe41fb850907d607546ba4b5996b2353255ccd4d15722d666aa833d003a0d5c1fd83f7171e10046a44ab98a121c946ba4a4387f20fec1fb8b8d171e0f1c55c484d9a9a00741ab8cbb07f62d6467f8b6b172635345ac8cbb19fe2dac521801d06ae1d0c0fd83fb0a3214746b785dd0d3e049c19487f3109a137429f8bde96d700741ab83f907f60ff41fb833d1aaa073c1f582d91a8e352417286b916d5290e00e835707f6290a5accb5919754e6e12f85eb06512d666a48d4d068200741ab83fb07fa357c6a382e516b14e4e1728d48a6ef1f3c130536b80824e4a95fc011003e03328f1c2811b910afe12d82bf0be5465e00e82530561456e24784ca9cf336c4715c2e51b91357e1fc83fd0c9e4eea692c7cd04953456342863099c705fc0a74c6b98d600cc0168cd698d7324c01c8c6a998333149d98ce2995f18443184c8586160c4c51d4c71a2b64d4a3c9c6a523c50cee28f815c82f70fe41fe8dea803b33041fd83fd06761e4c8ed82ad1a2a05ec638801d007e00cc63b401d87f60ff430e827d0032005c00691db055a32146a488791a9a32bc6aa833d080234946af80ef019a074400e4d5f9abe0fec1fe861d04fa006400680c9003a14740ac401d87f60ff400e82410e96080c6ba84751aca4e5432685730d4a181a6afc3f7139d34966a4840118ee08340fd83f7022a39e44f24caf9c56055a642c3fb07fa187413e8019009e00348ed827f055a18346578349067e4efc6f78c851b82055c0e793a7199532be30683fb07fa476c13f824f0f9620941fd83fd0c3a09f400c800d27960572638c17b1a2a0fec1fe91db04fe0ab49cd8e4b1ab2324c01888791be60cfc657824882f734541fd83fd0c3a09f402791db04fe0ab46388d591926347c018817b069a01fc3c587c5049131c61fd83fd23b60ab430e827d0032013c13f939b1abe183401f919718e2349495f824f195f1f2c3c78181195d4afe19f93bf1a1d465e01f860d069a093c3e587a50f1e14340bf814f0246363c03f8c849b1f0fe41fd83329abf0fec1fe91db055a09fc9cd8d5f18ee33fc019817b195e1e343d18d8f26ee0d049df8d4c9b1f048c0928d4d1b1e35ba753c1d1019939fe04b80991b624ecc7284e799a9203d465d4e6f807e38de95f824c9c0b00cc214919700f937e601f93c29bd70b8432782d69b771a4c6dbc7271b1534561fd83fd0c3a09f400b804f001a476c13f82ab055a4e6c6a88e151912183401f824d0f961e3c03e8db701de03341fd83fd23b60aac1568c891aa200fc13f939b0c1a09343e5878f104a10a46db8d1503a214247144d1587f60ff48ed82ab055a32246a8803f0c1a187413e804f04fe34546dd87cb049e0d1c9df8dea9b6f386c6e18ccf00ae36da6e7c78f195d1e4e19d879319bb337430586091ab13376734860d1af11e4e19d87931981323e2fa866296eb0c4c1858b74962319348c24793991e1e4c6ac9381278a4f4c63b8cff02fa291a1c1c383162132be02b807e99334dac5cf4c8f8f264e6c1fd83fd191e00ec64c8e4b1cd24e8c3088c9326c201949e2827f1b9209f470a824f0bea1f243e2880f0f02381438187230e4238c466e8e629933323c01d87932736105c6578e7f19320a7c12787cb104a14344514c9980764e6c1fd83fd19324edc9b08065278a09fc6e7827d1c36093c2fa87c90f8a203c3c08df91c0b198c340862e9bf31c0c39187211c6e39e466ec1ab08020f62657cdf919ba32bc9e0827f053a4d849b68c88995f00ec1fd83fd195e4d84032827f04fa093c2fb87cb104a10a427d850f0d761c847564cdd824605f428691f0991f1e4c9cd93c91c0a33746478d3d04121d4429b8bad0a4a4f547534db781ea01f2647c03f191d337603a8df9007e105c3c9939b07f239fc692829f049e1f2c41288a309f633746db93d106f64f3473793c6a7a34e6c1fd83fd252a38dc39186bb057217dc13b529587f239be1cf8b9899bb0b749d98cdd08ee39ba702d39b27a2381494a8c98a7a34a546574e05a7924f0414e8e04a79339a49cd8e4b252a324c9d1c031191d4a563a18751278a1b82647c611053e4a523c9d39b07f20fdc9df87931c9635646f9841904720d0c1a3833f1c62381468f8e150e464f149e483eb192614640e782db0062015c72e8cd7274636c23c9d39b191e357c9df8d4d27a235449e28c7700ae00cc11f841707f20fdc9e98cff02460d146aa872307d6069416d82df1a92351c65d809701ea1dec3c980bca7a74e6c6af93c518ee015c0198d790c2208243a8853727a61c846ba85090852207c3be843d0a4a35bc9eac6a5025e14648f153d3a736357c9e28c7700ae00cc6bc8611279a4f2440f85190efa35bc292843ca7a30fe41fb8341067a33fc6aa872307d638ae0e981cf1aea120465d4c8fa73600fc6fc8343068e0cfc70293c7191e0b6c16f824d0f961f143cb88250f024f449e993c51c564dfc70d53d3a79a31c29e8c3f907ee0fac0d293cd196a342468580f5279f025c05e53cda7924f2e27d8428a7930fec1fe86bb0bee09f4936c00d00320572647c03f1c224f14647926d085213ec27f86bb0d4a))) (q (q (ReplayFast.packedGroup 6 0x5343d18823265635f206bc4b71501035606a80d70ef529262e485cd1c7e3a545248a9508a62a0a524c7210a0b171c2e48eb10a0a2a6475885c70b92141409b8a4907c629641ee83c3150e0dec52e8583152529763af857d103a297440a86e911021c1a52cc5c70b9229a42be8a6694933ac42e385c90a0a04dc3a4874103fa081472481dd14920b741e683d308260efc52c4e0fa4e61c1a54cca950af62a62524c5c70b924dd2282cd7d1c5e0fa489a8d411d6229241a38e0f24ee3aac28286b91427171c2e48a12a4ef172c2e48e78a26b3a0c1f48e2f83fa08147248a491c5e44d40ee80471afa0d0c707812d24df1ae40ae51359c5e3a0e35c80929c5f392475885c703fa08142e48d4103b606ac50bca190af6285a543ce2f149104de09b8a871526164c54a4a878afe161c54c4a13950e2a242bf8a1294933ac42e385c9149615ec5244e2f9c5e3a0c6be8349069a0cfc7248d411c1e1a9c09683dd06713a0e89a8d7d1c5e082c2e5874f0b9a0d3419f8d411c1e024c43c851906ee480475585251d05490671f8e94a3d7036494b51b9a37205328f1c54522a3214c410513d841e07f49b89213022944d62e685cb14fa17245468e3f08a63a5283ec02d01ea39769d280829bdf00342164cc999fa18246f78cc920fa397421488270f9a093465f511985ca098283ec4fb09fe13cc6784cc9999233f26f7ccb919fa143401e8609085220843c08cc91bdd3e3e39085b089e7172c2e484f289e31a942784ebb83ae16ca279c12f09e539e62129198999332fc14c8cc89cc70d541944ce199c248046614e5d807e32fa71fc5c90b9a38de32684649c57019c2244def8c12172c2e6937f19c2480488c8cc29b5f1d743874d878b3612ec05c82170eb60f54189926f258535d637f81a1077d35be2f184289abf1d7c37392769aab41f49544d4d9e323e3c23b8f8a9a3709041594d0f80e2490209bca17026e2862684c515085d33fe3b786e08ed31da48a84ced852218ca662c05f04c1330629f8bb0996b1a4c331864b0c921b7a5f5c61b08952efe26e800908792e4e14c93ae971f17dc13d4251869e069c89a8250971b19342344b718cb211aa5b0d29304992d662d881970b752b3e0cb8576958344dc19b443b8c22015c21d4ab986ce09ea521c6110c6521361b383368fe3005c23447db806e00c475d47bf85a206741dc42c38f7e094212dc60d007e332c12d8343067e334c667832b19e614241618e368fa3183401f824c85870fec1fb827f07350afe140824c84b70b0c12d8cd3065633cc3e88cc10a120afa3e8ccf30e96080c228857526de33b42818b8e86570fe41fb81d31571096e306803f04a21f0c08f825b064a142427f8cf3271a33b2192c03f0c1a47aa15ec03f2655096e28c851d19da33cc34f812708ea0cac1cf8cc0812b0c7c9b2809504b60af419282c306860d1c68d43258c1a00fc27d8d0f159e37ba161c60d007e13ec8f542bd863e096c306803f012a4d9416f8ccb196a048c1a382bd2266094215ec4fb07f20fdc15e425b812a0c7c9b28cd705be096a15ec151034a4da212dcdf3003a347c12d83571c2a048c1a3803b1c620af412885e50bce357c6d8839f26a60cac12a87f10fb60b0a15ecdf31a3e048c1a3803b09f61f2c3e287a50f02053c9b6827f003a05f464982af19ba4464734425b803a478c1a3803b04b638c4124812309f61f0c3e5811f0f4a0ca40a8869f035639742888e6284b700ec1a38123003a0c9426f4095863e025412d82bc8f7f047c3e144df89be1f0c12785e70bc60ca43e8825e89bf1f3c08f939a864b0b6473c42bd99ae4d946f98d1f068e0ff415e8b6105b236c4715801c857b347c28584df1cc5096e04a831f05be32d4286936519960af46628123068e183401f8417003a0fe41fd83fd17262e6c5b0832504aa093c3e187cd04b50af609183470a1a0af23c3c78710250af600e83f907f60ff45c98b9b057a2d82287c21925850af615e860d007e105c11d825504b24eb215fc60d007e105c15f4321824e0c8215fc251057e1f0a26fc3f907ee2d62190c69f09bd025618f9365012a38c4669803f0c1a37bc68d834706421f0c20b8d5f1b5e0afc283850f1c7e4e3472142bf803a08ec1fc83fb07fa2e4c5cd8b61064a0afa190c01d049e0a046e24095863e4d940fd82030642335c6658cb503ae00fc306834304a21f0c3e6809484b7007411d83f907fa096a04ac123082e290c4268095073e1efc6624095882e007411d83f907fa2d6c12c877b012a05ea3dfc01d04760fe41fe83f7064a0f1c5ae825b84b609643df877b0c86025416b484d8a1a2b02190c31f26ca0c849b28df3068600741fc83fd1abe36c41cf8e2b16b50c861fc832116e2343c1a18b9b073e21325b8c60d007e2b3e1a791ea86430c842868d0e86430c84286884d9abe3422190c34325290c7e9b28d4d19762e3418f8cff1aaa0d1400e83f907fa357c6a3839f177d0c7e9b28d59197621345c68d551aa235346c3831f073e357c6a3431f9ab20c8418f874303f62b3c28c851d1ade35d42ee81271ab200741fc83fb07ee0e6c13f86dd0d7235e430991cf10ee211c26f85830af62fe2567cd5507f20ff41fb8b7117d60f4456780c913c60c1c6a44321808e13ec27f85091ade35d4097913c863f011c1fc83fb0d3e0c7c1908d6f0a32) (ReplayFast.packedGroup 6 0xbea32cc14f0fe5094611f85f70c1639b4161803b04a2115627d84f10a0239da161c5cb0b92048409284f91ced08fe11f8bc105864a5219dc1250a02338a11fca871b2a01940a78753041e082c3a7823f06360cec6b4837504f609f413f8d632242182c19f86591ce6106c34c81230076093c3e187cb0f4a209473b869f08aa17ca412c4f109f6338a34cce6d05ba338219dca871b2a34ec6b1833b1b2a0aa403285cb0b92182c1a3803b1ba60a6412787c3023e2ae434c869f1cee13e4008808e8fe7182c14c8d152526093a19dcd950c563aec22b414f8c56183c30986110676377c5438d95029e115c3f98bc1104a3aec6b447f38c56183c30986110676377c53382c3950e1fca0a7c6130c220cec6ef814f0c1e365452e8347069a2f041618d6886770cec14f8a5c8677184c308833b1782053c3158a5d068e140a412c14f067e297219dc7410e9e18ac370833b029e1a9c412834f14b9209630986110c1e454c2f6c753041e365471c8367066e0cd400c83ab224209f219dc6110c26178c3158e6d08ae338452e812d008e00c419d87cb04990cee75585ed104a228c19d8f8e9783172c2e691f2977b0a7c1274ab986aa0d9c6fd812306511fce6ca82c38552019455c414f9d564a5430886130bc617ac30785cb0b92053c73b8425233213cc27885150d4a4a5c7c784f9007a048400c842923e2468440f817d1b2a32746fd811f1cc5053e75592950c22184c2f185eb0c1e171c2e5862b26d2053c52e82c308ae147c5e0853f17790b0e092803b02fa377c5408d951a760d541b38dfb05860ca20a7d3691d561fcc52e86130c22377c75585e30c5600c414f824f0f961e943c7807f0012053a3f9d2950c22184c2f5860f0c562a046ca8d3b0552019455c83551bf6297409383290fe61e940a7cc830076053a731ce631a754da675585e31f1e4da49e0851d252e049401e8429104e1e9c0a881a52785363671c92011b194f0e2e385c90d7216da9e0d36909a618ac290813d0a054da67c78eab0c56140c2f185eb0b8e049401e91f10852207c42384dd0a7e2f02985c1d10b653aae308861309f613c47558e7709fe3e3a755c4fb0c22184c2788e770a0213f47368eab1b2e338294ac74f0c561d0437051f39bf648046c24e778b9617346d092011ced454e2e585cd088d377e2e585cd193a480463e4d698b96173470f92011b1133862e585cd19c134ee15491e69a5f0a1c14f8c7c94bb172c2e693688a07115c73685c90a0632fc9ca921114ba35a46ae84751aed299e3a0874f0dc1140e22b85050a06484452e8e67007e13cc752860b09fe10a441387cd10c6379a281ca670a0a182c22b8e6d0b92320c65c93951a7634bc72a803f0a0610a441387cd0b924e544318dd69a770b7c2798749040a39041a18e0726163922697c54f09fa171c2e48c291872163c35c8c3c9a4b011c3a48205025a392401480a122a60efa686cd0d067e0d246f84d0d9c260d0c6f64cc98f2220ca533c4570a0a299c30592111f1e373414c8bb78c66349443f4a6788ae39b428285c919924e54686827f05320a1c14f8a5d1bce17249ca8bb714ce36025dbc4f30b8e17245db8da11b32366c2e8854f17952ede2e685cb24022edc6e98ddf090e375a686c03f0c16093c3e287810c664a5452e84751d5513ce28c84f2976f171c2e485cd176e15ec5dc4cb99992336a641d21108ad299e641810f23e5115e73685051972340c30592131a4600fc22b88270f9a218c68644578b924e54697842908ea13ec5338d3a88ab17242e6845708aa2eda68ac60b053234529ddc5c90b9a028c2364105844a04129dbc51109e1057e00f815ea75b007c0ab49c580aa2712736ce3f1cd94e9e0968156a74b00dc43153a3898e396a954c4c71d1139b67368a5d25513a867508820a7372a046b153938c2601541498260a29f182c8a753758c16093252cc1d30b8e172428e8a58a6d3184c30892c39a8a48046b14e2f8d4e14745624d7d8b8e172428d8d7d1c5d4aa67368d2f016207f410292a903ae4b0c23b8d22a5c31c9435d52c38b8e172428d8d7ca553171c2e484771a46146c2d952978b96173430986111a0e480469452958b96173430986111b3248047395241a5c2122289ac84309112efe2f785e9177d3e3e2e585cd0c2618446c992011c9d154e14c8dcc8aa3154c2a888729d77010c1548eb180ca023a755c5cb0b9a184c3088e959b4a480473e4e6d9d5648447368e9508f239b67368e909d5734bc23c8d3a9d431e043164e9588ee399a736c4811ca939263538d41825a0ce267ec36710f114167248e6d0a0a33f423b92409967003c00f81a502ad2a662e485cd232514167248e6d153214142e385c90b9a3aac758851d1a8205f465991931d2a11bc5498ea09d57392473684752481392654c85050a3e35040be9371196538be6cb85c703fa08142e492111d752a6654c8e6d1c5e48446a04e2f953239b4282817d085e32ca6bec7250b612a662788eab09fe2a623c3c78708092a6628285c70b962a56613853f18552a4e08784c8950f019c8d04a838a2a13c2540c5cb0b9a38aa533c5c70b923e3a52ec7210b8e172428e85b08a2f145c27946598b921734056865908d9296639285b494931a9c19c45058b9214142e38a490e0616dc0d285b109f6146c28e85111cda3504755803d024a)) (q (ReplayFast.packedGroup 6 0x172496f40d58a02135a02dc21b0365012602d8a8301aa01246be8ea48093035411f804900b6053c31585250b9607f41028d7d2422115c0ec813726e232b40be8a14826f33dc01a80b9026e4dc4656413780ae05f421e8cc900f5035611f804900b6171c2e581fd040a17242bc80d50a4a48440ec81370b22161462c41378b8e172c2e48af90af62bea06ac5790092016c54181fd040a33c4736813d03b206a42e385c926e21fcc653404980b64dc4315805b047e2a0c90884570092329c017817d1ae6196430591de80932a0c6cb921101aa115c0248431153214949b885c70b96172409b8ca102fa2a342bd8a8e826f171c2e585c90a9e31642c786b918b5035622b8a990b9617242e68ea51d2214949b88cad02fa2a342298a7c80b718ac281805b0aa61154304803d0852208c42a854901aa4edc2a98455047e182401e842910421e040bc40d580b6154c22a823f0c1200f421488210f0204f42e580d5026e14840bc8a84826f172c2e481218d4a13e206ac05b0aa6115411f8609007a10a441387a7027a172c09091f1029a069406a92770a422a1450985251d49035606a8e0b068e35da06ac517034a171c2e48723026d016e27980d500ca154c22a823f0c1200f421488210f02172c2e4805b0d4a13e4008808f04fe4dfa21ac0650115016e2a98455047e182401e842910421e0402d81798a4a19649bf405b886a154c22a823f0b8e172c6198609007a10a4410878102f2207c3be814f086e10f402d85cb0b9218b433384b10ec2174c432883b0be6122221ac55308aa08fc304803d085220843c0882310aa04f42e585c90af214849bf84350a8615ec6284435847e149432c40d58aa61154304803d0852209c3d3813d0b8e172c06a84350af2116c2908a9488b7172435285cb09f2048421291990b8e05f46438c7b068e054452e8bac886b035421a93b702fa32b221ac0d5047e154c22a8609007a10a44108781103e211c3be85c70b9605f46538525024a30cc110814f0b7a05f429f862d194e318421b84dd0cce12c43b0869b0d3a1f0497240d5847e18ac2a984550c1200f421488270f4e207c27987410b8e172c3a785c90b9a29cc5388a7514de29dc46c84350bda285c06a8121024a048c70386a7109a1b8206ac4350832053406a877b0436063422d85bd0a52149463491310aad285e2e38a770b9a29bc2e48a7514e2172c01e8429104e1e443d393b70d4a13e4656812100f647c40a686b9096647a453d45ed827a172c2e485790afe14840a686a5024213e22a9c23f0b8e172c2e48a1708aa154c64b817d14e629c453a8a770a4a398435c93b714f615f47334553942e172c2e485531cc21a9427c8d5d0242004422a860b007617b451584f300ca05fc70c82a9011d154e50b8455047e13cc2e585251aba17b4518817f1c320aa42a98b189463182c092803b1457154c9c14a178c56140a32ccd730532378a28bc5171a9e0d3c6f84517868e0d146ab44f3847e172c31584f31b26145c22a865918fa05f45388a730a4a14546d045178b9617242e68e6d08ae330c28b8a991b4236642928c1d0be7114c61844f3847e053c3158609142e28ac73684571986351411c85f309e636822f9c4190b96149427f896512ce10a440f877d108e2efc21e85f3009e1a7c6928d849457285c3048455085220843c08a2b1b4a08fc0a785c70b96173431686811462307461984b1098e366a518c525276e3682515c5c70b9617245158c310af630ca515ca17047e182422a8429104e1e9c2e385cb0b9214946d08425233236140918a3114ba28ac8f84a5d8a7e05045d84a3182460544515c3471a89285e01f8d44904b000421447f382fa285a32cc0450cb2146c2184659847e04f42e581fd040a369432c8d09198607646d081a90a4a2b8a32cca991b32172c2e48d971b4a34246d085250cb117b61a3834d069e4dc46c98e351c3237dc15486a70bd91a6616591d68bdb1d4c10780650bd919662a78c308bdb0d9c13a833507564482278c4ad168d1156280845509f6135e278850d1cc111566be845488b320c43e5445589f613c428585011d4908fe11f8250858705f453842518b961734961423f8c56140c22a823f1bbe0a7c16193971ad21a6473b841d0062182c11c814f0b9617242e6862b02fa327c9c18bc1069e1a9c12892011b020ad483e8a31145628bc67084d70c6621dc2f9864308b21962128c251047e377c018829f0c1636546e985ed06ce41f42fa833519c24eec1ce83ab1ce636e443191a523791a6611f8ddf00620a7c2e585c90c5610948cc8bc109e213cc27d8ca908ad19669dd8d988587049409182c31cee1ac45e042518b9617346c6423f9502094473a823f0bea17242e68659021e338423293711ce611dc72746599502094473a85c70b9a1322128ca810d3238e46e986850e8212a431587530d2e365411f85f5029e358c3058251053233849dd8e730fe6115c01d834f0cb11fce20d82390b9617242e684f31cee1fcc5dd8bc9179a092c22c84d726611fce1a18349178233f46b446999502374c3428741095218ac3a986971b2a08fc2fa85c91ac60a6434c8e6d08ae33842798a59277639dc73e8e730a9e2d4c5e6826d055221e46b4833f17811a665408d951ac6374c032823f0bee1d5c107803b0cb20d1c1a68bc11ad20d9c15483350756) (q (ReplayFast.packedGroup 6 0xc2c5bb49a394d6268c1838a40a843267453c830b1479272e4e5830913d1507e189830b16e5507600980210199506e1e68acca83346040fb8376a82f2e0418389f4a72300349c8541597060c1c60252a18e8e1d3495052f9863a4be2a09c47509023d9aa08c3cb17d1503e27c8662a81b0c742c993e8a8171d543a981312295502616880ae9d4b0674752540784620384260811aa80b1d8c202467f8bf6180433f540382ca0d82a00c09302754fee9fd8576a7ff1a9c19b53fd81c212829fdc57509d216ea9fcc05727ef00c48af53f580da4f329f9c2270436088450653f18a9e131a9f7c229019204529f6d227098d4fae30f84469b3707dc6cd407381ba05bc039432fa79a0ad2135c26b065d287696a8a1c95a70f141e883d315a54cc60fb9330a7d3050497c4ad994d2085456c53e798064f669ec8c3ea7cb2ba41848ab2a7c730b41848b7c83730f449b492c103714f8660284b7180506be10c83d126d24b040d74ab787a20f4c55b53cd8eaa1d1c3a9873f27994f7e1e083eaa7bb194423453db81c2131a9ecc30917014f5e04f809d042126de25c84ab136d0eb609a83ad06654f4e035844aa7a30c7497353cda3ca09f2965c1f525954a3e9478c02a79708041e053c9848609144ab8df712854f1e03a912ca65f07dc99753c582c60de29e1c06302e94f060a18b16a777023c020811aa01f1644807539786f60ac2984c2430482091498453838e461aea771cee3052e3f2a9bbc6170c814dbe00d844aa6d308641e88404a69f090415853438bee17f433f41b3836606bc23f933b88f24a7a99ac37506e605bc13c5331840e0472997c207023513962728534a62f1664926530d83fe056a983c241048a0dca97fd161226d4be65df83cf03164be2279c67909e54bc61199336a5cb139496fc5350a6205c422552d5884a108429846b182e60de489b8245084a1ac4303488d87264b54132888ca5bb010404752d7848609046c64ab995720a849935199844e0f448cc52c389563092957cbcd255e3182950c57703fe14e294bc14515492abe0a28143155d4936384924d03654a5622990c8a523220441e528f89562fea943c4ab14554a0e2ca870ea4ef1fec1b1526985320a047725257a4ae40341409044a4af0a641468fcaa4770a9414582971f9945de3b2821f0b1e45dc98d4bc3828606da2d3c5a724851fde3fb8bc2a433007c00c80eca40f174c43488650ff62f0e401836105ca0e9257ac17306f12b0e5e18af515852f0e0a0814317852bd60a28af4a3e701d415a4cc9999201f28f8c7d3198947660fa8572a3af08a42a74f0ba00a0a5c7854f139e260a9414c8ed4a35707fc1bc478b80fa1dfe3c5877ea34b00342254f13a01a0a5c78951998b2246628d0c765233345dc40e518f8b3e15d26ccd27325f9314e29f8c52995f015c6cc8caea2bb448c0ba5153a47e2eba8a7c4c1244939760188e5ca29704d41085141a296205288dc615087d443e0188bc100ae4572886c17306ed43d69bb87c2a1df00640454cc58c2a331283ec21907aa22426e9c1151ba604627c7c85b1029078e0c692dd25f906de0db81e303713aee01d824c9d5712a489541398272148264ec75d19393a960cc91049cfb0a8c1448fcc9cef01b413d4e7585420a247654e738b3a05e2731cb15145205045504e4f986a30fc29f8a789c1714fc61a4df783420f026f8c07104f1378e765828d1db1377e37487fe9ba708c42634db98e7e1d343704da5801e005c047483180ca018c1bc4261a23609823e9c7d31062458a6d0c1d30125366e10381149b33477403e4d97845e46026cac491224d364e0338bea9b1b037c17b4d8583ea080408a4d818452075a6b4c491230934ee033844a9a4b0c2c3184d15848243d2684c201221d33f69aa92d699e3472c9a747b98b861ee2671c30b25210cbe301832e8bdb088c2f6425ba6ca096a64fc03b193d1ff625a87fc99c3086c99a4cc389764c32654c7632475329e1119256993b0f3490c4c83a6c243ba3f9c6170fe5155e09a855688b7089422d4bbd8c162ef263ec609240d1da61fc876898d30fd48a04c6181b24a8262dc3dd25052f360c7926891570fd44554bc98a224e32135c16f04d5035627d80d4978300c48a747db807e1f6a5dfc3cf26852eee11693169743086494748a384364a1a3f6c76b114d105e20b88a2847b08f43f6481d8eca20725a9c51926dd2c6607091aa95f317248864ad783ea080408d4abd957a2b5c4a683c712052b5e1e483d511e12af64a1895d079e23ca55cd327052a0a8c76c4a8d8ab611aa543c043109521d636888749507185c30c875894c708ac99d4a5d87ba0b2c6ba4a458b4249f2518c0a1013a4482515c5d325e2122a50bc76123b24bfa50ac01f002204440e580cc9427065c2b948e3845a176a470c06f089123660ff81f703b122a6328846c8fe71924303469d8c3e112a34dc06b042109ae13583768cb30a84153932e8c5b31042f9cc2f0a8229ea246c0d90cd612322f6c3070806463c44c425b84b6335a2abc2050406154e94e83388a9f173407082108a93238447186068a530864111821f1325140e28185291742050453145298292050c5224503941a2af40a28ad686a30c741a844f987ca46b2279c6750c0d135e3a387d488b70c2c06884bd222e46a222ac765115105e61199306826f) (ReplayFast.packedGroup 6 0x215441754b182fa15126d3c5c50b86369aa57c8550a8952b62e085c3024a136aa55c12f005152a63ba85d8a94f015c21c54a58eda103a15fc60d057d528e3b085d2a343089c8d054a18d6613caa4fc3fb0d8e1d621b2c6bd0e9a0d9412982fca93b1974303549b8ce651ba5b8c0ad16e1526626180df02c243de03894988f6718e430347b18eea19c42ef81f9094907be87b827c81ff08740a080b9036e1ec43d987a90f3a060c0f780fea933189c22554978d9a14daa4ad29d06694b6e0c5927f25b64d42354c6ad0d521d62a49c6c90eb21ab429c549187ee1ddc2e38673291646cc20a87230d761b540bc87590b3a192c9428700a91f2e3489380e322414f4e5f5861b27a601c40b0548d8c3a09eaa45c6a30d421d62988c3e523650e9698883a4a437036490d54898cd6095444c54878cbe181aa31c5a90bb1505625f86710eea1a5a7bec7731b2d389612a8f7c966b11842534b0f8452360439381d89403008423544ef9c4a333c23e8e1481071b1429b408189de15da000c083000202024ded485161e26f41838b34939328044e45023a8c6408c14e82911f7d4fae22393eb190b188c3ac424fa6b6093a503cc85140d360e6c19414a90b52141898309135d5216583830b1365520e68782fd0cfa4faaa40c7710bb940b61408295205951fe12082fea8fb004c00d808ca8f7088c780412182421482899c223080d093e60383c517e9052e01d824f2266052a9b7c5fb26dd51e62fb93d2a46f12d491b5463a0d6518c7ea547787c6469a218c04b086151d61e9875f24ea4c6aa39c65508c950b640b88130ff6200ca168362a5ff4bfc8a1404980921412a38c771225551be31f946d8ede1a5aa35c61b0c811b7e32586dea73f08e41428055273e0922408c4530cce1d6c2c186e70d0e222440888430ab207ac2444aab95362aac1848a9e96ab2c9c55083c716612c9654f8b37079e2c92586cb551619515e83f8f4508ee422a661c30b19854fd60e89456a4cf1dac9fa49a7843a269a272c6c909c9463e379918ea21b19ac9334bbd80622ef22d3c6f30b4d3dee368910c9be3189c6f84d698ca235a21f0c3e11ef515462e08550a203108488052418b8a4902811d02305063f8aa34c4950d39519e3469376a8cb30fc61d857f15d1518e1439016a8c308c42ef545f890211ec7a6545d802200640475257968612dc5a050c5a4ae4312a2dc0130036023a62bc0670d392a2e5458c56a8a711bc8364b83a8a6516c5c183011809516e182830f16e5516630f84991a754fc6032945aa4d307fc2b94f6188ea3d82910c5850b223152793cf2d08de3caa772cee51e4d40de81b9074a40711fc240907a89e32d0c25b84f0a18b3f7c8488287203d40de7eb828720313fd6347811898a7037c08a4b898c4209da545cb8915162a4629d8a90971315046294b5596aa0c041878b888d131d8491086889bc7378c81b4b33823236146cd93f0961b2c345994a35946a289c1848a1e9fe7222c2044fcd8a7a2d3a780d2391117222c8624ee59fe611dc7fa4edba4062e326f1d23b24d2378a625c53f1895246e182830f1235244646889110a7e245276cc29b1db53b2e7e68ee51db23b2c1488ece9dcb3c0414e82831dc93c06a2c8f009f9b5174153828f05363f32a2ed45d1f860a4c7f8545d853e0a14816545b8c4209e2a2cc2871dbd4ea630982872751515e0238513241540de8e68ef5206e3b328e6d457239a3efaa2bc29f050a408aa2acef5053a3b3281bc29f050e3b6a60bcc171e0e3b441438ee0982f305c7fd82931f89305e142829f206d28ee1828a3a96ab305c1828b76961b2d541848b0ca8a72c245988309168551465a184ad1671513e619853d14ed512e1e3944aa58f25b425b8970a08b4114963544d8956308a9fac5a90bbd41168228293053e3f2a822d00d050a411256cc24527e9286650c8ad8a897062c2875449895a318256cd3f315b1511e87c8c3ea197089c472c21f11c910263b18408a18b1d8c344411783ee081c08b50c1a18a11ec23890c0a18b432c23790c494334fcc10f821914315116165819507ba0efaa21c6e903164932a20c0b105c150fe3a3819928160f02a1ec10f244950ee2128015083e009ca1cc1570a412036451880d24fd50de07985b6a7f7066c9fd5435973e0c1c5af53698e4217728a0c3d322824da2a19c477216950c641f942f8fea0d423fbc81310061fdca16c1e9074d48a611292289f1f3e3c5e652438b42488a89ad135103148a605c8591245145062cd914096db090c170426380be098a4eccb6d13b12b761e583cd15b930462d09242970f0104066432f87260cba5c0c3d717f106e60a081b896eb0c2c5c04a0196ea280460849a7843e08544d34a01860e2e1a4f3c21502824be24e4c9e714020c244e4542b8c92198aa14c2b9056601944ef541f8b224d42382c8810e092db6a0f831316d94fd6a058028a40b1d543a993f5240a09f28ccc7652331509e95f9156a83f509c5ee511b80be446a4efc041011527664ec941f13bd509e1858b6694571d74515542583ea177aa11c8cb061222ea5b6c30716d9507e18489c2a82b50544e04d839b060c4c1858b5ca82b275c18489ce990b507ca0a4a0793ca32144fb49cb9396509418994229397272c5035425982e0c1c5c44c858612271a4d1c9a3190a266c1848996a847))))) (q (q (q (ReplayFast.packedGroup 6 0x83465687d50d2633dc5b482430c9e466a67bc3fd07ee2dca656c01d07f60ff41fb93b316d22d9e5b3936506ae37ca5b4c01d05ca36c254ccb69070a28f2549c04302b9155e10f822313410ed61da8556841f35dc5498e672426083a549c20f19ee2a4c54c86931d392a4e67b8681152632b430685051d56053c9d78bc099ef2a4c6568e950c1a00fc10785c70b9a2a6474e84cd01de379c14b915e953317242e6846f19ed2a4e10785c70b9a2a4c74e8a9908de3a4254cca99041d33de8c98e90841f083c6568cf726e2399a67bccf708ee38fc748420f80ea33dc10785c703fa173408a8e3f1d2211cc2648e9c9d2b172c2e6805500ae3a52755c5050532379a631c4b7294517a626494910995025e04b82618bd217942f18261058917a61268c630f8617a43eb82c498cb182c14f93b498c743d4126456b8ad615942904c5f863a2efc0a4942f100d31666f880eb21ed31560cb822d0b42076a626c1f723013116362853098131ad43034be587fa19ec3ac4bc7845203240ee4a7da3ea1a5a4b4c61b088d1a8628d842a85ff0bfc2e285c1183e12a435094b905fe1ccc2e281ed03ce1cb42e18bc715be12a43508be50bc20bfc39985c503da079c3968a7d09c6306c6128bfb12d229ba53ec4a90d422f942f082ff0e6617140f681e70e5a170c6048c4d14fa25a4622859d29892f963b5859f0bb12f1ea38822d03ea17845e38be50b3a537c6228c09189a29f44b48aec97cb15cc39d85d8978f167c0ad4a8f833e53a248fc041296d1a862df85c505fe308226bc3e32531126e2fe86ba85ff0bfc39e8a8f25aa12a426b86a109361cfc2df94eb178e25b4303845f0faa038448f4bc78ede0bfa547c4d729992816117840c8d430bfc3b894d68b7b17f433144d78ee20bfa24dc2ff0c0a180c2fe85f70ede466a17fc4a905fe2814547849b0d4a1a842de8bc709ae14d25e3c5c10b7e1ad462a45bd89361a9454785bd095253b424c94e297772b9c5d8814114ed126e2548a8f17762f1c50285bd0b7e25b424d4bc7884a108c21094d2893713cca7594e70dee181c22f87d5041a126c3ac4bbb940a535a5d1c4e318552bee37b860708be15d257cd3530076048c8dd4a8fa99a28169328a05151e1674a704a8f8b860bfc6138a05940a03bc93285790b8212a489585e1248a07e4547859d28c65362547c4a9248a178450292650af20bfc2e08ae118522ff42cf924f185d281693284a9140a1444a6f4a0585fe12a491289ee93031a8c3528a12893b068437f83bc85ff127417f85c30b7e2a3c17f849d0b8216fc2e18c5917462bec5e38145140a317c57c93d518c62602502c5c3093a16fc17f8bc717462bec5dd83c307a6304c1159299234e281462e4bbb8e06170c24e85bf05fe2f1c0a28ba315f6170462c84fb0d762eec338942a977716f435186a52916284c63181d318c92e8e2e185bf178e170c2df8ba318260fdc0a181a509f61ccc0f681e70e5a024c4c08c5f07ae22f24c0c5c30b7e26044c185c118b216f437994a1293e1d645f286d50702345a5d1c143034a170c2df89811306170462c84fb0e6616f40f681e70e5a0ffc5d18c5f0de652845e380930716318c68b86d50eb106e61c581b8974722f41eb83d51745127617f849d09522eec39981ed03ce1cb42e185e10bb2167c5ff8ae314e630dc4b4c3d5117914e630d8d9c893b538417fc49d0b8216fc61c82ff03f23aaa24ec2ff03f212a489582ff041a16f424e948b0b7e12a429c849b093e108c4b694e6923f27d425d8c3e89371d14295849a8a73083410385bd09521d6429c8421088216fc4b686f68a7314e42b3849e893b0bfc103874d093a14da45ec59924990bfe2e085bf09520bfc45e874d123e1a9429a81f7225630e248fc74d25aa247c27948bd85fe16f425487d5094a53b422088bc923f17044b448bd8846193450046478846191a17fc4fb0b7a16fc25493510faa1294211845f088210aca76860723da090417f88bd1b663644a72891f05ca372a45ec73303ce16fc254847b12da17842ec9225248a167c48e8951117a23d44b98307298153b6a4586a50d42082429a54e58bb2156ca6f535189525394352874d25aa19d433c93510c0d53963a694e30a6a126426b53518ce212a4a7285d90b3e50aa927c73303da1cb41ea924f26a153ae2fb85fb0882539aa74c19b00514eb600793aca9cf13cc24f84a508be081ca4b860689af07fc10384d70aed53962df896c8937080424d8576a9c714cc29882070e9a1292a70c5c10b8630c2a6fc6c50a6a07dca385275a4ea1012500ca010c0d53763628534a8c71daca3154d9a9b217142e081ed0e5a307c6008c3d15ca27cc33883d501721f542878b71060e48745bf54d9a9b230eaa6dc7712449536625d89f2a9af17042df8c38a9ab4dc408c5425840e14e2502c4bb1409498e0d09262a31f1dac2cf9425231d534e950849e8def1bdc37d8606a9a3038425254cfa75610e2a66c5c30b7e30caa65c0ab08d55326009802502b1057e007815ea98f18643648606a98b17142e185bf1892530e3b885d8a49b050c92654c187aa49ea323c64d0c0d026e2e285c10136191c22e54bf8452046a43dc85510f552f62e194bb8b7e150aa5cc5a111c5454621491510a8547f68fe8428a96f028c01454b58b8616fc0be85010a8a52b44238850a967) (ReplayFast.packedGroup 6 0x181c327912094372b0c50d81491499305660c8a6d94da14fc60a53638ece1b829a8c6490c9e48d2999c1d111c52f7697493dd17b94b1623587d4a54707e439f912097bb449c17c4a5594aa2f741c28381174d31762a08c5ca4fb0d342868df889cf139c935c16d29b9499637087670d75493e35284f688c70394231524d8d66181a920c4fb0b7648de1f191d097a32f4425c89d6a4530f6c72451f9897a32723ecc7730fb147be39e8534a3db08c408d4bdd949a0df45354b978e8e0be252acb9714aa0e2c5ee423b8f0208ea8ddc6230d8a113a8c9c12f152540f63638378a00b1dbc53e4fc9a7f616da7e3c51d1b413aae7558fc7051a4012755c299050240f25bccb7905320a048214b79a0160a347e449eb8bfa3aaa4e6c28d1e61224e44989cd06060c044f549cd939a0c345bc4b47895e2d1a8b9c0e101b611a285cd0bd08de42e28afd0bd08fa3d428aecf2508fa3fb28add02d1f860a347f8502d853240b28a5c6a50c8d447e061815ea21f1cf43a6869688c7118c3ea4df98c1a37e287acdf1221248748a19200a12f1c8433150178ee21b14370500781be0bf27bdc0e10ce2130c3ea4f4d896e16443444811895a204276cc771229d2bd63688af49d570b3c8854e9d879a0c748b9933325cd33b63098cec9d2b015474a400b8a02002a74ac28f271538562888e149d2347743194e7f8c224eba734c6550ac211aa733c48f21ed392e5b8921d08cd213ea57882e8f4f029c24984668be31584a39407b891e10b4006800f231a112a005c17d024a107401a80570a4a213c2f885eb087a20cc3d3879100160534059807a909f05f4092803500ae149426e8e4b109d395e247844a9ca3015c29294cf09b5392e3d38791029a02e403d4dcf9b9e1f2a718c48508753856352855b09ed381613282fc9be70e141848ff295bb062c1e781b483c7161c0f14acb853e443a55dcabb15a62b745654de78d26198a6e4c2e5272536c62ad8b529b1f0f942094d77863a425a6acc0492915347e2e592a2979b163c92346ed816233822acc75b0f41079618984b51e01063e22986ed031e2f342ac885d03ca210424444d78456135a67bc19b09d215c266bc3e1077a1be435d4cb3808652aa656c3f302ca1ef206bc0d7152e12b453f40d78956035a649c75f031a161c287472f81a648da2acc5d3258a15621d3c72f074d31ae3bb840e98cf12e49144b6987ca52925b3c75b242d2d6e3bb8d96961708bc8c14b078ee6104a582c0550c123812563cb8923b61a5a54cc77314c52266188825501a219a444c926b0205270e14182851dd1265e76c90168fb30e543cbc6c70dc11e1e3c391f9200d1e1e239847d1ff91dee3a693f106ed1a0e326846a8c8b18f4303425b84b632ea26fd15d0421106e8368f3b08fa41ca1f6c3ed1e8e3d342378f4a87db0fb4855847321510fb623e94328647183430590b0862f180433142c18bfe198a130c24328fd097e116947084bb21d46f88f7a84b318fc3b783970dc109261fd816b229608f63638374817b4ac40eb405d897e49f202cc48f1b2500160028dc907f20ff46ac805916d2193c16e82d719ae01741a1936280bb356401b801f003a0a0412487c30f961e5c6c78df300ba32cc6ac803707fa0fe45b493b11ca2026405e80ef01ea44fc649423b8c2618c202ec3fd07f22da49d88e510132106c1e1801d047607ec1fd83f71a3e47bc0d38123017a1dec1838259158d01666ac800507f20ff402c8db12762193c16e8e5105ae335c20d809919ae00dc00f8dc9003a0a046c78df30686017412484df0f8600243e7825c80bb335c6e483f907fa0d0c5ad801d050200dc1a1824906464e7c649805d01de44fa02ec7c70fd21f2c3cb8315078e02f202ccd5907f20ff49b28df3073e0d0c5ad40059b92007471882db1b622da40028c9300aa0a2c16f8cd718d6025c6ac40059b9238c400282db16d236c400e82df19ae35644cb80370502394411e87d90fae447c3e1824d0bc6097c9b186dd06ae3852002cdc91c620b6c5b48db1003a094c63383ed1cd20a3400282df19ae35641598e7f006e4e941bd82610f861f2c3e3805f00ba01643eb87970fd2392c11e82c11ca2191433089c3062a0c5c05e86830432062c3c349c381de03e48ad8e568c8b335c73f8dc905b62da41fc83f707d619140d280bd01f2395c24789afa27e2e32322c0ef062e1a046c540059c6232b46e4801d1cd20a3471882db16d236c43228e51047a1f643eb911f0f86356400288628c8b39fc0588dc9003a39a4146861307f208341f681fb07fa0fdc22893b31b622da45828b071ab2337401b8863012e1f0c3e587c500be017402c87d70f2e1e0472582c50c8a26bc077811b017a12a424782190316490458549afa90a18ba4cbd3b30162356401b8e7f003a08340fd83fd1b922da4140826100be392c6c98997091e385472b811b055e03e44d742619b6200745b4828104c1265e9d98b6907f60ff46c9848f1cae2a645b384011c6232b407c89c3070a265a656c2df19ad2d9e00e83fb07fa0fdc5b34a99995a364c10681fb1532123c67b82af1b92046c70a840105be38c267bcd93091e019c10681fb27752a666c98755041a1f54261946b19ee0fec1fe82af1532385267bc20d1b261d543ea8dc909862da4a3582db055e38c42008e14995b186c6c984210eaa)) (q (ReplayFast.packedGroup 6 0x12c699e891d296e534c25888c8a9a74cf448e94b7097a12d44bb5437917622e41e388b0896312c446052a78c0a1aea130c24504860ee41dd82010e8e098291cc8c1017223e289ac605286d3e3e49289311b0f0f24491472f8e76488a2acc55911f223cc11180228ab302e410b8d870cce034c397855912b9361e4bd8d8712a51e661e18f8f07be48e489a80b9042e1e644bd89751926254a91cc8c1119a231c91f88b09f1f4a9c46088c7116222ec45c858512de3e3c91c52a7a26a02e410b879912ea254c4a385850ec6512a3ccc66701a61cbc0808957254e1e6289ac8f911fa23cc33380d308a6088c89a9238a98b0f2489954c1895a12ec46054b781d619f4130533d923a4b5c9aa824125d2090c8b282f703f21cfc99e547782fa327aa1dc24303c70b8405881e2a87312dc8d052d5848a090c1ef91f6a4ef091412183dd28fd474625b91bb8b2248ba8dcc0c916d9438e12190d3283a0b82626c24120310dc61ca824504820dcc1b8873d1899434e27c92b5062d42b610e807903050e9e3b9947686c70e9c1b1497d834225f27cfc2310fd924164868905122e242c47583c719511c3e38784ff0a023e5a387cf9f0a1a42b2386c70f0e521c327dcc39901213ede33e93dc9f6b187415691e69a8703846a14f638d1e1a54a454f5d9882166c5734ea78c26182c14386329c0b18343048fe29b1f1b0c3144ce3807a04948dc8428937b2ec422a8b9e932f005437c86fd0f65260e338946c92fb091412186ff078125be10c8217117525ae45b88bb116a233445c93591189259ea0e8b6c9127224c4de49618aee15c437985ba880714a420148fb802a1ad467848f7844a237625e8ce2917f0e64403c63f056516262c484548e0b270c4cb46038d8e0dda2ffc77307b6103a2fcd0b71e9d15268e88a05019913568738f5b08f2437224fc207094d109611480c918a5108e1198d8e883f037c70242c18e0a219a00ad2d50029079693b8806804f3ef47db850121c5008e33381e4802b008ca6082c113064d140118027083e0054212943929820b0447d85ff0bf2180c2a48023004e107c00a842512fa05640a18fbd1f6e108627e8fb48583008c160943b11b90b06011934512dd008e96a8967296e25bc45f82c1098a127c96a89670046005475380cd034a46ec4b588f708422582160d2d50582259a210c423084a135422984210a1a3ee24b1c0e1094d22fea62896f117e258a210c41f0842108c21290d2917f0b0446e859d09f6131424f896b11ee258445f845301723d72160c8dd0b520b027aec421084610947ae85251ec5258e96a896691ef23dc4b152c187aa4c04960931aa1b3498c2db48dd91ba14f44b148f78b5623da869d0d90a4a434aa67c66906121a22a62d2d52983259ca5bc53f11b9116e05c845aa2fb114c8be4edd852e0a0476e54af8ebe1c22a55c29b1bf152961028758a94714740ae54858d8e0dcaa3fc195077113862e185c109c12b4e3b991a695772aec5695437a68e1aea753c023002a3a9a04bc037012d50ce3b9840e84b31b1c12c5023a29a10a2131c61504c51c5638a9022893f10842118671097e127aa17c22118c508ae1158b068f7705941f987bb260150260d285b6882308ac99b43e784560f9c20853e98dd23c829eac1f9266d496e92d88a2a64b0e645b4418f8af6063a8ddc5a123754bae3638cfea5ab1b1496a52178ce2127a8ddc19725d54476075911ca2b70e542074c59872a1b1c1ba81f723051a2625b8688973b44249744abb87aa2aea569cabb15a62e721d2c6e90749188e8ad80670c46485c06f80908c47456c687910902e6188c29a84210482316431391baa42f4ba434e82fc8e3b1d642b390428e2f1c7438b8758a39f50dc2dd51bb8d4a29328adc321012143962478b8ca0871aa427b502d96620c1c584500196860c2c58446238c461b446ce4fe5833a502279bcaa1193a2c9a73ec3c9242d2bc62bd85910b122bc23f5c0e10986046a190c3211cfa1faa790c5930436491a73ec77307ee1f9454084f9275e198a4e6c31d042a166c9f447eb86422e0a3f2c6230d8a367238ad02d1cfa456a291c06726490c8638a810f0226019ca3480ef1be22a0434084c30ede364c8dd8e2b08964dc42fb860f27aa0fdc1ff92b523061d640478da528ba1c640158b8d066e0f6c8db854d0a461aec27d84e306423aac5bc84770fca0a044e647e59e6e0a64790432186321f943f587e7108e21fc3e28321285e3f9423b91cf1e6d3f968e79042864350cc8728fe506424002872c24d274a179c26c90e4a8673d6c4318f28a85f0afca178477239e3cc2a17d1cf20154f56033871528d2130c08793d49d1b120423b8e8ca7ab019c22585f70ede364c71591bb1be22a04a2e8cff26da4f543ac53fb8b1e16245a653d587362bd419c83b3075e0b8238aca8100ce4f545c183f70ee608bc96e841315ae4cbc2a791bb1c56112c34e85f70eb21c5435d80f307b646da9eac06708421dbc62b86970c36364c6ce80e127a9315e3388c56a7ab3dec326876f25ba516c997811b0f6653740fd86ad1a3d4ece9d98b12a777019c96e53b5922e2414184890ca50f1d741109286a7672c741848b02a75f19243258758a50f03643359286a73f2434459830712094e2e58989b1060e2c0a737c60d1cdd1ac636886b098331a9435d4a4da396) (ReplayFast.packedGroup 6 0xf4c6c342578a4e0f8401183f505c6091412082431232242c1a9875f04ae4e7c45990191b8e411c82a80d10446531417683a11032204c0f983f102c60d7435e83791211095e5b680b10ebe0324475821925b1091e29f8986828f432c4ac822111ad03f6123894880bb149c1f0814701fa017447983e1121a008c8dc88bb0606090412b405d87c20904163805d157a0d4c8dc825796da0c5ca3e8de30d2629142c6857f1fba0a14777405d87c20b1c010860100ba08c4838846925760c5a02ec3e1058e2db48388b11272a507418b85a100b9061e35e93c481fb051c29383e101fa0bbc1638187131e0f244a4418785de061c2c7894d078a24c20c3c2ef07c22af412191b905c21d9411380230162095c1e48187251222e212bc023119a034412b435392320f2448542ef87c22af4121890d12ba25643ae858f05c2008c06482ef060622ea07ec14707c2008c07e890d12ba23cc4ac858f06a60c0c5b680c911750d4e1f0895d0eba090c17082ef804602c406488bb01a2089412bc4b9222e174a07ec14701fa240c4c78b6d016206263b280230192233425c8ca681fb0f840a382c7004609043af8257103220543cf888103120bbc5b680b106a603242c788c901a2088c07e9019050a3f5a1a9c58f11fd0bbe2c78914858f008c1718301273e2db406488ea84af101c91888e483131d7c0a3852703121c2a123c18711e1062601182430dd2242c4a488f1060248bc1708187819212e445c41478a4e0f840118237034a2af44b985a70aa207ac0c58189030e250c48588ad12921afc1808593102e204c40a87f50fbe2204a5787310dca0bc4177825504ae0b1c49987dd031e1e141bd8923048e051c1a9455187c2149c0d28abd12e6169c2a88819113e1afc4a189590dd21d742c987088d7f008c3af821917420c045b6890b122a02c499645518f6a0f8429381a5157a25cc2d382430aa22564a208ce08aa31ed435f8ba1102a22042a889490b2636ba2a8c7b50aa21afe011830116da1bb448a45518b3615422d3c317034a13144b3455197422054440875f1cf9149e2938919099a2504122824307720654481802304aa0f844ae8301048240641e889308a4f091412183b9032a0f84293855111e60f4c476457fa72a40722a8c02307c2091412183b9032a149c2a884cd0afe09544be83d512ae161c170897d12ae008c12093950b4e41048108303060a22ec4ad8f7b08a6254a2d3c6010cc616dc262941c8b1b005430286010bf628022bfc93507aa23ba2a8c90d07aa23aa293c3e1004615fc29382550aa115fe1228243077206541dd86e3099a25f401189351276242447783010432161c93d4527848213341f085510a4e0dfc1cd90268aa3091412183b9032a25f4486891311d61d7c10c943a8a4f091412183b9032a23b400a8241048609141dc819504020eec3a386e312fa0f8401186050c0217ec2cd90350a4e255c33185b7140240c42298953097e1f52293c301043249ea1f0d0d307c11336122824104860eec1dc874523550f861f0831689670e64a1944b1908644321f9c01b0482004c7eb901901120a1477543e18eee298c4b34023923a09041218d8d00450d6e010860108d215ec2c8858f131624042d38990831f0914120948482d30e241e2890a819f149c462402380462474a5b933d24121332011c91d29a6008c96b84b107c212cc90488ca8047534c77b891d004652dc122824104864b5c9aa916505ee22cc3a686650e8e232c067820103f2081c98483c1266e1d8445d8227117222dc2df8169031e0fcc46688b512d60df48d0857d0b160d6a1f9c22707e60fa445a88b106fa0c740c591a10f7216342bf88c506b7230c07988c6831f0fcc122824104864274826835b206505a645d88b911820f0ca1b83c916da233458885a7031e231a011c02329a63bdc48e82450482090c9aa82f70e7e1d1c10081f9078205a4485890d0826241c53183e511d6327448c4169923a008c0b4895084c3006c009808a82d3090c12093d505ed008ea6982250b7e2474a5b8241048609840b4855100464d5417b874d0cca033c98488731271154648e94d304c205a418983ef848a090c82c839f209105a63b294b707c248240b483c307920f1c4c8890116da4d5458886650b4e063c4c5416981a60894120824326aa0bdc3a686650e8e08041039309127e05a41c288e682d31d941f7881d234220642bc88430916122421984510a6e15d44c2898b0d7e05a42a84261923a534c13082450482090c9aa916505ee1d1c9e5894a87c352dc120824322ca25e2130c225296e09141898261245e008c4a3897d12ea15fc2be88f907c225ea130d4b7078609844a38b6d01621ff2a69d33d123a52dc4bb8ef7122a48244c686670b8a0914120824325ae4d5417b88c909621d343a380cf040207e498483c1127a2524439933712b121ce1f982450482090c189876304464164824901f06b70e841acc3a306b20d6c43952098482090c8b24ef7923a09041219165123a52dc96b94d31dee12c446584b312f13bde122891d26aa1d1c121824105ee08041e0874d26124b5c13f80132412461c77b8311117222dc45a831d1dba3f9a77bc2451196252c49f88e71dee24baa69c91d25ae09fc99e82410486004c4c688c9062212c4904918692ab256446b853f12a93bde18e80791ded))) (q (q (ReplayFast.packedGroup 6 0x89c91988c8830f06d402e8187044a088c2434187848205a480c8243208e0c846e380b1036a01740c382eb0ec21d8c24342eb836a01744ad8765246626320c3c02305d610241d182ed074205a40da805d07ea0d64211895b127e329c0c384a90b5a2632211c4bb0f411026122824300ba47dc0da83e1117205a40118661129646bc334830b097651ec4a1416982d20f868dc81b4831f03843ea4189897216220b4c3ef036a01748d781b500ba48cc266802305c605a41e2892d116a24bc6c18227097a19a4445840906f6063c490838511a505a60b484cd048a090c02e91f7004622e44a5892312920c1c1118669097a222c204837d031105a62668245048601748fb802305c6224c1f088b91296248c4a482230cd205a425e8ff287c3133401183c5125a22d449783e1084513360da805d004622ec4ad8b6d016248cc4ac876111ed121e91989588847089c5b680b111b906d60da848708460c82243c1b50a4e121a211c4cd11da06d487188f300460fbc4808309068e3f5a0dac245048601748fb84cd11e206d43b588ed078a108c47944cd899a259a293c0250026055a287c141115d133602e81b50ed60fbc2668b6d244a0fcc05882310ed6171c01182e3004a090400984c1021e10b433f82b10dae229c9138159012a1c5a266c527099a0fbc869805d036a1dac122824323ee008c1718b6d0162154448593b5121a245c482818b0ec612a4287857928c115465b681b500ba1dac12082b5021e1c84a304527899a06d4869805d0ed6091412191f70482149c15a943d16d9149e48583c7121913365b6827f036a0fbc02e876b04820fcca1e8de287e717ec320435380460c04182895a85cf0f2449a41b5a1c606d4122824300ba47dc17388f3099a250a173c1b5048a090c02e91f705ce23c41e288ec85cf0914121805d23ee06d41e383d1124506d602e82e706a606d447790e30cc224d401182c7127d06d61a98245048601748fb81b511e20fcc871894287e70914121805d23ee008c1f7894b058f0c248e841b5848a09042a89025058e0e841a9857f0a4e0174330896716da434c05888f307e6256c0da87af18c50d763f187e103e60d7439c457f848a09042a89025063a3134011830907de24ba2a8c2c706a6149c190802305d60bb42df805d07ea0e8418e83590cc20f82293c227044a086c47990d311610f863b0892e86a70b9c1638245048601748fb802307ea09044a488ff127a062c190896721a60fbc4ac898d195208643b1866906120bfc80c82eb06b10b9e121802306e20b9c4ac88ff07de2634184876328820914121805d23ee2524a2585970d7225fa173c37105ce0b1c1a983a106410d4e122824300ba47dc1a942e7858e008c12083e105ce0bac80c435386a623c21f0c3c907c10fce2c888f287c30dc41f085bf06e20914120802307ea0fbc1f98301044e48c440c81f302c640f21f9c02311e6256c10d8669060a3d321f0c02305c624341f793b507c10fbe330805c830f16fc01183f5048a09043b292311032204c0f981870f810b1e02e82c7235a259a1f0c8eb23a2245a163c3ef00ba008c1718661058e23cc486895912b6086c48d86691e990b1e02e82430cc20fbc1f080230482149c1f98227078e240416388eb0cd212dc7e7901305063fca293c3ef07c2008c171824311fe2c341e3904687df0f8402e802304860fbc4ac88ff078e411c330830913190fbe1f0896700ba2db4058866107de23cc4ad818b0436164463188670de206d4266c3cb12490fbe0118241044e0fcc1e389010cd20c2425b83ef1fe6043c9cb43f380ba008c1219047061224042c88721209d0f86122824300ba47dc4788949048a090c02e91f706a7250c10d8245048601748fb80230cc2252c2c894ce85df0d4c2c982ee86a723f42be88fe85df161c4c442578b0e4c020c4c3c91265061637186e70dd24f2207ec75f22662e84458405d80ba06141778025002603f4498818912060f440ab88e90282121a0c4c93116da02c493b894d078a062489a898e81fb0f841a9927701fa0f4c7c740fd96da0d4c0d2875f06f603f437487071142206c12b889081fb2db40649277034a02c401188b9194e44d407e43538ebe0dec5b680b106a60fcc10c943b099a24ac4be92d9124513363af9140890f008c12082431f123e0c1728f8087e70d4c190875f06f62db4476839711de095c18e889111e220544be888111fa160c97e435387a60f5447642e98eea45ba12bc223043e22bc06488ce830b01741f082450486257412b8353128625f41dc84cd24ee255c0c289350b82160c1f088f3004600941208013124a235c0ab821502821eec7c482e91f010f26122824107910d4e1f0824504820d4c49a83c9872e52121a9c3e106420c74492432180460914120824320964154172902485df180468d863f0cc5095e5b683e112ba095c45d80c911e60f5c492425787c2257412b83211285095e0778b6d24ee507202ec3e10a4e017412b895d12860bbc190c3cd12490bbe5b683e1121a114401182e30036090417783050606256c45d8f7b12a60d4c7e282971dc20c84437902f090e40ca1a9c02304860b941408fd085df2db41f0890d0c0209041a9425780ba149c1f080230c02090412b830105de2db40648abd06a740dc6f390732426514a177c2570a4e008c18083f312e6) (ReplayFast.packedGroup 6 0x486c05980b7046d100e12088be846f22b401182370482017c3c287dd237a47ac18188bf12150e864a1897d25aa255c4ae91e912550d6e02e83c300460c1c8dd42ef80ba0f0c01188f1114e25f41ed890311e60bbc183922e85db040c06780fd1162232445c816992fa231c96a88cd23d222d2081c0cf02ce03f40b4835b019e059c1d0858b07fe198402e83c302061e6c378888105da240c374875d0b1e1c2a176c05d0786062ca0f4103844a008c068810302020bb405c840285db01d412082ec8b170e74067805d0b160faa176c2ed0d26461a2c5c66102cd0e8607e896c86b7033c0b380fd004609041ad8303060e100c1d08915117e2562201c24111e622fc47543a180460d6c181816704820e843308403193a22fc48c4403a51a24c21d0c02306b60c1c0b3866124b625721adc0cf02ce03f40b4c8b11192198445a8c9d1199033e02e83e306b6059c07e805d0786008c0b488c1119222ec2e2866b0eca48c49178819102615e4421929f221a114413088cd0b1615f446188c7032e25f42b888b909c6033c1f8416980ba05a41d0840307d2263a201c05d08060fa44bd4403804601741e18765194e48c440c8843267648ba1d0c05d07d225720b4c16912da0e8449a8241048a2bd44aa43a180ba0f0c0c2416980ba0f0c011816912b225dc3af91331032204c3cf87df10be1bb403a891504820d7631f82b482d301741e18169030b163c917416980ba254c0b483dd128505a6011866b030a1d7411285bf01a20fd41228241048605a448682550dda404c80a83a106b905a63ae82250e0618fc20181690ba5100e120886b0f3a47cc8bd435b82ce03f402e83c300460904131835b060e2e844ac83dd07d208944a1895d124a1ba43ae83c9126a0c7431f82b306f6235c0b28169240d0d6e02e8023119222ec18083dd07d222cc45c88cd116a1ba41ad83c9116d0d6e02e83c300460df418e87f71039098e1f1805c82cf03f402e81671202098c1f1818684c7017413183e312b5098e4c6805d07860d6a130c3e900b9059e07e898d00ba0f0c13081671322098c4ad835b86b648ba131c3e500b9059e02e83c30b2648bc4ad83db02cd098602e818707ca0f6c4c88167925e32744a540fd8046338413088cb02ce03f40c38303082a0e6448b40fd9322232c48080fd04c6252c05c821700460344080879b0de2166c56e426387b6017207ec991120201741e183eb12b625f43af80fd19d2262a0b3c26112f23384480805d07be0f944a5892f030e256c0c588cb1202085c011866b00ba0f0c473838b080617b440c879f108631a442f910d02ce059403c826284c3198467082609743008c1718303273d098613089269257008c476893100ba0f0c1f5892512fa0c1c3af8ba1125633a640a86e70b0e4962130c77500ba091412182610bb21784895857907d607d41e0897311b62544371947484c30904674863f04c20ad2674c601048251f44878de71bc5338602e83e9226913a627481530a411a6e037869a998b02e48bf4b4f998a48cc5a74cc58d722d242a08a2e9967094c8f2861d009129f607480288b47138c07985a326191266326861b085a0034007844b089a11ac24c8a7d0dee44ec3ac87671b151b2629888750d920cda654c3b107d5328e1db81a284970d241254c938b3a17740fb80f2990b18fc4c146898b1e1a223e9c3e903bd098e3e98262989b187415686408c6f4e1c3be887726fd18d631b85e30c6930260178d3096db187c64248358c2a017c172843f106a331200ac0152009293600a8a4c95f700549264ad9802a521a4f5c01513d52af600a8cb28c8b00543224abb802a302248fc015123d280600a8a00951f005457d46f7802a1bda53ec015298d285e00a8a8e817b005405e49c3802a29f24c4c0152561261e00a94a08f6700543d94985802a52724bfc01515b125d600a8ea492d7005495944f3802a13ca3f9c0150fe5259e00a8cfc929300549a44941802a33c249fc015239524f600a92cc9277005492e4939802a47d2499c0152215248600a8d148ddf0054377491d802a468a48dc0152335241600a919083c300540f048ff802a444247ec0151a1123de00a911291df00548824029802a00a2303c0150c0d23961ea907d11bb49cc3864363902e204c3fd880306c5234e00a912f0cae3022467c6dd118b09fc120945b1bc5091e123898e914f017496a83e911e121ce43988d5071a2482439c38706fe234a437c7470d2d1ff610194a48fc70914120903c8f83160c8be47bb8086528a3dcc3ff15750d4e1a993b48f630f5464947af803a356239cc28113851c262e594ec857f00fc15f46ed86065222135c60504d50e8e36483a28dcb1dcc8ad4557844e155a0cdc4bf0f6102060cd808088c719d423146bf85fe34ca33fc2ff1bb9169e17f8e588b1b0bfc651457f85fe3a7a2a8c2ff1d35149e17f8e02899b0bfc6b6448785fe33a2211c2ff1d0d102617f8e9687df0054171802323fd0f861e794428373087c0dc426b8d9609aa1d1c5f725c90d662c78a168643165c91042eda4764732175c621240906d63828fbf1faa0a3c76641698b1e257202ec3ef07c206d402e91af02d2061e0118187060e0c2c4ad4187a846008a0b4c243036a0b840b4805d00460904823901905da061c46588bb05d63c0425484b70b5a2322175c1b500ba)) (q (ReplayFast.packedGroup 6 0x173419e844f24023ed43188d371a5231d431dc525030229ca318c34100920cf42278fb500fa083c1bd93b70b960d346b9825106be18162928a72889f341c1a68d4486830dec03e820f04161d3c12983770c620d2c9db872506820d3419f84571a6e344c35386bb066e13ec28d80191a46113c306803f1a52408c1f8434186f61d3c105825306ee18c403e820f276e35cc681850102fe0d046a786a7066e006431d844f0c0a358a31dc37b14cd18c61bd874f0416094c1bb833c8c0b0fc4a5991c8867b0dec03e820f10f229646868d4f067a355a1a5c34b0c0a34641a48d1c8c0b0d341a78e128697354c681834b1aad113e2e585cd0c36113a300c52507e24eac9be45ed87022f6a2d6c5ad071a0e2453045ad94520e2c598458b8086055a2acc61d0c81143e620845b86e229ea201cd29068e37ea146c28d0c650fc629291628743112431443718a7e30da146c28d050e352a1afc17d02fe32321adc2531a5e0a4c63d407d9c7e01f42e385cd06b611c423a93a31c7e0d6c03e85c70b9a131c23c847107410d6e03e85c70b9a0d6c72a847b25510d6e03e85c70b9a131c744921308fe339a03ec3f10ea61d0434b835b0b9a17241b884650b8e01f41af8e5480fb0d6c2e685c906e211946eb83f10a0a053c34085c70902182467384c901de043c6508033054a18c443e878f00fa08fe02a8057047d0fc61ad85cd0b920dc423283f12426395423d86931d110fc6673869308fe3a221adc47108f211d41ad869307e10d6e23a847908e214142e385cd0806336c72d84c91aba37340878c9701de0d6c16e8db486b700c44318acb0f860d6c11f44038b8e1734909835f19d50fc672d83a1a42633aa1b8c5f50c0217f44c2435fa27a13221adc7cf1b910bc636186c113090bbe2c7845485db270c31d898485cf167ca304263831a170406991310f810986007918a84af08840a0859326064c0212ac75f0b3602e40dc42478b1e468211bcdf110e906ce364816d0a65061e2c78583179502360468926830b0f8c0ab417785be0172059c2410165059e1c0838b05cd03f625c818481a3235c1be88d4816f063412b40b39bc6243a046c023011a02cc0c380b706160c0c0b38916816f061c01188cb060a059c45940b3816e0234059805d004603f4459830111760dc41f183db0cc222dc45788b111722334067c215281902de04680b300ba008c112830301fa2e841b883e307b6198448488d111d6242ca068918816702cc05b802311920c0c07e8914816f12fc068408d81fa02dc487801b0482004c462808d06e21b7438288731fa902de122801b0482004c0bb88c5011a1b7405b9485019e24d205bc8c50dba02da0bbc8b3121a01741e1816912321d7c899881511021c1c37386e9122625f448541698e4601720b3c01b00260e64045934e81fb006c120801301160ad436e82b081b3163c12388e881a3017430280210c0219c43ba93830bb251c42ce81f92589033e011824125a102de120870507123f52059c0b3016e033c06c84a9095e17844a940cf819e02dc059805d07d244d406c40cf816e008c18380d1019e02cc0128013283a12bc91c88df02ae050478c40d1816e034405940d9895e12e44bb40cf816e033c05940d1895e23e2067c4af125102de45a80cf016e232c12088bf019e017406883db117103460688371116d03464598023048a006c120801304aa0c7480a8fc101123b72067c8c1016612ac46480d1019e44d2068c8b112de22ec06888b1019e23343af80231182036405982ff00ba0f0c1fa84ab119222bc07e88c30b3a231c3e0818d10ba218442087b710361ef40d98177080903f62bc88b1119a13ec0a185b912fa0f8445c40d1918202dc46580b3095212aca5488c8819f230405984a9019e230ca3184ab1191033e46080b30952017401280210c02004c27d8469095623242d6918f1162056446388af0286165c22987271f7502dea6080b380ba0f0c01180b30cd202dc07e830b01a251ec06740d18ec220ec44192fa819f03f405980cf016e008c3b080d111124bea080c59108b50346011805d01a225ec1f2895281a30894068830b0f3e04043b0886d0ba611e491640fd819e017446680fd07ca22ea081c4e30a6503f605b8023016619a402e83c30205033e05980b7004619a402e83c3019e03f4081c309044e3c0207ec8bb04c622c40b488b5193a22e2067c0b3016e008c334830b044a1a2205bc0b701661a0418b40b780ba0f9401180cf01660c2c05b866900ba0f0c130947b11e5033e05b80b300ba22c406783e91199033e3408263030e22ec0118669116a222c98d88ae816f008c05986810cd202dc06788c1119222e406c80fd119a1d6c0b381870205059e0118233116a0dc445b831d177e202499b87e1115622ca081c18b004603642e2805d07860914120896f1176101c40c881318d21f7c1f8816305e21af41af8379116d03f60c580230d0201741e183e5030e25bc45d88b50ec6101c28788190f6a210c0d940cf80ba1c8c05980cf01fa263c20a92f1119e246207eccc30045033e01180b30616069402e83c30ab102de059897d034a1a0402e83db030e1e62059c0fd02ce033c08182ed12da008c068805d07860894177835b074219841ed8923128e25343358593114628ac43288670fbe20ec378929f027e100c4858303257a) (q (ReplayFast.packedGroup 6 0x7060e581c10421100e201916d0b61217e2008b3090bb1d1c02e8041021a02144ba897f077921160ba82108ea71d4c3e24841a182433423a90c8904f0a6414b8f069043078419e48138e36115a404c22f02351fde3b78db90d2d1f86659827c8fbf078467f47dd8a2a30623e0c7c10fba26640a489928fbb050c0a289a48f83267c4e9814113551ef6524833502d6180a3dbc34d1fbd1e8e50b85728f3f07ec106811a8adf1bdc2b7479d834608423cdc303061a2d720b3c74b0ae903460b380d08f333fb4832828120551e4659e8b410a7e28a23c6c289052a3f2a3c2c9c713ca0c044da477f87560cda3b4c56d0caa11b23acc3f9132e08e23abc19900511d4e3c086348a5f14bc964474f8a2a10aa3a4cf3d20f611cc83c4741a426535238ec16b02751c5e2d288fc833f007c0cf91390aed1bbe1cb92d285ab0e046bb419d85aa067494046ed8d2651aa36fc5090a8914ae295855d0abe08e402494688d9301b403482108d8306ec10846bd8a3a4e3a354c04304a11a6e23484670caa15ca344c6ef0cc51966108898904a10756086810703aa084231dc519183118ce0c7844a8c6318c40c0817d1ee118c6767817f1d850126024869a8c0b01245b6449980921262300c0491ec517be02488d28b9b0124a4a45cb80924eba2e4c0490e39171e02490428b6b012438b44df8092137a2a9c04917c9092602482488a4b0124a4945178092154a282c04927ad137602486a888af0124a45444f80924faa0f7c04903dd10f602486de883b0124a4f441780922a0a201c0490ed10fc60248cb48757012494e439d809244021c4c049263104ce024813286bf012449e435b8092471a1a5c04919050d060248920867b012448e42d3809244ba164c04922750a36024917084a30124894423f8092448a11cc0490eb108460248210841f0dec32c8ab928a90816534853b14c907f60fe8205169614fc5a442058a823f320feca2d145e14ec51941d5809206ec894414f8bee19020a6d44f00fb14ec2a08a728093012403e8a4681ab2ffc29f8a6080fb01242e385cb19822eb2024c1fd00fa083c9db825101aa0e2436e85050092053c6b98d5d0a0e00f4304842910421e0414640d581aa0b4c16480490a0a0a1c305820500fa083c3928a59029a146c35d86a70696321a06ac2d30592012428281d504a200ec11c807d041e4edc2e485cd1c6e32e406a8c971cc239540be823f083a049404c877f00a90b4e06a82d303aa336c164850500920a1c305814f0c6621fc3e693a51b990b4e102807d041e0b242828049050e182c0a7872514b24edc0a6851b15021aec31986a710ee381c201877d07e10a4e28d842e81ab109c16480490a0a0a1c12880d51cdd07560ea820484a3081403e820f14b20d040fe4205829a01f4107829305920b4c102834f08ae39b428e87bb025a024c0e88ccc840b0b24024850505a60a1c1028e4104a214041c48e6f1c690b4e14982c9009208146b9850500fa083c169851b1aba182419e803d0a0210a440f877d07e24e6a169c14d1a9e1a9c03e8ac5041d0a4e0a6807d041e0a4c6488c7b190e0d3c63a851d025a4e3c7368c6e85270b240a6807d041e0b4c1498d4f0d4e2b12149c2c90a0a0124149814f0c164e221a5c505047e053c22b8e9118110b4e2828049052608fc03e820f09f6147428d845718121e4441384171aba0d3c71a42c98dba07f2105c4ff1cdd01560188055050a01fa102c07d276e083a0feca6703fa17242e5814d1bda39e471382051a321404092807d041e1d5c3a487410b9a082c28d86b91c3200f41a58d5305a6364c70f85252656207c3eb877d108e0fc426e8d890bde17ac65982ad087a492400382e30592517452442c9873a0eac1648dac85a71834280807d041e171c2e4835f2812338a105c1fd029a37b410286a700fa083c35d8725069508160fe814d1bda1a9c122807d041e1d5c3a4820b0e8208143a78a5910f2392428e8377077e1aec65982d315f505360fe814d068a0d0c6a986dd067b01f410785c70b92115c736851d261632fa0a6c31b067a145c19e834703fa354c19e8347024601f410785c70b921b7428293b70e4a01246b985010c024e6c63d835b005e01540be8c090f1a1e443d18827029a105c0d28d5d0a3616d21c4c07d1afa083a0eac07d041e1c942e385c903aa16da19ec1fd04a20cf468c83418dba115a19ec07d14b2083a148c00d1089094668e807d041e14742e385c91cda4c2c66a41fd80fa083c9db834106f6082c2e5874f0b9a07f4148825107120d2419e8a591c820ddc29292011c710e2603e820f276e07f41a0829104a20d342e585cd089e480469b85251a510a462e68291051e0a0c2828d7318f614946c98d6283fb0d041c4838d06f61d042e581fd23022992128cd730a4a09421a0c34100fa083c9db85cb0c620d346b9825102fe1812318c34100920dec3a7820b0c620ddc30e930706ea1a9c303807d041e1d24102863b1a0629649678e488c77172c2e6837b0e9e082c318837724020dd4353807d041e0d2431d868900fa083c9db85cb0e4a0d2c71c8e410a3a14945a780928c770d242e585cd06f61d3c105863106ee48041ba8341009201f410793b7055a1af43928c911c7218ec72046bd8d4e01f410786898d7613ec28e851b1cde348a318c341009201f410793b70b96) (ReplayFast.packedGroup 6 0x17ec0ff81750d8a4b7c953863b09c6234c57f408186f602cc1cc82a90101045e042827f0d0203bc0d2896b0422001466e81470fce045c18c844b1bd1051e3ca87c50fa22e2c65d41178f021f9c31783191bd1020603e868f26e20bc4089810b098612a43b78081022e0fe44ba8210822f197404283c307d60e841a891a1028e363c0418abb022d051e219814686a300142bc88f30902096a040c2db0d1e044c08584c3010e01d41e1816303fe082411c86010dc62614314843310e602bca39916d0ac20fac479813d0102051e603858f14c22dcc5fd9287180d02061138765103a205c40a87a90fea22040c18707149e295c1a88a5e80fb173ca37910f10de2b5c9978c5705b601f41228147078214dc49b8945124e25444b2935912e501f616d946f18ae19bc336932f15ae1e7c6428087010a1dbc176886f221e0f0c2e78537157647041f58229010215f403e899e8afb173c961928f13221d7440e857d1b3102ce0598c0f89f20e6a606c57915fe33dc98e4b2581520b5a508c3b305c1048629081330241171e55f8b9f07aa2ed229dc7b91649045e2e7899f0a762ffa059c1170dba516c05944b18266171a08bc4b1022e487c06f82dd22ce0e6a08bc11711f1282e14b9010822f045c34786930962130c16f88d71b0a366c06ec39b22ce08bc1ed80dd11aa0e8632e81e10ede08e422b9383130a1c0407983a0896312c4349811689631dbc1cd91a70dae045c1ed83f7021e130c16d921f0d1e1dbc32e81e104721b8c9af9371078651742c584a908ae4e0c4c287010c5210cc715862309c614842bc84b126e236945c6945d0b1630346a644b18eba0b043838f210442227c50884b11415303653d8bb502822baa462c0051d1a0252160c75d0581174e7468cf285830b042e94117822e2314a2d936f2662020c46d853f12c92316462811914cb0b7c47cd2b50735231636e8da50dae045c3b7920f0d2e2b1c32e87410cde315c9ee88c5234e0b7c99785cf01062aec3c885bb218a05dc3f5ca6521b623e236bc4d7073505de990858f06e1045e3b78f7b163219c43f5864d0d2e07ec31c86d70592229408c8177022d22966d2945b0dee11aa040c8a501012f9649c82389797044c0858210916b22d411c4bbf84a6007403292cb0d912e86a0583329717351c01c93ce96db4a4c3e84b518e0a3f54767828b1f851ce63398b888e0b1c1439c8297052a3b7a5a7c1e116931c4411c4b339b860a046a84959875e0cd23ccc0ab08cd1e363cc878d12b12b763648278958702fc062802894030ebc28b48e984520174474810921fd23a608a8211018a2622356c1970d591fae3f58b192776350a201c40323a91ab610187fd032a23a208bc6f70caa280423591790d5a005c08b94dd08990a3e00e8ac3051e0a0c63b4ac3803a32241428d50955f094c13b8a83803a32ca470c8e11be24d042234a81957610aa11bc23715e9299e3af870724e64c6a532d0df21b63d6252cc51529b928fe5a28b410b262a82517c05d03ba077c021898882cf080c0b34a2d9ff23c1414f90d0945707fc05788fe94370efc0cc877f0775271e12d8094935b05cc470836d1b1d02060148b8d010121f643e821092f3285ca6547878f0e25e479449a588de3d9a335cb4516122c7c59c8b15164e2d0459e875d0cd6377a4cfcc2b185e091c5fe499996a228dc29f8b56932f11fc238847b1ea921161ad8844932330e42558c1e841f083c993498f890211f474c45258a4a525c303498b807a3c5a4bdc6cd0c5125e63c38f2692ef517c85d847d1e9d25be33993f092bb07843ac495b9fbe41ec7c8906524fa25667ef901f050641924abc4570f65255658a8b3106fa2c7a4a9c01704e92536514853f1679252e6f78274927b3f5c83a8eeb053e24f24a3cfd720ea0a7c7754943a7325264a4d493d9fae41d4775906f0c1600c46574935a0e641b4237907092632bfc7ae492b957e16445d84929989e4a7c5c549238e9211f42378f3e8897183c30986110896406a482c087010a25ac05789049233043448c4921843a26b248ec3ab0f652466083823f11dd245e11783f71665244e5578a0b029228e2487c8b90781242e51f929f14fd240e55e80950265240637c86fd0c8923f630d9496916f0fe411c828d851a22da47cc46f1ec923ce4b581d891e325d447b821091d71bfc6fb48e98b961c02473c6c304f9237e30086ba90fb005c43e48d783f6083408a486f8e7621ba46ac6c904e9234e11481d891a304440848210919b182c0a548cb8d9e08e2464c06904f5231e5148b410a822cea462c39b1b71230e3b3841c918319cc171802307fa1dbc45fc1e1047122ee1108bcc836745ac0d945ed974a17b453448b98c9622de37c8606916b347c36686069167303460788b18a7e29c2102c2050a8214f460948af8442266a456c33107821bf430348ab8c0a112a367c6cf0d96181a26fc1bd09bd19de17180230cf619dc55d48a78caa08e2445cabf176a2ecc8a98ba891131b5436d82389107193c303487d803e05d206ac0d518051c7e5618a1b14e11c6638c871f047114be5ec838114c101be037852e90ef23bc4a480ae90e723dc470486b8066182465748659b0a3602430c8611ea5218e0558b8c90c303e407a8f029083430442090c283df094c00e821111fe07ba0edc7650371072e10081f903b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda4010876f06ce47ec32e866107f60cb47fa83ab083a17ec50891610e02067c6f5432d8ede09142f680211b4a0b846f583b3065a24e420e436980421dbc1b483670cc209141fd86d71fea10741d78a0100320e8236bc76f0bda00841fd945d0c5a1a3c500841c8c5b091435380148bf72e3471b801f227117b612c80208afb18fc15c435192ee0d4423f8f4680fb25d41f5402180fa008431f8d1b089514ee2f6853b14960df4529453b870a0e2c5ca44dfa6ce0df41c58a508043198401043ed9fd2417414b8ef8863325e41084289826a0842141ca3f1682468459840218632197401082df00ba01f45ad82890d1a1dbc4ab828312a90a2601083190cba1a3416f80c900fa2d6c3b7805d12ba255c70883ed0a75008618c80210d260462010c3190d261e7c348868d0cba008402e89568507007414182891a910fb6599801c804301f418c80211f6a1a4c9b883ed0afa1e7c31c86910d1a01f45ad84df0be7115c4c2457d8afa1e321f6c6390d261e7c32e83ed163222943f282c88afb1e1c14a892287db36945c6402186324dc434886930d1a197403e857d12ba00844be846b07d915f618c865d0d264dc42be807d16b60faa2bec07d23a645cc1f6456b95422d141ea8b3089bf241c484837d121912363b781e1116d116e58a8aa116824664598444b8cba1f7a219d0650783417c23e8f3886a325dc85743198cba01f467f87df0d8a090438a891084b743145bc846f1d55058e0cc893a828f300c57382191882300c5f88ae70ebe4b6206cc39907d502ce1e9875f24e901f6330807d0c7e036203ec07d01664ad40a380c9098a096a0a3c0b3256a051c0b184c500fa096e1bd80dc82c7361446b8119045236040ee851d11bd051e05980d9256a02141bd807d098a017404382a923f60b84327816301ba017411480bd028e054c096801f19ae37aa0b1c975164902ce16f80d907321dbc0598d8511ae131403e837b0cba3fd415a824104a60bc43d782390d76045c06e41218ebe383c448411787ba4fbc38087170b4a055488a40b3898a01f44b6807d01b20e64090810b0226130c15493710d1e02cc1f5811703a618ec0b1874b000a096c5098e371d19058e3b780d905e20e64154807d010a0484261811302161a3c05983eb022e18ec09e82db095247ec03a83c3098a0dec11c83a109be1b8c0b189050a621144219831907820d445f38bf9286224a21e0cc0b16ee2fb45ed943109190d46533875f12164a443834319974a292c5dc8b63043e060c3d5848c81670bc43b7916d116e38dc6c780b31c55045e03e80d907320484347937105b619740858113098612a415491fb010e0f0c26283dd12d623cc2bc8bc9063208249b2811729ba04ec71588771b1e114455d862d0e1a227c45088431036242c98d8bb086331a3c32e876f05e208e430087010b4a1aea090c76f078613141768ad705b647046208a7717622fc460186e914cd03666078a6501b1037662080dd15cd036636e80d911f10376601859b11c9036616d921f098a01f406c811911ae36146cd8ff5098603741208de3122903663b782db243e1b5c32e84c500fa4d7c06c84c30d1e4dc4a2d945d1b4a0784234839b0b160fdc1ed82390c021c044c293831b1e15ac71584e30ae215e45738c4114ee2f7c5d889e717e103663b786d70cba131403e837b15ae4cbc34b866f07360f6c404917301b2181c55d86a529ba258461c862d17be2ec45f88e9d18650366467891480fb198403e40b3810e0fe47f288f0815323dc29a407d8152031c06080c9016618fc03e805d05e2173c16e80d9056a094c4a1801d143a0c648df8d75002a1aec2db8109022210b41288120863302a432e80b30c7e0dec03e80d9056a250c58c918500ba0bc406380c1143a094c00e92b501924fcc04084a90d1e180444489850dc609bc1a88c0d1275020695a805d0b9e1d0400a86b50b76020206cc2dd0cba0304064863f00ba4ad42e7810f021a041c9b888ef190a51bc4378015287e461435a8fc9010102a6059863f0ede01f402e865d0152046446b8d9b1fea12a4261860111121aec37180d907820c6429290f705690c6603e92b527e60c621e0c22910ca14748ea40d981523fd403e805d05e2235c44486e30232180435d8d9b1b0a197438080f301b24ad49f9811909520c621a8c2c106a229b218cc1770582116a06cc2290b4a0772054c0b300fa0174178863f0ede0aa4043937105c20364261810b02261a3c05483f905a222dc4ba821110e618a2054c07d01660b84154808526e2036426191270d1e044c08584a923f6197431f876f00ba0bc495a837b1bd6007c05481470b160c6438489850c52173c1e08209239e23121e0d3f3116a084437187010a5a15c42bc82c1180e0d463dc91a08633173c71588451b1e001404a8abb0b763a320a3ca2f0f76360206cc2e10c7e017495a85cf190a21bc56b8015224e1ad435286a70aee0ef42d880818be64d6c420407d85be02cc31f807d05b6487a03ec0b300fa020412082b4810301f4059839906f60bc404081190952366c46b876f07863fd411c82b50dc6250c0418a6d11762982040c2f107861d9440e88151102366c46b876f07863fd411c82b50dc6250c041870708b501f6059839906f6021403e84a9098602044a8936f0786173c8d08147010603620a3c579004a) (ReplayFast.packedGroup 6 0x2222130c64d224e265a102c72305c1051e9b880dd04b617240a383c10c9a198c5b4820514260242102c205171a38dc173826087830d441d0c7211b15051e12d8091028e501c4b291ec828f051c1e0862301224cbc2e480dd0742257498994d1161a1dec25b8a548743051c06e899f0409051e1e085c901ba0e840a3868505322d0a1e0c0910b92096c326917310120b241e04a13a8ce51aca6849d79faa3e1c1a39052935b2e3412d499f84b6267c4b28808933f096c1308b8c8b930374048879f15ae4cbc2e485e1045e153c4ccd0f9289a511a2e4c0dd04b636940488b8d28b61724328d4d10ca2195633c891a8b930244997825b1b4a2e341cd945d0caa17224cbc95705c1264635c866293174d0c22b48a78ca2229a4bec65112e719e455d496f8ace14824b2c0db171925760708808914b2a5453845c98db61b1c1fd94591112115c2e491371a1e0de452486f50d751956a2e8da528b602441cd83fb0d6a13cc44494d10caa2294235862722724d024accf5708f2435a4abc7230cc52196151829520191f9e5d3830116c91ede870886521d516b63db8f9085930b242d687e7173d250e24d866284b70244a6d825a927b4d34170425ba6e2096a335c6b3127e228212dc25b01221e7c06e894312ad096e0b7862301224cbc04193fd01ba24f44a29215045e1f643b98f7d08260dec27c83db04b619aa49ec091127a255e0b7862301224cbc041895581ba25163c880d5061e393a4a1cf7d06e2503a38cc33d0e3201724a0c77309f2241a49ed2150fb24d7a499c12f0b150cb61968fec8e931d2458e89b106162c0a3a4c74906060c445b2474993ae0c144e046578ee61b1c3a446538cae194c4444929871a29c2493d36d1111248e1fd86c70b951ece36d87b28a4b48f4292491d8bea4d4492444ab8956312a48ad0b71e8d2446326891a91f300fc47c490d8b222baa485c38f0cc52426247918d1a75241e2e58662920b07e425348cb87f6232a459cf231fb211dc7ee486588ee3daa37dc6b315b1119e9ee846908ce1bec444481b973a4c4a278c86510360c3c555419f833e3cd423b903e871f17d432041fd83fa22ca102c0d727c20e3c27841fd89f608140fe830f120a2a4454b49058a7a3172459ca8b11660c3c0fe48fb8072262a47cc03700763c7a479cc2d16760c3c5fe48f1898e129c474cb71093a4ec2432c86515b5233e82f8f870a0e419a1a9c45506a522863b38b4e9123362c98f487389e6129217ec93f05f9219655583011569206e555830515611a26138868885f74d84032935f01be0bea344c2f30d111fd61e98120822f1eec08b47eb9f263f8c1a3905a87570d9c1d581768f77182475084288f731ee43dd900308f23ca23ddc47508ee3cba3dccf2b1ffa120480447b38daa1e162e58aba8eb3418c79c847720bd1d261ca94188e2f1dbc3ac46d788aa23ea344c45514990ef610f83bc817b017405e45ed89521c5a274c64b0d1113162d284e886ef166c1bb44c388aa2502246c45512650676357895881c7038c0ce42e78ed60b9a22ad2d7011910f61298a828807065466b43bd8cd237ca1dbc3cf18bd0ece0108dd286ef0f3c96d43718c9210f20cfd03b207211cc7994177804202344c289390c5105be4918749210e11dc7a04147a2be42c208bcf8b1fb20d1c82b40dd80420242040c78506060c345b94021898a19840b780210d8e2c2c0cf85ed07f603bc34083b3010212a4261868f01ba032406380c105be1ecc02e837b11fe0de446890f7022e1e543dc8282822f0084363819f0182031c16f805d11fe0de432e819906ee123206ec76f00420204347841d076619741fd8d9b1b0a1f8c0a385f701ba045c1d980dd27de036c11480210d8e067c6cd8379028e09c413980810d1e1dbc1fd886511d237ac28e8402822f045c46f40dd80421b1c3b78b0b033e0ecc6cd823d06f617b404084a909861a3c20e86e306f243dc0a382710106037450c83b702ee0b0460a899906e2115418086d714710ede50c8177248e468460a4147810200841d98d9b0fc6206a040c3b30cba05bc0108b0b033e1dbc437869724be04649658671077a02c406491850102051a1d9c16f00421b1c585819f0ede17b41fd883125ba1eec261868f083a1fac3fa88730bee0ecc4d68bca876720c496e86ad19520edc1d94873804217b40cf816f28b61b1c41892dd0f76206e1fd860113091fd601085ed033e05bca2d86c710624b743dd810b07f647ec138860114991fae010816f25d51eee01086c70ede067c2f68697265e25bc1bc416f804217b434987bb02de4cc496e932e8fcf0e3c52347bb8042067c36e823c8f7324f44138ed1054a3fea3cac7b90f291ece1ba930711fd1eae47583ea8f2b4d6c60343b7876e0b823c6c71721d23da423b90de8e2f265c3f5470794c2050456a46d7956e0c0422a462d9dfa0a5c7f643b5802e09e21bbc2731275067e01083fb0cba0ed43b7819f0182091406388ff0d9e0ddc31643b58ede0914346891c86ef1a3c46883b50471067e32e824500420fec0cf84c30ce21dbc1d587b30d2d067e01082450cba067c3ef82450cba1b3c1fd868d0d221a4c1d5932f130a18741bb45fb84e205821d9cda51bd50e868ae8fea86d33fb473790aa865b0a6485e42c98b5a2c520cfc021048a197436783fb033e1ecc35782c8833f)) (q (ReplayFast.packedGroup 6 0x165c57e4993830e2f4a4c3c7450e9a22d24bbcf1d08ee3ea24b7c335268617324b2c6b70e22181456c437186e2198a1e6cb01079a2b424aec6d504b9256e01c8f2c8ea31d143a687511169256632694ca8633193424983188bdb17b45e849558dee15da4a2ca9f017226ca141c56b0505218643080f901f63ae2478cf3b20e603dc77547f1825a145a277c021011a13bc2254447888e11242fa87f08e2f417c389cf39090241a2277c2b111e210543468021011a13bc32e81e10e2513be349871709de17ca38bc8f1082a008416e91650102370c2f947138c7e47841fd94850c0605ac38b452f8d861c4a26fd36709be14ba38bc76f0042023438b85168be718e43b78021011a1a342f945c78842171a160c58f058125061038a2a814f029c10849278c5222da491c15303760124014491d842e268248ac2250436264a478c021011a112c3b78021011a18fc34686390cba261455d838d0e120a3c3c848c38a0a0332452c8a5132922b630191e08103020445648318fda20c2456d02d136922965138307143d224614a82a11da905360a688a4908b26dc5a389ba834700640d148318b3a46da1c3c51d070e0b4a406d1c514511f8e5a2923f167d1ebe73790a080df01bc253479d8e4a16ea2f7c2430bdd132601084c88bdf17bc1c64797a91a06d2382cfdf1de20a6c83241b5836a2d443828e748f1b26d425c8b408e271b1422641a3802e068c36446ed806600f47634655847e43c230fc7250fb90e3636c86d3067a115c35d43878d461c4c35d437f870e187c1bf838d14a1189689b91090a6214cc3128e768c433df4164461f94520e0458f43879722291c1c38b1486730a2419c435186a225dc85545ed897612dc4ea4345869e0d147f344218bda301c1eb8ad4804f3ef4013850b08410e2636d8457071117b61e983d115d5093e9ad824f1769162e84e83471f5507362f6878d039a2562190c32115e512ae50b879887131c04444435f8df6187c45043538cbe22821a5c47d1349075628684ff1f5907362408f60838707340e18210811f024404783fd07ee00845c1808f07f60fdc06b91e11b85035e9b6808f811e4b740318091008207540479213011e024408794db01ae023c04892dd00ce018c041895505be2b4a06bc08f25ba019c03180830122043c083802100823ac4a2d834b029e1b7443980d712b50d2e0108791218a035ca6886750ca9035e06b90f90956511a182c05d039e53220ccc199115906ae1fd839a820b06ac08242fb946a0d4c520830114d50a26098828881b719bc314408f811e0fdc17d80db0122516c6d2945d02260d7c376858a83fb08fc0ae40dd84820db432c408f811e0bec021945d02ba4d1c2c5408f85f6010c047862301ba0c140ae8129010607f2182c2fb00863ac4048808f01ba2e0c33b900685f74dc417d830501ba1dc4048838f212e489a17dc091060a037417d841516161e7217dc30501220bec3b8808f01ba0e241cd834b170636e4803438981220c141c485c98ee21e5a1c4c0db28b6044c06e87e286a70c3c51d434b86961c4412991e70c421ebc35d430581b60244085808f01ba0c141a98fb50db2053c36e945b1b2e0bf45c1435381220c141a98f7d01ba1e721a9c30505f60e6c047862301ba07f43628c4526c63062182c2fb0122023c31180dd161621d40fe42fb87120d4c0488771244e167406d945d1b4a516c08993470216023c31180dd0d6a144462293c305f62e0c20a830508250bee1fe82fb05fa2114651834a8713024406d835302261fb406e890b0122036c1a986c716161dc4a2d810b011e03743708b830d6a0fec17e893f04e2194c8904353812217247be808f01ba2e0c06e808f0b9202447be83530d6a036c085838905f919463288a328fcf2ed45cc880d157d19463f38a088b9317243b9809116160fdc06d810b011e188c06e945b1b4a131c36e86b50ca213cc25345c981ba023c06d862307360fec6d285c91705096e12d93b28b93131c33e85c88ca7194c55d45c9898e172444445f9a16e17e448a84751e951f9e5108a25193a28da3bdd3a505324ee238ac2991cdd0e2648e899084bb172c4c8408f81ba09740218eb128ba057404780670712162c9a3806301061dec38a879087130974a2e858b01b602440898043011e0e241fb835b0ddb06f4583438984ba51742c580db0122042c0898043011e018c1c4839b0d8e392441843839762291c29f8bac84bb4dc412e838301210bee17d8d8c87075174a2d80db0226042c06e89430ece1acc39087230e221f9c19b85dd235a0d2c26392e9130e0e0c37688f105c10e0e1cd86b326c61c54361864707051f9e38886b30d8e1f8c9b187f311851f8e36d8923212e198c2ee86b30e22230c27984c68f3b1b541cd83f71281097606e825d0ef70e3c4c8425d81221ae406d810b01ba26446c5942b191e192c9a8891d124e3df438a8383083a09743b88d9d11210e0e45987591a9a0d341c146518d6a1b5423388a709e62aec4448d8f26be172688e8e4b1cd225ba1e0c8a708d50c161fb840b07b61e72130cfd71cde41b20a3c6211141036e9b88091028e202406d895d1359096e3f3830f060a2d720a3c1470c4603745c1809101be4cbc8f680831289051e164814720ca024412d81471e82480c847839b265e1f8c6ed80dd04c236943288e6928b2) (ReplayFast.packedGroup 6 0xabc04740d781ae023c0a340d782d2035c1fb8a9e81af035c0b4817b0a4a032442e8317156e2a54106879f1506131a42ec0c9127914960b4852507d60fe454f452582d2017429280b1152a250c0028a3b063e371472384fb0e2914960b4893c82f705a40bd827f285614920bdc14701ae05a4319913f02f6023402084cb144a2a0a3e9c9d10df72ecc1858b5e8cd7071c0de835a8c670044877458b87f20cca06bc0d702d250aa166c2cd16010ef6033946881af051c1de806702d2035c6478d8b0c65035e0a380d7077a05a4087808700ce323c18b8a950cc6250c6c5844d0406193c2738876877b0ef40a3816901ae09fc292c08d152a250c6c581fb041a001427d94710faa39bc87e8d6a877b051c7dc806702d244fc4ef817b811a134455b817b15290d169ca82e082d319ac517866b028e035c1cb82a909f205a41bd83bd0df61d54042808704fe13e43b3865f0d661ae427987230e42131c29280b101920304086810710ba24ec481809312fe162c4cc83448a4b131c997852502991bee27c83bd1b1e1bea1dec02312e225b44a888db126e12dc1de466b828e3ee4046898f0cd6231404686b3246613cc390936b09961f4a4c7c14701ae09fc7dc816909a22bf43358a0720f642448408fdf16da4dfa48fc02312e20c244a8435f811a4afc48f416982d20d7c4c78a2f84622c2a4c7c35f011a23161a981fb16150d7e46281698eaa197c0b4835e918b2c740a387e5118a1d9c35c87230e421c4444487fd000a2f1c4c780930129231658e814700ce131c0878113091e1ae439187210e2228bc444809311892c7632f808d163a1d541af4b1d95fa13440468b1d1bb60d4a58ec08d163a0d4a5a3c2a9011d2cce03389de92cb1c6c4b24b1d87ee0ff45034b198ed6489a585c76726d12c1e06f921d07652c0e535939895eb0aac2ac48e195ea2382073d48301ce03ac224466b87fa023432f866a866312341988b00934b03d47ab492395aa161460048f1838a248a430c86111e124ae14582811da9051e36e8146922f042498f476d800a39bc18f458b878e24aa1a2c3451ef2162c1a783431f29051e0a3876d23660f9418b91b307ca0fdc54a42f5a77a173417a8ba08edb051c3b682df122e269251fcb451e6e2d024d2c1470eda0f8c1ed83e507862bf41cc8395134a28fc2688a4e947f28a45a28b1f154228fc513c9e7164d26965da8bb1157e4fa45cc4345944e0d144d24b0187de0bda1e6c3cd07962e0257fc2a505323b5a3b6c05d028e0fdc3b68a9495fb43ec25d84b713e92bce5358df08edb051c3b6841303ee017435c81470cbe0fdc1af8af18106053256dd12705c12a6e05c8a9a95a3423c7b480f51e212ade54a894307f24d1c1f54ab5980e310c1848b8495570a9414c8ed28357074c9a241479556051c18b82b503562a52558c6a50d4e1ad4a004aad9e7641b423b90709557094c00e8147153f0c5c54a4a6d8baa241a187d21d246a448426581f928e10bbe1778a6d13ee0c3c4f24189a43a2dc488e41478e46051c0c4876b00ba0e6c37d83fb0e421c444448679143a17622c4cbfd185a0c4c4f74147856a09040a3418983121624529c6b926991626529818905ba2aac327824306f6198c08c84a9028e1622529c1891556109416e81190952366c327824306f62a7c529814d0106189c48d4aab955606249a68a0705ba13443908a64955706249a68a9f83120ff432782430cd52a5e15a839727312a2e7ec907f053e3bb22c4c2b51bc62e0c59d8b310b122d02541c5bd191e191ca1584a694a70ad46f18282946b0c4c5f049ad8186032c01442ef936a2cc41898b4283932ecc5cf831313a106265298a3501920dec0c481c9056a378c92b89b5168a2cc45a18b4106260bba0e4ca5303120b7c02e8a968313294c51a80c905be0dec95689ad15160ad46f181c924ae2c9c4da8b3116862d041e283130312269251ac37b14a60b7c5418a9f056a378c92b8a34953f294c16f805d15062a5e129801d152b323c3d9894292572ecc5cf8bb1125650e2548d157284e04a409588d09507294c1bd8a8315170b7c02e8146878f2e645cf83c7157d051e129801d0cbe051a541c2b51bc6495c22d4147828e1bea2c0cd0f226e4e62190caf10b020c82415cfd720ea3bac8378bc100ae20aa53ec5bd1a8129b6188830d180929ae90e90f7091a51e417b4a67a91e07323e9ca0714c916be2d787d294cb2994915908e94cb480c79e847b1e81297e13e839704f1295e10081d783f2075a52ac2530039294e102894314a60ad4129801d040a0c5c64787b294a74db436d895c949f3c4c7ef9091053e3bc2526cfe1212a0a7c7794a4b9aea1efc2354a41a6ae2904a0d8aea94830f5c1e58bf494770fdc1fc87949473301462183d515d128de6f88275171201a42534a358506171c60b4a2b90f245ac2904a279f6639bc7bb4a2581ca29f250fc3c5159928769f684ca942f3b6c71b497b888225ea509c43d15b11d463a8853483932c545099044837f07240df821094272ecc25d89d093ab003c68242859ffe40ec1428f08937702bc47b49b7a1ba11cc7ad49ada4661342357d2ed220e1abc98a49a5a18639bc7fb437991fe0de24d0cb1f14522d0c59883bd1611267e2cb859515590c865788320930f1cf44c349978cd23fca4cad0e71eda11dc87645818b02))) (q (q (ReplayFast.packedGroup 6 0x2a6455482c709f22d5a163c215072a2c8c58d859b25f20f6c59742af811e047204bc0d1045e0fdc56983c31b42074c12880e1055e025c3c842af804216742d4877e840b0f6c54f41ff83a22a4204bc0d1012e49aca5140d1804202be025814681534dc40a340978a264de203ec8f911f5008e0478087085a025c047863d143a008403e8d8b0c9a008c57d407d855e023c0108a1d0152131c0879339010a021c05780d1062e50ac4b182e10a7207fc5e5898900f9034615780a9021e0812011d33900ba0f2401140af812e023c99c8a1d07f60b1c057805d004703441f48022815f0b1c0108a1d0152131c3aa89630a72042c157810f040602bc0478005041221dc273838d12c216cc19085d2871b02a4087808f010a2c3c55e94dc858f008450e80a9098e1d544b1853904060abc087808f062e198c43b84e709350abe04780210c7a0aba04bc08f0c7a2db404b42af9106070e35985bc812f02a4087808f010a0abc13f81c3003a00146678d511b56370c1728477012e388402f8b651c35070e1c6846301520b1c085810f011e287404382af004250ac6c5831712c617e4170853903fe070c8e74463858e00843a687e51b16258a1c6c0a9058e023c157863d021e1b4c38c849105c21c9c2fc42c78152287458040a9858e4cbc0548d93143a2bc404782c70f3e18f436986d916f21e12163c08f267228741578463058e0e341e488ec871b023c05882ad143a118c16380950db202a431e8903071a24b435987f2925b02c404a80210d76262c492c2dd1b19240e04780b1143a118c36982c7012a1b6431e8784858f0434083808f010a021c8ab80930d5224cc01286b90a3a1d2c1638a3b0f4624c472148a780422662231c10723a502a6047863d010a021c07088a7016204343698463003e009448180a90a7200940708873004217f4012891a91db0914010802301a2247c4eb42c781622dac04a402380ba0f0c0118925125a24bc16388ec914f03840478ad7265e1e7c08d822908c6009436986d91562063c22b88a70c892ac60128ab109e5118e047863d16f223bc231802112352de602e80210e460c5a5bbcccf090238a250ec08f0c7a28745b6c2430042193c48d4a1d8042023ca6d810f0ee2130450e82e10e4e362c9b882af04fe2db40028fc7138e11dc6958e2124fa35925b6d4db021e1dc401084c1143a0b8439386631693192ca1582d28c33190430c876716912d9630d8e5696c704cc70a4b5d8b3a138c64985dd0e8a47625adc3eb0b72498c89388ea96a30ff41fb8080969f19840a34b3780ce4bca29bc4410a6d2c965c2830713f10dde5938aa1136a0ddc5a24b1d943e2baa586ca3d133a0c1c530426395aa30045fd8263180d254e82d8ee7053e3f4a09dc201027506260c4895308d52c2e507859b14f52ade7918eb7053e3d1224ec2d1093a1a0a545c217017206c2470cdf111c11f86118926686df08e41b787e0943f166c2c18ae4932b08c407084c102391ec60108a79096e29da3c5c0210e82051a2dacc0515d230ec3d88c428833106402b878a871f0e3c1f99467121607842da492b92563b8a457c60508990f1e1e38ab707a2287a3fec8af151513564ca941309a902ae24880aa8adb129c055c0ab0ada1ff24b0c4eb12c12c0601084c695ff0904038802895b702ac234456d8ada11aa568cae9096e2b9a55bd41115a925a625b8bb08f33343c4b482b48ac7158c3cc4aab804212a48ce8998953f28fc58a4a9b8406080454d49938042264c08c4a9b85124ffa505caff141529a614b900a93d313c42c88b0c93274f6c08a47e39276366a3bfcb3916861f8c55045578aae1dfa48ec557132608744f4413b840e04ec5124301842a247207cc30101f128362d281de9327155c3bf8a68915f2aac78548759c0a3f64305907e836721d40d9489184ca4ba23bfc225115d162e2c5877e8d371a6c2b84865837a055a294c52914191ede83d850d1f210d2e1a587b6830f061c4c947058b7e170c2e28c488c5b1c14196c8910c590a7614e886506590a768488fdf053a419254ac59b07c128de1838a9a94631ad44e14a0b94163c524e7c43d04f90d3e7ef9073069e3e423d7c1e126c515ee3d78fe9214a0a6482e4187830e15ec5e749c1a48e468459b47bfa30a2b6a3abc3b90f7e1d5a43ec2d7164a029443e49b1847218a437b479b82a60d02180c79b271503e64d889cf0602270207bcad101f203da517c17d00a926de32f882086970d2c4db4a018e42250a0afc15f2416056c34149eb8c162eda4bbc9771f4926ee35b87110e36284a1afd39106bd0bf622a82fc91731cec45c4199804a06624bdc67912f5263e22a89ea8ed302ac3b448838486220a4c6c08d00422632497c08d004224ba4b8c08d004225c2481c02512051ef635387bc90ef021c43b425787ae095a0f7c24103dd098e10b826291731d1c500440f91724c52206c40f254610320ffc1ff040e26ea4acc15502a600a207cc0fb01f23afa1bac94106e924561108914814f256405386828d9717dc365933492ff24fc890434184a600741a047af8f5e3fa24b3cf5f1eda3cbc6328ebe92a30a241994937a42216ba0c9c193015d236e86c83ea839728c489081cb01992316884911d146d2176215814681ef3bcc07b8f428a4b42547798fe118ca420a0bdc96704f9051e0a380d702d3) (ReplayFast.packedGroup 6 0x204010826327ce2ad43af82550b1e32648bb838b263612a425b81dd102e206457487a90f6a06e49e382568583008447d82e084c702040108c99156a095498d881511020f4c3b882310bba15e43864255947a0c2453c42278ee21b842e488e68103281c0408661044e2c92123c2090d2d020650380810cc2301a040c22713ca091c60182250102281c046876f05e22c342a08bfd0d6a24e417684a905821b8c374823907f22fa2123c22716e6279424487030102281c12a8c010dce160c12c8b0d17b2137c0b282470ce212fca374247843a30041fa8bfb04c612bc6308453268e20fc41e8bfd0f5220e442d81450306155407a84ff0905089e123822713de165424483d3161a237498d4227848e089ca0b8a070eea45bc04089a90b36096426f88e484ab122412a8ad50b36279405c870308421c1c0db87b5113e1c3212aca070eea490a123c307048e2d7a113c489044e091e12a8b0c844f281c113866113f1089e2448227140e020431f876f0b9e091c34b8671261e45dc586424787a61dbc254868f048e1074332c37d13b5089e50380810c7e089c371886f0cc212a44fc83d317991226a1a89d084ab0e2c11183070102281c3308b8507a61d7c9ae881511021224a3784a904aa091c9418ab3282e4d1c5be448984460e2c183808d140e19845c2935d1032210c33287470cde19b43388b7b01a6223ca0b8255095e2acc244845108a630445bf488f8a822aec5be48598ce20c82398c0d3031a114c54587ad107621642448731111d0c0e58a8b5f0606274249bc67112670084987492f80420b6c90e85e8925b3b0455b82971e6124ae10a82170432266a486c0230b6523f65a392e891f7193c331864f04862bec38d871111fa008c21e937111f523f647e864f04864d34388871b05ba235c20b8afa91fb0b6c327824305ba046446b88fd140a0ae4529934d0e421c4438d842b03c208e46ca82c90bf1240e164828291fb193c0a388ed0cc523ee0a385b291db1ae421548bd841249e244bc22f07ee023c6f191691b0a2b72441c4f3031d2076a02881d187d21e6909814690ef29dc4ce84bd14f12196432900d0c123ffa432c60b0c1a4382430d145056d201e9748627262513de6d1855b0bfa1e9c27b8a1502651f96087851e8c6b1a1431a47d591ee382a3e7cced23ba3a52153c2a70302477a3bfc02101151db601f860b053239fc9ba470984fe023a358c02301211abe2478b108d234a8456784a70e8a509232ac6550b36163c5734655921a31022efcc5728dd147e4ef936b00c2018c0e044e7a24a23ac8a343459d7a3c2423b8f0c863f2dc41a2428f81864eb202acea723ba0152106c20d051e4db49c0428f8dba0a3c01180ef041a00740589211000a0c7c3bf8c8907f60fdc8f0428f841a0fec43c801d07fa0fdc36e84e7051e147c4498dc31b8231fc1ab81811445147e00e8253242213ba273c08f041b09fc058851f041a1b742738a9301260324319420d803a094c10681d10562056602381590caa18ca106c305041a011c2ef9197021e022c033915901ae1a4454184ca8d23007412988068bbf1d54a379211232e07ec3a185df060a00143488e9915fa077432ac0230ca91a4600e825308f611d4742864d1b16080c159451f89f6147c3b64655821a041c32a8a550b6503e607c8021276503f61278bb5173e27445d88b15061a03f2312c9df00ca16ca2f9c775241d174e28d86ba8aef065435783b881cf039c989453d8a7a3b3c7f88feb160a3f0a29ec3231cde3bec4e290288a7304ac43244e589ca4a5c54e44e582824f0224cc6e9042a062c45e4467a56e225a231c775225607ec0fa92450bc2008404686610cba078423185b90932537c233449980420234352855d17c9119e33085b90042023432e81e104121f7c24c82390aee19c449c84671622449c353913f238229045ad886113de27c429e899c893308244374463841200840468775146111364c38530841317cc010863f0d261a440fd912b041a0ff41fb868d0412129498780811bb50826104863f0a721132104c0210d220824346808d11fa1c244c2444d8c361a4c348868d004202344c284631be2174c30d842d085600345f5844d09ca081c10484990fa9118e1fe846301ce1374312414b8d620e6a03bc00900ee052a3cfc5130c3a06d20b9c17316051e16077893b009e4fda3bfc60d13891c660878b328c27184c15f87c50f021f0c3e7860d05024e4c69289c48da70b74535463d855a023a30cc60b053e39fc5e045db9a1e450c58143e7916a22ba0eec4a9133249c457e40d78cc2176c0ee80d70cbe0fa402e87ae83bb07741f4805d0cbe080e359864483bb198491985db03ba03245a782dd07ce4ddc2688afd0ab20be44498ddb0c310776330923303ba4ddc2688afd0c322d446ed41dd87d2197c33082290ece017439087111236077410184168bb710ac90989368ba71b7427745b38566023a289c27f011e083a037c20700dd139e52a82b489930fdc0688250898f36144b5808e893745ac9a592f488c74ba49e943c99256461a19ec253003a090419e438d8bb617743ba84ca85d30c8417484ca8643132426342c7810a023a0c2c08f0231025e0688ad3011e0b1c6cd8185025e53744a68096858f2b4c04b85cf039e455404984e70f21025e04b8179027a08bc51987730826)) (q (ReplayFast.packedGroup 6 0xfe6002837b01aa143c1cb80b30b9a1b8c0f443f796c218ba146c74505190eee4998998859b003c16643b792b2077a0d2c3dd03490eb632e867308aa0b2c9289165040209a430388b70d56243a1c4c00508aa18fc3b7867308ae261413482b286eb0b2c1ef86f50d320dd41dd416381be11540b142cd803e0b321c3d21d06410d5e36e8f7c86631ff4198847712590d0e0028241117d0cc65348f0e865709fc0478de284cf001413342bf800a0824133d0970e422d22131c343229108ee09686bc841b00141c4414f829e0bf444941d589de224a0e5c1d51d924dc47d2820d03963ebc240847508f63c747d48fab021e4e541af8c5509a1072e39081ca841b19840e5c1d51d924dc47d28f89041a3ebc240847508f63c747d48fab00820b7405193951ad2043c0e58b8718aa134494d8080841b3dcc0ea8ec926e23e94106823b1e3a25dc23e864d1bce3eaa11dc00503aa3b24011851e841b00140ea8ec91f123ec410686810d0a323c2de8fab0fca0754764937100ba191c4bb420d9f62075476493711f123e9414c87530fa107560ea820d0d423eba106c1d524260b84106934d0d02193c7b98f1d08fe11e47d58fa91bce01ec7d886191f4d083647681d59f4a3e247b982971cde13ec0ea850904c630620b1c2cb22420bdc1338747254a058c1df41fb85960cc20d2c2cb07720804233415190b213420a4c4e514e228240a48a20812b15e459c8b0916762d1458a8b1f164e4abc1db8b3f0b422a8200ec92b134e14a2002c3f707fa020404a8dc30dba00146858d4926ca37041a3803b003a4ea46f44005a422001204ac3fb07ee47846a4837b000a007412981fb07f60fdc158842f2422146c35c939d1a163794a40853b069a05fc9b94005800a02543159380800b051c3408151003a025400286091a920a1c3e8823b0f8905461fe83f70101025600283f907fa0254106815119f211dc0d28e92841b05441068095000a0fe41fe8cc708ee06946ea420d841a054404a800507f20ff417093b10c9e082484b8e8c841b0544195820d07fa0fdc9b28cbb19960d0c1048d82841b054404a800507f20ff466984771c7606969d882e082a302c41064095870e0afc0a8809501620cac0028477003a0fec1fe83f7075a069410489d906ae2ddc6db8e20834b0254002847d08ee12040d293651bf906960d28e091b7638020d2c7550e860fec2c5801f0d06126c39381a4870f0afc0a88095000a11f46ed8693000a120423b8de51b6e375215fc2bf02a10cae01188d6857f00143aa83870aea3a3439181a58412362a0a8c0050b06054419584811d59054600e80051bd235e415f87cb0f4a0a0469e858304a60fe41fe83f726ca3834091834701f20acc0a88b4f07d505460028039034a14dc0a84583841a33e22bac9c7041b083404a4557882e1b822aac6f90dea174a145c0570c2a0a2c88c454f834e3d0229bc50d00091226104946c890726d42578b38875b08240a3413180420ccc1d6896f0262153a229c08f1d89114635392e0884349ac5604419841a24621fac2090fbd07fe10681fe87d309044dd438786560e1a02dc3ff00b501be3a6806e87571b3429b407d884e01f2072c0e516690dd60fa8a9a860324742e785568437086c180436b8e9622e21acc02111f50c2613d85f7048225fc13a4307838a083436042f586d60eaa06ec3fb01b90bb6983837485cf011c4784257862e2a0a12aca97057107a61fc8a1a83bb4efc17a41b1a24a292a0b3c20d152102d625d84af1845020602d8167180204fc05a808114c200846028b73058202c40648ad5042a06344918b9f0e0e06c43d6883b28923b645fd4167810204fc05a805b0042247c5c181dd05820304010876b05ce1bcc2cf84c1021e484c0a38b8d02ce262c50982b083bb0b040648a6115aa08540588021180a301c3ad92d917d223ec6ba413f8102016c530802127ce04fc60385410d722ff20c1c707173d04fe04080b5027e0324160413f80b62e7c040802127ce2b54381842106b2301205ac05b0102008405a83e9180e0f745f48c050eb62e0c48f80c904ae0f0c5b9813f0306501c5fd84ad03ba16549a38bfc83bb1ba438592af113e3004421929f08a21cbc2ba41838102008402d80b507d2301c1ee8be90dd20f0c53093e727c222ea09fc0810042016c60280b507d2301c1ee8be90dd21d6c06483c314c22dcc2bc870b113e21b4421813f285e4f9a09fc021180a501c2d08bfb2892300205ac3c30102016c5308021180a2b5410a80b5180e0f7c5cf8be90316060c98086f110ce318c9f38725027d060e02d8ad50102008405a8c07030616449f341838af204fe58c8080816b016c56a859b0102008402d8c050eb61c0c56a83c3173e0fac38380b50e1902ee118859d290102d602d8b9f0102298410a8021180a2dcc334894f170609fc077889b113e22743d4886d0f6a210c4428c63016a4c0409f81b727ce07a40c680b10176501c6008bfb0dfe12b48868687083218ac0c1837b09be36e43b8841c80b70204010825503ba016c9ec8f9f24664f8c9f285970286326404983d104c71c8c3908fae80b70774040802104c64f942c8805a84c703241f482c080b70204010825519321d942e7821f00420f441c58141037220748d080b1102e206425487a90f6a046402d80752605095e4b58d8483bb) (q (ReplayFast.packedGroup 6 0x11e472941ed83ce02642e285c103da48cc11681d90402065c60f84bf04ad07b604c88d90b8a17042df8c39184225b44c0819707562a3a081c1e7013217142e085c30b7e07b4131857902060cdc61c8c21186625b44c08197151e13cc0ec844112090cde0f688d9045a07640cb85c10b8630c4215874f23de45ba081c1ed0af223642e085c300f6040c11681d9032e30c43a78532820701ec0f6857911b217042e185bf085630e40818c3284c702643508d3926e232ac3a7826283db07b402c42938a161f920f6d3710b82170c350842b085a1d3c27d8011002607b41498c731a7234d422e8d110d4e292419b934b226e30c222ec5c50b82049c7288d2700f611e46964293835232ac131d4b51d4507b635085c50b82170c2df8adf15ce2b8c57287d1088201ec2b741e7813201642df85a70d7e079c35085510352530c57341e78d7e079c2a882930b1a52d45e4840883cf079c9b8858c83cf15e447186bf0a1616fc0be94b508121454544409984c6016409e845d0a3a02640dfc7330b8a17040f681e70e5a16fc60f8c21183616842ea859f15be309405c931713da0f0c1ea91a717f5026628e80990b82170c2df848f092e1c842438c3912da30cc2dd8b59088206fc2968954890f147439084bf1285117602c92111ab6484422e86810d26146c32e89711cd6181c6e5860b0c1e2e4c9d2445d8132484473285c50b7e11e4729848f21ca362c4318c2126de003c355923302bd026604c8449a422393204cc09904c748442d34099a422098c1de80990d26394c3268d8b212e1c44391871b00ba105c8a58647142e12442ba43bd8f5a09ac6c8863d1929098e9088e6b1b4e20cc3e683bc813320b441b88330f9a17142e080990136117423c8db30bca399416d8e2f1ab638cc1318df4877b39ac6e593a51ab50bfe26884cb246612443008ae283e3369c1358cb080b3016465b81f1242233620f8ccbd03e2170c2df82bf8c1a00fc8a841f189f6142427f87f119e9066e34f812709c1016602c82bf19f501660f88ce50c9a016427d82ff103e211ca568cef0336336424383ed19be123c8728465002e138c22442bf85fe208c42a82bf19ea066c66c84870b8616fc34986df028e05fc66842ff8336336402c84fb057a32f215fc19b19b200f402c84fb057d0b0e304842883e3066c66c803d00b213ec0f88cf5057f0afc2888cfb19de18248fe94ac83e3066c23a8cd88337016427d85c30b7e145467794ad1092214c9b894b118d901661de8cf5090e1714285842b19b2016467d83ed19be306c23a848f19c901662158cd9077a33d428582ff0e6e17140f381f10e5a16fc161802300b230ac60d89ef033605e46168bfd06261e82161c3bd19ea142c1618c6c80b3121c02c847519c90ef61de86a119b10ef628684870d4233644098c6d077a337c390881d07da33ea40ec693285620721f6c3ed18f90ef624383bd090e17142e185bf0e42207460d8c271856175c95d8147202d20763498663102b192c1694813a96a1fc69c68cee8fcb170c2df817d109e09aa183d3f51cf5018e0318061060d028605180a10f291f7e019803d18e513a62e285c30b7e151442888550efa208c27447d1a6461cf45ae47058b8a16fc38284e3188d1ece42a94bc8f5b17142e1911a8f2b36cc04d8e5289d3209421c4459890e154424085a687db45346d34281864217c42ea85ca84d717142e194a683d30a5c126405f8c2217142e1828700be093422c843e827f17142e18281106901b601180212426051c15882df018203240638a0509d209ac1ac8b030c3a017432492350d9209f46c5806d027e4b2c48b83ed0ee207a43ca413f940a484c2e694db0b8e04fc49a426b804201740a3826b0fe60b4a324c64915f650aa1f6c3ed0ecb3df426f43ed940a0d6401180ef1fd2417477c83ed214218349fc90a30eab29ac040469b8ae2124c34d475393c6277450189ff0b264be232dc65b0ba5058e1e18163078d1d3618e8f848e9707f402180470229015e21d805719911d0e1a38af88e5f232c2c54727977a00c46e744f78282072a002c00509ed155e0028556826300140984725800a475a0fec00503f919ae002866a87cf00141f3444d800a1132385c00510411c1e00288ae8de300145b1436f800a0dba1c7c005071d194e00286528dcf00144a846cd800a26c2364c005136d029e00280a68d83001443e46bd800a230a173c00505cd1aae00289648d53001453641bf800a06fa18cc00506310dc6002837086a700141a94687800a2572336c0050fe1070600281c08cd300144834339800a0ce20d1c005034517be00285ee878300141e04289800a0a2212ec00504b912c600284b085eb001417a4659800a1eca30ac0051795181600288de8c03001445a45d3800a22822e6c00511a1172e00288aa8b2300144444583800a23522bac005102514ae002852a8a7700143644537800a1962294c0050d51012600280488a3f0014302451b800a180228bc0050b951416002851689cb001428244dd800a137222bc00508ad113e002844e826f001409b4417800a105a1f8c00507e10e76002839c82670014099435b800a0d6a169c00505a509460028250847f001411f4239800a08e2108c0050421126e60d84af13dd03ce07984e324d1119e7b78f8d1f26319476243fd8796072a1fdc93f2469) (ReplayFast.packedGroup 6 0x2e1c0048d2100c62af2004c1270006397c04c8e6b1b4e20bc42a8049105a20dc05080091b22356c305803b00bd00262d38049021e01042e185bf00120194690850b0a8a05fc04482a91c2d026604c86a50337082409fc19b0e4604fc02e87f283370c5c6478102827f1c4416941038fe62054303409980060264652826b105a20dc41987890812012416e8de11b7e0a2c04d8d9f03da3a2a04cc2090006012416e8c4d1b7e35c46cf813f1bc1016602c8d350a2234e202cc51d0a323a8a004c12f06824952001c0030092002427d84fd0a020264081819b00b248440ff8e648013000c024800910921fbc3d68103024e169c6908d910fca3254020810f0869049e9098048820721243f780032422369c1de8e6a801317142e085c309b6136400485eb087e1ecc4174099809243cc69040038b8a17042e184ff0132136c26c8003035902662e285c310921e0c3f78823086e10e42f1882480b30124293823b0aa101260818049066e016404c80390b8a17042e184ff024e136c26c81ad8012179c8118438824f02640248337020613fc02c80390b8a170c42487830fde208c6b784368207012409381bf040606b42eb839f020602641928d348093049c0df8203035a175c2ea848f0ac617c4024439f8ab61e9c37843378132040c69383258a1a06b409382030baa01642e08325185245bc19b4325835a080c0df85c30b3a156c6228c268407016404c81030406120469c4203864a06fc0d6812701321714101864d093e0e7c75783ed1cf6123c2238e3716ba306a1cfc09909020162101c1bf035a049c32682091bce080c58c808c864b040c04c82818a1a142469c41bf8502026402c8477035a0c940df859d0b8a306c0d681bf0b3e049c19281031a5a167404c84270b8612fc0a386a91c461b140bf8a84837f049c0d685c10b860e7c390844d18a206fc36286a8889b016409381ad0b560cda1cfc059013211dc192c1030132143469641ad8b8216fc0d68c388107081c04141ad873e01642df80b9035a00844fa41ad824e0c841cf85bf14ee06b402c809908ee040c696814302820c946b341ad835a117c84b439f873e16fc57341ad873e16fc0d68459089a2b9a22cc0210b7e27d2226c0b900b106b61cf85bf15ce11340d6809900b212041408e4508be255a226c39f0206026402c85c50b7e2bbc53f844d0902050c69c41ad820601640d381ad1a7111360818099084e17142df87050a42311a1cfc5bf024e040c1cf81df0e4611742268681131a19c428d86950132109c32e898507ba1aec36182390e0214842b38280889b0c5c26884c711a50e7e2e085bf1872049c2d28a01037f1c843024103824e06fc190839f037e040c140872116b216ec22694cd03a601745e4895508821a421cfc103073d11362e085bf187206fe08181bf073f1474140c09900b211dc2408e8e837f040c04c805908ee12047478fc71c7a049c39081031c5e37fc09e80590b8606fc25f8663269a1aa42738dbd0d8a0e7c5f7415f8ee2488c04940f396ba1cf407941038502049c326849f02be146422c8021011a040c3a8844d03ee123c2ee83208207170c2df8c330042049c02c85c50b8612fc911810288b319344c8415f824e193424f8281090e1a9427a8b5308b2159c2b4805d0c02124449c93dd2856003c06b815e890f049c3268487093f1c6c34a8662890f049c14084b10922121ca66864d093e1c8c388805d0c01127e093864d093d12c63268a17093f181433144878c9a049c25f84c10cc602343b587110847078411c4281824e0a0421184bf0741108e2e185bf1866049c140848f1b623112140cdb10846311414044238846117619081268847049c17fc5630be2175c2ea80498092172a140c5c50b863072093c5c3084610242e0845d05fe1afc1408e2f0a4e049c26d884910a652ea22ec4ff0131116628c86a527050bfe17f84090847026421384590132016422e8477084511763268a8d003e385217fc059013200e428394ad0f06208c140872108ee108c6c58209058615fa140c099084e1162131c64d085608244c842038c9a362c36c891b0e22105a0f6c61d04821a4c320864d0406198a079c73b01e5079e0728dea8353123c033828082072bb405c89fa8133079c04c80590b8a17042e185bf020630c46198c1d098227c405c8ae30b42065c11681d8820702640818d2103ce01642e285c10b8616fc0f682631cca06a456f8ae715ca23d426084bf08f2394c22f8d8b0e361bcc17f426383da02640818d2103ce01642e282630bae175419b845d229e306c56f814314dd11762e285c1011a121c05c8adf15ca11745704487811a17142e089f313de27b422ec50108ba14ac72f43378b8a17042ce8ae5183e130405c89f284c707b404c81031a4217042e185bf1872098c27d84e31cbe52b442488530a85098e2df81030132348402c8ae7034e1e7471941ed8132040c69081e70b8a17042df81ed04c60cdc61c8c2112da1694615845d8a02397c352855b09e6127c04143378b8216842d58a75185205145d742638b8a170413185d70baa16842d58c1f1852125424b85010962397a131c5c50b8216fc61c8c2112da12542208a7702fe1bdc2c88e1683db040c0f380590b8a16fc73281ed066e098c6104337820639940f3809900b217142e0822d03b2065c60f8263891e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c32684650012156c007868d0cde19cc010808d085a017c027808109ae0f6c031827900b20c0c19584ef0cae28fc1bd8abb0129018e1cc82b880bf005c007877e809f1a34338869d0cde19cc0108681009e4c3c522859d00b20ad415c827d065e0d9c5ad405984f20cac241404f9fbe424484086191de10026338864d15b60084046866f0e8e11948a58572800b082400480050fed0026002876f0042023436e804f24260b7416f920f28da270c8df89830d6a2c4400491b309ae16ec5208840801319bc010808d0012020449a404f8ede1b5428b8021011a1acc49c85d2807b0354090850e800b484c010804f0d1e1644388860509f61dbc36a851705be0b7428d808d0c0e00f43498005065612346c780590736017c2b580c301960ba4173837911fe111424b8029038204e202fc08104c1016634980050656013c3b786d50a2e0b7c28d8021011a181c01e91b3064225ec3c84005807a0084027868f0b221c4430284fb0ede1b5428b82df05ba146c04686070d26189c00287d925364a649c881f906110016047839b05ea46d40408005128e093ca3f85c6800b2cc45a280051629013e010808d009319741fa403d8d261a3c28d876f0042023412c921305ba198432e82df130a12cc17883f50c0a00f41548b330c5100f627d827f056a2c0c134808104c2093c2e3947f268e28ac0d983010af20fe41c14009849e103c2e3400587a60982001c03d009235ec36e804900060024002850d027a17042e1863118f252d453a8a7114e6138c6b840498006012464080090092000c0278c8b069a05fc002850d0b8616fc14a93530f96215c2a3404f807a000c02486dd1961012600480050a1a05f404c403d80060024002850d007a05f463c87151901000e0248003099900f600480050a1a00f42e185bf23c60b0a024c04f00120014286800300be15fa001c0490e32000a027c00300ce012402080230115000e001805919360024002850d1ac202640bf8e1d02d2013c740405980060024002850d02fa02646b040058006012400292131c99001602481270b4e001438c8c94800b049c6e581271ab60164735800902fa1b7470b829b069a00bc2d380490b8616fc9a987c30f961f2441487a510ae200419d85470722397c27d850b08023994719800505b21e5202cc1271ab62f04004817d0b8616fc3e588570a950026024800900b2484c69040598012016402481c500c501660048049051e0164031d2110b4e059c024405980b2012402385c50b7e073c0e8805d05ce4dec0fe92111cbe169c732849709fa057c623405980061122004c0490012016402385190112026c04e8049008e146435284f500c60234097926d0051027602485190d4a13d400180a309ca14b49fa8e7b08ea39c204dc22d241502260248519025e026c04481c521e1026e02485190d4a13d4031808d025e2d4c0238003013a2894014870500d6142418340898092146435284f500c6011c044809f03760332044c0490a321a9427a8063011a011c108911f11ed018e097804724160c140dd81c5158625240b8821080b3002400180490d7e349c02c8111021204cc031808909f60a043c9924f0abe14b42e640898b82170c2df8c33174630e2031c0490212044408785c50b82170c4ca8c1d183e257c06380c109c60e7460d855f050101660318089013601640018d270d7e17142e085bf184230e424784951a5a02842c8405980c6022404d86db0006349c35f800909a601242e285c10b8606b46188c1d2486123c95f8d2d0f2611d402c41ad80c6022404d86db0006349c35f80090b8a17040d68c1f09c6306c14085d70a5506b604680031a4e1afc00486a509a6123c2208d2d08ea016456c8c18814300242ae84751a71026e63985c30b7e345c0c08a73202e29da044c06318e602340018d270d7e17142e0861b0dba345c0c08a7514de1bdc24a82d280c7000c6938b330091002600180490012349c0448b33001234d427f85c30b7e018a044c0091a6a13fc35f80490b8616fc08780638fbe0222004c5c30b7e018c00482be8133170c2df91e30579018e26685c30b7e35c427f806318f200cc044c5430b82170c4288855108e208c26c85e70851018e0018049021e2cdc6b0405f8e2a19fa027c7151ba1002602484ff0135000e2e1800301320024027805f194a3aa431b829f1ae1017e02f80890d4a2b1402780090fbe02640f8877d103e018c30482810851018e027809900c5022602780090fbe02640f8877d103e13ec28884290c12018e69f8cb105263aba02fc05f0091013e04c8003009217142e1804100c60224754857f1a7e043c28c812f011a028421c804f223e00a2050c099009202240318d7b1a7e000c75480090efa207c15e93f50a123aba044c0091b4e1df440f8063000601240448d351ae20af404dc5091afe3a8a044c0091b4e1df440f8063011213ec28c82bd1a0102260318089009201049bc8d0081131a940048da70efa207c03182bd0a12464c5628d3880c7002404c850d07da35ec004850d07da026430682bd09d2207c0bf877d1c5a1eb45a38da88013026409380030092397c2d38e6b1b4e20b441b80090a220014729809b05ba36ca004c1270006397c0248e65001232541498d2100bf011c9bd4009824e169c04c8e6b1b4e20b441b80490142000c72f810f011a) (ReplayFast.packedGroup 6 0xbc84881f103fe3e4427d8515211a049411d8ef102fa09647ef82b90c16327c9c29059069e1a9c1b3884d033a00642c886772799096611d802f056908ee9b881f0805f07fc7c881f126e23bc401786dd20ca3f7c2d6862d26a61f2c3d2833b0e9e42320f8c1ff0f6e41ec0f890650b5a08ec12c8fde83e31b740f842598e1237e20f8c1ff03e23f7c83d87b704762d1c1958e6e847707fc83d87b704763f7c5278e6e847707fc77887b720f63f7c36e90650b5a52aa0ffd21103e6082c0ff8fdf1cde41ea105c27f0407023c52741ff83fe41ec27f908d0a122f2484741ff89f610c20f9c209027d07c614e8f9120ca3f7c93e907a83db024c281809e83d32f8425b8bde838723bc0838288827f070c09f41e1822219020b9c1731a1d07067ea905f119e37e20dfcfd520be082c83341b380561af475940f38b3a03ca0d6c08f1de105fe215869302fd01fe01d8c7100fd06a61cc808083474fec5ab8595169505ae0b58585163905ae50f8c3c80e701cc0b587e2831318fc35841118412042202fc18b00be202c1d441098ce602ac010808d00920424010808d0cb10426339946d0ede008404685f50d86154c1fa81110312042419085d710620eb4165839b04e245920c4c67328da0394010808d0cb61f64a4885e9073216dc974856111890446010808d0bea0fd4072867328da12a432d811129224a147dc8399125e290454f865514590446010808d0bea0fd4339946d02120c841c681f90dae17ec1cd41098bee042207dc2990c160fda072c0fb004202341fa80e515764d1c339876f08ae51b426b832102134ba490e868904d20e6a07dc0e5268e19cca36864f070d039633980ab8042023432d860528d9027e0558f970d42027a055c0fb1f4602ac0848f1b013e11dc1d08f9a8157042478d80ab1d8e03947ce84270d0213bc7c380f5054a11dc4358f9b1cce3e62084c0ab084e3dc407d8fa302121a042778f8705721db416e8af31f3104267b880ab1d8e03ec7d1829f0c1a0b7c02e80e51f3a3e1c15c86131efe0b740b380ef022204243c293f9051243d47cc416789a2105417740fb81ca3e743498267013f027c78d8fa101f63dc404f8f1b1f0e06247d193a50f861df47d0842d001e11e40b38f9a83133e1c04f8f1b1f4203947ce80ab0d260624216842b001e004c23c8f9b0c9a2e346c5846b0922124c2d78b690e161bcc2fb861d082e0bf4158876b13d1062604f8f1b01f63e820bfc13f0d6e16f20b3c0ab1d8e03947ce807b171a38c47cc40fb89023e5a04fd2131f2e3e840728f9d1f0e11d47cd86af162219347cc848501f63e8c6f382dd16d2027a07dc0ab1d8e3e1c3768609087620cc3e681e91ee103960728f1b01f6484c7cb40e581ca02ac76340e581ca3e8c07d8f9704c611cc7cd40e581f63e5c254862b01ca3e1a07dcf7108fa3c6c2138f8701563b1c0b38e6f08de11ec7cd8fa10c9a368c38740ab82fe3e749b88f9701f63e8c055810f1f0e3c6c24084771f423e6c0d48f990ef63dc20bfd3711f2e11f42378f871e363e6c16f804105ba2c440518549013d02ae048913f02fe03ec9b880ab1f2e3e1ca1484151e36120423b8fa11f36193454686830e1e16742c4417fa6e23e5c07d8fa30d0202447c394291e3611f424084771f3a3e847cd81a91f321db47b840fb81f63e7401193711f2e023c156863f1f0e02ac20a846f01023e6c0b8c2cd17b903ee011869309a2132c62692e91f0e03c620a808081cb3e8c7ce80fb054a01d43a082b9136902ae2688afd1f3900e6100856c802b00e413f808f02e20394055801507ca323a00ac01501ca19e401c832b04fe44243b980ab2366104c8d381f909a21292072c0ab04fe00e4195801504ee206c3b980e52366469c26840e58ee609fc0478039002a0cac13b921d041e0b3c33e827b11924424205853b0daa15b2055c0390656090400a877304fe19c432e81e102fe2314884815f01560394078417f807209fc0478171872a2ae2055c0150ce21dcc01c865d065609040f0823904fe2314313869702be198407285610dfe02ac5318005282a023c3cf8171125e19545208a2c82e3160c2058dea82cf0a5c1508f7080730d5c01c823302ce1a4c2684167807208cc1ab827f011e059c1048afd0659059e01c823306ae005413f808f072a206c0b3403986ae005413f808f230600e440d85e102cf476c1048afd079100e63b9918108260f941f84033807200cc01f8eb4819f033c6214015802a059c13f808f0ee605c46cb841521fa0cb20b8c27f028e484c0c285e121fa3c4c57a83c8802b059c13f865d117a19cc346832b17120e5400a416784fe023c3b98321046646cc8c181670d265244002832b0b06252c13a8aaf07621da4531833103460a642b287b882cf09fc19084152366132c98882df191e0dc444b415f8312231209ec08d08950056010808d10de005446086a70d9504e61ac9234824f024c114874a8133185c3a3873f0046008436e8099269e192208dcb15168a0f4c598410b8e8a1b14383406180c2129a078c2390dee0f02066c17d0e850286065804c813f4874040409d848a1854085811312ea0ce204dcecb0a79026620b8640812b10f413c408985660ae403289ce8007000c6564063800603c202fc00303e5016633592f2809f046c07088a680131a3c330867127ba)) (q (ReplayFast.packedGroup 6 0x1643638cff007e010c55c80590d8e12a408193631205039662189f906162e1202cc16901ca0164978804b028e05ce08880808207010c00982b10572187431f803f01262aec2fe810281cb05a402c804b01ca18fc0a340e582d2016402580e5028e06a490e83212935039602c81690732020402c8043056a0bcc07286d701250396072803e82d3016402181258572044e31f813e80b3003402c81250096010c0898b69082a48dca19932907b60b6c0fc830909de495c54f41258096051c10480590096051c26b80930cba1ddc34080470056004c007800d022209d428e8abb0d6a183c01989c321ca135407dc0fb0f71044e3cb8ab880cf19c434e405987360164021804b001a13bca46810904e90166177800d0102037c1ac830905ed00fe021804b0256019c02c803e80cf012c0958113024a019a095c147246d04961cb80430562099436392370026003c00689591392035c4d1854113961dc4334411381ae010c02580470582366c1ee814714fa08f2033c04305de01662128080807f0bbc009800f001a256401f80d7008e24f2029ca790a8230fa01fc04b028e0b6c01f805328561dc402382e1001a010c15c82b10c3a09f401f8013002244842c58201121e06ac1f54053801a010c15c82b10c3a09f490e804705c200fc02584cf28563684533403f81ae3a0a01bc7730dca316420e83af0cd90096012803f006e3d5a019c6c30c72036a012c95b1ffd006e01a802b0036212c01987db1da600b4794401b803618cc015801b004a00d4844808d144a49bc12b8671094e19341fa401b8036009401a802b004224340708113011e02141ac82410a5214dc06b817304ad009600d8035005600940ab8291025604a430a92f2804b00d447e802501520b840108058804b05a45a3824306b2193c979801700ce0b5c054876f0ce20bc4493401b824a00ac0be80e1004a006c0338052804b00ac092817d01c206b40128035005652fc0ab41ad805600d4092817d035a00845438146835b00ac01a812502fa008c6dc91c30a3a14640c787a316e2049401a802b02fa008c28c80e100a648742c085b282fb05f4844808d00a5067633a8972824b00d40928633152505f6074808a826317dc3619264824b00d401580e1012608a40fe407da9a2229a01aceb300fa4dc447c8f29006a3dd2091c6730cde19c41da93dc823f46cc56984d0821708e42f791c280e701cc30140d18eea118c2ec40bb8ce619c490c40978af24d1203fc76702160cf203bc4a900420abc070945080c308bc0109339011e018443c899280c3018456983db2672047c03b83a700fe0e540bc8579024501fe04b862b00c201fc1ca8773045e2b4c1ed80d12672023c03b80150656254c8848467068e483204bd339011e2654030807f072a1dcc1178ad307b603441e1811f012e01dc1d384f90176005436e87ea817702ec4cf8123963e289c55040bb82462a8c552881101762a9a091c2150282048c5948b2b247e02ec59641238eb62a52030c097023e1d6c03b83a700c213e40109339011e2b4c1e183db157e2e645d889951116126405d8baa823f13e45da8077074e018427c822f26720e54569877307b603445fa8c4115d62d145f1807f028200543a640d18262037c373409789f20084621809700422eca04bc077074e00841ca8ad307b62fcc57489cd17c101fe99c8ad3072a0e9c117802101a2132429c809701be160c0bc838f065501de03084f9004229e453d8a7723664c1497b8a470786283c5858a5b0dd22d9c44a880300be0e5452840618b9e13e41ca8a9915a60f6c03b806114f6296c50787b11939018699c808f153201dc56983db0b9e13e4117802100c2310c5758bf50ec205040c58993016212dc807406184422a6403b8ad307b60f0c2e784f90042018456686e915a21954923406195a60f6c1e19339004201fc593806117e501fe2c985cf0042279c0f48c9c80ef2b4c1e1933909f2008458a8bb517662afc030c01522e9017e0c592ee80ab536c4534053894225f425240518c224e82017c33f13d5001e033806080030674017820303e2001c28a908d09f600bc8488fdf0c16014c0ce80011de2148c84091c910f6290a000c00103fe01442d69065005e42447ef860b1f2200ec029819d23be42048ca8055203d01460ff8f9103e2001c28a908d024a13ec01790911fbe182c02980512709014e0ce81ff1f2205f40d64051805e082a003c19d011e00040ce802f03fe3e445278007211e142c58b8259069d001e01790911de207fc7c8817d149e00047ef860b03e211448799073069e3d0403f8e5d034e01da000cfdf033a00bc84881f103fe3e446ec905902460d1c11d901f0482099c1318ef1149e09840be8bbd119a140439387c30f96423484087d7023e1e3c87986a50c4e37c48848c0900023d0430382e306aa001c0298051042e069c32182c5064e0ca4375805e84c741641318267833a13ec04782619fbe00bc84881ff1f223bc45279476847741640ff8f91068e00bc848803b050e221c3e5878f047628bc778419d833a09fc017909103e207fc7c88fdf0076182c1338ef104c205f4839834f110e1f2c3c78c09000201dc879854e84cf0674131c42f03e109867ef819d04fe00bc84881f103fe3e44778817d04b2416464f850b0a02423c30f908c84b31a9c9c1419d84fe) (ReplayFast.packedGroup 6 0x676009808d02de054432e8695084615742b086dd0cc2236c2d280aa82df1b7400441558776004c57e84a9021319c424440138042051c216801302de21e4084818508560084190819d12c60d4c6c5410982aa00840a3842d002610ac0b7806106b20dec535946b1be21ae40e284a902120cac141416f846252040aac0210d42051a0a5c78d0042495a091c3d709ed036e10d8915124102b604987c1013d02962e881da812b001404a85f30102106a04ad4150cba008402e82e10f7e3b9415d8aad104e0204165837706ba09a4033c51b1309013605280ad094d00263fb886f28da1cfc33880090b960034216804c8013019ca3687390011019e033946d0ce602540044067809a10b4006806728d9013632e886f009a23046f8404d8656023c277865d10de008404686810ede260c4e1851f089e0e8c0aa814a8013001432e886f009a2304004404da21e036c32e8021011a2a02004c08f09de013432e8983091200243df404da42e048c047802102de013404b802101ef26d435080f6809b00fc026416f885a120c4da816f0696067c3c383450c262692091c32b038202564378395000a1dbc244809502460034216808102dd07063b78ac6836f1cec1b58a110a0906461ae80a115fd029ea2b9075014e0b6c3d54155918e2d0c0bc82332576055401091b3078615e44da8aa11cc62ce405c81c1036e2cfc3da859f113e1c345a2417d82fa008415d91b307ca0f6c1bb417d8dba1dbc16d929903ee05f42fb89c306420eac3c8417d82fa231a0aac4d71685042611480c90322023c6c293ef03b205544a4407b804204e49a8867b1235007e0408000802f24dc244400b8016051c104907f000a005c7a2400b8d42007c0f9921124263e4c7a2847f08f24dc43a7800121163bd4849807b0016421200fc6dd2129005e0588427090211f40008147169e008432e86930a361a3c0469457212a181c08485911b1e39a42f88561001e005c00f80ad097e083442685b707ba06aa0e7c02105f613c40a0825a838b00842de8c8f1b1610b444191a48377346c56c41a38b36331209dc04d027505764898b7c812f012c06b804b02ba025c0d1415d82ba2d142c78b4082bb4d1c025caa10096166c5a2404b9542165c35c8b3a808f0324023800503a24d142684047839e01740e881bb038a011c999815d2556082c064821507360014025820f042108560e781c503a20574955805d037608541ad89ac842b057436e879b0569083e06188fe8417073c115415d808e4de40ae926b26660532090cbb502422e7a025c08d07de2894449804a840f2bf4000405f8796017a03ec4a900f902de1eb80b6809f12a402742038e760a320ffc45507f507c63618556838312bc0e041ef80c23df2081c103011d02ee01080ba83870c3451b41c18b0a1cc20d8c49d036106b67158798835701743ab417d8486194a0b6c08d05f248741388985099505a622b864682b31de40a7c0611b2d050e36285a2826f1344000411f8cba0e641fa4109891e0bfc19040af8182023c057837b0046346c0208085005204340838249015e0dec3b240a38082028c1af8023020e0214087810d0206346c15980290832047c5b89127021204dc0b680e6823f176c08f8fb72241047e08f85f50bfa07bc43984aa823f00a4234897929a21c741754103821a09140e140af82060d7c04780af021e1e2a084c2d911d102be086810f010a041c01180a304fe010468d80290386106409981092426027c1918ebb0f8a1e0438780af06d218d4858410984fe275c90981c082074dac08780230206023c90983590212047c85c90b0823f0aa40308d8d010104260818023028641aa057c0af1cdd040e9b59213011e040c084811f028611bc82f4143804221e208fc08f2426040c084810d010a041c010862b0d0a11bc2388971127608fc43c802115d229e4857809f05be1c840a1857b15a628e2084c10f04fe07c40848369215613ec0ac80ae82130aa403089250101040e0878021020621e485a4103821a023c04281070042484c08182410552418c85486850e2a29e4574893b028608fc04f4103811e00843158879056502be286809e80b3274433289e48007000c438404b899e43f400040438a6244dc12a839a807f00fc36e804b008e003c0a38b4f0212010c7e38e2f0a3a37ac20180928087010c01b804b0dba011c0078d5514ca43945c686050a4a50540aa8654807f07cc007802b008e012c0218037007e083c15c8b15006e010c023805903fe046424189b50f1a12eca0a8b4280b300dc025804700b235544598349155a1c8c28e860512850166025803710ea010c01580130022003c872864d171a1a0c242849100b23b347ed82a71fc5016643a833f049a0d243e1882b0efa0164773849f22721cba02cc05920ee10ec83f40599cde13ec391849f08ae1aea01fc20f1dd23f5483593750f8610cc3ac877d21ca2e347189060806f00fc0408111015e00da01fc037072a016201bc043008e040c01f8415006e2ae408f8119029e495c95c8844829f010c01b8ab9007e2da491b81030bfe053a08fc4a9008600dc55c803f16d248dc081814f07b631ac08f414f882a2a7a01bc03f02060164a338036807f010c023803f0232040c1778013009100fe08180590086004c01f86930ab251ac3018073040e053a01fc0590b92))) (q (q (ReplayFast.packedGroup 6 0x16043138d0f09da2612015c0330016077c35080a70016135c0108013003a19c401e8695006600d4046865d002e0f9c015800f091e028415492e91bd600e4101403d814e007434a8671006600d4010808d0cba005c1f386e30016077c2bc84a9002618fca0a84d701ae0dec05e8213072e044405593990cb225ec06a80810a1e02cc4de403385be00ca01ac0a7001619c4009863f006a295c25380ab141a0c7a01ac005014d001e07480190ce2001c0c884a68067007400580d7014e1814053801d0d2a19c40058021006a44fc9b880130552005c16d80330c7e02341788239007a1b3437b85a521ca183c6aa8013014e18fc076403d814e19c400583dd0cba035c1064035814e19c400b82db243a007434a801306ba0dbc00583dd0cba035c010808d007a10b401a8a5f098a46da01ec0a70ce2005c16d921d003a1a54009835d06de002c01983c309ae18fca0a80d706f6028435088d914b2008418086e3007900d61b78a250052064c230819e806748741ee867101ae0084046803f25e6074c0de81c706ba0dbc019815312b228940c980dd08c246dc0bd403393aa4de40fe869b236e297a00ec109014d005e00e80a70016135c06b8021011a004c31f82f10222020400b86050a3619641378176803b029c00584d700e201ac0b0876f003a091c040811b04be24da00ec00b01ae029c010808d0c0a0ba422286588037002c0538021011a004c31f84d70ede0bc40bb8457126e020408d400b814e0084046800b2422509c01f8033003a08d4148815704a204a405d848906420c64075803514be006c01cc60f01e500d600580a7004200fc00e8033046a09440ab80bb09120c840758497011a004c1cb82f10ede024c31f892701b100ce005803f0026029c31f8021282a00d4a488233006500d600980a7001600fc31f94150eea0084a1392110cc2024c97193ad171a171c04a83eb075a020428e8d54804f526c3b78397139d002e00580a70026009c0058017814e00040688016804f0084046811f29360202005c02709f6029c010808d01f200d432c860f0072004c1cc80a7000a1a0413f8eb30102002c9d087bb1fb100e60538021011a004c1cc839705e200d407c868f0d2a1974330863f085a1a843ee8255001a003c008804302ea03eca0a8039046a084434d89310102149207dc0a7002610b4010863f006a0e6407c86610fba003c12a86a106422e341c681f50ae202040b58524806b029c010808d0d2a1a3c9b88457130a183c00982a901f218fc0028399006a363c89f90e501e7020407940ed81da1352079c013014e18fc340827f001621d4317887f0f9a4dd445940d98026029c31f8021011a19643478d8f0732001432e866101b208340798321046a25ec36082e081e7029c009863f282a03cc0d640f98222029a07bc26925d103b605380050d0200d407d4027814e009c34780130c7e02aa013c027014e004c31f802129360e644c1808109360002013c0a7002610ac330949b28de0e6460c80810002009c231893681530b6c9ef40a7828e10ac36d8686803b0e64009c0a90ee2004c343885d002702a4009801d02f100ce1488251275a03b200ec16f0d1e19841f88013015208cc94c83db0cba02ac2ce820c8027082407b80a90eea004c046837b0cba0b6c004868f084600cc579839b06ce0db407e80910dc61d14004868f05be0b6c33083c30eea1a04046801d07d645b437c88b702da183c07c85d70b723f1c2aa84fb036602040538117024103e604880f902d6070207cc0970a4a259c07c88a5128a070c0e2403381ee0b6c8b28013011a0824004868f01521dd432e8423282a19841cd80ab01fa19641f58033075e238207bc209027602a4330800901fa2d1c0a8856b01ed0546004813b01fa2d1c33085c7022202044a3413b80120cac330801301fa15ac054809101ef025490880f681fb02a425f801305d248cc30240f79cc6072a054c013015203f40a3808d08560fa46478658815303f400984d101ee03f405440f782aa03f436e9045002621e40a3809701ed046e347800081fb05bc34a801302a21974046811b242610b4008813b0736232c0db80fd022208dc3c840fd8026046c0b781510d2a023432e813b0736232c37186cf060210ac04886610dba0dec195836d14b21a840e080d501fa1fd428740fd830e45b407e413b823604ec1ca8111129504ee36e832b09ae19840aa817c8237004c048816f0d2a0c840a8865d0dba023408d832b06861d140af839b000a07440e0813b22da1bdc0ce82710c4e079a09dc005002605bc19086dd06560d9c0a8865d0cc202342db85b10222144428e820d1be204ec1ee81b1094d0746009816f02be1b7408d832b0736054434a865d06861d14330808d0af20744498800506ce1a5432e86610156146c55d820d0d5a09cc1ee83b905a20eda0e8c01302de057c002832100360e6c0a886950cba1b7408d832b068602443fe8681011a1bdc30782710a1202043dd800a82bf004c0b781510d2a197436e811b06560d0c048815f064107065058a4c82bf0cac3fe8005072a005488488c5156e057c2b084811499046e33081550236135c0bec20509ae004c046800502fa0b8208dc0130cc205bc04b869502a219740aa808d06f60e6c18088cb0dc6046c0e041c5937e51d44d941c193822d020cfc4570e01) (ReplayFast.packedGroup 6 0x478484d809f1fde033477f400f82b20094003801f098200cc007802d005e0adc1d98069044d00be089802d846200848f09481071e1722007c159004a0204007842d001a4844215817f000e0094118803300421fb464782b904f23b2c406400f801e05640128081000e007c3ac400f800e007c2608021171a1934007842d212e00b2012c01f046200cc629401f800e007c1188021004a0e3ca404025803e144c04b802116860324058815916622a84514876303722c5200fc007006601b415c401d852e0002004c01f00620074004861b03c100760008035003e00741bd8025005e00c60898008805f188c6f881d4804b3ffc00e802f006a00944e8402f869a0d2419f8fb3218648a484f4025803a0dec00f8035000200943118df109de1d22012c009000218fc37d401d803a42ac0d48000803b000400f86231be20a1481d8f09001200d44da8b09010203d41728f5720a20b6400e4009804a0024003801f0bbe15f2012d0e1003e000401282e3005e3d5c00390ab14d60a8c16d90c31ffe2194200834904961f243e3880f0fd20c54018870301720f62018c2cb06921004520812b173d00be01286d3003d00960038025003e0acc9cc8d0f005e001c01282b31ffe00c40038fff215600d400090c30692360a018c0072156007c01a80011b060d347d987230c761602017c4b307b64bfa012d0e1003e00043118df11e1240ec00390ab1ffe219401887ce803f00bc104802f000e007c01280350002224c5b4890a805f001c855801f004a00d400090e100120a8c80089b4803f00bc012801e805f00bc1cc90aa805f0dec025827f004a435408990e10c2212cc1ed8fff0b6600ec9de802f213d00ee62c80471c9200ec7d9404b822600aa012c04b004a00d4003812502261892025cfff0002001c8558295004a42ac00082df05ba430c206885e800b519c16e82f9000a1562012c0071ffe00048558295004a011c855804b215648dc9428b69082a044c7ff8001052a023c32881811e11012e7ff8001052a3d5c01a8113136a0bbc07a81891e11011e86a805121c100d67ff803504fe011c0258023021a4384012804d00a24352026c04b0046001c6dc804b004600d400382b321ee063c3138d1b00422442025c007006a0ae40368118808f011c7ff803d03de00048d88080808f00048c4804383de020201ec0c9015d00d6000818501923ffc0478f09052e012c86f81ef05be1c842b590c2806700840198359000e023c0428023006a00f40ff8c8f04fa16ca01ec033004216f201ac0210066362c0478023000e346c1ac8087021e1b1c4a082ed0d4e0272019c6b3011e1c4401180070ece07c40dd402d805a00f404685f90c9a0d4438b803309a2132c331841509221dac040817104d205a2019c0330afa00b601e80330bf219341a88717008600b40b3868109de399c01a40438d26379c5b482ee807b1c5c2fc864d22e60d640198b07022a08bc040403380660d6401e921d0e2e3df4040403d80660d442fc8b8d06421054021803d20bd010e20a8b8d0e2600f60409103244d00ce2fc8033135d00e657489a906262b52019c03906a217e4019864d09a205e4046871301020bbc0b88269123500e61a885f9091e1a0434980391e8e429c82f90b11fd60c8c14c8e7f274900e63498681091e00d601a84811e4a3ce47a4876d1ea100d68348fef21661db485f4033935e124c24884d102f21934331876b0bba44fc04881f508d6056c26e84c30102417a016c5f906a23d1c77d802d007200cc347905f01ea00d4a4780f1064100e67a38efb005a17e4326835101de45cc1d980359df642c4242848f214e015c152905e80673bec85884cb006620cc3e68bc11fd500ce242848f0876429a015c0070571009e16588ea803b1b74a19401b980a12d44f2400b805205340148c2b15322b840138c2d001604045be400b803a00d40138a99012629c499292850016052458b83fd1655002e0478c2d001601e400d8eeb034e041200ec0351532024c013802914e2036c61684b3003a2df494280330056006c5a640338066048c1e78b9a803b29c404984b3097a1d8400e88a302461a2c58b401d812629c40158bc5169a01e44948899003a027a01ac02715320f6c0498ae1185a29c41e18033006a0f945fb4035985a1d841e1818b18cd00ce25e8593114621a443387a9110200d45b38b9b17ae05041c08165215a027c1cc8b2a804f00a45388a9901b627fc4d580331406024c3e089d3004e072c45889fd07b61d4c01ac39525fd00ce01986f515321dcc04987c113a64c9494289b916fa002c49480ad072a27745578e2480672a644f189ab01261f044e983cb07ca072a015caf702822f12014c0070829009e4d583d713a5006e005801a803b0e541cc89dd16420c4400dc07908a5005e049871f013d004e0c5838b04320f440b2831d06c61014394872b03ca017a005c01511e5001e00380a70016035c009863f003a044400b802910de097c013801a805300841748604803b001c053800b01ae004c31f80210ede005c2e586a310de0ba435d4007814e0084003800b008e005c01980130c7e19c404682e1003a01344ac80aa803b029c0098021000e00fc00b808b06ba0074046862700cd001e01980a7001600840468013003a00d4247802b24260b7406580c30e324874003802906ba)) (q (ReplayFast.packedGroup 6 0x300c9a38589004e006c00e8be90b2a08b43b8800517b2072412784df03ba0c740a282d52136074c04f40178006004c00e8be901ae301c37489e5000a087400b84bd26b62f3200ec00305de020400d8269004e004c04682cb003a0aac480944509be00ba00ec00301020b2c177801b04d2009c00980072852137c00e802f8306027c01b8157025a066200ec2cb07ba065462d857703ad006e003800305de0acc001808100264ba40138bd90392007401b81fb17d24bb418e86dd09be000c0098bfb0036132c84c401d8dba009c0018013003a137c0c1809e803b000c040898f011a0bbc322801325d2005c06b801d180e2fa43ad86e90006072400b801317f6199c0138bd9000a137c04f87ff028a2ffc1d18588804f000c1778081011a09944c78397290a21843538644803b0b2c5cb94448007005c0018015136a0c2c584801d250a2a641ca8b15082a2da492b8a3e803b000c00a8017136a0c2c5849285164e2c7c54c8aa114522c541bf81650011005e0098c05000600545a1401387fe00141ff81c9002e0074177805b00260b2c377805906ea27e49ae88190f6a205c3fd89db005e0c6c0d28027007202dc4f9402f94d64b9ca0189f104a6020c17b4013802e00744fb83ff03920bbc13f805b05c627841e28013243a1bbc4f689db00b2199c18e9405102e20643fd884327a200140b2940306c647c40f5802e803b0ffc10f80048027005c1ff81c90576007400289db13c20ffc10f8013007e00d200ec05b07fe011c177401787fe0724177805b04460c4c01d8017003a0aec018804784ca0e5c36387bd06e500c61ff8be106fa00fc0188c42807f0c741be83c5074a4d7200ec3ff039200ec00b83c50626088c177827f00b60b8c90e86ef18462f84069837d063a007457480d718861ba49ae9359102e2064a1687fb10861cd4002940323e212bc245403b86260ffc0e482ef00b60b2c01d86ef06ea0f4c621403181ae00c201dc3ff05de0c4c111805b059629ac3778be1007630ec0d080270d3207248b5831b18860df43af8405102e1fec9738c45186900ee1ff803f00720634189803b07be072462185872582001201dc54d07fe00fc01c831300b6498461182cb0446038c02383bf04024484454803a808f0b2c37a8c430ebe078a01fc31300b6498461183dd288a297407186fd08da30ec01dc4cb016a4a5201ac9f901ae26a2018c039003b0074002402f895a122a00ec013002e00240b28a3517b1005e5f4831317e5004e4ed89e500262782005c0030102001c1c4400380060e6431f813c800700bc00e800b00064bc420889f517be005c5738165070200245f8402f80064bc45d8401d800622341c984150039005e942801c8017000c9788a76801305041e580628007002c523839928664cdc1098411002e173c87e8009264a0f6c5d489d117322afc4468bb501a6062c5c880031145002e1cc943308224c941ed800b14f2267452d8a0f23f229ea005c009266e07e42a086d70015005e004889124c2005c9788a99264a27d45d88a7717762f7c5f88ae7079a05941c08062802f002490e82bb24c2173c0178017133a21dc52d822515324c94507928b14f500be2e785ed15324c943f340178012487415d92e904a64984448801713b627840b28381063a0d8454c93250ff226a44fc880524fd005e004889124c2005c90e80f70cfa03ac54c8399264a00bc43487fb00622f8c56491f917a900c63b9816507020d94085402f8b9e19548d4401797c22fcc54c9325019e2ba2004c009264a0392004c00925e20072004c3990eba508411087d3246e005c0a0859328660f6c1f08008803b30fc5ba89f4802f26a4574830b156500265f989e106162dba002ca6114f20c4c4ce4001801e002403a8119001e002403a925f001e00045698017010201b4002401795a6003c00b8ff7000203240048075149e003c965808102c600ba00bc009001e00740048075001e497c004800f004203bc00b8031006a433c56590c700022b4c1ac8754806b025c1c790cc8063002403a806d0055005e00b803115a603240b180808063003c00480c9002e01d49658ad3005f02045aa86990ad50026007803100124dc40174031806200ba019c133014500c601880c1020603241638041001e0d6416f803d03562b4c1e38ff68063001c38480310046003c0478d1b000219348b9880900f60202018c00f0002109c01081cd0f0e0d6439085bd03fe02047378159248100be0078ed50042001c92f813f1dfa18b45028f0300020ae420083491625009600794da803f003c08c40178002003e00b8113001d005e0078099027207bc01085590c8251ac1f98033000e12a4039879f1341003e003800f006612a400b80c905be0ae42898ad308b600cc00382b9003d005e0178017003f001c310401786b200cc00b8b070049005e00b84fb000e007c01980ef013500960178007001e00940188a291682398c04f853f007e0a449d38b3d228609d2018c0070a2500be019802a802f001c0198021002e4d3c017803102621b244a140318226005a017c007013236e200bc0071efa0d6400780330952008419080e1243a049c9f78a190592027c00b81ed02ba073c4cb402d8cfa494a012c229001e00cc4c9401f800e00cc0bf82b9001e3df4350874f242210ac35a84fb0a261e4404b91370842) (q (ReplayFast.packedGroup 5 0x3600687ae80270004319400f80024cfa006c08d0003001c7be80250002008400b93e1001a0084012800f0ec600040648ad10f6202c425b8bb1177606bc0dc809f031a062c2bc915718722fc4097934a801b000401093e10f62003c1c58968801300240488113001a001c6dc400d800a1dc4009800d00360074a40801f0a5e001c370401f802600340048007212e4514326911d044d007600d8013008a0104004913f011a07e42eb80031aaa24241a982568037002426540138012024408980090116019404880070565003e00780531859003e00d80030026003c00acafd026d003e6028009001e44b453c8015003a2ba40099465187e076c5d9401d80020024009822901922aaa00dc1ef0026000c10384d10027005461d8003268e2ba400d85790b52310c00e80131809007610c83d51abd006e9a3817914f2301435c801d1885005600a86b91885005600a934714f2006c00e8c04803739cc00ac01b187e12e40778014803727dc00781ef180a006c62187e1003d006e4fb8a790002006c0cb800f297208a453c8001001225c461f83bb15561c9406280bf0fa9007e53c8c3f0a7e050c61a401d80062ba400d821f0ebe1c0c1ff8a39080e206400081a313ed006e10f875f00061c0c1ff8a39080e20643da8ae90036007c616801d187e02945d9401f8b322f0a00ec00300360ffc38185b509521674a61401b816212a457480b913ee002408c4017803e00260038009011e484c1638107021a03240008003004600f468d8fd9127604cc051846f1fb90026007800100aa023ca038023001e4cbc0708809000e346c00080210f624f8400483851b7207a403e818f083e180c136914b0b0100260079371000e002200ac003026d004e20a837b14f21784254859b02b227dc1198bb307ae03fc03c93371685002e391805d0e221c6c20b8afa8013000c21940058042023400380488007000c0218003001e001413f808f2662061406380c10002467c1dd92e9243a128c98980e710360b3c8bc8aff0da213ac29a400580060d64001800515a6020400794db243a002a002c003000a020400780df00120b7c8f6400980060014040800f2496008448f800907d6002c33e88072626039c221807f25d1002e1dd80008013000406f9253005a0b2c6c683bb001e08c48f6943f177e24ea002c003029e1cfc0308415045e003c010800100ee0f8c02780c107764b1c0c780e1023a00cc47740038012000c005800509ae001c635841516d20f6c1818015029628fa004c111000500160b98003800e000c009801d17d2009c5ec89e5000a059400b80390392137c00440178006004c06b8c07002e) (ReplayFast.packedGroup 3 0xc01480008007000c32f800700160032001c0050cc6192c2de819b00021dc49a6942b0026001c1878089000a0004a15934d12860c3c3b8825d0cc6192c2de819b268e362c64780130022001c13b8003065615ac00481f503ee02a4456905c80130cac3b88005000e1774a38800f0a3a01bc45680091019004e0028007000216f40cd85c88023005c9ff8011026a006400b800503e6004c00a827b04ea1a646474013802600aa008c011085a00040038013002e45ac00d8003036a06fa00dc029002e001c15891e0802f001c00081f30b9100060028000802b0ccc19a8019171d000600180010029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32335 : (runProg 6 (evenMask 217) (s32335,get4 s32335 0) p32335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  intro h36 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h122 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R Z7251 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4886,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1617,(R (R Z5712 u36 36) u100 100),Z1617,Z1617⟩,⟨(R u113 Z2536 113),Z6422,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3823,(R Z7532 u88 88),(R Z166 u36 36)⟩,⟨Z971,(R Z5033 u76 76),Z971,Z971⟩,⟨(R u38 Z1942 38),(R Z5975 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2859,Z6591,Z2859,Z2859⟩⟩,⟨⟨Z377,Z4178,Z377,Z377⟩,⟨Z1187,Z5189,Z1187,Z1187⟩,⟨(R u44 Z2140 44),(R Z6103 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3175,Z6826,Z3175,Z3175⟩⟩,⟨⟨(R u44 Z585 44),Z4678,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1397,(R (R Z5469 u36 36) u100 100),Z1397,Z1397⟩,⟨(R u38 Z2353 38),(R Z6240 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3320,Z7057,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7316 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),(R (R Z4923 u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5764 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6462,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3879,Z7633,(R u65 Z226 65)⟩,⟨Z987,(R (R Z5063 u36 36) u100 100),Z987,Z987⟩,⟨Z2025,Z6000,Z2025,Z2025⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6644,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z406,(R Z4370 u90 90),Z406,Z406⟩,⟨Z1242,Z5240,Z1242,Z1242⟩,⟨(R Z2184 u108 108),Z6131,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u122 (R u118 Z3220 118) 122),(R Z6901 u82 82),(R u122 (R u118 Z3220 118) 122),(R u122 (R u118 Z3220 118) 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4747 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1464,(R Z5535 u90 90),Z1464,Z1464⟩,⟨Z2378,Z6272,Z2378,Z2378⟩,⟨Z3399,Z7114,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,Z7373,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4963 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,(R (R Z5785 u36 36) u100 100),Z1808,Z1808⟩,⟨(R (R Z2696 u100 100) u114 114),Z6512,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R u86 Z276 86),Z4018,Z7689,(R u86 Z276 86)⟩,⟨(R Z1044 u22 22),(R Z5108 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2065,Z6038,Z2065,Z2065⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6728,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z471,Z4466,Z471,Z471⟩,⟨Z1291,(R (R Z5273 u36 36) u100 100),Z1291,Z1291⟩,⟨(R u44 Z2255 44),Z6160,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3251 127),(R Z6952 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,(R Z4799 u90 90),Z706,Z706⟩,⟨Z1499,(R Z5568 u90 90),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6350 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,(R Z7175 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R Z7503 u88 88),(R u65 Z115 65)⟩,⟨Z940,(R (R (R Z5002 u36 36) u76 76) u100 100),Z940,Z940⟩,⟨Z1912,Z5874,Z1912,Z1912⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6548,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4098 u76 76),Z7751,(R u79 Z335 79)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5150 u36 36) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2109,Z6068,Z2109,Z2109⟩,⟨(R u124 (R Z3122 u108 108) 124),Z6768,(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4560 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1362,(R Z5424 u90 90),Z1362,Z1362⟩,⟨Z2329,(R Z6199 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3272 63),Z7009,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z723,(R (R Z4839 u36 36) u100 100),Z723,Z723⟩,⟨Z1536,(R (R Z5614 u36 36) u100 100),Z1536,Z1536⟩,⟨(R Z2505 u108 108),(R Z6379 u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3540,(R (R Z7211 u82 82) u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R Z7268 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z752 79),(R Z4904 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1631,Z5726,Z1631,Z1631⟩,⟨(R u49 Z2544 49),Z6434,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3831,(R Z7542 u88 88),(R Z188 u76 76)⟩,⟨Z975,(R Z5038 u76 76),Z975,Z975⟩,⟨Z2001,Z5982,Z2001,Z2001⟩,⟨(R Z2883 u54 54),Z6604,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z383,Z4202,Z383,Z383⟩,⟨Z1191,(R (R Z5212 u36 36) u100 100),Z1191,Z1191⟩,⟨(R u44 Z2147 44),Z6110,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3200 u58 58),Z6841,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z620 15),Z4694,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1405,Z5503,Z1405,Z1405⟩,⟨(R u38 Z2359 38),Z6248,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3328,(R Z7084 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7333,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),(R (R Z5769 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z6478,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3885,Z7644,(R u65 Z237 65)⟩,⟨Z1004,Z5069,Z1004,Z1004⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨(R u113 Z2952 113),Z6663,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4390 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1259,Z5250,Z1259,Z1259⟩,⟨(R u44 Z2198 44),Z6136,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3232 63),(R Z6907 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z689,(R (R Z4758 u36 36) u100 100),Z689,Z689⟩,⟨Z1471,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1471,Z1471⟩,⟨Z2386,Z6283,Z2386,Z2386⟩,⟨Z3434,Z7120,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3699,(R Z7404 u88 88),(R u65 Z68 65)⟩,⟨(R Z885 u22 22),(R (R Z4974 u76 76) u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1813 u100 100),Z5824,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6524,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u86 Z287 86),Z4034,Z7705,(R u86 Z287 86)⟩,⟨Z1049,(R (R Z5117 u36 36) u100 100),Z1049,Z1049⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6048 u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z3056 127),Z6737,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,Z4498,Z478,Z478⟩,⟨Z1299,Z5292,Z1299,Z1299⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R Z6178 u82 82) u88 88),(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u127 Z3255 127),Z6973,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,Z4806,Z710,Z710⟩,⟨Z1504,(R Z5574 u90 90),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6362 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3493,(R Z7180 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R Z7508 u88 88),(R u65 Z126 65)⟩,⟨Z950,(R Z5008 u76 76),Z950,Z950⟩,⟨(R Z1920 u102 102),Z5930,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6558,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4118 u76 76),Z7799,(R u79 Z344 79)⟩,⟨Z1135,(R (R Z5154 u36 36) u100 100),Z1135,Z1135⟩,⟨Z2116,Z6075,Z2116,Z2116⟩,⟨(R u63 Z3128 63),(R Z6794 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4570 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,(R (R Z5433 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2339,(R Z6204 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3292 127),Z7018,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4855,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u86 Z1546 86),(R (R Z5653 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2514 49),(R Z6390 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3547,(R Z7227 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7287 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z4913 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1655,Z5735,Z1655,Z1655⟩,⟨(R u49 Z2597 49),Z6450,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3866,(R Z7549 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z979,(R Z5044 u76 76),Z979,Z979⟩,⟨Z2006,Z5988,Z2006,Z2006⟩,⟨(R u118 Z2896 118),Z6616,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z394,Z4230,Z394,Z394⟩,⟨Z1201,(R Z5222 u90 90),Z1201,Z1201⟩,⟨(R u122 Z2168 122),Z6119,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 (R u118 Z3208 118) 122),Z6865,(R u122 (R u118 Z3208 118) 122),(R u122 (R u118 Z3208 118) 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4726,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1420 u60 60),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u38 Z2363 38),Z6255,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3359,(R Z7088 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,Z7345,(R u1 Z38 1)⟩,⟨(R u79 Z793 79),(R Z4932 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5774 u36 36) u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2670 u36 36),Z6494,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z247,Z3978,Z7649,Z247⟩,⟨(R (R Z1017 u82 82) u88 88),Z5091,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2038,Z6019,Z2038,Z2038⟩,⟨(R u113 Z2958 113),Z6692,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4418 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1280,(R (R Z5258 u36 36) u100 100),Z1280,Z1280⟩,⟨(R Z2236 u108 108),Z6142,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3238 63),(R Z6914 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4770 u90 90),Z693,Z693⟩,⟨Z1483,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1483,Z1483⟩,⟨(R Z2395 u102 102),Z6310,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3454,Z7125,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,Z7446,(R u1 Z89 1)⟩,⟨(R Z889 u22 22),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6538,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4054 u76 76),Z7727,(R u15 Z308 15)⟩,⟨(R u86 Z1057 86),Z5134,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6055,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u127 Z3063 127),(R Z6753 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z484,(R (R Z4514 u36 36) u100 100),Z484,Z484⟩,⟨(R Z1311 u58 58),Z5302,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2303,(R Z6186 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3259 127),Z6979,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z715,(R (R (R Z4816 u36 36) u90 90) u100 100),Z715,Z715⟩,⟨Z1512,(R Z5581 u90 90),Z1512,Z1512⟩,⟨(R u44 Z2465 44),(R Z6367 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3500,(R Z7191 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z7514 u88 88),(R u65 Z130 65)⟩,⟨Z961,(R (R (R Z5014 u36 36) u76 76) u100 100),Z961,Z961⟩,⟨(R u38 Z1926 38),Z5958,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2840 127),Z6571,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z356,Z4142,Z356,Z356⟩,⟨Z1154,Z5173,Z1154,Z1154⟩,⟨Z2130,Z6080,Z2130,Z2130⟩,⟨(R u127 Z3152 127),(R Z6799 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4578 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨Z2343,(R Z6211 u82 82),Z2343,Z2343⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7041 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4862 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5668 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2522 49),Z6408,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3557,(R Z7235 u82 82),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7309 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R Z4917 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5749,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z6456,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,Z7571,(R u1 Z201 1)⟩,⟨Z983,(R Z5053 u76 76),Z983,Z983⟩,⟨Z2015,Z5994,Z2015,Z2015⟩,⟨Z2912,Z6638,Z2912,Z2912⟩⟩,⟨⟨(R Z402 u88 88),Z4250,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1208 u22 22),(R Z5229 u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u122 Z2172 122),Z6124,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u118 Z3212 118),(R Z6887 u88 88),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4737 u76 76) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u124 Z1438 124),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2367,Z6264,Z2367,Z2367⟩,⟨Z3392,Z7109,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z7354,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4952 u76 76) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5779 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u124 Z2678 124),Z6500,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R u38 Z262 38),Z4002,Z7664,(R u38 Z262 38)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5102 u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z2045 38),Z6032,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 (R u122 Z3003 122) 124),Z6720,(R u124 (R u122 Z3003 122) 124),(R u124 (R u122 Z3003 122) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4438,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1286 u90 90),(R (R Z5269 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,Z6155,Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R Z6947 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z697,Z4777,Z697,Z697⟩,⟨Z1494,(R Z5562 u90 90),Z1494,Z1494⟩,⟨(R Z2399 u102 102),Z6316,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3460,Z7146,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R Z7494 u88 88),(R u1 Z100 1)⟩,⟨Z934,(R Z4991 u76 76),Z934,Z934⟩,⟨Z1885,Z5853,Z1885,Z1885⟩,⟨(R u113 Z2745 113),Z6543,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4081 u36 36) u76 76) u100 100),Z7742,(R u15 Z320 15)⟩,⟨(R u86 Z1110 86),Z5144,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2104,Z6063,Z2104,Z2104⟩,⟨(R u124 (R u122 Z3108 122) 124),(R Z6761 u82 82),(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4538,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1355,(R Z5418 u90 90),Z1355,Z1355⟩,⟨Z2319,(R Z6194 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3263 127),Z6997,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4827,Z719,Z719⟩,⟨(R Z1526 u22 22),(R (R Z5598 u36 36) u100 100),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2501 u108 108),(R Z6373 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3519,(R (R Z7205 u82 82) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z158,Z3794,(R Z7523 u88 88),Z158⟩,⟨Z966,(R (R (R Z5018 u36 36) u76 76) u100 100),Z966,Z966⟩,⟨(R u38 Z1933 38),(R Z5963 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2849 127),Z6586,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z369,Z4158,Z369,Z369⟩,⟨(R Z1177 u88 88),Z5178,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z6090,Z2135,Z2135⟩,⟨(R u127 Z3163 127),Z6818,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4638,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1393,Z5461,Z1393,Z1393⟩,⟨Z2348,(R Z6222 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3300 127),(R Z7047 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4867 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5704,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6414,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3574,(R Z7244 u82 82),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7253 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),Z4888,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1627,(R (R Z5713 u36 36) u100 100),Z1627,Z1627⟩,⟨(R u113 Z2537 113),Z6423,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3826,(R Z7535 u88 88),(R Z167 u36 36)⟩,⟨Z972,(R Z5035 u76 76),Z972,Z972⟩,⟨(R u38 Z1946 38),(R Z5976 u88 88),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2877,Z6592,Z2877,Z2877⟩⟩,⟨⟨Z378,Z4186,Z378,Z378⟩,⟨Z1188,(R Z5208 u90 90),Z1188,Z1188⟩,⟨Z2141,(R Z6104 u82 82),Z2141,Z2141⟩,⟨Z3177,Z6832,Z3177,Z3177⟩⟩,⟨⟨Z586,Z4680,Z586,Z586⟩,⟨Z1399,(R (R Z5470 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u38 Z2356 38),Z6242,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3324,Z7071,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R Z7317 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R Z4924 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5765 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6463,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,Z7634,(R u65 Z227 65)⟩,⟨Z988,Z5065,Z988,Z988⟩,⟨Z2027,Z6003,Z2027,Z2027⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6659,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4374 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1247,Z5243,Z1247,Z1247⟩,⟨Z2189,Z6132,Z2189,Z2189⟩,⟨(R u122 (R u118 Z3221 118) 122),(R (R Z6903 u82 82) u88 88),(R u122 (R u118 Z3221 118) 122),(R u122 (R u118 Z3221 118) 122)⟩⟩,⟨⟨Z669,(R Z4748 u76 76),Z669,Z669⟩,⟨Z1465,(R Z5536 u90 90),Z1465,Z1465⟩,⟨Z2380,Z6278,Z2380,Z2380⟩,⟨Z3417,Z7115,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z7374,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4966 u76 76) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,(R (R Z5787 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2700,Z6518,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z281 86),Z4022,Z7690,(R u86 Z281 86)⟩,⟨(R Z1045 u22 22),(R Z5112 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2066,Z6040,Z2066,Z2066⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6731 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z472,Z4470,Z472,Z472⟩,⟨Z1293,(R (R Z5274 u36 36) u100 100),Z1293,Z1293⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z6170 u82 82),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u127 Z3252 127),(R Z6955 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z707,Z4800,Z707,Z707⟩,⟨Z1500,(R Z5569 u90 90),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6354 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,(R Z7176 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R Z7504 u88 88),(R u65 Z116 65)⟩,⟨Z941,(R Z5005 u76 76),Z941,Z941⟩,⟨Z1913,Z5883,Z1913,Z1913⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6554,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4100 u76 76),Z7755,(R u79 Z340 79)⟩,⟨Z1129,(R (R Z5151 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2110,Z6070,Z2110,Z2110⟩,⟨Z3124,Z6772,Z3124,Z3124⟩⟩,⟨⟨Z512,(R (R Z4564 u36 36) u100 100),Z512,Z512⟩,⟨Z1364,(R Z5427 u90 90),Z1364,Z1364⟩,⟨Z2330,(R Z6200 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3273 63),Z7010,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4842,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u86 Z1540 86),(R (R Z5616 u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2509 49),(R Z6380 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3542,(R (R Z7212 u82 82) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7269 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R Z4906 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1644,Z5728,Z1644,Z1644⟩,⟨(R u49 Z2545 49),Z6436,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3832,(R Z7543 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z976,(R Z5039 u76 76),Z976,Z976⟩,⟨Z2002,Z5983,Z2002,Z2002⟩,⟨Z2884,Z6607,Z2884,Z2884⟩⟩,⟨⟨Z386,Z4206,Z386,Z386⟩,⟨Z1192,Z5214,Z1192,Z1192⟩,⟨(R u44 Z2149 44),(R Z6114 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3201 u54 54),Z6845,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),Z4698,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1406,Z5505,Z1406,Z1406⟩,⟨Z2360,Z6250,Z2360,Z2360⟩,⟨Z3352,(R Z7085 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z7336,Z35⟩,⟨(R u79 Z787 79),(R Z4929 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5770 u36 36) u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2647,Z6482,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z238 65),Z3886,Z7645,(R u65 Z238 65)⟩,⟨Z1005,Z5070,Z1005,Z1005⟩,⟨(R u38 Z2032 38),Z6015,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2953 113),Z6664,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4402 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1260,Z5251,Z1260,Z1260⟩,⟨Z2229,Z6138,Z2229,Z2229⟩,⟨(R u63 Z3233 63),(R Z6909 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z690,Z4761,Z690,Z690⟩,⟨Z1478,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1478,Z1478⟩,⟨Z2387,Z6302,Z2387,Z2387⟩,⟨Z3439,Z7121,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,Z7412,(R u65 Z70 65)⟩,⟨(R Z886 u22 22),(R (R Z4975 u76 76) u90 90),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z1814 u100 100),Z5825,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6534,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u86 Z290 86),Z4038,Z7708,(R u86 Z290 86)⟩,⟨(R u86 Z1051 86),Z5127,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6050,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3057 127),(R Z6748 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z480,Z4502,Z480,Z480⟩,⟨Z1300,Z5294,Z1300,Z1300⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R Z6180 u82 82) u88 88),(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨(R u127 Z3256 127),Z6974,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z712,Z4809,Z712,Z712⟩,⟨Z1506,(R Z5577 u90 90),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6363 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3495,(R Z7181 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R Z7509 u88 88),(R u65 Z127 65)⟩,⟨Z951,(R Z5009 u76 76),Z951,Z951⟩,⟨(R Z1922 u102 102),Z5954,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6559,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4122,Z7800,(R u79 Z346 79)⟩,⟨Z1141,(R (R Z5156 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2122,Z6076,Z2122,Z2122⟩,⟨(R u63 Z3137 63),(R Z6795 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4572 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1371,Z5436,Z1371,Z1371⟩,⟨Z2340,(R Z6206 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3293 127),Z7019,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4856,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1549 u90 90),Z5656,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6402,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3551,(R Z7228 u82 82),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7293 u88 88),(R u65 Z22 65)⟩,⟨Z758,(R Z4914 u76 76),Z758,Z758⟩,⟨(R Z1656 u88 88),Z5739,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),Z6452,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3868,(R Z7554 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z980,(R Z5047 u76 76),Z980,Z980⟩,⟨Z2007,Z5990,Z2007,Z2007⟩,⟨(R u118 Z2897 118),Z6618,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z397,Z4234,Z397,Z397⟩,⟨Z1202,(R Z5224 u90 90),Z1202,Z1202⟩,⟨Z2169,Z6120,Z2169,Z2169⟩,⟨(R u122 Z3209 122),Z6866,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4733 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1425,(R Z5514 u90 90),Z1425,Z1425⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨Z3372,(R Z7092 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7346,(R u1 Z39 1)⟩,⟨(R u79 Z794 79),(R Z4933 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1765,(R (R Z5775 u36 36) u100 100),Z1765,Z1765⟩,⟨(R (R Z2671 u36 36) u60 60),Z6495,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨Z249,Z3982,Z7656,Z249⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5092 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2039,Z6020,Z2039,Z2039⟩,⟨(R u124 (R u122 Z2992 122) 124),Z6713,(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1282 u90 90),Z5264,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2237 u108 108),Z6143,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3239 63),Z6922,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,Z4773,Z694,Z694⟩,⟨Z1491,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1491,Z1491⟩,⟨(R Z2396 u102 102),Z6311,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3455,Z7130,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,(R Z7489 u88 88),(R u1 Z90 1)⟩,⟨Z917,(R Z4987 u76 76),Z917,Z917⟩,⟨(R u38 Z1873 38),Z5840,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4066 u76 76) u90 90),Z7733,(R u15 Z309 15)⟩,⟨(R u86 Z1058 86),Z5137,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u124 (R u122 Z3099 122) 124),(R Z6754 u82 82),(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨Z492,Z4522,Z492,Z492⟩,⟨(R Z1314 u58 58),Z5304,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2304,(R Z6188 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3260 127),Z6985,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z716,(R Z4819 u90 90),Z716,Z716⟩,⟨Z1513,(R Z5583 u90 90),Z1513,Z1513⟩,⟨Z2478,(R Z6368 u88 88),Z2478,Z2478⟩,⟨Z3505,(R (R Z7202 u82 82) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R Z7515 u88 88),Z139⟩,⟨Z963,(R (R (R Z5015 u36 36) u76 76) u100 100),Z963,Z963⟩,⟨(R u38 Z1928 38),Z5959,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2841 127),Z6572,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z359,Z4146,Z359,Z359⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨Z2131,Z6086,Z2131,Z2131⟩,⟨(R u127 Z3153 127),(R Z6802 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4586 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,(R (R Z5454 u36 36) u100 100),Z1389,Z1389⟩,⟨Z2344,(R Z6212 u82 82),Z2344,Z2344⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7042 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4863 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5669 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6410,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3560,(R Z7238 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R Z7311 u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),(R Z4918 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5761 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6458,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,Z7574,(R u1 Z213 1)⟩,⟨Z984,Z5058,Z984,Z984⟩,⟨Z2016,Z5995,Z2016,Z2016⟩,⟨(R u49 Z2926 49),Z6639,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4326,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1235,(R Z5231 u90 90),Z1235,Z1235⟩,⟨(R u122 Z2179 122),Z6126,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R u118 Z3214 118) 122),Z6889,(R u122 (R u118 Z3214 118) 122),(R u122 (R u118 Z3214 118) 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4740 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5525 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u38 Z2368 38),Z6268,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3393,Z7110,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,Z7355,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4955 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5780 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2680,Z6502,Z2680,Z2680⟩⟩,⟨⟨(R u38 Z265 38),Z4006,Z7669,(R u38 Z265 38)⟩,⟨Z1023,(R Z5103 u90 90),Z1023,Z1023⟩,⟨(R u38 Z2046 38),(R Z6034 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u122 (R (R Z3016 u90 90) u114 114) 122),Z6721,(R u122 (R (R Z3016 u90 90) u114 114) 122),(R u122 (R (R Z3016 u90 90) u114 114) 122)⟩⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨Z1287,(R (R Z5270 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u44 Z2243 44),Z6156,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3248 127),(R Z6948 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,Z4780,Z702,Z702⟩,⟨Z1495,(R Z5563 u90 90),Z1495,Z1495⟩,⟨(R Z2400 u102 102),Z6318,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3462,Z7148,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R Z7498 u88 88),(R u1 Z101 1)⟩,⟨Z935,(R (R (R Z4992 u36 36) u76 76) u100 100),Z935,Z935⟩,⟨Z1886,Z5856,Z1886,Z1886⟩,⟨(R u118 Z2781 118),Z6544,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7744,(R u79 Z328 79)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5145,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2105,Z6064,Z2105,Z2105⟩,⟨(R u124 (R u122 Z3110 122) 124),(R Z6765 u88 88),(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4542,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1356,(R Z5419 u90 90),Z1356,Z1356⟩,⟨Z2326,(R Z6195 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3266 63),Z6998,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z720,(R (R Z4828 u36 36) u100 100),Z720,Z720⟩,⟨(R u86 Z1528 86),Z5604,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2502 u108 108),(R Z6374 u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3521,(R (R Z7206 u82 82) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3797,(R Z7524 u88 88),(R Z163 u36 36)⟩,⟨Z967,(R (R (R Z5020 u36 36) u76 76) u100 100),Z967,Z967⟩,⟨(R u38 Z1935 38),(R Z5964 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2850 127),Z6587,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z372,Z4168,Z372,Z372⟩,⟨(R Z1179 u88 88),Z5179,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z6091,Z2136,Z2136⟩,⟨(R u127 Z3164 127),Z6819,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,Z4646,Z579,Z579⟩,⟨Z1394,(R (R Z5465 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u38 Z2350 38),(R Z6223 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3317,(R Z7049 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),Z4877,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5709 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6416,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3575,(R Z7245 u82 82),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R Z7254 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z4890,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,(R (R Z5714 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6426,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z173,Z3829,(R Z7536 u88 88),Z173⟩,⟨Z973,(R Z5036 u76 76),Z973,Z973⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨Z2878,Z6602,Z2878,Z2878⟩⟩,⟨⟨Z379,Z4194,Z379,Z379⟩,⟨Z1189,Z5210,Z1189,Z1189⟩,⟨Z2143,Z6106,Z2143,Z2143⟩,⟨(R (R Z3198 u54 54) u58 58),Z6835,(R (R Z3198 u54 54) u58 58),(R (R Z3198 u54 54) u58 58)⟩⟩,⟨⟨Z618,Z4682,Z618,Z618⟩,⟨Z1400,(R (R Z5472 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u38 Z2357 38),Z6244,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3325,(R Z7082 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7321,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z4925 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5767 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6466,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,Z7640,(R u65 Z232 65)⟩,⟨Z989,Z5066,Z989,Z989⟩,⟨Z2028,Z6007,Z2028,Z2028⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6660,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4378 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1248,Z5247,Z1248,Z1248⟩,⟨(R u44 Z2191 44),Z6134,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u122 Z3222 122),(R Z6905 u82 82),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z671,(R Z4754 u90 90),Z671,Z671⟩,⟨Z1469,(R Z5538 u90 90),Z1469,Z1469⟩,⟨Z2381,Z6280,Z2381,Z2381⟩,⟨Z3418,Z7118,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,Z7380,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4968 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1810,Z5817,Z1810,Z1810⟩,⟨(R u49 Z2713 49),Z6519,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z284,Z4026,Z7693,Z284⟩,⟨(R Z1046 u22 22),(R Z5114 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2076,Z6042,Z2076,Z2076⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6734 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z475,(R (R Z4474 u36 36) u100 100),Z475,Z475⟩,⟨Z1294,(R (R Z5276 u36 36) u100 100),Z1294,Z1294⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6172 u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3253 127),(R Z6956 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,Z4802,Z708,Z708⟩,⟨Z1501,(R Z5571 u90 90),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6358 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3489,(R Z7177 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R Z7505 u88 88),(R u65 Z117 65)⟩,⟨Z948,(R Z5006 u76 76),Z948,Z948⟩,⟨(R Z1918 u102 102),Z5911,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6555,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),(R Z4106 u76 76),Z7756,(R u79 Z341 79)⟩,⟨Z1130,(R (R Z5152 u36 36) u100 100),Z1130,Z1130⟩,⟨Z2112,Z6071,Z2112,Z2112⟩,⟨(R u63 Z3126 63),Z6776,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4566 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1366,(R Z5428 u90 90),Z1366,Z1366⟩,⟨Z2331,(R Z6202 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3274 63),Z7012,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4849 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u86 Z1541 86),Z5639,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2510 49),(R Z6386 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3545,(R Z7217 u82 82),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7275 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4910 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),Z5732,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2551 49),Z6438,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3854,(R Z7546 u88 88),(R Z190 u100 100)⟩,⟨Z977,(R Z5042 u76 76),Z977,Z977⟩,⟨Z2003,Z5984,Z2003,Z2003⟩,⟨(R u118 Z2886 118),Z6614,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z390,Z4210,Z390,Z390⟩,⟨Z1199,Z5218,Z1199,Z1199⟩,⟨(R u44 Z2151 44),(R Z6116 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3202 u54 54) u58 58),Z6856,(R (R Z3202 u54 54) u58 58),(R (R Z3202 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z622 15),Z4710,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1408,(R Z5509 u90 90),Z1408,Z1408⟩,⟨Z2361,Z6252,Z2361,Z2361⟩,⟨Z3355,(R Z7086 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7340,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z4930 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z5771 u36 36) u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6483,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3927,Z7646,(R u65 Z239 65)⟩,⟨Z1006,Z5072,Z1006,Z1006⟩,⟨(R u38 Z2033 38),Z6016,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2955 113),Z6690,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4406 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,Z5253,Z1274,Z1274⟩,⟨Z2230,Z6139,Z2230,Z2230⟩,⟨(R u63 Z3235 63),(R Z6910 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,Z4764,Z691,Z691⟩,⟨Z1479,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1479,Z1479⟩,⟨Z2390,Z6304,Z2390,Z2390⟩,⟨Z3451,Z7122,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3704,Z7437,(R Z87 u82 82)⟩,⟨(R Z887 u22 22),(R (R Z4976 u76 76) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1815 u100 100),Z5827,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6535,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z4046,Z7714,(R Z295 u102 102)⟩,⟨(R u86 Z1052 86),(R (R Z5128 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2080 u102 102),Z6052,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z3061 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,Z4510,Z481,Z481⟩,⟨Z1302,Z5297,Z1302,Z1302⟩,⟨Z2295,(R Z6182 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3257 127),Z6975,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z713,Z4810,Z713,Z713⟩,⟨Z1507,(R Z5578 u90 90),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6364 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3496,(R Z7185 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R Z7512 u88 88),(R u65 Z128 65)⟩,⟨Z952,(R Z5011 u76 76),Z952,Z952⟩,⟨Z1923,Z5955,Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6560,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,(R Z4134 u90 90),Z7812,Z349⟩,⟨Z1142,Z5166,Z1142,Z1142⟩,⟨Z2125,Z6078,Z2125,Z2125⟩,⟨(R u63 Z3140 63),(R Z6796 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4574 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1375,Z5440,Z1375,Z1375⟩,⟨Z2341,(R Z6207 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3294 127),Z7031,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4860 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1553,Z5659,Z1553,Z1553⟩,⟨(R u49 Z2516 49),Z6404,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3553,(R Z7231 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7307 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R Z4915 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),Z5742,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6454,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3873,(R Z7561 u88 88),Z194⟩,⟨Z981,(R Z5050 u76 76),Z981,Z981⟩,⟨Z2009,Z5991,Z2009,Z2009⟩,⟨(R u118 Z2899 118),Z6620,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R Z400 u88 88),Z4238,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1203 u22 22),(R (R (R Z5225 u36 36) u90 90) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u122 Z2170 122),Z6122,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z3210 122),Z6878,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4734 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u124 Z1427 124),(R Z5517 u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u38 Z2365 38),Z6260,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3373,Z7100,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z7349,(R u1 Z40 1)⟩,⟨(R Z810 u76 76),(R Z4934 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1783,(R (R Z5776 u36 36) u100 100),Z1783,Z1783⟩,⟨(R (R Z2672 u36 36) u60 60),Z6496,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u38 Z256 38),(R Z3994 u90 90),Z7660,(R u38 Z256 38)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5099,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2040,Z6030,Z2040,Z2040⟩,⟨(R u124 (R u122 Z2994 122) 124),(R Z6714 u82 82),(R u124 (R u122 Z2994 122) 124),(R u124 (R u122 Z2994 122) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4426,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1283 u90 90),Z5265,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2238 u108 108),Z6147,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3241 63),Z6925,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R (R Z4774 u36 36) u100 100),Z695,Z695⟩,⟨Z1492,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1492,Z1492⟩,⟨Z2397,Z6312,Z2397,Z2397⟩,⟨Z3456,Z7131,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R Z7490 u88 88),(R u1 Z91 1)⟩,⟨Z922,(R Z4988 u76 76),Z922,Z922⟩,⟨(R u38 Z1874 38),Z5843,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4070 u76 76),Z7734,(R u15 Z315 15)⟩,⟨Z1063,(R (R Z5138 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2084,Z6060,Z2084,Z2084⟩,⟨(R u124 (R u122 Z3101 122) 124),(R Z6757 u82 82),(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨Z503,Z4530,Z503,Z503⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨Z2316,(R Z6190 u82 82),Z2316,Z2316⟩,⟨(R u127 Z3261 127),Z6993,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z717,(R Z4822 u90 90),Z717,Z717⟩,⟨Z1516,(R (R Z5588 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2494,(R Z6370 u88 88),Z2494,Z2494⟩,⟨Z3506,(R (R Z7203 u82 82) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3774,(R Z7519 u88 88),Z141⟩,⟨Z964,(R (R (R Z5016 u36 36) u76 76) u100 100),Z964,Z964⟩,⟨(R u38 Z1929 38),Z5960,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),Z6576,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z365,(R (R Z4150 u36 36) u100 100),Z365,Z365⟩,⟨Z1174,Z5175,Z1174,Z1174⟩,⟨Z2133,Z6087,Z2133,Z2133⟩,⟨(R u127 Z3154 127),(R Z6803 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4630,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1390,Z5457,Z1390,Z1390⟩,⟨Z2345,(R Z6218 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R Z7043 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4864 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5671 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6411,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3566,(R Z7240 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R Z7312 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R Z4920 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5762 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6459,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,Z7581,(R u65 Z221 65)⟩,⟨Z985,(R Z5059 u90 90),Z985,Z985⟩,⟨Z2022,Z5996,Z2022,Z2022⟩,⟨(R u49 Z2929 49),Z6640,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4330 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1236,(R Z5232 u90 90),Z1236,Z1236⟩,⟨(R u122 Z2181 122),Z6128,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u118 Z3217 118),Z6890,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,(R Z5531 u90 90),Z1447,Z1447⟩,⟨Z2375,Z6270,Z2375,Z2375⟩,⟨Z3395,Z7111,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,Z7359,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),(R (R Z5782 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u124 Z2682 124),Z6503,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4010 u36 36) u100 100),Z7670,(R Z268 u22 22)⟩,⟨Z1037,(R Z5104 u90 90),Z1037,Z1037⟩,⟨Z2050,(R Z6035 u82 82),Z2050,Z2050⟩,⟨Z3018,Z6724,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4454,Z459,Z459⟩,⟨Z1289,(R (R Z5271 u36 36) u100 100),Z1289,Z1289⟩,⟨(R u44 Z2246 44),Z6158,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3249 127),(R Z6949 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z703,Z4781,Z703,Z703⟩,⟨Z1496,(R Z5566 u90 90),Z1496,Z1496⟩,⟨Z2401,Z6319,Z2401,Z2401⟩,⟨Z3463,Z7159,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R Z7501 u88 88),(R u1 Z102 1)⟩,⟨Z938,(R Z4997 u76 76),Z938,Z938⟩,⟨Z1897,Z5857,Z1897,Z1897⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6546,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4084 u36 36) u76 76) u100 100),Z7745,(R u79 Z331 79)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5147,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2107,Z6066,Z2107,Z2107⟩,⟨(R u124 (R u122 Z3112 122) 124),Z6766,(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4550,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1357,(R Z5420 u90 90),Z1357,Z1357⟩,⟨Z2327,(R Z6196 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3267 63),Z7001,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z721,Z4831,Z721,Z721⟩,⟨(R u86 Z1534 86),Z5605,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2503 u108 108),(R Z6375 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3524,(R (R Z7207 u82 82) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3799,(R Z7527 u88 88),(R Z164 u36 36)⟩,⟨Z969,(R Z5030 u76 76),Z969,Z969⟩,⟨(R u38 Z1937 38),Z5968,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2852 127),Z6588,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z374,Z4170,Z374,Z374⟩,⟨(R Z1180 u88 88),Z5183,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),Z6092,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3165 127),Z6822,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4652,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1395,(R (R Z5466 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2351,(R Z6224 u82 82),Z2351,Z2351⟩,⟨Z3318,(R Z7054 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),Z4883,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5710 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6418,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3578,(R Z7249 u82 82),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z7265 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4898,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1630,(R (R Z5716 u36 36) u100 100),Z1630,Z1630⟩,⟨(R (R u113 Z2540 113) u114 114),Z6428,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨Z179,Z3830,(R Z7539 u88 88),Z179⟩,⟨Z974,(R Z5037 u76 76),Z974,Z974⟩,⟨Z1978,Z5980,Z1978,Z1978⟩,⟨(R Z2880 u54 54),Z6603,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z380,(R Z4198 u90 90),Z380,Z380⟩,⟨Z1190,Z5211,Z1190,Z1190⟩,⟨Z2145,Z6108,Z2145,Z2145⟩,⟨(R (R Z3199 u54 54) u58 58),Z6836,(R (R Z3199 u54 54) u58 58),(R (R Z3199 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z619 15),Z4690,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1402,Z5491,Z1402,Z1402⟩,⟨Z2358,Z6246,Z2358,Z2358⟩,⟨Z3327,(R Z7083 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7332,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),(R Z4926 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,(R (R Z5768 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6472,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,Z7643,(R u65 Z233 65)⟩,⟨Z990,Z5068,Z990,Z990⟩,⟨Z2029,Z6008,Z2029,Z2029⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6662,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1256,(R (R Z5248 u36 36) u100 100),Z1256,Z1256⟩,⟨(R u44 Z2197 44),Z6135,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u118 Z3223 118),(R Z6906 u82 82),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z688,Z4757,Z688,Z688⟩,⟨Z1470,(R Z5539 u90 90),Z1470,Z1470⟩,⟨Z2384,Z6282,Z2384,Z2384⟩,⟨Z3420,Z7119,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R Z7400 u88 88),(R u65 Z66 65)⟩,⟨Z878,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z878,Z878⟩,⟨(R Z1812 u100 100),Z5819,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2719 49),Z6522,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z285 86),Z4030,Z7698,(R u86 Z285 86)⟩,⟨(R Z1048 u22 22),Z5116,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6046 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6736,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z476,Z4482,Z476,Z476⟩,⟨Z1296,Z5288,Z1296,Z1296⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6174 u82 82),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u127 Z3254 127),Z6972,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,(R (R Z4803 u36 36) u100 100),Z709,Z709⟩,⟨Z1503,(R Z5573 u90 90),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6359 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3491,(R Z7178 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R Z7506 u88 88),(R u65 Z118 65)⟩,⟨Z949,(R Z5007 u76 76),Z949,Z949⟩,⟨(R Z1919 u102 102),Z5915,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6556,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4110 u76 76),Z7763,(R u79 Z343 79)⟩,⟨Z1132,(R (R Z5153 u36 36) u100 100),Z1132,Z1132⟩,⟨Z2113,Z6072,Z2113,Z2113⟩,⟨(R u63 Z3127 63),(R Z6793 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4568 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨Z2338,(R Z6203 u82 82),Z2338,Z2338⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7013,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4852,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1542,Z5649,Z1542,Z1542⟩,⟨(R u49 Z2511 49),(R Z6388 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3546,(R Z7220 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R Z7279 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),Z5734,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2594,Z6440,Z2594,Z2594⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3861,(R Z7548 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z978,(R Z5043 u76 76),Z978,Z978⟩,⟨Z2004,Z5986,Z2004,Z2004⟩,⟨(R u118 Z2888 118),Z6615,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z392,(R (R Z4214 u36 36) u100 100),Z392,Z392⟩,⟨Z1200,Z5219,Z1200,Z1200⟩,⟨Z2154,Z6118,Z2154,Z2154⟩,⟨(R (R Z3203 u54 54) u58 58),Z6860,(R (R Z3203 u54 54) u58 58),(R (R Z3203 u54 54) u58 58)⟩⟩,⟨⟨(R u15 Z634 15),Z4718,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1411,(R Z5510 u90 90),Z1411,Z1411⟩,⟨(R u38 Z2362 38),Z6254,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3357,(R Z7087 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,Z7344,(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z4931 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5773 u36 36) u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2669 u60 60),Z6484,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z244,(R Z3974 u76 76),Z7648,Z244⟩,⟨Z1016,(R Z5088 u90 90),Z1016,Z1016⟩,⟨(R u38 Z2034 38),Z6018,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2956 113),Z6691,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4410 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1277,Z5254,Z1277,Z1277⟩,⟨Z2235,Z6140,Z2235,Z2235⟩,⟨(R u63 Z3237 63),(R Z6913 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,Z4769,Z692,Z692⟩,⟨Z1480,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1480,Z1480⟩,⟨Z2393,Z6306,Z2393,Z2393⟩,⟨Z3452,Z7124,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z7440,Z88⟩,⟨Z888,(R (R Z4978 u76 76) u90 90),Z888,Z888⟩,⟨Z1817,Z5834,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6536,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z300,(R Z4050 u76 76),Z7715,Z300⟩,⟨(R u86 Z1053 86),Z5131,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2081 u100 100),Z6054,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3062 127),(R Z6752 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z483,(R (R Z4513 u36 36) u100 100),Z483,Z483⟩,⟨Z1305,Z5299,Z1305,Z1305⟩,⟨Z2300,(R Z6184 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3258 127),Z6978,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z714,(R Z4815 u90 90),Z714,Z714⟩,⟨Z1510,(R Z5580 u90 90),Z1510,Z1510⟩,⟨Z2454,(R Z6366 u88 88),Z2454,Z2454⟩,⟨Z3498,(R (R Z7188 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R Z7513 u88 88),(R u65 Z129 65)⟩,⟨Z953,(R (R (R Z5013 u36 36) u76 76) u100 100),Z953,Z953⟩,⟨(R u38 Z1925 38),Z5956,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2837 127),Z6570,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,⟨Z1153,Z5168,Z1153,Z1153⟩,⟨Z2128,Z6079,Z2128,Z2128⟩,⟨(R u127 Z3151 127),(R Z6798 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4576 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1376,(R (R Z5444 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2342,(R Z6210 u82 82),Z2342,Z2342⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7039 u82 82) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4861 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5666 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6406,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3555,(R Z7234 u82 82),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7308 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R Z4916 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5747,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6455,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3874,Z7567,(R u1 Z200 1)⟩,⟨Z982,(R Z5051 u76 76),Z982,Z982⟩,⟨Z2010,Z5992,Z2010,Z2010⟩,⟨(R Z2910 u88 88),Z6631,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z401,Z4242,Z401,Z401⟩,⟨(R Z1205 u22 22),(R Z5228 u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2171,Z6123,Z2171,Z2171⟩,⟨(R u118 Z3211 118),(R Z6884 u82 82),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4736 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u124 Z1429 124),(R Z5518 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u38 Z2366 38),Z6262,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3378,Z7108,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,Z7350,(R u1 Z41 1)⟩,⟨Z811,(R Z4936 u76 76),Z811,Z811⟩,⟨(R Z1786 u36 36),(R (R Z5778 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6498,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨Z258,Z3998,Z7663,Z258⟩,⟨(R Z1021 u88 88),Z5101,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2044 38),Z6031,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u122 Z2997 122),(R Z6717 u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4430 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1285 u90 90),Z5267,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2240 u108 108),Z6148,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3244 63),Z6929,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z696,Z4776,Z696,Z696⟩,⟨Z1493,(R Z5561 u90 90),Z1493,Z1493⟩,⟨(R Z2398 u102 102),Z6314,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3458,Z7133,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R Z7491 u88 88),(R u1 Z92 1)⟩,⟨Z923,(R Z4990 u76 76),Z923,Z923⟩,⟨(R u38 Z1879 38),Z5847,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2744 113),Z6542,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4078 u76 76),Z7741,(R u15 Z318 15)⟩,⟨Z1075,Z5141,Z1075,Z1075⟩,⟨Z2095,Z6062,Z2095,Z2095⟩,⟨(R u124 Z3106 124),(R Z6760 u82 82),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4534,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1343,Z5309,Z1343,Z1343⟩,⟨Z2317,(R Z6192 u82 82),Z2317,Z2317⟩,⟨(R u127 Z3262 127),Z6994,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z718,(R Z4823 u90 90),Z718,Z718⟩,⟨Z1519,Z5591,Z1519,Z1519⟩,⟨Z2495,(R Z6372 u88 88),Z2495,Z2495⟩,⟨Z3517,(R (R Z7204 u82 82) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R Z7522 u88 88),Z146⟩,⟨Z965,(R (R (R Z5017 u36 36) u76 76) u100 100),Z965,Z965⟩,⟨(R u38 Z1931 38),(R Z5962 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z6580,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z366,(R (R Z4152 u36 36) u100 100),Z366,Z366⟩,⟨(R Z1176 u88 88),Z5177,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z6088,Z2134,Z2134⟩,⟨(R u127 Z3162 127),Z6811,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z568,Z4634,Z568,Z568⟩,⟨Z1392,Z5460,Z1392,Z1392⟩,⟨Z2347,(R Z6220 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3299 127),(R Z7046 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4865 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5692,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6412,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R Z7241 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R Z7313 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R Z4922 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5763 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6460,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3878,Z7590,(R u65 Z225 65)⟩,⟨Z986,Z5062,Z986,Z986⟩,⟨Z2024,Z5998,Z2024,Z2024⟩,⟨(R u49 Z2932 49),Z6643,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z405 u88 88),Z4354,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1239,(R (R Z5237 u36 36) u100 100),Z1239,Z1239⟩,⟨(R u122 Z2182 122),Z6130,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u118 Z3218 118),Z6891,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4744 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1452,Z1452⟩,⟨Z2377,Z6271,Z2377,Z2377⟩,⟨Z3397,Z7112,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,Z7370,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4962 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,(R (R Z5783 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u124 Z2691 124),Z6510,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z275,(R (R Z4012 u36 36) u100 100),Z7682,Z275⟩,⟨Z1038,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1038,Z1038⟩,⟨Z2064,(R Z6036 u82 82),Z2064,Z2064⟩,⟨(R u63 Z3037 63),Z6727,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,Z4458,Z465,Z465⟩,⟨Z1290,(R (R Z5272 u36 36) u100 100),Z1290,Z1290⟩,⟨(R u44 Z2249 44),Z6159,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3250 127),(R Z6951 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,Z4783,Z704,Z704⟩,⟨Z1497,(R Z5567 u90 90),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6327,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,(R (R Z7174 u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R Z7502 u88 88),(R u1 Z104 1)⟩,⟨Z939,(R Z5001 u76 76),Z939,Z939⟩,⟨Z1911,Z5859,Z1911,Z1911⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6547,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4090 u76 76),Z7750,(R u79 Z334 79)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z5149 u36 36) u100 100),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2108,Z6067,Z2108,Z2108⟩,⟨(R u124 Z3115 124),Z6767,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4558 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1361,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1361,Z1361⟩,⟨Z2328,(R Z6198 u82 82),Z2328,Z2328⟩,⟨(R u63 Z3268 63),Z7005,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z722,Z4835,Z722,Z722⟩,⟨(R u86 Z1535 86),(R (R Z5613 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2504,(R Z6376 u88 88),Z2504,Z2504⟩,⟨Z3536,(R (R Z7208 u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3800,(R Z7528 u88 88),(R Z165 u36 36)⟩,⟨Z970,(R Z5032 u76 76),Z970,Z970⟩,⟨(R u38 Z1939 38),(R Z5974 u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2855,Z6590,Z2855,Z2855⟩⟩,⟨⟨Z375,Z4174,Z375,Z375⟩,⟨Z1181,Z5186,Z1181,Z1181⟩,⟨(R u44 Z2138 44),(R Z6102 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3166 127),Z6825,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4658,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1396,(R (R Z5468 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2352,(R Z6238 u88 88),Z2352,Z2352⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),Z4885,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,(R (R Z5711 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6419,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3579,(R Z7250 u82 82),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32335 ok32335)
