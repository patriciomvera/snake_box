import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s41146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 945857082723811384) (lf 57349)) (node (lf 85837127663781805736280084) (lf 113262784528424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 1116978477548240924) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 891787498916200456) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605869320014209030) (lf 3178809) (lf 1044942872669519940) (lf 79791760605869320014209030)) (node (lf 100617059360903) (lf 900827140340645946) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 1135009369000722472) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 111060070252556) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892968591) (lf 3211625) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 7379400270195359711248) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602707) (lf 9298086853637220974644) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 81371108933652) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659591) (lf 1134996725959720976) (lf 5838659591) (lf 5838659591)) (node (lf 1107986675685179542) (lf 6641611576436974796824) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003407855819) (lf 127550328864831) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 882798992701292586) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3408153) (lf 1044942872669356092) (lf 1335443)) (node (lf 990879889489035404) (lf 878304193596047406) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543813) (lf 7527109337371195686940) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 6789068428839538032652) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3162439) (lf 1044943972449714246) (lf 5033271307)) (node (lf 7046766601) (lf 963880284506996808) (lf 7046766601) (lf 7046766601)) (node (lf 8043708269824413548682) (lf 1135020364117164072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 990868891083964428) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3277175) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 6641611572038928285712) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443285653) (lf 7600977392753112088630) (lf 16443285653) (lf 16443285653)) (node (lf 16712130791) (lf 7231952430489609371686) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 918823944382414872) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 7379517368183718068248) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 8117233999950018412552) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 828760195219259442) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 14764703804) (lf 13221601413)) (node (lf 1237135) (lf 878304193998700596) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 9150566931048665137180) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500509225) (lf 7305676342096147333132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42333143965709) (lf 3539279) (lf 127558113624156) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 1117005970372755534) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249052438445024641036) (lf 7527172397661583638574) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852679219) (lf 97866467393556) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 8855337954478412857360) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713690646) (lf 8855365006862502707272) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113643749955258445950943288) (lf 108862791794726) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715631349909) (lf 810737553593761820) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 8855337958876459368472) (lf 102816351084699) (lf 102816351084699)) (node (lf 193522637176920) (lf 93467615510536) (lf 193522637176920) (lf 193522637176920)) (node (lf 2105591) (lf 120958225186866) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 108864805060676) (lf 13356032135)) (node (lf 1400995) (lf 1135014320561684532) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 981883680853491752) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449416) (lf 9395732492) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1171471) (lf 3490139) (lf 1044956067077619804) (lf 1171471)) (node (lf 11142328850567594852366) (lf 6420151563962208682000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1504245711217672206) (lf 9297996781644673400884) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 2007157) (lf 1098959680723976212) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 810737552788455440) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258007) (lf 8043483061248158040088) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 8855419052257054507084) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186360) (lf 801734198066298922) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361547) (lf 1134996726765027356) (lf 10537361547) (lf 10537361547)) (node (lf 8389107765) (lf 9150548914451132366872) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 882780298319200264) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1044936275599523896) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 101162318233656) (lf 1106053)) (node (lf 86322065875085) (lf 119859854393384) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336097181701) (lf 6715425576528734748700) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 9127690248) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370119) (lf 3391803) (lf 9003002007648207601732) (lf 110511187370119)) (node (lf 819750800901554310) (lf 963872585778118714) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 981894675969933352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 909804097791148044) (lf 7584211047) (lf 7584211047))) (node (node (lf 10035172900632860393480) (lf 3375473) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 9297861653864642740240) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698569875) (lf 9298122882434240004148) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 9003001981259928535060) (lf 16712114357) (lf 16712114357))) (node (node (lf 12282175639) (lf 89620398538776) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813337) (lf 8855220865286147522584) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 6789032397843495747592) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084797) (lf 127554758180906) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 13288128572) (lf 1409359877)) (node (lf 516129) (lf 963865988708352046) (lf 516129) (lf 516129)) (node (lf 56630687899719) (lf 8043681221830785957916) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 81373255860236) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3424585) (lf 945866979670638666) (lf 10403029131)) (node (lf 3959808043) (lf 1135017068199903304) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 1135024762163740712) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 747678906030800916) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570256915) (lf 3449251) (lf 5570256915) (lf 5570256915)) (node (lf 64325255864371) (lf 7379508356586416799760) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154513055892) (lf 9150666024534118629430) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 963877532842246168) (lf 48932092846101) (lf 48932092846101)) (node (lf 16711622839) (lf 8855256894083166552088) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766861) (lf 6789149491433807593480) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105000128732) (lf 11945869362) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 115454627168316) (lf 2617319431)) (node (lf 2214830097) (lf 927840490224205876) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 9298275991627431346204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 8117333081340843999244) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112709673787531) (lf 3342675) (lf 134155988795496) (lf 112709673787531)) (node (lf 892971) (lf 1117010366271782998) (lf 892971) (lf 892971)) (node (lf 121509793849541) (lf 9298276001523035996206) (lf 121509793849541) (lf 121509793849541)) (node (lf 8255332403) (lf 9002812830075578630164) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025331) (lf 9150503874056812068880) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164759) (lf 9150548940839411433544) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955257345633878072) (lf 127554489745446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 720660063086346376) (lf 837759151358033948) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102816283967642) (lf 7896125281440327368728) (lf 102816283967642) (lf 102816283967642)) (node (lf 193522637144096) (lf 801715504489578504) (lf 193522637144096) (lf 193522637144096)) (node (lf 2056431) (lf 990889780731117618) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13745036271621) (lf 3162419) (lf 7748542345840383574084) (lf 13745036271621)) (node (lf 827433) (lf 918841538581725238) (lf 827433) (lf 827433)) (node (lf 12101532535098123534344) (lf 837769590141796392) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7181262891) (lf 1044912086343712780) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301739535) (lf 3440993) (lf 5301739535) (lf 5301739535)) (node (lf 16040452267) (lf 7379382255796850196496) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717199) (lf 8855337974269622157364) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867061) (lf 882786898073387028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268876933) (lf 878301992559493136) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 783709901133512728) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900403601495359512) (lf 9298276018015710412876) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389615675) (lf 828755795830571050) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 98966985670696) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 9150666008041444212760) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 990866690986704904) (lf 1925283) (lf 1925283)) (node (lf 2105585) (lf 882806687940509752) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 1044936275868319800) (lf 1597573)) (node (lf 121506840682645) (lf 136347495456808) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940559313576148996) (lf 7600869292068403839004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 1044909887320686600) (lf 7449944167) (lf 7449944167))) (node (node (lf 684626317392527492) (lf 3522875) (lf 13288276038) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 1080966176089964602) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 927853678659469352) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 9396125708) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971784712) (lf 3482023) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 100617462112403) (lf 900799095143464976) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482323) (lf 9150666023434607001652) (lf 16443482323) (lf 16443482323)) (node (lf 16443547829) (lf 8560054953404329705510) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 810737553325326360) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 7379508360984463310872) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 8117197971152999383048) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 990885382684606506) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 13556596796) (lf 4630618117)) (node (lf 516119) (lf 1080959579020197934) (lf 516119) (lf 516119)) (node (lf 98531217785703672605851654) (lf 7600977378459460927516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 6567788564747913576460) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3293515) (lf 990902975944425546) (lf 13624270987)) (node (lf 7181131819) (lf 963882483530252364) (lf 7181131819) (lf 7181131819)) (node (lf 59929625469003) (lf 1117024657037197352) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657386792662171752) (lf 765693304540315668) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 8043591143241168617488) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587207) (lf 9298059835337991585850) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 91265371176998) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210772) (lf 1116982327987077144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136901614280857) (lf 7600896311467144855576) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832738461) (lf 91268592222216) (lf 14832738461) (lf 14832738461)) (node (lf 1056879) (lf 97863783120946) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 7248478268) (lf 9597689991)) (node (lf 270353) (lf 981883685752750132) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 1080959575597105192) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388489) (lf 828739301277106188) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112710479126669) (lf 3473751) (lf 115455969394770) (lf 112710479126669)) (node (lf 499725) (lf 1117012567442522202) (lf 499725) (lf 499725)) (node (lf 120960038027460) (lf 8855256909476329340980) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662547) (lf 828743702544842772) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836931262867980292) (lf 734170311808974864) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152768102578) (lf 702645107438092312) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108007568553853078) (lf 9298140907827865796680) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 990883183661350950) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828750302635262088) (lf 918841536836894748) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1126002723126591642) (lf 9298077831044803428376) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13060808272824844976194) (lf 801715507710803976) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105473) (lf 8560280139982768406578) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3326259) (lf 13154058308) (lf 22541666230281)) (node (lf 1368103) (lf 981891933365026870) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 981884780365135912) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 7453367388276404027404) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3539297) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 8043465042451602014224) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 7896125296833490157620) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316468) (lf 909808495837659156) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12147990677) (lf 900827137522073616) (lf 12147990677) (lf 12147990677)) (node (lf 135802102669479) (lf 900803493189976088) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765561280206010400794) (lf 9150666042126304673878) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16980599027) (lf 11408998442) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 107214597963816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105505) (lf 810733698323644444) (lf 2105505) (lf 2105505)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 111063023042616) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 13153894460) (lf 1597575)) (node (lf 8117288054694580748428) (lf 810743601377476654) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369576645) (lf 9150395794262824747036) (lf 15369576645) (lf 15369576645)) (node (lf 6912794663) (lf 990866692060708872) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803498022609030) (lf 3195205) (lf 1044943972181147718) (lf 900803498022609030)) (node (lf 31338833174537) (lf 1135009371618508858) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206375243915) (lf 1117004865827602472) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194287) (lf 990868890010189836) (lf 16175194287) (lf 16175194287))) (node (node (lf 88520417976457) (lf 3277173) (lf 88520417976457) (lf 88520417976457)) (node (lf 6863008549520194945170) (lf 981863889644093456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443400341) (lf 7896107283534492270646) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 7453286337776762372134) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 837759151089598488) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 8043591147639215128600) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605901) (lf 6567707497755597504520) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 828760191998033970) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 111057922768956) (lf 9463472261)) (node (lf 1319055) (lf 1135014320159031342) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 9150503880653881835548) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500738601) (lf 8117315066942334484492) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 3408207) (lf 14764703832) (lf 1155085)) (node (lf 129205167022219) (lf 1135019269370642508) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458639373) (lf 7379508373079091216430) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 6789203541226405904404) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 7852204085) (lf 7527091316375616405520) (lf 7852204085) (lf 7852204085)) (node (lf 47834326425623) (lf 7896125307828606435400) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 1098969576328626214) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84122774184073) (lf 89620666974236) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487979) (lf 7527172385566955733016) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 747672312182259720) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 9002893911361545863218) (lf 974959) (lf 974959)))) (node (node (node (lf 11208351879) (lf 3522857) (lf 1098999263142838332) (lf 11208351879)) (node (lf 10805780625) (lf 1116991674574110772) (lf 10805780625) (lf 10805780625)) (node (lf 48933166964745) (lf 900818886352863272) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621465828) (lf 828739304498331660) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918813498284261508) (lf 3277145) (lf 120953527566424) (lf 918813498284261508)) (node (lf 1351139265865924620) (lf 1135039060579942512) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 990904631520952460) (lf 7527109350565335220276) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846315731) (lf 81369766526996) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876947) (lf 878287698908119056) (lf 10268876947) (lf 10268876947)) (node (lf 134152768102548) (lf 7379400274593406222360) (lf 134152768102548) (lf 134152768102548)) (node (lf 5973401625) (lf 7896134317226884448332) (lf 5973401625) (lf 5973401625)) (node (lf 1153058410315284712) (lf 8560280133385698639910) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107127819) (lf 1080953531236483100) (lf 6107127819) (lf 6107127819)) (node (lf 4094124061) (lf 9150512885654113337368) (lf 4094124061) (lf 4094124061)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 9003056040948131495986) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 134153572876356) (lf 79790579942186610048679940)) (node (lf 30239724199943) (lf 1116999922186387510) (lf 30239724199943) (lf 30239724199943)) (node (lf 1044945627757707400) (lf 900822184887795752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478797) (lf 8117450174931155845132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745222795) (lf 3260771) (lf 11745222795) (lf 11745222795)) (node (lf 16174669969) (lf 702640709391581200) (lf 16174669969) (lf 16174669969)) (node (lf 50033618214931) (lf 9298077846437966217268) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641320629) (lf 9932996628) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1677910035) (lf 981891930814890000) (lf 1677910035) (lf 1677910035)) (node (lf 135801968320663) (lf 981868287690604568) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139091) (lf 9298276037806919712880) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 93465736609834) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 109964249595944) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 927827290380107804) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 8117450172732132589576) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 120958627840056) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 945857084065988664) (lf 155653)) (node (lf 85837127663781805736280076) (lf 117658683621416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 1134992876326158364) (lf 1663171) (lf 1663171)) (node (lf 958565) (lf 9127526408) (lf 958565) (lf 958565))) (node (node (lf 79791760605869320014209028) (lf 3211577) (lf 107759388000324) (lf 79791760605869320014209028)) (node (lf 127005875364007) (lf 918836589504331834) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 918844280247222312) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 7748542315054057996300) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 3309929) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 30240126951443) (lf 7526974222785304559632) (lf 30240126951443) (lf 30240126951443)) (node (lf 16309215443) (lf 8043744285419708792884) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 1098959680724205588) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838921751) (lf 1135014318145765392) (lf 5838921751) (lf 5838921751)) (node (lf 1107986125593821334) (lf 6715398552731947221016) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003407855771) (lf 5460866824533992112136) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 108863060230186) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597587) (lf 3424537) (lf 107759387836476) (lf 1597587)) (node (lf 270363) (lf 900815593925050414) (lf 270363) (lf 270363)) (node (lf 8412634141899923931268) (lf 9150422815860589019164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 666609714691473420) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 3211591) (lf 13556711498) (lf 5033287691)) (node (lf 57728185999369) (lf 981894683016511560) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 981902372551442472) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 1044912086612508684) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9150368766067990708240) (lf 1482805) (lf 1482805)) (node (lf 134155184259268) (lf 8855355989767643299894) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130775) (lf 101166210285606) (lf 16712130775) (lf 16712130775))) (node (node (lf 31338296188949) (lf 918841536568459288) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107974297) (lf 7527091320773662916632) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 8559955857719852957704) (lf 14832853197) (lf 14832853197)) (node (lf 140754468946164) (lf 9002839868166017318962) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 15570108476) (lf 13221666949)) (node (lf 1826967) (lf 900827139937992756) (lf 1826967) (lf 1826967)) (node (lf 127007486173319) (lf 9298140883638609985564) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807456308923179341512744) (lf 93467883945996) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167521805) (lf 3162451) (lf 14764834908) (lf 5167521805)) (node (lf 8633913991695749628042) (lf 1135020368882270286) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124496039062568972) (lf 8855337970971087274030) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986896979) (lf 7748434233061047418900) (lf 7986896979) (lf 7986896979))) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852171285) (lf 9150485859658302554128) (lf 7852171285) (lf 7852171285)) (node (lf 12618104419007622332438) (lf 9298086864632337252424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 113643749955258445950812216) (lf 891803992932794406) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101715094446217) (lf 878300893853155356) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260109995) (lf 9150485864056349065240) (lf 138001260109995) (lf 138001260109995)) (node (lf 193520221224992) (lf 765686709349597192) (lf 193520221224992) (lf 193520221224992)) (node (lf 2105583) (lf 134152364916786) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 891820484265033796) (lf 7305658333200028598407)) (node (lf 1466531) (lf 837769597188259894) (lf 1466531) (lf 1466531)) (node (lf 57730333745161) (lf 1080962874132037672) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 945832893065166860) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973579) (lf 3318163) (lf 1098999263142969436) (lf 1140973579)) (node (lf 11142328850567594819598) (lf 6641512492847125954576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1504262753983479822) (lf 7527172400960118521908) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 68727597867123) (lf 7453367392674450538516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516339658901) (lf 810727102260609040) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 8855139800492854706200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 9150566957436944203852) (lf 5973286937) (lf 5973286937)) (node (lf 1153058410180968632) (lf 828755793951522858) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 9298122867041077215256) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 9127297032) (lf 1892515) (lf 1892515)) (node (lf 2105597) (lf 101162318004280) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 1098979471933505592) (lf 1138821)) (node (lf 121506572230805) (lf 131952334995496) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940561512800755778) (lf 6862999529118679597084) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 3440955) (lf 1044942872938086468) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 963877535123947578) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233316286277107722) (lf 1080973869248479272) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 9395961868) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035172900632860393480) (lf 3408241) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920813158069854226) (lf 810727101253877776) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16309182611) (lf 8855419039062914973748) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 1044916484659019796) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 107212584583192) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136309) (lf 9297942723055982067736) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 630578718649188360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 11409391658) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 73733) (lf 3326235) (lf 108857557303356) (lf 73733)) (node (lf 221207) (lf 963877534318641198) (lf 221207) (lf 221207)) (node (lf 47833655336967) (lf 8855337961075482624028) (lf 47833655336967) (lf 47833655336967)) (node (lf 15503777959) (lf 666609716570521612) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3457353) (lf 1044946171204403274) (lf 11476770955)) (node (lf 3154468875) (lf 1135017065582231619) (lf 3154468875) (lf 3154468875)) (node (lf 51132458688581) (lf 1080983764853276712) (lf 51132458688581) (lf 51132458688581)) (node (lf 70926084186217) (lf 91269397528596) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570453523) (lf 3473785) (lf 5570453523) (lf 5570453523)) (node (lf 4094074931) (lf 7527082309176361648144) (lf 4094074931) (lf 4094074931)) (node (lf 1098999269451923604) (lf 9298276005921082507318) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577781975) (lf 828753598149492774) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 981891931351760920) (lf 48932092846089) (lf 48932092846089)) (node (lf 136901614297241) (lf 9150404799263056248856) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733389981) (lf 747672308961034248) (lf 121510733389981) (lf 121510733389981)) (node (lf 140754468896988) (lf 97862440943666) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 990907372917112892) (lf 4764803079)) (node (lf 270365) (lf 927848737702264884) (lf 270365) (lf 270365)) (node (lf 8486466154191170060422) (lf 810743593928343592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 8560054939110678544396) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112710479093899) (lf 3359063) (lf 16375513196) (lf 112710479093899)) (node (lf 4093992973) (lf 1117010368419266646) (lf 4093992973) (lf 4093992973)) (node (lf 112713566560397) (lf 7379517383576880857140) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 828743699323617300) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702322573461) (lf 9150548910053085855760) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 9298122893429356281928) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 11140956198) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828750302635278484) (lf 878304192388087836) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 137451504287914) (lf 8043699234030272217112) (lf 137451504287914) (lf 137451504287914)) (node (lf 876645) (lf 7231925392399170682888) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 1044932977064869938) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541129293829) (lf 3195187) (lf 909834882774548548) (lf 22541129293829)) (node (lf 434181) (lf 927848737836482614) (lf 434181) (lf 434181)) (node (lf 12101532535098123517960) (lf 900819985864507432) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943819) (lf 76973062193164) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723147) (lf 3473761) (lf 5301723147) (lf 5301723147)) (node (lf 11745419407) (lf 7526956208386795044880) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 9150485879449511854132) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329300533) (lf 891794097328144404) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147957909) (lf 837759150552727568) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 810731499300388888) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 9150548944137946316878) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 8560118005998136262698) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627467) (lf 98960543219752) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 9298239960631389061144) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 1044909887320457224) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 8117450199120411656248) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1098979471933669432) (lf 1138823)) (node (lf 121506840682637) (lf 136352529055784) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940561512599404548) (lf 7896017197248293535772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 74774039166984) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 3350935) (lf 120959567364166) (lf 7379382255801213173892)) (node (lf 3825541159) (lf 1080971125435793466) (lf 3825541159) (lf 3825541159)) (node (lf 113813212455051) (lf 963882476215304232) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 134149814779916) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971768328) (lf 3506545) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 102816485367955) (lf 918813493921382416) (lf 102816485367955) (lf 102816485367955)) (node (lf 14832787605) (lf 9298239976024551850036) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 765703203366191142) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642887) (lf 878300893584719896) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 7527082313574408159256) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869901) (lf 8559919828922833928200) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658419804) (lf 93465736839210) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 172037) (lf 3473693) (lf 945866977925742652) (lf 172037)) (node (lf 10551816850932691550222) (lf 1116988376039227438) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 98531217821732469624815622) (lf 7896125283639350624284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 6789149493632830849036) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476885643) (lf 3342667) (lf 14093582418) (lf 11476885643)) (node (lf 102816082649227) (lf 981896882039767116) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688525) (lf 1135039055815114792) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723052) (lf 93468420816916) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 4094107701) (lf 8855247882485865283600) (lf 4094107701) (lf 4094107701)) (node (lf 65426915254355) (lf 9298077849736501100602) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 990883183661121574) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252196339615170568) (lf 1116999920173121560) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16711622809) (lf 8855274908481676066840) (lf 16711622809) (lf 16711622809)) (node (lf 16980353181) (lf 747672310840082440) (lf 16980353181) (lf 16980353181)) (node (lf 1056831) (lf 1098976173398392882) (lf 1056831) (lf 1056831)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 134148203937852) (lf 10134560903)) (node (lf 10805813401) (lf 981891933230809140) (lf 10805813401) (lf 10805813401)) (node (lf 57729259987013) (lf 1116988373152940072) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 101164465455116) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479093893) (lf 3490135) (lf 1098993765584666706) (lf 112710479093893)) (node (lf 892989) (lf 1135026965952036954) (lf 892989) (lf 892989)) (node (lf 990904631520952460) (lf 9150404814656219037748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662515) (lf 882786895388966932) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931263069331460) (lf 684626312694005776) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1098979476296319124) (lf 6420169582758764707864) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 9150666034429723279432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 1044926379995103270) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 927848736091652124) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 7896134288639582126104) (lf 4094124085) (lf 4094124085)) (node (lf 1892581) (lf 9002812823478508863496) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 990889781804892210) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40133852274697) (lf 3375413) (lf 120959433146436) (lf 40133852274697)) (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 1080963973643681832) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 107761535320076) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 8855121781696298680336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 8043699249423435006004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 9932832788) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147925125) (lf 918841536031588368) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 918817891967893528) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191374874) (lf 9298276023513268551766) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599019) (lf 93464394432554) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 102265520603176) (lf 1286173) (lf 1286173)) (node (lf 17181376672) (lf 837755296490520604) (lf 17181376672) (lf 17181376672)) (node (lf 1876069) (lf 107761266884616) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 909828285704781880) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 945863679390810172) (lf 1204363)) (node (lf 990879889489084564) (lf 878300895061114926) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13490495621) (lf 9297969746852769595420) (lf 13490495621) (lf 13490495621)) (node (lf 16040927463) (lf 1044909887589253128) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609028) (lf 3260741) (lf 108858899628102) (lf 900803498022609028)) (node (lf 57727112241161) (lf 1135014320964337722) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 1135019264605519912) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 1044912086343942156) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 3309941) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273753084066) (lf 1080943082922639376) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482309) (lf 8855337975369133785142) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 801731999043043366) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 878304192119652376) (lf 48929945346069) (lf 48929945346069)) (node (lf 11511025036863824265240) (lf 8855247886883911794712) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605853) (lf 6789068426640514777096) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 101167015591986) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 1098989367538040892) (lf 10000343173)) (node (lf 1269911) (lf 819754099167117364) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 9298077833243826683932) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 8560036924712169029644) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957195) (lf 3440975) (lf 15570108504) (lf 1140957195)) (node (lf 837765199679471754) (lf 963883583041880142) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 7527082325669036064814) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 801722101559345172) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864341) (lf 9150404794865009737744) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419557713788998) (lf 8855355999663247949896) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528305946681) (lf 107763280150566) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101715094462613) (lf 107212853018652) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665770) (lf 7600959361861928157208) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 9002758780282980319240) (lf 1827031) (lf 1827031)) (node (lf 909375) (lf 9002902918560800620594) (lf 909375) (lf 909375)))) (node (node (node (lf 13355835527) (lf 3391789) (lf 1099005860212703292) (lf 13355835527)) (node (lf 1319065) (lf 1116999922052169780) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 918833285130780712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 882782497342455820) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918820095555379338) (lf 3359067) (lf 127550597431384) (lf 918820095555379338)) (node (lf 1433647) (lf 1135043458626453624) (lf 1433647) (lf 1433647)) (node (lf 120960037978252) (lf 8043618184630142189620) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846315699) (lf 990873288056471572) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516339626131) (lf 89619861667856) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7526974227183351070744) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 9150512914241415659596) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812360888) (lf 1044926380263669798) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 9298086838244058185752) (lf 8389107771) (lf 8389107771)) (node (lf 1876131) (lf 828737104132898824) (lf 1876131) (lf 1876131)) (node (lf 1056889) (lf 882806686598266936) (lf 1056889) (lf 1056889)))) (node (node (node (lf 79791760533807327459983364) (lf 3473719) (lf 945863679793578052) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 1135007172595253302) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 981886979388424232) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194661) (lf 882782500026875916) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 1974417) (lf 6420169578360718196752) (lf 1974417) (lf 1974417)) (node (lf 63228026183699) (lf 8043708256622689763380) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549875) (lf 134150351650836) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691192343) (lf 1080953530431176720) (lf 3691192343) (lf 3691192343)) (node (lf 828762948696850582) (lf 1080947480969150488) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439131) (lf 108856349286460) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 1098971775351881770) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 112161125400616) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 963856087935942684) (lf 614467) (lf 614467)) (node (lf 860261) (lf 882780301003620360) (lf 860261) (lf 860261)) (node (lf 3326211) (lf 127555697705016) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155655) (lf 3293449) (lf 990893079266000952) (lf 155655)) (node (lf 85837127663780156267462668) (lf 117660831105064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 6641611578635998052380) (lf 1728707) (lf 1728707)) (node (lf 827461) (lf 120955406614536) (lf 827461) (lf 827461))) (node (node (lf 84122371432583) (lf 3277113) (lf 1098986069003272260) (lf 84122371432583)) (node (lf 127005338427527) (lf 918841538850160698) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829979623499) (lf 927851479636181032) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 909804096448970764) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 63225610018867) (lf 8043483056850111528976) (lf 63225610018867) (lf 63225610018867)) (node (lf 14430134419) (lf 8855401024664405458996) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 8560280123490093989908) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 734172511369134104) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 7527055291976643887128) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 6124949611188743929864) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 909820589123387434) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3473689) (lf 1098986069003108412) (lf 7158066364012550996100)) (node (lf 270359) (lf 900827139535339566) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 7527172387765978988572) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3260743) (lf 120959835799626) (lf 5033517067)) (node (lf 10920940896786378440712) (lf 1117002669690388552) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8634058123378647646346) (lf 1080981565829988392) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 1098955282677858316) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3408249) (lf 3422724115) (lf 3422724115)) (node (lf 3825639475) (lf 6715425569931664982032) (lf 3825639475) (lf 3825639475)) (node (lf 120960373522580) (lf 9150503894947532996662) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130743) (lf 828753596807315494) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 927848735823216664) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614297269) (lf 7600878297068635340824) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 666607518889443336) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 882803388063383602) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 882786900221427845) (lf 3178789) (lf 884796) (lf 882786900221427845)) (node (lf 999887088542466190) (lf 918833285130903604) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8486466157489772093634) (lf 9150666010240467468316) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751456828358694338600) (lf 7748398199865981878284) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167620109) (lf 3277139) (lf 134155183489116) (lf 5167620109)) (node (lf 499755) (lf 981902379597906006) (lf 499755) (lf 499755)) (node (lf 12249124504285601153036) (lf 9298059828740921819182) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986896947) (lf 801722103438393364) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944596496389) (lf 3408255) (lf 15944596496389) (lf 15944596496389)) (node (lf 93091568025198314593337364) (lf 9298059812248247402512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 8043744296414825070664) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643491687329514818043960) (lf 11140792358) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715631349897) (lf 819744752848519196) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109979) (lf 9298059816646293913624) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337443753328672) (lf 8560054936911655288840) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105567) (lf 945853784188928050) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1122313) (lf 3506479) (lf 891820485607211076) (lf 1122313)) (node (lf 434217) (lf 878304194132918326) (lf 434217) (lf 434217)) (node (lf 12101532535098123534404) (lf 1116991671687872552) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449960523) (lf 76971720015884) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973575) (lf 3375457) (lf 1099005860212736104) (lf 1140973575)) (node (lf 11745452199) (lf 6715299469142098378768) (lf 11745452199) (lf 11745452199)) (node (lf 1504262753983447054) (lf 7896107282434980642868) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 68727329415221) (lf 107762072190996) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537345173) (lf 878300893047848976) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 9150287705672744402968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 9298140910026889052236) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 7231952432688632627242) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 95668450738216) (lf 14698127515) (lf 14698127515)) (node (lf 8389107741) (lf 8855419023669752184856) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 945830694041911304) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 1098979471933276216) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3440913) (lf 8560280143281303289912) (lf 1204357)) (node (lf 121506572230797) (lf 131954482479144) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953832472922519257092) (lf 7379508363183486566428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134155989721284) (lf 9002956938666584981512) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 110511187370117) (lf 3473723) (lf 1098986069003436100) (lf 110511187370117)) (node (lf 1035923583015338118) (lf 981886984287633466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1117002666804314152) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 120955675049996) (lf 7584210991) (lf 7584210991))) (node (node (lf 1224988445433233416) (lf 3441009) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11289920815357093109778) (lf 819734300642836496) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8929206034056095482002) (lf 9150566944242804670516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461493) (lf 765703200144965670) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159251) (lf 783715955561054232) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 6715425574329711493144) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029609626) (lf 76974940848136) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 134151828045866) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 990900775847247932) (lf 4630585349)) (node (lf 221199) (lf 981880387217866798) (lf 221199) (lf 221199)) (node (lf 56630687948871) (lf 9150485866255372320796) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266164902) (lf 666609717912698892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3162443) (lf 111057922883658) (lf 13624254603)) (node (lf 7181033515) (lf 1135017070347386952) (lf 7181033515) (lf 7181033515)) (node (lf 59928551710789) (lf 1117012562409111592) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 8560036929110215540756) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 3557187605) (lf 7600869285471334072336) (lf 3557187605) (lf 3557187605)) (node (lf 134155184144532) (lf 8855337977568157040698) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577781943) (lf 882796790993616934) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 1080947480969371672) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416622745) (lf 9297978751853001097240) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 7231871349203642138632) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 990889780730888242) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 120952453791804) (lf 4764852231)) (node (lf 2214797329) (lf 963869287243235380) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 900815587817930792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 765688909715030028) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321394720901) (lf 3408215) (lf 990907372917162066) (lf 86321394720901)) (node (lf 7315365931) (lf 1135024766928781398) (lf 7315365931) (lf 7315365931)) (node (lf 121509793849485) (lf 7527091336166825705524) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577896691) (lf 101165002326036) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931263069331474) (lf 10939293736) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134702591025301) (lf 9298140877041540218896) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 8855419050058031251528) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 134151559610406) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 828746454143238280) (lf 900827138327379996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 137451504287898) (lf 8855355973274968883224) (lf 137451504287898) (lf 137451504287898)) (node (lf 942181) (lf 7748434226463977652232) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 97863783350322) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40133315338245) (lf 3277107) (lf 8117477227315245695044) (lf 40133315338245)) (node (lf 827445) (lf 963877534855512118) (lf 827445) (lf 827445)) (node (lf 128106595147973) (lf 918834384642424872) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1098955282677465100) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3490145) (lf 5301723143) (lf 5301723143)) (node (lf 16040452263) (lf 7600743184681767469072) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 9298059832039456702516) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 111060607123476) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516339626117) (lf 878304191582781456) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 819738698689347608) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 9298276019115222040654) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266907) (lf 828755797172748330) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111115) (lf 107214463729704) (lf 14698111115) (lf 14698111115)) (node (lf 1515681) (lf 9298275989428408090648) (lf 1515681) (lf 1515681)) (node (lf 1990819) (lf 74774038937608) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 882806689282687032) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 891820483057057852) (lf 1204359)) (node (lf 121506572181645) (lf 138549404860456) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758963909) (lf 8043591149838238384156) (lf 13758963909) (lf 13758963909)) (node (lf 7047274567) (lf 1098953083654438920) (lf 7047274567) (lf 7047274567))) (node (node (lf 900799099506311300) (lf 3547567) (lf 127556637229126) (lf 900799099506311300)) (node (lf 2751782921) (lf 1116994973108994106) (lf 2751782921) (lf 2751782921)) (node (lf 129207314784459) (lf 981896874993221672) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 945832893468000268) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 3539313) (lf 9731956877) (lf 9731956877)) (node (lf 133603213615283) (lf 927820693310341136) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443400389) (lf 9298276004821570879540) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 801731997163995174) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 819744752580083736) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 7600869289869380583448) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369947) (lf 630578721870413832) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 1098971775352111146) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 111056580591676) (lf 4630683653)) (node (lf 1319067) (lf 1116999921649516590) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 8043699236229295472668) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 747674507984289804) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624369291) (lf 3391821) (lf 120960372670546) (lf 13624369291)) (node (lf 129205167055019) (lf 1080976073842098252) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710733) (lf 1135043453861691432) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723048) (lf 765693306419363860) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 9150395787665754980368) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587159) (lf 9150548933142830039098) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440295513) (lf 1044926379994873894) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84628054252200188107210760) (lf 1134996726496591896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1116994424628740248) (lf 9150422813661565763608) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 139103053652125) (lf 8117315064743311228936) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007735) (lf 882803389405626418) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 1044956066809086012) (lf 11208302727)) (node (lf 10805813393) (lf 1080962877555081268) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 819754091852234792) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 828739303156154380) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 702640716170477700) (lf 3178841) (lf 8560280157574954451026) (lf 702640716170477700)) (node (lf 892941) (lf 1117024662070427760) (lf 892941) (lf 892941)) (node (lf 112713499443340) (lf 9297978767246163886132) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880275) (lf 891794094777925652) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 878285499884830736) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476296319124) (lf 6641530511643681980440) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973401673) (lf 9298239987019668127816) (lf 5973401673) (lf 5973401673)) (node (lf 136905641238713) (lf 91266713583654) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 8043708241229526974488) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 828737102253850632) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 9003001997752602951730) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40134926016521) (lf 3424565) (lf 127556503011396) (lf 40134926016521)) (node (lf 30239321546759) (lf 1080971125167358006) (lf 30239321546759) (lf 30239321546759)) (node (lf 127556839325892) (lf 1116992771199516712) (lf 127556839325892) (lf 127556839325892)) (node (lf 1126030764498567338) (lf 7748515293456293724172) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11745239183) (lf 3195235) (lf 11745239183) (lf 11745239183)) (node (lf 1433745) (lf 9150269686876188377104) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 8855355988668131672116) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566708) (lf 120956211920916) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 6641530511650192507012) (lf 927848735286345744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 927825091356852248) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388745191309338) (lf 9298239996915272777818) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599003) (lf 990885382684377130) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 107214866432040) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 900805692213231644) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 7748515291257270468616) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 115461069619256) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3326229) (lf 107758045659196) (lf 1335435)) (node (lf 990879889489084556) (lf 819750800632234030) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15369609413) (lf 7527091322972686172188) (lf 15369609413) (lf 15369609413)) (node (lf 16577798375) (lf 9003056017858387312648) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3293509) (lf 1098987168514900038) (lf 1138699)) (node (lf 3825541129) (lf 918844288233209928) (lf 3825541129) (lf 3825541129)) (node (lf 129207314768011) (lf 1080977167783411752) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943791) (lf 76973062422540) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 3342709) (lf 10805715085) (lf 10805715085)) (node (lf 8929043885775664726162) (lf 1116971880478474256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832672917) (lf 9150485880549023481910) (lf 14832672917) (lf 14832672917)) (node (lf 113038991888536552793096246) (lf 801732000385220646) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 31337759301641) (lf 900809545872900120) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511308765289750364200) (lf 9150395792063801491480) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369933) (lf 7231790284410349322248) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245789) (lf 828760193877082162) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 14093533244) (lf 13221568645)) (node (lf 1269903) (lf 878301994975412276) (lf 1269903) (lf 1269903)) (node (lf 118210990497927) (lf 9150548916650155622428) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 747674511205515276) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42332338626571) (lf 3457359) (lf 884824) (lf 42332338626571)) (node (lf 1053944579064422562) (lf 981897981551394894) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 9150395804158429397038) (lf 59929625468941) (lf 59929625468941)) (node (lf 140753663541480) (lf 7231925398996240449556) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161436819) (lf 3506557) (lf 14161436819) (lf 14161436819)) (node (lf 4094074901) (lf 9297996761853464100880) (lf 4094074901) (lf 4094074901)) (node (lf 12617969311018801217558) (lf 9150503904843137646664) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 66527500640313) (lf 882796792335859750) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101715094462601) (lf 783715955829489692) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 7896107267041817853976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 6789167505832317108232) (lf 1827023) (lf 1827023)) (node (lf 14093889000144529899582) (lf 9002920932959310135346) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 134148204101692) (lf 11208417415)) (node (lf 1319057) (lf 1135006073083625524) (lf 1319057) (lf 1319057)) (node (lf 57730333745221) (lf 927840484519739432) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117020816129425608) (lf 891789696731414540) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918820095354028164) (lf 3391835) (lf 1099005860212703320) (lf 918820095354028164)) (node (lf 11142112669538808283150) (lf 5756068777307456864272) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1695823) (lf 8855274923874838855732) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 1044916484390223892) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 107212047712272) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 7600761203478323494936) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106505241) (lf 8855401037858544992332) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153058410315284664) (lf 9003056034351061729318) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957988797898440714) (lf 1116982328255512604) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 8043744270026546003992) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 8560117987306438590472) (lf 1925351) (lf 1925351)) (node (lf 1056881) (lf 12348522552) (lf 1056881) (lf 1056881)))) (node (node (node (lf 79791760605864921497911300) (lf 3506487) (lf 945863681135755332) (lf 79791760605864921497911300)) (node (lf 10847144907794660253702) (lf 1135014320695902262) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127556839325832) (lf 1080966172666970152) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930637) (lf 7453376395475658784780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222791) (lf 3342691) (lf 11745222791) (lf 11745222791)) (node (lf 16107552912) (lf 6641530507245635469328) (lf 16107552912) (lf 16107552912)) (node (lf 12470512451469747699730) (lf 8855364995867386429492) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664576181) (lf 990873288056700948) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838675991) (lf 1080971122617221136) (lf 5838675991) (lf 5838675991)) (node (lf 1107986675685277862) (lf 1116976278524985368) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139083) (lf 1826876) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 107763548586026) (lf 16846250203) (lf 16846250203))) (node (node (lf 85835946946058649289785356) (lf 112163272884264) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 981870486713860124) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 9002893888271801679880) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 12348915768) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3326217) (lf 1044936275599753272) (lf 9518817189505810874372)) (node (lf 85837127663781805736230924) (lf 119857706909736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 7527055294175667142684) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499207) (lf 3359035) (lf 990899677409542212) (lf 110510650499207)) (node (lf 127005875298439) (lf 927848738104918074) (lf 127005875298439) (lf 127005875298439)) (node (lf 50032947060747) (lf 963880277192015912) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211051) (lf 8117477196528920117260) (lf 7584211051) (lf 7584211051))) (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284424723) (lf 9150287701274697891856) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309248211) (lf 9150548929844295155764) (lf 16309248211) (lf 16309248211)) (node (lf 136905641205941) (lf 990873289130475540) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268893319) (lf 878287699444989976) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813353) (lf 7600842268271616311320) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 6272523563778688778248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 909820590465564714) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1089541) (lf 3490073) (lf 909835981346619452) (lf 1089541)) (node (lf 270351) (lf 918841538044854318) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 7896107269240841109532) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 7453151215494289850380) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3293511) (lf 13556875338) (lf 9597722763)) (node (lf 1400875) (lf 1117002671837872200) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 1117010363385823272) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 6567788569145960087572) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579221) (lf 6862999522521609830416) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184259220) (lf 8855401025763917086774) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880279) (lf 8117396146029278461990) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 963859940656201752) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 7896026202248525037592) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 6272640657369000624136) (lf 14832853149) (lf 14832853149)) (node (lf 140754468946140) (lf 909824986230259762) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1105927) (lf 3195173) (lf 16375513148) (lf 1105927)) (node (lf 2214830105) (lf 918841538447507508) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 9298239962830412316700) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205353373736) (lf 765688908372852748) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 86321394720907) (lf 3293523) (lf 15570141288) (lf 86321394720907)) (node (lf 352269) (lf 1080981571400237142) (lf 352269) (lf 352269)) (node (lf 12249124504285601103884) (lf 9150512897748741242926) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8255332435) (lf 8560090972305744085012) (lf 8255332435) (lf 8255332435))) (node (node (lf 29139004497941) (lf 3441023) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740181) (lf 7896125277042280857616) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 8855401035659521736776) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 120957419880486) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6789122479188201341064) (lf 878301993364799516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 7600977376260437671960) (lf 138001260044443) (lf 138001260044443)) (node (lf 193522637176864) (lf 765686710691774472) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056439) (lf 9002956961756329164850) (lf 2056439) (lf 2056439)))) (node (node (node (lf 22541129293831) (lf 3522863) (lf 111063828348996) (lf 22541129293831)) (node (lf 335877) (lf 900827140072210486) (lf 335877) (lf 335877)) (node (lf 12101460469257547055112) (lf 1135006070465789992) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8255266891) (lf 990868890009960460) (lf 8255266891) (lf 8255266891))) (node (node (lf 3154255887) (lf 3408225) (lf 3154255887) (lf 3154255887)) (node (lf 11745452175) (lf 6862873421732043227152) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717255) (lf 8043681235024925491252) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867109) (lf 8117450179329202356244) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 99516071190661) (lf 819744752043212816) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 9297861658262689251352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426767385) (lf 9150666036628746534988) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389615707) (lf 101166478721066) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 107214061027368) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 9298140881439586730008) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 74772696760328) (lf 1925315) (lf 1925315)) (node (lf 2105593) (lf 107764488110136) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1335429) (lf 3457297) (lf 990893080339775544) (lf 1335429)) (node (lf 88521223348365) (lf 136350381572136) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 7527082315773431414812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 990866690986934280) (lf 1892455) (lf 1892455))) (node (node (lf 110511187435657) (lf 3506491) (lf 909835983628353606) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 981891933633462330) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 1135017065582231592) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960495) (lf 127552744914956) (lf 7449960495) (lf 7449960495))) (node (node (lf 1224996691971784716) (lf 3457393) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 102816619602099) (lf 837748699420753936) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832787653) (lf 9298140896832749518900) (lf 14832787653) (lf 14832787653)) (node (lf 16980549813) (lf 765703202024013862) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 878297595049787416) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 6862999526919656341528) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 630578720528236552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 945849386142416938) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 106501) (lf 3391773) (lf 1098987168514752572) (lf 106501)) (node (lf 188431) (lf 981891932828155950) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 9298059818845317169180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 6272640659568023879692) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3244363) (lf 1098989367538155594) (lf 11476787339)) (node (lf 3959775243) (lf 927853686511222860) (lf 3959775243) (lf 3959775243)) (node (lf 42336231399437) (lf 1135026961187029032) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 6789167512429386874900) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 7852171315) (lf 7896017190651223769104) (lf 7852171315) (lf 7852171315)) (node (lf 1761367) (lf 9150485882748046737466) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 11140562982) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054144109948558278664) (lf 1080971123154092056) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16711622837) (lf 7527109335172172431384) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 7453232278088559411208) (lf 16980353229) (lf 16980353229)) (node (lf 1056887) (lf 1044932977064640562) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 127550328864828) (lf 4765048839)) (node (lf 270361) (lf 963877534721294388) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 927837185984806952) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 801717703512834060) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112709673787525) (lf 3424599) (lf 1044950569250914386) (lf 112709673787525)) (node (lf 7315218445) (lf 1080983770423492698) (lf 7315218445) (lf 7315218445)) (node (lf 121509793800333) (lf 7896026217641687826484) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 8117396136133673811988) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836929063844724740) (lf 95668450910254) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101167217918100) (lf 9298275985030361579536) (lf 101167217918100) (lf 101167217918100)) (node (lf 1108007568553951382) (lf 9150566955237920948296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 945847187119161382) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828750302635278472) (lf 918820090991370268) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 137451504222362) (lf 9150503878454858579992) (lf 137451504222362) (lf 137451504222362)) (node (lf 942187) (lf 801715506368626696) (lf 942187) (lf 942187)) (node (lf 1153058960071049438) (lf 1098976173398622258) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 22541666164741) (lf 3309875) (lf 909834884116725828) (lf 22541666164741)) (node (lf 1315106070263562244) (lf 981884785264377910) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 110514274869385) (lf 963870381587218472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 7305793435686459179020) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3514795) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 7895891089861657165840) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998050958) (lf 7600977391653600460852) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681396) (lf 8117477200926966628372) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312389) (lf 900809545336029200) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 837753097467265048) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278171) (lf 9150566962934502342742) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 882798990016872490) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 100066497314856) (lf 14698373275) (lf 14698373275)) (node (lf 2105529) (lf 783712100156768284) (lf 2105529) (lf 2105529)) (node (lf 1597603) (lf 1098953083654209544) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 108863999754296) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 909834881834975292) (lf 1335431)) (node (lf 720662262378037388) (lf 138551552344104) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342661) (lf 8855247889082935050268) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 8560280116893024223240) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 3178821) (lf 13288439878) (lf 900803497552822404)) (node (lf 7046766631) (lf 1116999922454822970) (lf 7046766631) (lf 7046766631)) (node (lf 120410282221707) (lf 1080976068271767592) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 945832894810177548) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956873) (lf 3178869) (lf 9731956873) (lf 9731956873)) (node (lf 133602810945683) (lf 963849490866176016) (lf 133602810945683) (lf 133602810945683)) (node (lf 14161584277) (lf 7527172402059630149686) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 7231925408891845099558) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026202252887867526) (lf 878301993096364056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279119897) (lf 7896017195049270280216) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869853) (lf 6124985639985762959368) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 990885383758381098) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 565253) (lf 3522845) (lf 990902974870536252) (lf 565253)) (node (lf 1319063) (lf 1135002774548742190) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 8855355975473992138780) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738633) (lf 91268860657676) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624500363) (lf 3359055) (lf 14093746258) (lf 13624500363)) (node (lf 129204361715851) (lf 1117004870861127756) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468997) (lf 6715425586424339398702) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200706664) (lf 765693307761541140) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 3825639445) (lf 9297969740255699828752) (lf 3825639445) (lf 3825639445)) (node (lf 65426915254343) (lf 9298276008120105762874) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 91266713354278) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107194376) (lf 1135014318682636312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 9297996766251510611992) (lf 1531963) (lf 1531963)) (node (lf 1135028616763637916) (lf 8560036922513145774088) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007727) (lf 882803390747803698) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3375401) (lf 120953527566396) (lf 13355786375)) (node (lf 1319069) (lf 1080971125033140276) (lf 1319069) (lf 1319069)) (node (lf 57730333745223) (lf 837768490630152232) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150666052579048063176) (lf 8560117989505461846028) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7526974222789667537028) (lf 3211609) (lf 1044956066809086040) (lf 7526974222789667537028)) (node (lf 7315365901) (lf 1135039058432458864) (lf 7315365901) (lf 7315365901)) (node (lf 120960038027404) (lf 7379535397975390371892) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880243) (lf 9932603412) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 734172510832263184) (lf 99516071190675) (lf 99516071190675)) (node (lf 134152566751380) (lf 6715317487938654404632) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901719) (lf 9298276015816687157320) (lf 8120901719) (lf 8120901719)) (node (lf 141303956185273) (lf 1098969576328855590) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 8855364980474223640600) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (node (lf 1056893) (lf 1044932977333436466) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 13154222148) (lf 40134926082057)) (node (lf 56628540153895) (lf 1116992774085738550) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514207752328) (lf 1135007169977434152) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584194667) (lf 882782498684698636) (lf 7584194667) (lf 7584194667))) (node (node (lf 13892722831) (lf 3228003) (lf 13892722831) (lf 13892722831)) (node (lf 1974447) (lf 9297843639466133225488) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 9150503893848021368884) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114419) (lf 127553281785876) (lf 16712114419) (lf 16712114419))) (node (node (lf 1237015) (lf 963877532305375248) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 963853888912687128) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 9298276025712291807322) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 1044928579018129450) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 109962102112296) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 918820090991149084) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 882780299661443080) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 12348751928) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597579) (lf 3375385) (lf 990899676335603772) (lf 1597579)) (node (lf 990878240020267148) (lf 837765199141748782) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931077) (lf 7379535384781250838556) (lf 13758931077) (lf 13758931077)) (node (lf 15638257863) (lf 1098953083654602760) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3342661) (lf 990900776921169990) (lf 1006739467)) (node (lf 7046897705) (lf 963880282359513160) (lf 7046897705) (lf 7046897705)) (node (lf 8634058124478226456770) (lf 1117005965339246632) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 8560280119092047478796) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 8929061900174174208146) (lf 1134986279256391696) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443482261) (lf 9298059833138968330294) (lf 16443482261) (lf 16443482261)) (node (lf 16712130803) (lf 828753594928267302) (lf 16712130803) (lf 16712130803))) (node (node (lf 48929945346057) (lf 900827138058944536) (lf 48929945346057) (lf 48929945346057)) (node (lf 11511308765289616048152) (lf 9297969744653746339864) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6241755165) (lf 81372987424776) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719069) (lf 8117396152626348228658) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 720956) (lf 10000375941)) (node (lf 1826971) (lf 837768497676632116) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 8855419025868775440412) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129453998121) (lf 6789167508031340363788) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1946296333) (lf 3490127) (lf 16375513176) (lf 1946296333)) (node (lf 1053937981793255562) (lf 1080977173353726030) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285601153092) (lf 9297969756748374245422) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7852679251) (lf 7305712375291212873748) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852236853) (lf 7527172381168909221904) (lf 7852236853) (lf 7852236853)) (node (lf 12618104419557713788950) (lf 9298077857433082495048) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445950943320) (lf 882796793678037030) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88520954912905) (lf 878297595318222876) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 8043681219631762702360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241853473) (lf 765686707470549000) (lf 6241853473) (lf 6241853473)) (node (lf 2105595) (lf 11946098738) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 7453376426261984362564) (lf 13355901063)) (node (lf 1368227) (lf 1135006070465912884) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 963869282075574312) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621465800) (lf 909804095509331980) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 918820095555379332) (lf 3473755) (lf 134148204101720) (lf 918820095555379332)) (node (lf 11142328850567594852390) (lf 684626310882066448) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1504262753983479878) (lf 9150422829054728552500) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 9224480056519836713138) (lf 81371108704276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 783715955024183312) (lf 12147925139) (lf 12147925139)) (node (lf 65424633258023) (lf 7895909108658213191704) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882073) (lf 9150548943038434689100) (lf 66526426882073) (lf 66526426882073)) (node (lf 1121531563521933496) (lf 801734196187250730) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 10537361555) (lf 10537361555)) (node (lf 4094074909) (lf 8855401009271242670104) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 828737105475076104) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 101160975827000) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79791760605869319544422404) (lf 3522871) (lf 990899676335767620) (lf 79791760605869319544422404)) (node (lf 10847144912192706764806) (lf 900822190994817082) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127556839309448) (lf 1116994970222805032) (lf 127556839309448) (lf 127556839309448)) (node (lf 8389533805) (lf 891789699281633292) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 6715317483540607893520) (lf 1466419) (lf 1466419)) (node (lf 12470512453668770955282) (lf 9150512901047276126260) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662517) (lf 1044916484390453268) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691175955) (lf 1116999919636250640) (lf 3691175955) (lf 3691175955)) (node (lf 1107986675685277846) (lf 1134990677302902808) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733373595) (lf 1826924) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 882798991359115306) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 113260637044776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 1080949679992406044) (lf 1614019) (lf 1614019)) (node (lf 893029) (lf 108860778528776) (lf 893029) (lf 893029)) (node (lf 3178761) (lf 134152767569976) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p41146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f2927c16503910a36315828c907720ec119524d806a1042925d1d1082149263038659248f177c389486990d224c448b86f091a723bc4694879925221e2922c5b119ed490e0f18216913b1bc4208889d12354906092920ca47f0b9c05782be90af469442b511f8186447a91ec81b123548ee02c9237221548e6030862b08991dc613187770ee20c8291bc0fd01f20092208c3f7082148d62f08019221548ce392923183120dfa917c7750b5a1e92916c18b241148ae0ea8200a45307b40788244a44f092c4788201106f225441b522584020b5c0ff522384b2071a910c7770795487e05f919103fd487615a83caa437188432e52198d2a1a4c2f8521783120dea90ac8e9124f24a449352138c421962908c055176b00ec0484b6596ca0f645da520f8f821f1c3d0520d87ee00d40a791d10821482e20283ff0a5148262dd872b08761542903ca13136601c44bf5205880619cc2f85203807e026a900c5e100320a3a8ffc011003202428fec015012147ee3e187a6a3f3015414751f78c5218943e751f584a6071a8f9c777079945de3f09176a3e31f8c1f951ef80fe240c402c8e3100947b612c81cea3d70e040c48191012d47a612f86210515240612d83f290bb240442e51e781ce0b8a8f2c2550b6a47828f1c777079d47860f1821ca3bf19cc05b82c0a1331f4c37487969d1317e43224e878d421a742f84e559caa420422d90629cab118422a90989c4339540d581a71c41395672a81a51c5539e67438e891cf212b47504e899d0e3a242558e7a9ed311842fc84109d1312c4743ce891d0e12dc7384eaf9b7a3abc0d38f68a3bb1f1c3df8760a3b71f543cb51d98316153a259c4b3095e421a8ebc2350476072244ec8e31139475611a823b039d206e471881aa3a71aec35c87cea3a3227c40ec8931039473e2ee85df0f0547362ea85d70f053a063158e80a3971f243e382830706090417951c98f920a1417951c78b2e2de28e2c7e30f4d470e2ca8b78a3831a341f580e705c146fe49b8939121546f6346867f0d6546ee3ee85c6a373037c3ef87cea36f1d3c3ab87cea36b24c4434508d81ee0482790c29d052a3c820e8c6030bfe42320e6c1cd046e07428d9c13d0a190d961f48364a363200444c51af805a103a146c25f00c20bb414651ada0e212dc85c51aba0e212ec74551a9815a12828d3c1e503c212828d2c94310b9468e2e381ff2343239c417c939105d467e12d919d8316073a8cdc5652281460638c9180a3331f7434584e50d6a465e48088b681bf1dcc3b885f081b7036c00580dea217097c1465067815a128a740c25f221539ce74090771ce6419a740ce81095e12b47484e81a14e12ec74051958c0e1c0432c51938c0e1d5432c5191845a043a8c7c7750b5a1e9a8c6c1d70ae939ce25a84ad1ce5462e34686b4a3131a3413982e289df16f408084eea30f02b425251858ef2141c2c55183a30641dc25c8e90a30712dc25e8e72a0e73a3486184bb20e523b647788eca3030fa4139868d05c608bc1b3517f807e44b4012517d8312096c1d381cea2f71dbc0ed83bca2f31dfc8bbc6930f9d45d62dc87810f9d45ce0218422a2e31c043d242218dba04f418e421f843e08d4110516f8bf609ba8b6c619009e10ca8b5c07d22d3211c400c93310011d8e3bb87ce8ebf1d8c3e0875ea2cf1f843d051659196250c40f440b87ee102a8b1c03902360362209c3f70825458612981caa2bf0354104820f048945761648f68a2b740241698fdea2b31cbc0ca837e915b22b44988896a2af06fc0dc8244a2ab1b6c3c0831ea2a7049c0a851518e5e06542a7514f849608cc2e28839128623928a6c3fd0d7e049c27f514b909220664838818a2931d2c3a887cea28f0104211514582fa1c5c0da87472287209c477892ca2830fa40bd871906ce44fe3a388771286248a89ec7750b15026e05580d48133026c0048098a26b100c89a513b8c420dbc02e828ea27344dc0e08174a26f44b412281bb02e944d633980b7094544ce3bf83caa26302ac17282bea25f05d400d912d023a0352896c12f025a0912462c8691262245a427c8c5109d13be35184ee8f5716f435184f28f531ea43df87aaa257017c012510184c60d2c880512983120e8c0e348558b7a13ba3fec7fd10a9449e42988a791c6229a892c2e505f924064a18908914324c445647ed8fda2282462c93111fd22c60c582448feb1fd446247f18fe22402436c7f510d9228e3f888a28ff31fe445851238fb21d0a890c931109d447e1278071223b171c88dc113223323ac407c911101d445e0c78193004944560c8818d0049444e0c38185004944463ba81e50b15443e0738110a21b1a0c06184c4a217018414751098b72123c2775107910e250c49a5105868e04c418e5103817e0422880c1310da60c7287fc2370476087287ecbcf0ab2357a87dc1e103ca129287ac40307fe43d481c90f98976405a87ac4b5095e408a878c1e303c243c2877c239047a0872700c45308c211747004fa39f4643d487750eda1da0ccc1928fa8a1ef393c1978e6ca1eb0ce41928fb29f470ccc7d150f383c60f32877cfa321dd43c609880250bd60c7a7d1c33f06563e8a877cf99065e3f92876cf9b06563f723e2c7c521d7016402e8244881b0fdc20650e9805600cc0178d82a1cf439c74e84b921b1439e25d84b71d31) (q (ReplayFast.packedGroup 6 0x105423f5259a4b2123c07f80fb0b1214240125319919e150298bc07302214c560b281cca627079495a5311a5061aca987c25100e6158c986c5c924a206d2985c0d302de0862984c7dd24c24722983c0bf25fd4c16426889ea60701cc2b18113260344642e452ff81ce0aa408791c125fb469440452fb8ede120c2ba52f9a22a0e0297bc0ef09c94bd62d0929ca5e71e042c7529d849602fc8e4929d25e323ac116880f021d4bbe2aa842725db1c6c0c18540a52f1a2c94b52eb8902135a974c00d06394b9e01f80d6a5cb07bc2c6483b905e20ea49fc799106f20dc49f52e385aa390a970c1db0ede0efa96fce4705aa3e4a935c20324d6043a96ec41508ed4b6e2d892a0a5b3105426a52d7847209040e452d583120e02969c621259d4b4624784d0a59f015488552cd8576477c06584d6a597123c2c452c98fae167434192c7a4c2171a8c8d19104054b16310910aa58705f40da52c183ca163295fc62b08954af611e8120a5771d9c2ba52b98542382295bc89312794ad6247858ca53b092c94e52b38d1633fa958c25302ca0862957cd0d082a4aac67f92ad891e13ba955c25101d21a2c3598913102222fc08884e500ca109423b52a38faa4a8c8e452818ed224dc34682a912124694443928105c14aa624792a783de1e042c646b7886a13c43e685508d631adc3d886b0a54b092c2e352a391ce23ac483890f0f321edc35952a1882a136a94fc2a905c14a768e4929ba342080a94cc7eb102a053a94bc0e909c54a560288090a527203c08852918c0e1972947c1d504054a3605680dca517080c8d085c6a5130bec68852878d16109c2725285809e1fac44b5283a4f21722940c22d077d49fe8de8094a4fb1a2c35a527b8b8e49e64768912a4ef22dc40452758d220b8a939c62123f149c6088926fa3461ad2936c203022649ae4078832a4d31fd444d52678ece15ca932c241039d498e2e292618f32497e48388e6a4bb472491dd119022148a647b88e4a43f079468651e78ff6239288ec251018644728dec05100a609123fbc7f7107d446e88d91c8a35f043c35991a3902624528cdc69709e1460e01c80d52303004c048489d8c0222728bbc253249d45c60658024a2bf1a5c35e5145886a15428a0c767231944c60748110a25f2e741da85591a0e43c60ca872f22a2140c1c1813d063d41ce2d085c49ed304f436e831e929700fc89749498492487a4a3c03f22bd251612591a292870e3c8c049418abe451249cc25f247524de3ea91bc92670e448a049318722466a494d18320e5248613190f0923f16e491444b3896a12ca488c02d1ed123be3b9917691c70fac8f348e187ee46ba44ac7df22e11236130913085c30fac17043fb87f61232219c3f908650d9e1f4836685c70fac17142dd87d60b72244c3fb09110d8e1f4836287770f9c1dd42df87d60b7a207c3f7081d13f61fe84fc885f0fe4217443187f210c241cc8951071224644a889090ff225443f4867912a219a42cc89510b120a644a882890272254409423391de08ca41ac8ef106922fe47788be912723bc470481191de2042413c8ef104d077644981dc800f224c003484d91262132403c893100d21c644988708fef238c3fb48c791c6231a487c911121d22f648888bc9157244445548639222218a43ac92910e9233e49488ce915324a44544907927224da46ec93911b922d649c88b4911324e4444485b9272216a47bc94311ed1fee4a187fa91b7250c46d48cb9286232a45bc943116d221e4a1888690ef250c43b471d920e1c7248cc9071231236648388d8910b241c44248af923e22ba46bc93311ad220e4998882908724c442147eb92621faa461c93111851ef64a587bc91fb25143de48fb92921ef247cc9470f7923de4a087bc8e3b248438e45d191f2174247ac8f70ba123ce47a85d0908723cc2e8484191fa174241fc8fb0ba108ce4208232907b20fc1194839908608ca415c83d04651fee41c823283bb20ac0ee40078ff6001a3fbc7f7000d1fce3f980068fdf1fbc00347eb8fd6001a1dec3e707790efe1f383be89170fec24544ff87fa13fa91fc261247d44f62dc913ca3f71f248fd51f984be47e28ecc5bb23b148161309204a3cb03448f2525b875a24028e4c251237503f607e91c8a34f100c8d351a9880646a28d9c6dd2365461e2019186a2ab098c8aa517b87ce45ea833c40320cd45b61fc916ca2e70ffc8b9514787fe451a8c2c5b9230944462d6911089e716f427942bb84c20aea15fc261057d0af613082bc88470ffc21145878b72161a253c403094d128620184a0893f100c24f510584c64412276c5bd09d913ae2de84ea89e316f4278428f84be0a3a145c25f05150a4612f829085830984160431984c60c6218ec26306391436202850c8513097c144444b8802112a2a9c5bb0aa515462dd85508a9f16ec2a7432184c60c8218dc26306350c7e131831e85870984161444d88021132224c401089111162008444888f100422344a38806128a252c4030949152e2dd854a8a9b16ec2a652598d2e44222c7c5b90b1d162e2dc858a8b1316e42c4458d8b72163287dc40321f548e62009238a4670eac91951df84c2477a900c5ef240145462dd91508443098c110513b84be44ea92bc03b23fa05d292ac6070e25494e0d8925191d2208e4948822a207092405f9103045a) (ReplayFast.packedGroup 6 0x33dc3408c6523e24e4c3ee86b31226242447691a519a6337c2c98d0d0b7207941224cdf8b8e410411382c505c1334e2d98b3498cb01ac17d8d11166a2e740688cf70d02046c17a8cbd0d1a319468a89371c12411448482c5052a469416f4b9d80d60bec68882f5197a1a341f58c65166a095466991f10fba337c67b921f0d021acc48988ed0b8e089c1279373265e2e7266fccbd00d62cd412a85b523ca087466f81e12661334e68a806b166a095417d8d1105ea32f449b891311da19fc3ea83eb18ca4cd42e38227049e4dcc5ce8cd3074e059467fc1890395306629087a8966b2cd467b8c1900d60bec688806b04964db259acb35183233fc1ec8cdf225f1f8c3bb85af0f4d341e15f82bb0ce64b9267fcc1900d62cd412587e305f60bd46888c65197a1f74675811b1bc60a848c5891311da4e0a675ce6105aa411259acd151832092c60c932900d623ac48782f5197a24dc9444847919e23a2035c06b225e02e49928d07166a095c3f1935f05ee3444632884726a22cd4992912f01724d7c17b8d1118ca1f741288a5b14b2034c06592b3047a077c012939105a64d9c6758415255633fc3519395887213c29c8d3252566078c89780cb1a0e01ac9c89044a567296452d932504ae341c8f8935f225e034c065939305ee34443ee806b01722cd4128821b272a0b4c9598d7f04894e5652c8a5b264a095c68391f126be44bc06980cb27260bdc68887dd01722cd41288d7d128e0b9c95982c91ee14e4e889911507694e4616491c51ee21dcc16048478fba41041698846a6bf341c3f1932504ae01ac89780b9166a32f49af939126a333dc2c98d0d0b724d429c8d12f197a01ac6839325019647143b98777057e337c1548f7126b70b4c7c5406ba25e02e459a93251a0e09442c885b526be33dc65e82f71a22319488d868126ce01aa92cc7e10f4d44be992825724b2478410e8cdf03c244bc68882f7197a4cc699882a90576390a897d32504ae496410e81e123c2337c59a82510fba44bc65e933125fd44be92c8d07264a095c8f892af225e2cd2998ccdf197a0aec15482d11ee14abe74682d12081496659a93251a0e16442da8cf701864d7c65e82f71a221a04748510d9c0e0a5c6d84d07a21a02e499282571a2a2cd452d8a5904a21f5c6838d1105ee32f4073935f021e16442ce85951012203c67b8d0d116e23ac06980cb0b72079492c821b19fe057434884e526b600942128ceb237a4b72683cd150fae2cd4128910d01724c9433f8d07197a31949b38ceb108e16742ca92af19ed211e12885c722364e4c475406b80d6211a922c2c52089443668a932504ae2cd412887d7266a171c47288e711d64694483880f221a34443f482f707e632f463280e726be04440388b9d074e334c13988e305ba1edc16782cb0f3144363eb8b3504a24c9412b93350b8e23ac48788e7116a19fc68386b3197a1edc345930919fe0f6c2778cdf090247848869244a64b4e4468a933101b64c943e485af23894cc659a8c19049202fc9ca8d1105ee32f4073810f101246947309399264b4e4468a93951a221f8459a8c19017e4c9499853998d0a0b849cbc2cd1d214e5663293911a2a1f8c59a8c19264a02fc124929d2392446c47582d327270a8448786b0a7232cd460c80bf04924e3468882f7197a039c9c7c10f101e23ac994538d87ca19fc822538ba2324cb29c4c8dd11cd4d2e129934aa70f09349c2c07102214e0e99285c6a70303a4087537f8b5e136a9bed30508214dee34580e9235d4de624084eea6ef232c47285c8a6eb0954045802503be055410b53738d1a46249b8c85d0d654dbe0ef81e10049487e2c88593243d4db63ee859f0b8e23ac48782f5197a1a3434086b2a6d7139422b86b4a6d3079410e53678c7e01d435891a302250dd6122837505e520f6407883ca6cb237445c536392121aca9b0c63f00ea49c29afc25101ce043c404880f234a23ac2e387b10fae0b8468a82a70552337c9aec1e323c54d6e07482510b8e17242c88563173a094c0b2821f043602e40f1810f19be202415491a526854d66129816523ae085a9abc1df02ba086a897c38518ca16441288a5b14b2087c8f0821d0282077c0f0816502de2e741da802500e20a0489793558b9249440db48ad915a1042683c7dd04a24cfc2e491c90cfe341c05c9332a67f1a3407388e511d64694407890f23824cfc08753538f821f1c3d3535183ca4444917d22f0a32086a959c0e102024acc8d7534f8eee1e9a9a6c7270f9d4d2e0b28216a693120c9a3c69109c54d163bd83cd0daf1b5c3e753438d220b82423c6810fba472488d88e711d622d448784c70d661ac415086050d1209bc4238e88a683095c8f0533f859e1aca99ec645108f1fc4423533b91da17223fcc7f9107d4ce63bf83ce9a0f164487f93350b2a08d41298d0d173a156468393378a02162c3e3854ea66b16442ca921fa43e0872999c0e70d1a46ba998c24905ee32f463280e7021e202440791a511d64ca42e38d150f620b8447182a7055209cc66f8cd30eee478c1e58235047e47c41b687cea65f0e9c669532d81ce043a995c7cd05e54ca62d087d70b8d4c9e475890f101e23948d280e70d1a462c471829b02214c962c885970f4e1dd4686532383aa1da41df48b18b7622c2990c41509a14c7e45588eaa63b05840aa8024a637))) (q (ReplayFast.packedGroup 6 0x1f943b047638fc21d8a95ec23525792d2e2b28b4aa97f013c13e54bd85ca442aa5dc2c71b8d52e630f8448a96f1794160486f918e21baa5ac7e50eb252ce3e686bca9631dd42c354af857e52b62ee910aa95719cc25254a983ca163aa53c2e5057d52961b4828ea9471ddc3d153b78c2e4edaa50c3690639527e38687a2a93b02d405b83cea7e31cbc9f8549b888a113402b847ea93349a4209484587ba1bca13bd1b5108909d613a82770fed525e09586cb09fd52560d3807ea8d71334a354841861a21c44205493801a006c06c549180260362a37c03928dd523e006801b01ad5236006801b01b9522e2a0842509e1522630a8642a90f09bc982840ea90b17941615483805a10448d8807ca9030664906483f914e20faa3fc897082151f60be93e928f7450c0d854798066069414e9426a8ef1794389537d806e4cf69be826ea1fb19cc05b82c28fe31fc4322413ba1fa04ec5e444898cd2122287ec52f0aae43f299dd33b10f922963fa88a4a2df17ec99e916e96972d2c2ac8af4914703bc11947ef91461fba8a5c125065a452aa3ac62b00c20a42a39c033066e06948a554718caa1d62a37c09328db004c06b546b8aee461aa34c0570895519e05286690915519609e86dd0641518e2399461807a108aa2fc68d05be219c3de545d8da60c6aa2dc45f0821516605582baa8af00cc8a5c14f229645baa2ac45b0c2a012c21954538066053c8a5826ea8a314843ae544f806e4ffaa26c61f0895512e365812b09f95126378944792322122a22c6c10de1510e88c9410a8830154144540b8abe502aa1fc3e70ed223daa1ecc0d19da0f7466b46d78db61b5aa1dc7690f3150e676683431ffd50de3059146a86b1bec3858e868ab71c5c2ad873ea68f03bc9a354338fea1742a18c18b039150be47688930b8e088c2ba542d8162029c26a53a584a203a49d285c8a857034412a821ca85303a446888cb117a239427287b12821509e03f9169a2d209baa12d1b1081944ae12281372255508e3178478a84307bc3c0858aa83f1f7c380875ca7071f5c9c1541d849e01cc9aa541b81e203cc012541981160214012541783aa1da41de54158e5a0e0aa09c7d70b2a171a852c593090642929c0c2512701504612885c8a81f1c6c0c18366a6470f941549322a81b1684101540b82fa1c5c29f540990f2222aa03c2ff280b1b841ab540387b6165482b540196fe19fc5bd53ff8c0a10429fed25f0f3524fe1ee893ea7f74454012831106fd20ce4878832a2ff02ac130917ea7f3377c0d38ed0a537092c0eb859725361712951c24b25454f9e1c893e6a7d70e440bd871906cd43969f590110e7643929f5c7370e7a404a499c63d126535269f58d489c5707e40fd8e2aa7ef18ec65a527d8c7a49f29fad3f527ee155c6a785951aad4fde61385a11a954fd62b085551ade16546b953eb8ac64faa9f9c67f0f354fc60ca8552a61b093c98653ef8b2a2d9a963c767258d4fb612781b49a934fb46a4856517794fb62ab855917854fae2b0855517c14fa638b8742a7cf05ec9ee50b183be085a836ce79096641b425d90b08277159487e4137827604dc12250ada15a3a742579082a7cb18fc2344c438b3a167c2c98c42a7c714042a553e1a7c216742d08b5aa7c32f442cf8b66a7bf05c410b50e7a1ce41fa9eec7db049e159498653db875a071a9ecc1e304894e5607f869727294f5e0f183cea7ab079424a858ca7a716c4069841f09b5493e1299171249d4e862d8930b274200929e8c7dd0cfe1d9c2ca8798a79b0aa49e64b9d857e1a6c5ce53cf8d460404278535f83064d7a9cdc32327363e8a9e6c3011ebd4f2e3b781db110e0efa9e4c1e323e5341e99a81ef1a0e0f3a9e3c23d247e0f3a951c1d50ede165c1df92a304054d8e20a85af25a1198647b93628cbf197c2e98660a3230924408883523214f160748249271d4f0e88c810ea6f71f74128937aa783060c38d823310fa0d929dfc15902d2009241ec83d021d4ef612881111012203c3fd88eb033617229ddc03901a94ee6280854ea3cf15640be91e70b914eae9d581e906314ede024827ea76b01cc0da53ab84424eac18d53b384560efa994c24b26514ec63b38798a75f4a8c10053ad8b42167461c53ab8db6162a9d4c03b01254e9e0c6837aa74b138c9d1c8bd11d54e860ef815d04314e7e180917aa73b244c359539b82620c629ccc88722f54e4e0ca8550a723062c2a853838b8a497c3cb4cc781d2039c66352c78fae4b1a9b9c31906023eb29a8d3510a021f1c2c5536d880a100c2c4536b83c6086a8b8c5b10476061c0c292b1261645c29afc71b06c94d4628085890a9e125c88b5335892e07b42c653318d16202440888b712264daa997c01502e94a2694481b4a6331f54124867f017e46ba45dd31911754c9641c88c0a5cb07a412252b5a4ee0442959c58d047a2152955c83704054a8e41a888e927f07543b4893f04054a26411882aa43f19fc95151e5807e0352479c23d0b191fc63f888f28ff3139427186150ff2122a68ac50122a134463f888989a1b087c877821d024200ec043936e99ef00ec8de802499bf070c01d8cd3a37a024265ed25f0b8931966f482951e652e763398854966b1dd495a4a5b882a134a52cce8108f901ae0358b3504aa296c52c82fb05ea344465e868d173a034406380cd022a) (q (ReplayFast.packedGroup 6 0xd9a8b4c22f09c939569f585652675380672a8e00840b051c1024079a2d201e230ac61522dd580601b8412abff44b40cb55fd8e320e443a355fb8fba397c2e455f9883222ae388860c88d722ac23547878f0e23daafbc12709f9450e2b287db036a450c3a155f5832a0e02af9c03704dd57c6493873eabdf005404955ed9c12431c22d9096abd7158ca0854bf8c3252fa89fd13f281d57a61808fa8abcf21dc1b355e59dfe0cb47e555e38b624ac2103c1d725564ec2102c2050446081aa4fc7c90f86527aaf0c51122a106de90a8740836706dc11281b2a7e708ac100525f8b424ca492f93f2aacb572403086a32ac934467448d110815577e5f485591ae1577602e828eabb7197caecc3b30131575e7b48382abab014c2a955d396e2051c5fa55d196f632c42af8ca4ab9f1f6cad255cd8a0a009269fc67f0d0234faae5c5a90f4135766b385571ab95726030910aab8f46c404155c58cfe1a0464d53ef8dd24fbc2e44e019c2238046fb55c38ac615946a955bf849e159438c817b0fb656faae0c5a30a02148aadfc5c911d2208c43c89272ae606c41988742ab7b1594a9355bb8fa61ba43a155b98016004c04b55b78fb6093c2b285c8a9af0024a6b48a790a6229c8b655b58abe4b0aac8c00b2b214c7e98f85c88d5b1f6435654d1a9a2245a455c8ab125556ce92985c8ab6304c418e55afa25a05d2ad6c5af0b66036aad5c73921bd48a63b79228ab5304dc28655a782d60d62ad2c5612b4753a42e455a18e321d1aacfc347042d567623880572971566e8d888e0ab3348542e452e9a5d20f32356c7190d5a1d1cacbc9271219397e475890f0d590bbe17786a49cb7397c2568e5aab2b12bc735559381560362ac8c0130125563e09a831cab1b0f3c9eb81eb01b9562e3ff807cab13325c3418cb2ab0f05f4986558580ae1122ac1d1df09a956063608125061955fe00982beaafb02cc15f547d8abe51f29aac24f26a9479e12791e6a607093498154e1806a538299ec5f926794b1e2ca92c6a29700cc8a5541d8ac650729f9c7d527e55036125940c9a0f1e046835171846e45c2940c3db2501556e09c955a9353092c4d4555784a2555aaa0c5972a81546e2fd951aaa6f046c9dd53778aae4ddaa0bc5f92a6d228e1f588a2a7b7096c9ed534981de4d2297dc1db25f54c2e2d8930aa5eb0f9497a518987d64622498c7db12614ede14d93b6a7ab0f74a0b53138b564f5259ac5a9166948762d5931292231dfc90e43f787ee244292dc0f7233544463f1925a8b7316e488855058bf25412946c04109964a32219c615086555ee2bb84a4aaf305ac0484d0d84aa34329c9c72f272555de30d861d0f9d52f631094bca8c71824a3155758c12451aab7c5a72add55ce38c8364aae3171c9d184e4aadf1404ab5556d8fba19f49fe93288adb42ac86b856d219d55ae0f2858aaad308ec11b8218aacf19ac25355658c461122ab0c05b0489138607484e0aabf095407982449be337c4aaf956108b641d2aafd55f1be537c6ab2955f1be15596ab09060aac70e94145556188c2115484a555f9c0e114c6ff555d868e086aaadc23f2a731b5c18f45bd8b7a03dc12249a98b2e17124d3c9a7135217c281bc5572a71407e2ac8ac8a02f405c25b84ad206d405e80f84b1202d0d161808344aab31a6c2f8555781ce4f0c8e455558cfe1f54359555381d21a2c2725551816a15fc252554f81560b02aa6c7df0eb14b9612c891f283216e4972554b8b264722aa4c25501a24232aa3c25707e55516384875eaa871a2ca64554183ae54eaa9fc24b040154f61289412aa77092c10155398fb64fa29bbc7db049e4ddca05553788a64932a9ac59517a154ce298944aaa630d2418e552f874e072aa96c6d10a1954ae3698712aa53232c491552580725492a93c7db2535549602a9514aa4702ac17282baaa43006c00680d4a8f3105406c5473854217ec19b9473000a51e2a8fc03902360252a8ec50d0a51546e150826ea88f511c13748019002205a0a7c033029d4cf601b845d2679546601c80968fff44843ff551781560afaa8ac11b0121509e0249426aa27155c2b28b96a23702b42534d7584a2446a623cd75188d54460b880daaa1f164c6bb550d9a223a22a85c01b02e935d62cb8d74aa1304c40ba550782560c32422c3d51089541623088e0aa07185c024829b04f954060e180908cd319a442144fb8fd613ec42154ff89aa16daa7ec597185953ee2cb8c38a64b4c9427154f981d20944980d301022153de21284788c8b0a5c32254f582620c7aa79d2790d65525e2b69496a9e31b4c098834b063d47f600691fca9df1cfc49388f8a9db0d341f9523d809e186421851538d7e48f48a94d6b8aca35aa3f9c7f50fe553ae12787db0b8a53a690a8746809b01343f554e782fa093c2ac87d724a61712a72c3991281538e607859719e553862578412a9bf179428654dd8a3e1e8aa6dc0b70ce6129aa6cc6d3063d535e00980d4a9ab02e426a54d389ca1ec42e354d181d603b43f554cf824a1b043018033029e48f691e86f296c32d842cb85a117cd4d0e0779342a99b1c3c3d054cb8496531c2e348d7a3a2052a44cc8d7113153263ee91c9298f49e435a51b3880a46caa62c34304dd111e02b84468f371f5c3cd54c38f0207bc1e752bf80c24afa9f7d2150e852d869f78b60a983) (ReplayFast.packedGroup 6 0x3cd2b98c2952e61527e6ed82951e491bf63e487c30f46527c37e9218ae970a8470157499c060a547a25747991a155c64356b18ac25ac2b47c7c90f865a3aba2d7431b630a746d857439e460a546ec57398d36461cb6a510dae7244326d8c2931b615d067f38dd908c23feab8ad7151a795cfe646856516e15cf62b0856316f924ce1398932ae77190431f8d669e230a8414a8f10ae730a8414a8f48ac5f58bc6e057379bc6410c2309018ae6b0b246c354bba9763652b99c04922d54b7e16492deae630124b97c5ff22d700ac8b5826eab8f444c0e748e191c200b4ae3572d858a41426dec2c91b793d961648f649e83012c0248f40ae5719b435257298fba531a988d05105aa3992446c7dd2621218e4468863268539ae73582c71ef14c463409310ae4f0aa49a15725ac0e18eca6357238c761ad2a9fc1d70b2e54fab90c5511a915c7e38c8362a4f3581443dd2790d610b7e1b3887b05bd5c763ee9310ae37069c76557198e061d72b3fd2212cfe47cab8bc23704820482b8ac56517715c4e20083ff08f55c4620083ff08ed5c3e09e8528906f20dc3cc570da77216da43ac875068956563a49594a7df1f6c9f7570b8b3a171aaccc7db0aae566481b489187ce1c641c583010f7a21fc448928baae608ac1de506f8b4a1e82836c1e5256139e6128928a896739e483684b3097a12e4837528b8182167c94557078ace5c1ab84c04f04fd5c1e03981b2ae0b05c410f570382e259c2839c7d30aca41cab80c3970aca4fcab7fc67d28752416807851f1da1207640e890490f7218c43d56fd8f5e3522b7dc03901ad5be619e8efaadef3fec39b8ffeadeb3fdcb79d0bf0e7242eab78c9070f25568e3ed87170aae568ab54c30f2d520f32b77c03901255bb63eb9570add70944ae7551d8b465472b2fc7cd2cbe5562851d071217a12b48514b4b83322d2ab74c1330a455b9e7b494f10a495b9621c8062a8db0024a3656e387ae307ab61ce032d863fdaa83c6c12a0d567e0f1959f07994c7e782832d1fa111a698f8468adc32a942b189b0adbf093c8a1550fa75a35a49d6950e9f870cac7e156dd9f520cbc82355dfabbe15942ab8bdeadb7188c22656d9895e3ba2b6bc6d306395b5607b84ecada703cc03156d18a0a153ab67ce032122116c85d56cd8b3e164c61f4d278e2e1c6469356cb99da165467356c9a10a0cbc7da56c79c0641c422a9090ad8b380c838846121755b0e0d28ef2ad834e4c6a44eed9fca3b2c1988f989dcb3bb477c84ad1dc934660be817b1a311ebeb2a87aead471b4cb5156bbad765afe2b0855715415af62aa8c3cad772b2c2aa8aa6ad7302a40538244ad6f010406a51698e2e109c8b48540ad6b19b415f56b386024d7ab58c555194d5abe0598244ad5b0ce486f56ab85fe45eab54c23b06fd5a9e20283ff0a45596618a9658ad4b002400980dcad471b7429455cd880a5732b50c1950dba0e0ab4fc5a30b0d5a763e985650b3a1712b4dd323220e50ea914d22913515a662ce859519e5426637487db21315a5e2cb81d7229d588e2d0962328195a5633682bcad2719fc3408cf8ad23167c4a2565b8b4e596ab47c70f0f455a3634e86a10f9a101436e8e8704be0e0aa4dd49b08e95a2e139940ead0f109cb4385c8ad13186c32d5687a7464bda272c0ef09c95a162ef85e50d495a0e0bd871928f55a061bf837d0322442aabec3cb2afa0f32b3fc1eb057d10b621687f6a7e71f5c0a385a127e559f6281854eaccf1f4cb33567b828207fab33c24b2ccd59e620a852cacef10d42a545078a0e123c2c35675807e05d2b39c0d12ce316c410f566f84be098c1be566d8cda545ab35d2150e8959a63e487c30f45599e1f19666a7e7091c2e288e911ce208c41793f30361599e2d086e9213342642e25665a87e1da41ee89350f2d598e0e9858eacc3186c32c53afa7aa0f740ea93aeacbf10d4b2855598d3e5562928d251035d5656b2a85f0a07340e4aca9022acbb004400f80dcacb7141cab556598f921f3428186ff0dbd595e2a7854b03261122b2ac4050802152a36ec263080a1b742f85653841a03723d7d1170aa11d2628191d88e8b1d243d78744aca3140c2a5564f8a064542b25c7d72c9559360818244ac9716742e0509991d2239c49389070e861ed484c5649818a4a6ab23c0af057d59160629540a6cb42ec838845321214bee97d9365269145968b293eca4a7093c0bd925289cb060c27256438ece075c3cb8837906e0802b20c5b109b553de03294f6ac771ba4b1d4205818a0812272c4270e361392b1fc7d7261958f67fd8fef08a63f9ab1dc7d30aca58e62ce824f0f3558de2da87a6ac6b16b4960547ba8f61d0ab19c7db0b9158c600d80150205494e92985c2ac5f3e242308f7c997b06541c1479b997a1e6ab16d1a12c1958ae0c1853ea7fb168499483e327f958a60e1847eac4f1f0c3e68758a44f489c2e3562587521d6ab11d1a10b8958863ed8cb0ac3f156465346ad8c761ab245dc05709d9139645d84e48b7b09542de560b82fa582cb0ed165036957ee12795faac371ba48235619828214aab0bc17b2619582e2b3817d2c15585618791f2ac2703142cf960cac2308ec1c1560f82f655cab06c24b251f0f649474e558fb63952b05c4272c131c5c2a04e55849e3952b03c7dd0b9158163ee85c0ac07579c40f533b90f2)))) (q (q (ReplayFast.packedGroup 6 0x984bdb55a5a2a23a02aadd3932b9257d2a23c72506fd4a2e188837a9123182430f846d0cb9222e9b7821690e706243e792d507060e8c1e2955a903b15843ed8641071e09ccad095a512460894af3479b8c06511cba745f58fae1e6a1ddc6bf09fd0d16265804101ad05fe5bd8bff028e318a0a5c38b06021da43e986e9251624d43ca814b11160b241dd414b8dd21da43e9830107164a2c49a87950f2e1c6449187410bea21cc1a295bb006621e41b1960f2ae60a5c30b817f11221aa42d0856102962074321584d8fd21af2945c877110e4a2a43ac8751115612eae4810130016126073883cb08f1c8c2a55845875e0fcac21c7050dee17c2c20c6a10f9d60fe30f8444b07b096c0e453358b524cd2c16c1ed3059604601c9810b077094c0e452aba5561e5ac1cc3a92a8d60de3bc85f109361632269c0b909a560d60f78781079960ce1d98900b063187ca3457d78f861f04beb582f8f8613aac16c1e900491276280965127c615343e3872b0476445c2f8849d0b1d5a7e24a969eb0571a5cb4458298a9a152c12087cd09e1609e27584ed0f9a09042a948f389d613b43e488f2a5e707bc97947798ef21df42f858258d2e2152c11c0f709e1608630e87270be1607e17295c8918f231c48d581d8fca1af2c0dc7e52fb5606601e846f2f49605e05680d8b02b08548f2581385b60bf2c08c0ad0049046605496b922ae0464b77580f814e02b442a413382660092c06c72323b10c2e365830ab01702148f64847ac0e211c2a050fdad2a43f442a58098e4a1f3aa72c24d00e25392a55c0b7295560060309800b00f193c32485f0a1d743ac1485805961601cc5b55803972201c459458018c561122bffc07700ea2b8abfec72b0aa15fee2ee85d50cb95fe636b831aafef3c1c77484ab1de11b5636c86d50f9d5fd6310828eafe7091c1248aea967f2ee459f807119055fc636786cd0f9d5fbe12483e5017e080a283c7790a0d5fb68c3877f0ce60f3abf5c6550d795fa60ae816f246d49d60779274afcf1a4413988e2afcb1c8438f85f0afc710949e757e18fce0ebcaa357df8d161acabeec3ab25a95f6e3918758afb31c8cbebc435228a090427857d58caa5302be9c81d02a158260be855f2c115ed608086a32f6a13ba9dac24d27695f3e32697ceafa31f74a0857cf8ca6037abe6c7df0f415f2e21a93ce90bb18f43ec80e7231621748c457c98fb2504447488eb124e243c39f97c78f721ad2be2cf9d065e402a041c7230aa10206041800101015f0e34680e726c15f060b680d3043d5efe31387ceaf7b475c10c57bb82c2055491b824503c24c72bdcc63b18c55ede12f82f2af6b477c17957b3a6560e0aa96c52d2a5a1492acbc63b0d1a565c2ad57b18d1a1acc42e82e2ae471f64b9141c78312071abd7c40307fe1342bd6c4050a495eae0b2821aaf531b4c19057a7812a014402b84f0ab2f565c35a405b8896016c42a57a580ae025224fc66f093d5e8e1d69546af4316cc3d4579f8f921efc35e579d8c96194406f57258fb25c92aebc19527264544ae495d6af3716ccbccc70f0f51054e380954c829b193c32480de8007054c001814caf2f187c238865aa9971f74a655795845a138abc4c4012f115e4e31f86b0ae53444c972545b8052516a177c66d05dd59f6393967cac1f0e44b0756518e4e594297bc69125ed546e015951aacb71de4b2d56358eea58d23a4c7270e9157d639795f4ab9318acae453138efa4c4aabcc1732af113ee1fe84faa2571004895545f87d6517a9a8d36d26a14dd60429374abab015caea5565ae52581a312c6252ac95d1eb589746af23401c14b8f24af1f35342cb8c2aaf1b0a7c1498f52af170a4c79e57898c4617c2791cffb052e3c8abc3cffd1ca612ec7f354fb8fb61712928c24f24a1358ea7d8d629e4f3c9c14b900ca03f003400a809693635e1c80f89b0af0f15942ab89a69cd74b8c73557858c36182432d5777a5c65ddc1638e90ad435a848a85095a12a418422b9074a12b11742289094af0702cc1e0813903e112e683884b91d155e060de8244aeff186c352577d886a4e4abbdcf2f052e410ababc0552ead5d9611d858aa90f181401b94869c970b441628e2f052e392a810cf2d052e4082b9fd73d2e7d4b7e96f9764aef309640e45777a5c63e2aa79c1d703aa31ea7acc7dd29e658126dacdb505420a547ac57758c4a0a2abb9cf31052a379a93dc7dd24f61acab0fd61f16fa155c5bb561f8aca587a72fc7dd1cbe171a177c62505dd4b8e16492e2aee30b44726445b8bf6116c025916aaedf05ac0e6576daeda0a741498db8aedb377c14a8f2aaed739641638f6caed3384414b8db2ae6b0b54b9a57679e960a5470457659f260b1c74e5763aec63d6c14a8e1aaec70a8414b8db8aec3092c1278b50aebf190431f8be8891302942444e2f85a20b14717575d9cca0b1c7b94d87858a361a6dacdb5052e385abadc2951c75562e12e91f09e530124ac54ddd9b260b1cba84d939b0a0a5c6c94db7992615645b94a03931215645014da99e5236a414f82931b6d36a66d48ddc9e530a7415082951e515d662fd85ff0c0a422ababc62522155d5631282ed221536a614b8da8a2df0a5c8b74dcd8d7e1b046e65753824a049c6e65733852a5ccaba8cdc5052e369aba7c6bf0de55d36ba68deb052e36aaba6c2950542) (q (ReplayFast.packedGroup 6 0x78c3b383cd13060c742da98ff01b2567aa74c7db2b6e17044aa855731ba25da98cc403080a1d943b794a912f136066c0895c8bdf25742f7897f1b035f8498c45ef880210149f8897704ae50a44ba85570bde25941d091f105ee260c4be868b0cfe3d622f7c401080a4fc44bb87170aae1f6c4ae839505ee25f431e94e90b8115b62f782f70ad924861968fd48adb50a44ba897d124215b44ae8d8112aa0ffc202852502d64c6613289649b031f743458199049e47fcb89862f0d6a244c47685c90ab263644bb456daf6e25fc4be856d0c7a25722b6c97f12fa1f64490942912ea1a2c1ff8401080a148cb8986e100ca15b44bb93f131ba25a49f389548adb100c20285570e2e15b46c094ef31ee25e2490c971003217641ff85e10022100404a865b1be117be1ff8405263263f42f787010a4517be00f80110bde0594c8445ef803e0044c8398fd23fe0bdcbdb98ff04ae006400f85e7002243bc10f90ff043a5c148f08921076a0b04bd983710bde4b7ab7ec7db0fba2b522f7c5ef003e004420097132df963f617b990531be0ecc1d491ff24020ffc2f08401080a148c8c998fcb213641c10f58df8bd617641ff84050a4a637c291590584ae007c00882f72a8e1f9cc829907af5e0362c82c01f0bce478410f97050582059400880230032007c1ff840309b212cc4d18ab9156a614c33f976ab20747fcb88590183c60c82c7fc25723e163f623d8df1221a27e22b3c67f2ec62804509898b13e227e43458566a633007c00880d5263163ee56a9599158d63e601183ff0022101429285230e1205d2c7bc7650b0d63d6345927b0b42165c5694d879b0e362ac79c559130d63c631e94e4b1df100c20294b0b1db1a2cb8e5319a8520ffc20184d9096627f455789d101d20bdc55a868b26322ae4bcc8265148d63ae074868b263163a62d0859513ad639e00f801101b163960609876b1c723ac4079380b1c305c429558df82e21c4ab92c5612e496376200840531b7062c2a658d98e465952c6bc3dd2875635631e9542a8531a8cc6a52ef884e4bbc2aa9428b1ab1004201810109e5634e11d8237043563460e1875eb19f3e5c82b82c91ee93e5e16282d31f2d633634b84eab19707949b658c9a7024bf49a147ab82021eaaaaec3cf07921efcaae9546aeab094c0b1821a84870ea4392837f06fa090c0c897550f9d4fa60ea824b0fb6155c4d488e911ca239c4938887105e45ec100832706624fa2c63c1df02b6086ac0dc6553035631612b821ab1873c1c7e9833121c533fe1d58cfeb18319f493d58bf84a64f627ffcfff0666411ac5ecedf06864172c5dcb6b0ac63162c5cc5610aca2e42c5bc3a7242d207638c881c88d31f7431d856108d162d663c814b191d62ce1258597244d62c62b0864108d15ca604597289ce300bc01b8e70b15f02d425353518b464d42b80c56502f60e449f6564dad725932b50c3e32e013c0e21d872f2d413b16781832f1d8962b619c833320a562ae392941eb153627c5bd55a589de5692a3bc5d528ed629e09e91509fe312b47f858a58b5244f2c51c18f09bd5b4639196d0b1431f343e18760ab5756ac86d58598fce6162c4fccb1072e318ac4ecc010aca2d42c4dc5050a5162665b985651931625e0c7854eb12b1c8c39783b4a9471f8ca515893857e0aecc48c6710799623e2db85770a51593e200843b2c9e17c2c46c56516f5587607b80f109454df6302937ca2cb157c0be961d2c111db62ab839902fa4594b04476b8d2e5b6a2fec7230ec1137e391854e885b120c0eb918d018a15c43db876b0eda13040ff84c509f2138c26f85fd006a03ac076842ca713075c9c4588b8496165c2e358898c425432c43c6810b3e49eac42c8db045a15caa69c0e929a54f96b0388e911524f92c41d8432fb558ce1289632b10346fc357550d83125772925d24b000532f63978cbcaa0b1184a869504b0ff10d4c1141c784b6071aad2d5a5247161f6337857d094961ee05b8673057d127e2be849eb0f3001c46484fcafbb0cbc19f83431d753b26764832d067a3eca764cee106563b22356c7252fb9159e1c885670d5961de0ea83dd0405081e2cd8206b0671f9cc1956378fc658da9c4c24b0b2e46ec9c48572a1fb0aec07d90fcb0eb146c10d534d8bbe175c32e45bb8b764d32c39c6d7064161c6296957b0a5161be0f485090b1161b612a821aa95b03dc35b84352e2e11dc26596d4826700ec099411385ca52b4246410d821a089c089586b87d205ec41c58698b26120c2ba52b581d24ad4aa945758b8e4e242ba58678f6a0ef2c32c0e92331618e14c829b0e8d61863bb91c4adff1f54b7f585f84e6217ac2ec28b05121774abf57b181de5ec248ac3e1243d21fe43f8914b07321ec8e4414b87ae052aa04c7e73071217e1ed87690552217c116822f077e50241b356af8b6a1ea29d9c2bb015e5aba42fc3db05521da416e886110be21e444493b306cd616e13980e70d1a238c97e8110b0b30ea43928760b0af158c2e454c78fba531cbe858558fba4cfcbe8530784924c1a83cc5dd0bca0c7cb404e93a0f23a4ac29d85300d60e6462d585387260e5c64c49a3934626840125017a02e4112185c12b061541e683c84bb21955d5e3e69757070157feaff8244b0a31a043418d78b09f17742ea8658af6f17842ec8658abcf178c2ed8658ab77) (ReplayFast.packedGroup 6 0xbf2c78c567057d639e25d8e84884f28142138a0092e30ffc20096c712e1299e1ff840309a925c6c73971131ee299c9008e0331f61764b8885e10cb6197470189f9003e179cc7883b1133e01c44b882f9144a0afc1398f0f05923d52c7dd8fb13f23d4e14a8f52b1f70a844fc58f79c06639c1d098f1ae223fdc14e89f8b1d71654a7358e7ae22290c13289f8b1ab1a3434597b3944e50a4557575b8b2216742c98adb31de2b42acdd59b00fd5c663e387bf0eb95c4e3ef9718ae131864b8456158f8e1e8ab05d3f1159556f653e93f11599567e05f932ca9ff0e2cb3352fb8b264beaa74c01f0bce0afc9ae54d58802100cb6a54a98b4a63ba3d6d18d0f5a622a9e8c4a931cd4f0e128810ea633039c05c810ea40f195423a4d9b84a22b669e185c694eb100420198cc93b70ffc20194d52b7925b656c8a5715aa26bcb5089da92830e4c1cb8a128e070ffc20185ef8b5e13422b3c2f50acd15b62d398ca8acf50a42f580230ada17bc381894106b6159c18e82f712da29d452b92071226295c525868b003e179c00895551b362982903c591295129d613285eb06b6008c18e8011003e179c53a8d9ba79216d416080d92eed29d62f78a0d0b22245450b498bafba3b224b6cd9b0acf0bdc1ad896d0bde1644a14898b0ace274c4f189db0faa53fc4dd45678bde06641ad942900320ffc2f084012fc247fc14797b714ea481c50b84790acd481ebdb824d00e25d8c33f8ac314d62b6a53ad7b700320d6c2f0828f15b22834bb186830b622ad24c5c96d0bde164453a97e1240e26bc4db80190bc247fc4c5828f2f6e19fcbb1520784ae17ac01183ad02c6481c1a79271b202085a53ad42913a653a44f1496da2220bdc4b689870bde09343f18591285225b44e989db14ea26ecc22807113be29ae3ec927092db444400f83ff0022100420185b52fc203648ff97b71ce611e46f88a9c92831c0c2b685ef0b22007c1ff8011080625044b68a6b0fc64f44a1483a105ee29d41f94a6b8802101453593f107420bdc98c89db141a2b1cbf0954700e205f456a87d10abe0e649865319a8524c64acf89d315762804bf098f11581567e98c824d0d1653fc4dd8a17140a5f84509855f0cfe5c72a7fc0e9049a01c4088880f11d6171a98cc7d10faa551c4f14a75849a095c4e989bb13b603a4038925c94d70934a1489c714d629f4bf08a790fa627c4038927105ee29d2938c0e90d1618f4938496d8ada1c0c4a085ef0b2250a44b69319138e29acbf082f714f229d434589f10c7a53224b6c94112da44444c353198e0615b42f7859128524c644e989e305ee53a64ed868b2aaa244ca54c8ed23914c661d0856d003e179caa387c10f7e5aa41609777240f007c00885b101b125064a092071b3653a498c83a729514c6698c8a3ca9d317bc2c8942905ee551c3f394e90802101456c8a5715aa283453a82510dd20e549f898faa9d353a433f921f07c2292c34594ef84a249eaa74cac315b6635450b54a9932609944c55207928225b46cdc9c304ca26ea4b6c0230032007c1ff8011080616d4c7f80d91ce6268c1d38a68928317bc00f83ff0022100c0cc894112da47fc9038d9b07524f464e385b501b239cc5344d9b8022066401198ff138605d44dd80710726366c19e8dd4a40f17bc2c889df240e0bdc2da96fd223a2ada4b6c9410bde09340cc859108021014399896d27e216cc4e189d513760e5c0be855f00e206d4567c82311d253ea4b6c9c7076a63fa4a0c5ef0bd617644a0896d0e661c4c55f819923fe2b3c98cc26513e12b3e1cb824d0b22100420293f1159e01c450283e10abe4262567c6e907c237ba55fc265142d25b64a082651376284ca0489f0928306642f79429080210144e18a61149628f49f88a4f23fe27b44a0940900d52506038824d07fe10043e9855f07322504b05862f08f2290a381c56d0e0625b2549c5650ab22b04c6c8aba92fb05f42ac930c92db0bdc2f780bf03e6007c00880d504921644a148403080a25b455f8ad901d2043c405882f2fde61dc0eb8a9325e62b3a4b6c5ef017e09242c8942912da25f45618a9b01d207541ec926a92fb02fc12487d50cfe24fcc758a8692db101420192f312d925e65308a530faa19fc1f2820692db07cc4acc3ff080653fa381c56d0bde164417b870303e6007c00880d5049250a42018405017e256455f93811016203c41788eb2c1a171c54996fd25e60ebc5678a5707be55024acc0bf285225644b68a0092b302fc00c85e112b20ecc1d397b7051e35d44bac2a12eb5256605f942912b201c44d2896da70244648e44959817e35d2381c1f305ee007c00880d50fc617bc2c8942907e608d412d91ff017e1c0c1ef83d912b247246ba88eb101e4e044d28071140125664d78a0d14ae2a4c03896151b120e3453a4703817e4a746c589af00e228322f7c5ef05ee25f22f7c5ef12b2092c2c887dd0b8e239c417890712ea25fc3f3931912da25e41f283df130625943bb87030f4525e6202840325e625e40eb85912a764f4406289830b5e25ca98cc7dd0b220f64b0680c512e636042d789829b0319fca1d49758b2217bc4ac942912ea1a2c4ae863d299525a611a83f28bdf50a44ba85910bd6008c00f80110806101412b85ef12d20fa46c0897f0fb61c6417b897d0d1653a447288f70eca4c64a54896d12f2))) (q (ReplayFast.packedGroup 6 0xb4424545cfa0d214c482f45cb874e0c72245c5550802101445c80a11d0a00c4257840d112e226c45088c31232122c2e585cf0cca199c81e824b0b2214c429984ff1af6049c09482011daa20b428f88f7205e1f5c3764e8587fe1004202901b0a624052460c8c103ae24747424e63811e5c4272ec401080a39742988e629d0b092c20084030ace3cf42ac85551d7e26cc51a8ac129aa096c1f58e8501ce3d3cc1783f29e9f0e141d393c114f13afec1989a51d7e267a79ec5eb0bb2179c2f08acb157660cc4d3856315423afea6a99029183299c4604e8592fe60cc4aa48dd958e0bec4bb48c18ad607cc48e85910a6a16da45cc401080610148138531206514d60eb824b118222e429a9833156d14d612581d711ba60cc29a8aca91bb159cc198a34917317ac01180190bb2007c2f385e10022269c4d18e950a6b120c1f593490d2203bc45c932511ba14d42b848c18496075c0f9802307fe004420281990ab22b2c55887010a5205d42b38a2b075e4d2407798ab118261ac536491d8802100c20296550a9a6364c6e87150f821f1c3e68177047608dc120858f09e6247451e836510fa3a144d98ad115823afc4ef824703ae3cc64518ec38ace28d275fd8d9080210142a684032caa08ec3e3858f15a263744d9871502ee28f41b2887d11da3a7612785b328262b6a742c401080a4fc4c6e96550f82153411b891d0482100c3e684f304761f1c2c785eb0046006400f80110aca26ac4d28e9d130e16c410b93df1346147c18e8e8513253a76c6e8565080210142a68241080659543e684f3134a08ec3e3858f13561c540bb8a3d06ca21f412581d711463a562b3898e9d0b120c7de833f1f4d391e2419140947b100420298dd31b24fc44cb856514f124761c283f2922f0ffc20287130a512276392875c90e30e9c2b39235242d21ae2ac89aa90d310042028fc70a623eea3fec401080a3b0c2988ebe8cd31f5cb21461987d6159c50d427f85a20b147234277a2c64b7a135c2f90129029611f87ce809f013c052826b12e20ffc2028525070a1b84200840502820d340e189930fb6093cb41947d147a4fc4527426b8dc20ffc2028525028209ac195826d1e9d02960528325014a09dc1ff840320d641fc202907b2056100483180190bc2525c46485250ffa21c413f830b1e7a0d6c2b3829084ef013c39982ff12e217ac2ec801f0bce0ffc20286690e26149444e827705a20b1448b88690c3221ac7c74869803e179c2018f8510d24f2416049178806101474a86191d09227602787330bd6176438982ff209a25c400f85e705a20b1474c8f9110d7046c16093c9240519a64b8801f240205c413b82d110d619a474c486b82e221a44b88019080a1864abc811b1d2921a64b8801f08063a14334c11b23c9186601b860510d109de01b860508061014824886b206902961ff8668809f0ffc13b9001009e029430c86699fd2181401b8ff28c3325c41ff84050c320d34292461987fe101403598d90a4a1c04527814103862984c7c8993319663ac52940a5ad4e013e2028e9d113a40044b8801f0bce0fd41ff85e10802100c027906320d641ec842812b0c061bc448b91b506160c341ad83b723f20b0479e8f7f0c3219a2027c605006e101444e900112e2007c2f383f507fe17842008403014a418c835907b210a04ac3788917123a46d4185830d06b60edc8fc82c11e7a013c7bf40a5880a227413b98e70822225c44f91b50149227636586c121a502968008971003e179c1fa85e10802100c202889d215e434c84e812b06160c341ad83b723f20b047ab8f95009f013c05280069d3b3a7413b915a9d3b3cc428f8e9c9e630ffc13485fb0c0a42043aa8a129d3b4004802812504ee25c41ff8e9d203a3cc408d98e7290247fa798c403206a0ffc80e801f0bce3994bae94a71e613a7616982d11d3a25c400c83ff0022046c04a91ff089e06649069082a00b3b641698f00a00309ac195826d065a0cbc7a74ff387fe100c2028fe920023fcc4349004a4030ffcbd64f4f87fe100c202901d2092414c81a8ed90a3e21ae826886989565264a4b4277864a0e1413b98fd2f1a159c00f85e7057e25c496f811b23fe0bf412d86bb07e509de43582ff12e221a47a782772402284c91a923305ca549496f54498c0a57ca7a7d4e1142521a6434835b06ba48047ab8a130e1227b213bc4051e9e181418582772be521ae1ff886b06b60d749008f3c90d70ffc815840520f60c2c4358883073940ae1ff8019053e6434bc5486980320ffc194902b289248041ad990b10d2643684094bd1efe0b24841590b8032101486794bd1f1e0b2486848698c021b044345449a892641e1498f4490d321a4185544986521b04c838601289257cac84c67f2179641e1ff9070a9c30e1417f827106ba27c4942c72506f940ae37083850c5e1d7c14f8a129e63028401883f508021014824902b1db23cc4a708127250964160b58528b1f7078c1e458e3b1c65f42c73d8fb31ce3fdac7dc3ff08024d92c73c9710022113c00c8097038617641ff85e1080a19743aa8528809b028c026439b87d20e6a13fc04f0c3209fc1ad835d22023ed2a14c0e931f6292ca148a1aa15b0ffc2018e77a15a639c83584b51ced640600f9536b1fb159c91a5155a2aa161ac7dc0e701de2594a6a8a4ab1cf12b4c7358f794ea) (q (ReplayFast.packedGroup 6 0x10141ff85230bd617642f385e1134e15945658869b1f2095c3f383ff080221a2435c5eb0bb2179c2f085550ac6269a3f9caa10ab2267a075c7f3113203ac43585590aaa267a435c7f301d660ccb5d466787fe100408d8df081d7199c0758e63003e004406c801f002216c406a466791421fcc44c80230032007c0088559135e640ca6a88c10cce22843f988990ab226bcc8194d511821a2c2c883ff080212a46bd84750c5e532a333c9a309521fcc44c80eb003e004434080dd0cce169c241886a91431fcc44c88a1117a23762ab85591365230654989a4917b0ffc200920691430ffc2009207117a398c3f9889901d602e44508557156e16bc2d88adb13be29d49e28ac091431fcc4508898917b398c9e880ea9143155c4bf47f38fe60ffc2008477114203ac00f9162914322840f998dd31b222f2450c40101d6007c1ff87f32a6e11da3f9c8a131ba63643f9899e91332374460889891bb23044ea824b01d602e42008403159a237c08288dd122e168cb6a8abb0cfe63d248bcacd0fae275412585910806101455885b70cfa4bcc49f8a8a91bf2304075801f00220352460c0eb042608542b38a2b017216442f585d90bce178490588c115961bb4b5d8565134e5e8c1d687e9039a2b1c047955712ed23062f585d90bce0ffc2f0840130661f9c4d383f30ac61d5423a8aa0913303ac2d7965c8ddb17ac2ec82150b66245a2e7c253042e15c611d81ca891703dc27940ed91321032075c0eb01da122a29ac7690ece2a3a245ca6701d614bc24582ff0b22008c00c801f07fe004420285570ab2155455b89a3153a48cc534871b0ae21e1438085a5117214a455985cf0c5e195455a98d5299225cca6a8535155d173e1ff840131a211ea2b8c3ff080215c49038ab48ae32ae43eb82ff246629a41f4859131aa15c455985b70ece059447b920b126a1b8433f87928ae316441ff8403080a4bcc2d38a8513a20c04b328a470dc26412257c0e901ce5eca076c3ff0802101425780ed0b9e12d43768e74895f100420285710cce12bc74b85311cfd1bb62988e6e8b9f0ffc2008403080a173a076c4bb095a03b22b8c3ff0802101483e853120c903b62008403080a39f42988e8281d71bb4c6c98dd01d615c40118019003e004445e80ed134522f645e85650b62261a45ec5b113bd15c62009655080610142a6823b0f8e163c0f9857112b11fce2b28aa68ae363740118019003e00442b885af134515c6c6c85af01db159455b40eb89161bb471884012caa1f3420184050a9a0904279823b0f8e163c51e83e902ee6374c6c859107ea0ffc3f982470aca2b4456084831ce203ac46f88bd118103ae0eb918d0ae21edc095944b264a232407580ed000d1fce1fa83ff080626cc4d589a50fb6092c0eb8483311639c447288db0ff615c407580ed02561fcca254e31880259543e68403080a153412084f304761f1c2c78a3d07d21c54c6e98d90b2238c44c389b3135626943ed85b3090626dc3b3942f11f639063488e949c63159420096550f9a100c202854d048213cc11d87c70b1e63644ef8ad115823a7424188e5116e23069a38ec29143158cc6e98d90ac226ca376c8c115961bb456687db11411bb64608acb0dda275424582ff0bd617642f385e114ce2ac4718891d0aca269a718c785159617ac2ec83ff0806293c38983e30dd243dc81284af207524760b583ad069d22864608acb0dda27542f585d90bce17842d796bb1562159445089a691831ccc37689d50bd6008c2ec85e70bc200443f398330ace269c51588c1159a1f5c48e823507e60ebc1d48a4f02ea281491a8a6d07c6051c1398ea8923b1bb44ea873311822b342b38a2b09160bfc2c8801f0bce0afc1f283c925c65a6c54548c18b2216942d78ac50a6a3cf2376c48b05fe007c2f385b30dda39145278567281229b41808a8b03c60afc1e446ed8bd617642f385e11c61122e2f585d90bce178448e848b0dda27542d988c11c632b2c2b28e41134d23062d88ab11c8a17ac011801907fe1784201856714565024536831d052228141398f171e3212bc718486987e61d5423a46ed891621a437688b9917216c42d98ab8917327442d789e28ddb122c4348d7b1182122c4348d7b117216c40b2855724162adc38486ed148d35ee0118019003e0044c7985b10ab2268a45cc8b91183155cc1989de9173164412985b10b4e0594559920b042e1f5c3b386e103c61e5c5429399126921a624588c11af6155c2ac85eb0bb221a472089b290d3122c45c88c11c8a1bb4c1989928ddb39142f580230dda502418e46ed8dda0cfc28f88689cbb01c4c2d4e4582e21c249054e4182ca094c10b920b04761c4c1d681ca9af7122c2d988c18aae15644ef9833130d199e2008403080a42a4298908e8917122c2ab8666917322e472e84af1d09199e245891d0bd617642f385e12d7e15943ed89a70cce299c5584667849607cc2c88403080a12a44508acd0b6e4bcc54593af07ba4f543b486669143228473189769143169456281d70b2239e406089450282482c387833d149d1ff62b38a2a8ddb0cf43fe448b923a164420184051182122c562824b25e616945458acd0ed24f543eb83dd275e199e4438141126a482c3708796891723042458e5d003e179c20286670a620b142b382bf1c89199e00f85e708020b14c788e408917) (ReplayFast.packedGroup 6 0x285c320844f003200444c180952dd644a41c78a7c84d7013cc6e816b0bb217843eb827704a615b446e8a051426282438b87670b2a23e432e891713f203ac450826b11ca1702135c9f9140a03ac00c8011116e232ca6a8a01084e45a497b868b13ce09ac506491793f21f5c075801900221004201809512ba44a4a0889f111ca0fa497788f714021a14279824127b523e6075801f07fe0044201897131be023c2d880d91cee27f246fc3ff08020eb4b1e48dd809e23742b392352f460eb43f497b701d65e4246ec0eb0ace48d4bd187e92f6e5e32450c3ff080237c244cc7e92f4521a63f495468aa722fc44984832f2a4aea17cd37d2105013e1ff8403080a013c434889903e60be42a984a911be4bcc2db852b0282228446e8ad091bf154c17c88691132013c07585a10fae092c2e288e7105e237c0a088a111e62a3c1f2824b0fae03ac2018405259203143b296632c45237e07585a10fae092c2e288e7105e23a443c88df152e0d642b38a21074229944fa827327d5237e1ee90f530ed154e17c80eb10d222642d087d7049617144728887009e100c20288df0ace154c5138ab325e64c8c542455381d616843eb824b0b8a2394443855315a228bc46e814111f24c8c54748f981d616843eb824b0b8a23a44938879104623e453893eb2e0257f414d8a0891f30e84187835291bb03ac2d087d70496171447488230802101447c81b129ce05ec46e48f987322822479c3dd2455154e07585a10fae092c2e288e7105e0ffc2008403080a4bcc2d1852b26da161c0a081d3046a08ec3e387bf0402154c1ee8a8b07e60e14a7348df83ae1d9c07585a10fae092c2e288e7120e0f94b1182d50f31228e075824b0b8a23c42008405229e61ac0be960b14f1228607585a10fae092c2e288e7105e0f94a9f42f981d621a444c85a10fae092c2e288e7105e013c0118019003e004417c89a3114626ac0eb83e501d61f5c12588a12c45228e1ff8403080a4bcc2d1899b0a560f740ea81410401228605c80190022008c00f8a6713450be607585a10fae092c2e288e7105e07cc1ff8403080a12a417c895531ca03044cd92f3135616dc0eb967b0a550be6200840305f25b544d242f981d616843eb824b0b8a239c483882f11ca236c45b8403080a391c4d592f313360f74c3b98d72dfe12d44d7934705f2263a44cc04f114222644c348a1809e228444c89de9143228441188e92b6d2286434804f0802101445193f111be226407589d502fa22849f648df809e0e141cc89bb02e20d62451c8a307320e444f848a3849e1f5c07583f507fe100420288f30a5616442e288e911ca249c45188db2e0206d44e38177045608c40be81790b62169c5368a6914e2154c3b392bb24ce1c5447b848511be1d0c3a3861109fa1b9ca1948f381d605040b881b102f6271a46fc6c30dc61d0a451c0eb114301944b84869809e21a44f1889982e2482a434c403080a21a40eb81d515a64bcc54d486981d626dc1278adb0fb622642c885c511ca26dc434824f1142159c51c48a187d61fec07380ef1141226602796a690d31004202817d02f656f2027c0eb0dc2013c4db8adb049e1f6c43488a331962b4c44c85c50b265ebc55c48a383e603ac00f83ff080616c445c897122c639da434c04f15b61f6c4db824f0dc203ac4f188690b22171444cc8e9124e2262434c567147221a449688998fe60e6450b48698fb6093c07584010806101447689a915a64db42c388f303a608ec3e38ac31146154c0be8acc8fe71f6c0758401080a1d0c81b87192b79013e02782768a6b1efc1f94277803e179c2b382bf01d625c400f953725bd013e02786e101d6007c2f385350b6225c42b382bf04ed14d61ff8403319614d426888988a6b05043eb80eb0b82632c3eb801f0bce239c4838567057e63140f185351f2e1e5a027c7f3009e05c443498cb003e179c76d85950ace28bcc6281e3151e0aa415f8eb091bb2b149f88a7091835bc447348998b2a16745594869b196007c2f383db0ace0afcc6281e3151e16547cb47f381d6007c2f3851f1db20b142b382bf1d69013e0758403080a013c900834b1f923eac2d098e907b64bcc4e540eb80460ffc0088401080a03ac3f996550a9a63743e082370a46149443494ed02e921a620280eb07fe1fcc29298d902e2637c3f98401080a4fc42f58023063a4f24434886b870a63fa434c401080a1fcc2a680eb2caa63743e68403048213cc46087c70b0e05dc38a98d927e221a44d98a7915a201ac54b824f03b60c041b28f3110f921a620084050fe61534075965531ba1f34201824109e623043e3858702ee1c549f885650fb6265c4d5899313360fa43b783012ae621e472088f88fe721ac43487f301d617ac2ec83ff080a155c44c89df0a4614940a0816b00d61c4cc778ad107be54fc418887904b6159c51a8a1311ba29e41d391f091bb0e1cb4548a19306535456146698b2e092c3344899b0661fca435c8690fe603ac1ff8403080a275429185250dc205040b58a4f049621ac3808acd0b421f5c1f19643158a4bcc54594f1275e48cc1808a6c90d721a44ea87f30496101407583ff0a4a05ac52781410a4617ac2ec8acb0e261f6cc778ac503ae165c1ef922690d31fcc07583ff080a059429247f381d60ffc202852310d61fcc44c886911b9226643587f301d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2544b845cb8b9622f401145cb8ace0bf22b6c3850046134e3f384af84ba0fca245c7e72a8d10b63928380884f1f5c2e2440581ce20ecbf74401805a566a13bc53f0456499a0d9c2512c66030c9c5404f84ae078caae40238046013c200802304ee25fc2028ac10ace28d40d989b3049a013ca548ad101d65d6c9a493a30b8510160118567146a09dc4bf80eb04fe29d456a4277804609dc76144018e062ada13bc2db003e179c15f8023036626cc1f5804f29522b44a6a8ac101de100447c82768803008c0d989b3009e52a45688401080a109c17d98ff26ba5bf41da8a9727e2076c8f38aca884f008c0d989b3009e52a4568827793be075c2cb88a305f65bf20d9c0231426013c888826500d5008e07581b304ee63740118e6312e225dc03282512c6623ac407811101ce1ff2011c27731ba06cc02780eb084e008c4bb82512c6623ac407856714560e9cc7f959f13a9008e2138277009e09642f580230ace4444438848b063d109e0d9827731ba2a845368a05103a1ff2201c641071e5baa13bc401080a09dc02794a90806609c381842701d609dc4b88401080a15340bb96550e2a0194027824f122e1b8438788a12285109e3ed80eb0046006400f8011135626944d185930b82239445b93491d290ffe12084f287eb093cad942778366013c3818ab101d60ffc20190a284d70e1481b41b3836609ac027801f07fe101413b85af0a4a05948f284da84ef03ac4b88065003e004406c90ad01d625cc2578251247658ca135c1b3009e109c21687db0366398c12c8717009e52a4075856704d6122c30c856d07ea294c4e18a41143609dc91443f58c321f6c38b84d313ae272c4df81db0ede0f4c15483bf111223f4342869107ea274a2b6c1650b66199c10f44d38fb603ac12584d30b9628bc2b694d51579172e1ea859727d1134e12580eb144215b4a6a8a86891717ac01185e72cfe172c8f8442d884e1f6c73194a901d60ffc5218aa3085a27341ef88b925362a7405c937e885b398c2138a43003e179c2b394e9144a2a0416182a907a63dc2213c3ff080a1c3cc8243f58802100c24541b3809e52a407580230032007c0088401080606cc49f8427132626ac4c3870f03ae256445b88db0fb6165c125894111ce20bc45a89552d1e134c4d183f5091626921fac3f50859134e02783ff080610142d7852b0282134c4a24955930e255405f895501d652a44d58987128223ac407824b265a3a524acc04f295226ac07588e512831f6c4d44427809e109c387817d122f093c07583ff080a25c4905852300ca05042c88acf035d18661f383eb1441109e0be893f0366013ca5480eb0c32270c2138a5312ca1f6ca149696884f06cc49f8011004605d44e1871702fa091c9bb87db0c32013c3c280eb07ea535452588a1084e245cacc95a3028a050c2d286bf0bee294c37994d12d2d24fe0d9804f11f2264c435804f0b66245e0be80eb07fe10143ed824f2b3256cc370961891f316cc1ff84050e1e63820d9c04f0e06013c48b81b311f263bc4d580190022008c00f89a30b2621ac3ed80eb0b8223a449390370dc21ea248bc8f90646008c1ff8011080a05d429243359cf2030419a894491f306cc02780eb0046006400f80110b6616bc2d28987134626ac3ed88b987be59220d9c323009e1e140758023002206cc2d985af02ea597445c814707be3b6245cc0eb215a22e20d9c0eb12e201941cb83ff080a148c29286e1028206cc413892d206d237e1cb8823124e06c41a087428bb31f64acb420587be0812213c0eb07fe10143ed824f28f606c437088230a5623a42c894fa83475cd4a5d404f8346013c55f8a6084ff0944c2a427788021a343488a5724b6292a0d1c04f084e09fc07581a3070a23e413b806b27e6277a13bc3ff0bd617640278713080a004413b8023084e05d4295827f0346245c2d1838511f2237c4e189db14a5237e213801f00221764027827f0bce159c15f8e6b01aa09dc01181750bd61c4c17d88df3179245e00f85e70ace0afc00880dd1cd523e60278277084e03ac4d989932cce261a46fc04f04ee19fc4b648a1914225044f648dd817e549a450c7f313660e544c947f387260e6403541a3884e007c2f38567057e013c13f801103460bec3e5c0d51cd5068e1ff85eb0bb2013c3898405002209dc011842702ea14ac00f85e70ace0afc13f896d0cfe39ac7f198bd1dbe02e4b2e89931386068c2d189788ddb093cb4e4427809e09fc00f85e70ace0afc2f585d9009e1c4c07583ff080a148c376975c84ff03ac2f58023003e179c2b382bf07c20f6c1f28a411386078c9eb825707921efc3e5831d2a8e0dac9ec827f00320454c7b964c84ef17ac2ec804f0e260ffc202842704ee070c2944277884e09dc02783ff08061fcc450990109a92286075801f07fe004420180dd1ce6291c55b89d129fe29a23f9c25b0ace48d496a87c107e51786128923a884f03ac4b84277809e17ac2ec871302ca482a135c5d90bc21972027c04f31ba05ac07583ff080a09ac56d8acd142e1f6c38b8277155a25c42928529011e1644370898304a2171447489270fe60a7c39f427784d62b6c02798dd159a1c5c3ed816b01d617642f0844f0cba109c4f1824b0ace28e412d827729aa2b0c2b6c6912d0d109e46f8a17070a0e3c2b38a7d246a5e8c3e092d484ef) (q (ReplayFast.packedGroup 6 0x5f8404886592219253e130893b9ee20b248224829803a003c0f980bf07b20354730466985ea01ba332cf2b052e40421eec5b525410ee613081a286f701d403b89508613098c13083c9079608f43e495ba860f097c4ba8d928563040435195ba855f16c40b8967884eb10547b742698caa457a0a2d059065e3eb204fc1410662260a037c9e5013e26341bd8a1d077201bc50f894f071a0f740a283af0cc9051604f83b9002e097c130800f04d23c3414a8dbf028a0242134c26704d2253c0378a1f07720dec50e82b1055e0b24334882906120c1c13a482984c63ec2334c09f131a0ee400b825f001e05144af809100e236aa1eec26304be09847cc8f630cd23c7a1bdc37b074219921bdc26304be0df41bd87c1040308dc1f9409f84c6097c04f98b71439027e12d83b9013e01bc50f83dd0766080450c9111106228dc4de876903aa24ec4af8829106a24f44798821146124ee0378a1f040228648888a3707ba0ecc41889bd12764f542ed801d04be178c13082fb13ca28c433f976d2a6e023cbb58a230cb60d7431f8f5a927701bc50f83dd0766080450c8831137a07548888a370ed20ee404f888f110e20d449a882912be0bec51888f38faa19fc3ca4829817e50321eec3dd04b620a44f2483184c6058c1a74829946609841c788211462579c31e8f6b05924042410c7e907e519a615882af06120c1c134826704e90f761d68664877301bc50f866907ba0e8450e83af14661c644f283ad131a0e1404f806f143e097c130882105f628c4af387d90c7a1d0449188772c1e0ee47888dc50236392a410c3dd074228741d6898d02f60ebc519871913ca0e1404f895f049a01c48a143dd80de287c131882914320d441a7870f146e0f74410482980de287c1ea83d7137a63fc51b466987a6286204fc09f0dc201bc50f82630cd228641ab83d9104305c44de46e385a6371a0d6c24d00e206b2334c09f00de0f4c50f409f8cca027c4de86e104c605c41ab414593ca28cc12f82611041027e370826304be09840a28a33013e26343348a1906a20d5c1c283a10282279450e817b0dc6208617d8a312bce18f4ba68f77058e046c73446e393ca2634123895f00e206b44108825105e203c8814669813e07cc010800f064605d413197dc813f027c51b91110ccb2864100c26513c90516370814514320d0c04f8a37040216442cb8a2d047f1dd444a4201813e28dc12586e1028a28640378a1f03aa097c100883110f208fc1d986ad283e28743918a2906725aca11fc82d110e20c443c8a1900de287c0ea81f30042003c4c68175047e0e141d48a1d02f60c04c338364828b098c1d78350813f07cc0378a1f04c6008400b801d04be003c04f8145131a091c332814102ea0ebc9428a1d0b4223cc41a893d028628c417d89e512be0354048838d017e01c46c4466583e61b840378a1f047e0ebc4bc423f84c6097c9428355143a28641c48301028e3ae20a2d833013d050e3ea8d80813f1b841318a330dd2286404f898d02d60eb41aa409f93ca027c51940a385f6196204fc39904c60d44414835680df253c131825f04c2159cc7d8a2d137a075c11f8977146e0f241e5859b0ece08d411d87c70f7e0e0c1f98a1d070a0ebc1d683e9146626344f287d30e32091c0bd809f0dc21b8c37383570282050c1008831105a208c43c88db0ff623dc0d6960f27d6450493380a30cca01bc09582748287098c13098fb137a25dc1f28a36813f098c13098fb137a08fc1e4823507961efc1f983ad131a097c11d87c7070628744bb8a37075e28cc4f283850ace28b44a783e502f6091c38c87d307d21d9c2cd81d70f2e590c955893b127a24d40a2814310f2249c449823311ee583c9f587412282499c04f86650d9618e413a423f84c60984c7d89bd0bda176c50c922107920f2c51b8235047a08fc3df83f312f225fc4c187130cd20ecc0a3898c9307098c764466984c60984c7d9221079208d41e587bf07e628dc4bc89bd14320f8c2b38669145925fe51b8979137a28641f185ed0bb6097c00795af038660cc38989e51e720a546f749799432098c010800f0dd228cc1d981752fb9159e0f785669053050441488f104960ebc1d68a3320e62632414c24b10520e841d783ad143a28cc4c6817b0aca06c24bbc26304c248824b9c48f256525c634e82f282c3004412c8161263a506c063812092db1c8c9c8818b04b60bec1d9919f039600ecbd249698aca42624b2c3a12a8d257612393d50b42223c9d788ed0352109a4acc7c70f8225a41e6495580224af4066936e927f1f6cad049178e3205ec4118879124e06c4b0787430282501a47ecb1d0aae2c5a47cc0110e021f1cbe7954c91af0f341e488bd8ce2545a451cb9b0cfe2e7a322c6170bf61912208c03508212286390862c8823235c2084889807a0252381d6c70ccf1c0c33384511bfd21c6008877b0efe601a41dc9f312d601d453f481d9b9a374c3658e0c8ffb28544c0807515511e664e0859714a11c0e6f9866788b2117c83045e79cc241040fb8ed68acf098c130878107a103ae2d0879880475f5c8af401f8c021042008c56701d625c400f85e7057e4b7c0088023023647fa011c3b300450046075801122ba402230cc251266517ae3ee83f489cb1a4427245cb8fca51c22b6c071003336f46ef40118ada03ac00c80110b96) (ReplayFast.packedGroup 6 0x562c1d0898513ba0e144dc89c504e605ec38c82de8acf01bc17d825f04c23c344dc8273129a27121afc261003a003c06a92e3131e0984bb842ab8d1a1f749b891c084f7094cbd5409f855619a404f806f04be098413d85670cfe23744c6827306bd159e13d82ab00de097c1308a15153209cc1548f0d06070b4c789427b855619a4037825f04c209ec50a82730fee01bc155809f05f619a413d8a1504e6098c13098fb13c2097c1ef8e2f14ba046c18382cb2bce5d8c1668f1084f7098c13083cb0eca63ec2b3835b00de1a3412f87d50cfe0c0c13d835f858a3c4a181c06f07d6098c12f8f371f6209cc1af8a07137223dc2cd893527610aae03786690d1a098c12f82610606159cc7d87fd14de27144f78a7b0b360f943ea867f1e6e0a5c15543038cd2027c41b8a7b060619fc46e420784c6097c103494d8bb6097c2f182611e1a0a5c1498f7712fe3d8a41bc09f05f601bc12f8261129a285454c82a912a239ac786896f106d25464a68a9904c625441ec83a1069e05c44f0494d813e19a4131867f11ba25441f283db07420d3c0b889c891bb01bc12f82611cd63cdc7bc811b055237b414a89f28cd3027c17d806f04c2282c56b866904e629cc3fe8a9105520f6c4b78e6b106f0a4c08d89828ffb098c12f826107960f243e396108cd3098c12f82610cd22a44c7d89d907ca1fde78682c91e6d19a6037825f04c20aa41ed8f0c855b0f6c1548f78855762049d8427984ae4da204fc06f05b6027c17e420787524a1204fc2790fd217b413180170bb60074130800f0556081c323809104b660cc33483f30e26070c04f883b31f61f2a04fc06f04c6098415482ad1d623d7c04f8a5c8c8f09846df82c91bd90c16131825f316d0ab6037801704be098400782a9132e3c34048829304e609943348f63074e28ea103c263002e097c007895b142a09443eb820713e6265c1568091316e27ba103c95b04c60074130800f0ace63ec50380d513724b8c05f8206855b01bc131801704c2003c15489971ebe0244180866913d10aae13c87e900de005c00782ab12a219a404882ad12ca0b2c1818273131a2852181ca7b07b6298a165c25f04c20b146d342ad803a098400780d51326361c1ed899e855701bc131801d04be098400798fb07960f2406a87c7047638bc1c1827b142a09cc53d427b80de26341f28273138909e6131826104f2260413d83e507b6255a13dc95b00de098c00e8261001e25bc1548e6b12d663ec06a427985961fa4037826304c21ff450a898d04f2262413d8323060e283c2b281b313f60aac4f9856731f6281c46e89b88557113c037826105524df413a427b8ffa1fa450a898d04f226243eb82510596113c353806f04c6097c13089e904f61ccc32a82ab13e60aa47868f5f1eee0c0413693b7109e191a155c98d04c60074130800f0ace63ec1e583c9140e03544dc876503a6166c9718147106d09ee4f48a1500de17b413185db04c2283c38996a10dd226e47bd98fb055227ca13cca15129a01bc2f682630bb6097c130825b306619a41f98a0f13d21c4c1d386e913de3ecc79c8f7b04f209ec015826d06060c1415682ab0fed1ff63f4826304c201c44bb87fd136a19a452e895107be63ec4f0497780de098c00e8261001e39ac06a98fb12de0aa44cc8669107525be12f8261052a3c3241dc265147d1ff61f283e107b61ff44e0866913091ff6131826131f62544bd189988773097c13082c505a60a5478942cb8ffa0ee40378263003a098400782cb01aa63ec41d83db06f70aa47b842cb8ffa0ee41bd800f002e02542ed85e312de27dc038899d30661974165897692df1ff41dc837b0bda176c03a8073131a2624c198669141e1c4cb0d89e886f7003c00b80950bb6178c4ad896f06f660cc334865d130e25da1dcc7fd001e005c04a801d133603541dc499f939202fc4b5499b84c60984c7d800f002e02544cb89f314fe099451f896b00de094488791190fae504c2e38591151a615c0f297551331265e037826107b60aa46df47fd801e005c04a806f04c609843fe899331f62a641548dc09327260400e8261001e03544f080bf1b0d263e1308e6a931b098c13083e507b627ccc7d89b8930f098c130896107ae0f8c4abc96b31f6255a4c1c5db0bc625dc6ea897f875219624bdc25b23e125e631e86b492ef097cba642cb84be0984165466984c62472183c263075e19a2165c3071bba0b2c788497592ea0f4c1ef89c892eb28fc1ec89c092a3254451f83db14b925461f083d3153117a6131825f197a17b42ed85e90bc6485c94289b09063062c04143098fba1a2c937938080df0c24037883105ea256a418c30900de254415889ff05ee20c45054951861201bc158826113fe0bdc5058f71058e0b249bd483185a20b4c9bd430980de0bdc18448298fca5faa334c70906a10c2603782b10cd220a4184883112a218bcaf383af306609944b08a4913221f74074868b24de4e1a4a8c01704be0984007910d01220eb41d983a712a218f44afd043058a3e224a8c26314ee01ac54a83d32bd120c613180170bb6007412f85e304c2003c87697450122096cc19921723e21964791895100d65ddc41880d492a30e3c31e8a7b14c60f6c821494f882a11d2414c06f0cd225ec00b85db04be178c0078309152220a44ec894f07a60f6c52a8ad72222))) (q (ReplayFast.packedGroup 6 0xdfc3df820094af1f5c8ed893d11da170252ac7e70402511a529c3af2b1529460058013016602440e297808e0f00e466946f98e0e1be42f84a4f8fd21b52525d5c9272529265248bd90aae2f4a524c5591ad5291e07d80ff1349290ea6183208e4f1c9c0c7854c9483181c3aa952a8f0307bc3c094c3079a61ec11092f2947f02fc9c74a3d8d1a279a51dc7752b9528e6391875c946f1f7435a4a359f360cb47664a33997a1132518c5010a9928be0bd817d114d28b641797ee90c70aa44319322945726240e44a2980be5582513c6530c9a17c2512c7dd2549288e38087df12ad28862ce91ba943f1f8ca664a1d894a19bc3d3487590ea4e7a50dcf5f05923ec22d6c2570fc607942dc85ad245d286627d947e942f03fc0124a1391f22252506c5af0f512826129823b042e031c0668988940f16546444a058b4e28060f2827a93ff5724277980093fb075c125857493f7094492e47278a964e4c393831c907f132c83391a90efa02b4020928d01b2469c2d3986d0a2e55aa218c83f086127e62f185db0cb927d62f186210c3e018c01245538b321a2c2a949f38faa19f49d849f18496621a4f7c7670b2a23dc472842682c305540b049ed819204824f3c59d3181229e453970893cb00a4a4a49e38c465efa4f0d127297d0046008972893bf0044c414133802204ca4eec0113085276e008981093b30044c1b477980221de224ec0110939275e008982093ab0044c16488b8022222a4e9c0112fd12746008936e939b0044be7414d802205324e5c0112fc9272600897ba938f004497c49c580225e724e1c011300d270600895c68dfb004437e49bf8022597a4dec0112ab126ee00892e4936f004468649b5802250d24d9c011283126c6008941a935f00449fd49ab8022493a4d3c0112639269600893be934700449d0499f802245fa4cdc0111d0d26660089170932f004467b499580224dd249cc0111271264e0089218931f00448dc40df8022037a4c6c011222926260089112930f004488b4025802200922f8c0110be126162cc868b0cfa1f543b38553127a1e4a4c1c2650db3544c03545798db215e4286498180224524338984292ff1c8c384875c84d31f941344977852e431a4bac975154a155c54f49758ac21554564496f85f6196a420c1250d8221024b5cf112ea124c6139893092cf023ca3049619c660a5c72b483b8bae20ea0a1c3db0285100e38c840284871f9c121495b849e615a4abc77520dd13962aa84e4838f0e9c0e34951830e602a4a6c7e730890d1605683449267063494545078b46141a48bc01105b601bc91b48dfaa3a14b246ec24b244d20ee2ef96a2906f1f5cb1c46e3ae72608a323c7d727f9159e2b195fa88b70f9492f43b98b3a55b2183c2a108b50c161239072846703fcb72409f872e56fa010c2c91b850076037801d055209841198f70803b00741828020803b098c130809f24420c144b58233002e003c4f9801d012226640388646803b098c130809f244200744f987e12f4620ea182c01d060a0344119898e860b098c130809f24420bec5488a8304661a0446e423380de09841dc8233003a0c1c0688304860f0c1c1318261013e4884541868104c20b147c5430784c6098404f9221060e01bc1308a9107730aa49ad430785f608ca182c26105a24e5c72143038952087c10e90fb183212ca165c0f710a908ce41b809f00421f8400e806f002e003c119895b07a62584bd189650122259c13983b9059508ce04f801d31fe0e1401087e1231e20dc03783eb01ce0c0c50382a907a6076c4f497a312ca0c1c4c489ef141e09340bd82331056219417087b10aca245a181c01d013e00843f0918f31fe20dc037825f04c2159c182827305520c0a182c3d30dc65e8c1828a3a8dc70f4c03782a9002e0984007809111be25944ca80710dc5237e03780e7070a0fac131825f076a29440358991197a076c1268071149a157c0be92888acf007441b8017001e60cc18394090122159c1e98a3a8acf01bc15483d30ace264241bc26304c2027c9108837152a0c1c46f483784c6098404f9221106e266404f80210fc20074131826124425e8c46fc83b13e520de3ed826304c2027c910896b004220dc531826304c2027c910825f197a2a2438b817d0fc2007446f8965147d237e2b2824d00de039c00e826304c2027c91083eb11be203441585b303a6095c10e89f3017201c408448378332098c130809f244225ac0378017001e27cc048807104e60b2a30cc7dd0c311ff62b295b70f970e4448b88e88cd30cac753456780de097c130827300e2369a1afc5af26a50b7e2cb918c8043604c037401d8042098400e800f058a0b243e5826304c2027c91088dc84eb1dd48e2402184ea098c130809f24420074007802101aa267c9718e4c8043098c130809f244201bc17d825d152247c43ee89f3004225d488883070742266454a8a630aca24ca010c06f04be09847868273004109d616f83d906be027c17d825d23e209d4010c26104be3c342ed85e3004209944a6829714763ddc1838658804309841318f5f0042003c4f78305074227a40ba832d1d6109d6125826107b2098c7af825f1e1a027c03782730602282c4f4868d22220c1c4c48a0f0aca5c9444689f726fa09d44fd42df86be098c130809f244201bc17d89d90d1a159c4ba9111060e) (q (ReplayFast.packedGroup 6 0x9229ec11d022a091229dc8e911ca233c46d853b0a7a1ed41158572a05f075c3b392aa9177014445d4657a9b20c6c0c68656a05726248b05027b17201aa80dc9d50b1540563bc8586a00b04d40cb4657885a0e0430e86568f231e443c790caa003180c01994c49fe7261c2a64fe993ae152a7dfc7232cad3e9e4b7806a9acb27746b24f95816a02c47204f5f8e323d7a764c3fd190e158c5bb43fd8aaa15645b8411f86863b5a017c7e70f9d0046ace8011008e047c28d850f0a3a518c26784c91cc63a2c85b90a71d22425c05083fd0a623be4865802f024e1afcc3c4e8b85a60b547304e639d1621ce16a90bc8b071b5c18e411f8022160c08f8dcd0c1211cc439865b0bba197c2c180110236004ca3184d7094e16143f38e3090e70bec2c146638d725a22307c66f094d160e008805300a2567423980991f2a1aec35c8fbf151e0714764860f0a4e198c3a788730b0635ea439c47301323efc0e2803d1c89198e3048473002202647ca86bb0d723efc0e28a8f0c1e149cace80531d92005401e865d269a18742868e450b07160c052460fab3a0044029847301323efc76481c5151e3e5435c86bb00aa014400a80130c1200f43aa865d2ff618747318fa70c1e21cc7a7460f8c121d5432e860f269a14543314fa7aff63e9c16183c71c89198ea9886631d8a3dfa331c663075a01ac4b78fc785a642f2331cf71207a40fc8228fa920520ff436595330bfe198ca194e6380aa014400982f31cc639141e382c09f7f11cc7ca86bb120202627ded83301313e5623980990022014c304865f0cb61874aed825b1f2a14840e54fbb878e0b0a7d5c77503e13e9e718865c9f3b1de46bd4f9990e21f3a56dcf69254e46ca4b7c56115b50046239888905f600f4239809712de197c008861d1f2b0ecc7bc4f918fd238c2762c2652e8d178e7628343065a3f3a008c96f0bc611cc444803d012e0964a3185210a360bec32f8755039600444c44a35946a0cdc1928ec09f1f125c2c440118192178c26b80112eed3e1619683371f393dfe779832d1f7d3de63f3875c985316842ca8c289edf07ac0f3802492df11cc444860912dd3c663048473305600f478c4ec9affa020c76449a7807e06e40df8e4d134e035c1048dcc9ed702d42524f63a12a4d9265bc403196d3d7e139838f227d3d5e4d881209e9f06241224f3d8fb6094403a98b082cf055c0b389169e63096407a82449e33608cbd34011823e045c05b94db0022025c6e681ef23bd3c5e4eb87ae86ff0c3c1bf4f11a40a135276ac5012d3d3b360eb87d507ca166c9d892b724cd3b2630484730cb9269e00e8e4d007e269c06b4ec38316072a75fc91705e53ae602e805904893ac611e91a721f61a6c278408780a6021c754c051128d3a9e300924c8f4b1ddc3d24e9d8202466a74bc0b304893a5639296249d0f03a434593609d0b095c9214d3f9a7e34ec3418d549d07128c250866f0b152a2e12289d11ced189e3e6862705961122527ca8b149d28a65458a2899a72a2c669470795161c1a4f1ca8b13c529465458a5093032a2c4c04e7d95165fe273bca8b2b5d39d654598be9ce32a2caff4e6f95164eca734ca8b30e5398e545984090e72a2c43941199516046272bca8b2a71272654589c89c9b2a2cb5c46d595161b52725ca8b2fe1391e54590ea9c8b2a2c93f4e4395166022720ca8b22ad38ce545955e9c632a2cabb4e2f9516474a3b1ca8b0ec51b5e54586d69c1b2a2c8954dff95164f624cfca8b133d04de5458136932f2a2c4cb4cdf9516337a1baca8b06e9377654593449b9b2a2c8de49479516251a477ca8b11dd371654591f69b7b2a2c8db498f9516263a6d3ca8b2291364e54591789b0f2a2c89c4d81951644da6bfca8b2259252e545894a8f9f2a2c3e74245951609126bec2532ad2072a6bdca8b0daa56a26b5c03b2a0135964e5875c9a8b00e4a8a4d0d990a320c6268c7925f6322267bca8b041256ba621c4ef17392f4e5458a2908912c26545866d130129a66218a68960b177c2eb865a95b7155c6724ad7875e1d7255fc461157d2b5617a91e895a7075cc594ad188ee187c32c4acd85fe0d5a565c5d70cb12b2617b91e8958f133caba4ac58ab23392561c55700d52b062679146957f0a849be4abd80560a54a134aad8c022ab255dc47f1a912ae69098382956f00ac9ff91b1156b00ac024829500fd2ace00d82c0914b115c4524ab195de155c57a4aaf80124cba556c33124812aa62d0859518290c2e8da830a954f20040a74aa582e24792549c61f089922962988a93114a512a551c03b02e92a86310865a953f2a145e24a9d9a8a165c6134a9ba9fa353a54cc59517f92a5e01a924a952b00d40a891d108192a4e298916c9523260cb0f4a8f83860262546c5610aae352a545cd7d05a635fa544cb090b2a2c12543c63b0c7e3002542c5590ac6352a541d4490c0a4c14b004a818d161f7494b91970d6529fe074868b0cfe46ba53ec03322dd29ee0b898c494f30bdc6034a77823600e4a48809494eb326c2ca8c9494e7004c04a43f582fa0fd2538d535179529be1ca8bf694db093c1cb959894d3299c61d85951869299e2cb85a11ac92996b4c8cf894c70024a484a618b5e1c0490746f98f9a1f0c34f869b0df21d7252ec7d7261d03ae3ea83e50cfe03aa4acc71b2c550dfe1d089592d52) (ReplayFast.packedGroup 6 0x29460578a50a90302bc0598e4087470e8c96a547f8a5214b42d3850ca8733beca1c457f8afe1352a3ec4d5094e51ee2d184daa8f32a0c8384a73801629ca885c5dd0026442a2bdc5b70af614a24e3d66f138d51c62b08bcea8b73ff47f384b71ff12676b7085650ac2267291bd237179d5126b0f87af0a9e10f4ae644a1894219d2a23c315079550d600e89b082af055c0e554338e16264aa14c5e50ce249343e75427930e153a914c993245149862ce9260a84b053492041378a4a04dca9645798af214b2930c7d724c2592aa0dc7d71182171a959d2b30aaa158c5e452b3a5662ee2222d8010c3e57d422245bb8b761f3a798d50d04b23ae4798910aa8333cbc14a8de2894302d4250540da3a60c82a03c6510be14ffe06380cd00494ff610492bc88f3572423c53fb886e27629f9c77724814fc63ba87ce9ea75da41508f52a7d709540688120a7431dac35e4dab853a0a4c6d54deba7420a7c14e8deaa7433f841508dd49e6b4e8414f82931e6947063e391c0a7d3079c4d953df9bc640fc22c9028a7b3032490353d58a8a11da790c6d31325375e7908dd6a7a3485cb288025093217c29e5d0070542376a9e0d5c908f936ce14e82931b654efe6e2828aa76703c407989a4a75f17742f287311b2532f63f286b90e9e3e62525ca4b197930a66148c2f0b2e35429d1cc8f0b422fd29d0cf1f052e3f829ccc01d043a087c01d89d0a72f27542c44e4985a20b147244bfd8b26167c5fe4955803a255410d538fb01e11329c5d80f240d4e1eb9b82c52c5d4dd6b8b81c8a6e30f1409c83209eeb0f3c0f3858307950b1e7ba82c71ccd4dbe6bd85229ed727547b55271a4e20d5a931c7d724c5268e06882552e2e4af40908e3313454db695e908d22e14da6654855916fd41be6e6906ea6cb4674ba3536188fa5b0297dcc5919062dc4646963b191d345e62d8c5718ba312c97d8c609983320c68b8cc09a7334e42ab8d3ca42f063c90b4f7785a60b247bb4079805601e2992c05f03161132786c2c905a63c326e3d3251b8d3dc616482d31ee14d6e3e094b2a69335fc09b8528a68b0f2c0f84dbf85920b4c6df53338a5e54b2748ce9105a241122bfc4a70afe136a997c0b513aa129a903d20713814c961628deca48b132caba4f93ae5a3e4a7c5d2451f1540068008ef8a63b105409d530f8082105406e5305930e263492652f9887a0092977c56529d53db67b682c51fc53c4e78982c51e6d4b9614e83392e5d4ade1648f669efb3df416490769a2f09cc68b52b38ab234e2955c989004a35fc0e552a5a2e6147426b52a18ce20af2945d7172ef101ee016942500f54a2671f927f853a068a937c01111223c6292fc6710f9d497614e8e12a4b70b4472c51af80d615945c94edf9ca60b547fe4e5b9dbe396a87cc3c1235d139662f8c551896139462e502396e215646434aad955a417276fc4b521f12ab68118edf155a3ec2928c1950e5e09141e387cea49f319c5bf8397196938febb582d5059238fa2a4c5490a5115e62bc8528a49b1874398524b80c62742920c7e10f4548ee72586d706ad48de5e88baf02962e8a77dc33706723bea91ac7292461362612082390395360e6c18d88a45f2c740398c8ca4571ca41c14e4784b645f48ea8e46a45319d42f852279c62196a90cc0b30581485e282854ca41b1dfc3bd8a26a41738c48c95207807e0732896c7d90e8d0f461e8877b225948063038e4b0e25391e3108e469f3b392c36a85289d9b3e743e749a381e2268a623c67f1d9930fe62385a10b2a30fa8ffc7cd0f861d728fbd8a722b1476e30f97fca3a71f3c89ccd932271470633a89d6a37b057c01251b9a17a382422f907690df541c437944aa36f1f1c33a8728a363570c5f48561178146be12291a7826a160a8c6c7e70bf945fe72680dca2f32c341c48adea15f004c8575171945211328b7c49310a925a61278968a2d302fc60b51618fce3a528aecd1b0296354a8abca290895453e75c8288a2931ca43e75143ad4a065a8a0c6812b1143ae8758ed0a27f3714147472784421c9a89cc77b0be116ee2dd872b0be144de2d08c0e8fff1c641c593ee80ff1ffc03f512d8efe17c285bc5dd216d3bc67808da50352384a710d0e52b55360e7108d830352363a716c5af09b136267108d889c4f5b647784e259c4a38b42568e2696974f3ca6d444993c61122394c72d0e5217c2558cb4b156116364ea858ca2570104a3c512985821794190512785b601bc350869d222f2774b1351158cde1f3a889c51b0ebd440e9e588e4a1eb49444ad50eb865a3e82869c5bb240942de2f287308ea71d343a987cea15f006c0cb50ad8dae441284ac1ab21293f967f290ad20b61cec82750ad8e721cf482950a984a6085a229d0192086114c8144fe59fca3f8439b8fdea14f44d473950a38156235c15d509d8152035284cc01d0fc227143d14f01835606947805095834a3b62847cdd52e363f7a842d80f247142060549652935f1cbc0ca8e4d135d41fe3ef87a2a0fb0a3c4e8898d048941ee62c83e1191d41ce11e823904352796109820d048910460d3945b0822227c002880713c941be0cb8244a0d70d0c9be506984a622c2832c6ff06b1047e08f9046a0c7262473a5061838a06f4726505f838a06f41225049868639b281ec36928e940ee72680d8a06b274412250338262)))) (q (q (ReplayFast.packedGroup 6 0x264c8e994d916de45643b48b6d25920c045b98ed516f216547e0567f8cb62dec30f921f27c6470ab3dc6f7031e556c8ac95f50506266ca6c91d30cb5599e2b18555231a2ddab32d7ff1c05598e5858b6b2cbf01cc701565d8d1a5c72b2bc0bf2a8159561cb922e9c2b0ce470a4e259c4a3232b27d4c50cfe5ab2b24c5630aaa53ac5bb563da9d62b12b1cc5630aaa53ac5cb54718c12516e30f865aa8034c0c16a8e12a5f72dc41c48c6aa2830e240398c7718de1f5c0be90f4a017402c2aa8b96a01715741c68cce974f0e4c1c38ba10aaa2e9a5d5cbab071250025d5cc730cfe31da48bcbab122e402c5d589172c792eae48b8bab2282409c035964f25f61cb63f483f3047208dcace82f72ab621a4bfd8e631296545ca6b92c5070258e43968dbf1e1a112c14c964918b14506a2d98ac922f2eac48b94710fce1d743918dd522b62b14bff91409bab37541698ddea5d304e41e74917a8e25c648ff8bab0fce390cb2983f3047208d43ae87230e3e1d7c718848b122e4ba417b91e91cc6252ca6b963908965922b29cccb17220e3462c564985a64f7a974ce4329aa0bf473194d72a0e0bccaa792e90135245eb8c94710fce1d7439191ff1c861d7c5629141122e0bdc8f496439b560b4cbb64917922e5c643f383f304721d7c718848b0cb6182426d894b0a5951c6b8c91ff1f461f9c721962497570bec2698bab28e258f67ef945b84ca5cfa5d5c2fb0cbe0bd412e8bab23e262b4035955d1fca437470890d70f1e0a7492751418ac62daa48bce8b2c86036c4348916a017409c8ad4917a2823a2cb2180db2c7a51c47d182fd04ae551cc7f87bf122e516a7efcfdf067e402ab21ce8b2c7a450417d94711f46047408a82f507e647c43df945b0082451c2ea85d72a2e5922a2dc65f2e82516c69f8faf202151c632f90272aba401a8a0d63d1d16590c06d82572a8e63fc3df87e905fa593c7d194712282245ea498041228e245cac985d72c935634b265471b0a65924a388bb8ac9f197c81396f300d5590eb1e8e8b05f60bd45d596492c8609741f987bf0f82045417a8041228e174c2ea85d72a2e5634b268fa32d025672b26c135063d592632f8faf30a6413c1998b92ac870becb1e825d23e2197c8a0806b25f73f941698e20a283450413283331a7e4beab1ece8b2c77134c8dcc48b01b545068dc8265228158e6bb68ef116d558beae29588ac575084110983495b72b6cc3d94c297573524b9f90272ab61fcc1ca8baaac4b160c11081310a4d588eb9f8265204d586e4de84ea8aef14a42bb852cac3348341e54fc5824a049c7e25611865a3e927e4cfc9065a3bf2b05c8df29bd15f626d84d50afa183aae5d5cb08953a8e16882d31d453ea67d4832d1dad25de4bb8f4aac030f6c93155ff8fae53e2afdc33f2df157ce01c95251d7d29f653e8f2ea1b700ec108820b19a53a6e74d82d521b53a3e74782d5218d3a463ac86d5144d3a2e7458e90abd317748fc8970abaf2bac2ac8b469e7f0a5c79f4fb9867e0cac7dc55cd886a33ba250c4350942593aae5d1cf13c5571e17995bf8d465b6aaded4ab09dd56ee21b95b3892217c27ccc23b1f3156be01c918101b128f61278a3cab570374857917eab531c2429655a58e120abaacfd5a52b914e9e09a93a6a36f1f348db52478ba6491aacec06b1c4e01ac62a839116d51a5634a862cab374f8c3e3956eab2f31acc5a8c8caaf3614c5b954eda9fe2772713c39929d9389662c839716e112d67128e27096a12ec77155778ab2191c5a8556d95c615645975569973615646824ac5958a2e42ab0d2a71ed1537e294852d30e215dca6f555fadae04d609c813504895576035955d18b218f4674555d8c825ee27d7cfaf2e76325c31d8c98aab344542524bab870e2eaaaa6c7f3071231d2a9fd1a32fbd54e631e8bceaa6b19ac3378dbd309d1d6e3ef875aa7e31f8c9f85533ad0a392a88ac66b2229445e335869f222d54c63bb87e30f9d549e4de9822aa3b266cbab5515888e51a434f82caaa1f156462f55079c8644faa80c1312e1d53fe338866d0ea553b61c78b8ca9d71f9c51c5135a26a61ea0fad0411d1a07d477a54e9a79e429a74cce9903ea3bf2a42c3c1290a0c82a70c5dd0baa179478854d58bba175432d5135a79e44d2a69c7c70f7e1d6236fc7cd0f921b7c4de4acb8bbe2b2a622ca87188a19045ff54d1937a13c27d7cc831a7a18f469d4edd986e18f461c4ec79dba0cf41958ec69dbb3ebc1968edca99b14a41ab813d148614327ccc237042d391e9698e468823117c2084a678fca3e62043c013010d0fd62ac83f493fb165c4fe404d87f2013208cc0a70231222e00e888a9393094c4e449f38b3e299a2ccc59913e5282600e8a0893db03c44f6483b8bca20eaa23c77b288d3b563be8ed49e333c640084f8f8da654c20f6c1ed1f1d1e963f187a494ab0ea452a4a41869229029b8c6db26e1532e2389830831f063cb6844058492101219ac59f066904660098118a4fb1f6493e47ad8b2e1eb2a62c7f3313d3c0e7819392a97f0944a6954bb8b3e532aa59c72f2bad52a612997bc936f00744db4995803a265237ec01d0df9529e27795c8a9332d841cc950e94fb185c53e5495a2b20a0c36e518180164602a16d42d0205429e25490a6a35746ac85e4ff19fe23ff2914c01d245152461aa94650a51) (q (ReplayFast.packedGroup 6 0x181c3a5875104fa00bc0a68a67003a0a7413291410c925afc36785f1222a19c428d866713fe5b0a13ec02f0fce195cc2c872504fa1d7232bd65325f60e1c1c98ba084fb195c017814d0dc2181c13e89f718b22dc41c4824f18d65a9c3248f210f3a281a13ec6e10cae00bc0a685912d7209f400e8b912ca63c8412787650f3a21c46768cd707b64e0a32bc02f0fce195cb8c91ff0eba390c3919653174e408a32bc02f029a195c13e902316e20e24af08c6a84fb00bc0a684d304f9195eb2995e1158909f600e86070dc216441c3839317422ba432b86491e421d943ce8779178a2efc1f087d70f2e24f4476953c805f456c13e802f2c9209f40a689c30a365d02017c27d104e5c648ff82652d8e1c8c017482784fa05344e18da904ca240cb63427d84fa408c3918f7904fa408c391941f191e063c62c89f7029a1bdc288851f22a2611c26f831d0482064c68c882721d6322a68cc7050ea2187c33194b91aca245e88a885484fb09f4132963c84fb053413e8da904ca2b14481c5110c5109f69df8dd4829b053448b827d1a32240cb118dab0bb20becb318917029a09f44818d192c4636ac312c5d905ee18945be82fb15be58cc475880f04a21fa45b4932d017e23ceaa38b508c4b0becb2a8e028bb31b842ec806b16d6557463187db049e256cb9288e90f7257c22ecc6e10bb218945be8b7b071618ecbe48b6d2d662b7a312c6e1072e5314aa6872f2bea4e4c8fb9159049e1894a6c960711ce23ac483890f11e654c492745d99bb62df45bd8b770c765f242ec8adf05ea2da26edc397298a329c12787dd02fa581c47388eb120e243c479924f0fc663fc600814721ea12bcb2a4dab9b525ae417b95c92d9d34660a6890313f338943f98bc3072a2e42481c14d2c46456a314d1511d02152c2a686292bb909f60a689170cbe181c32e82fb0c3e09f4b11915b0e5a0ccc9ef427d829a197c9a6891724aa27e430389930cba18743b1861f05f6486c13e915b0e5a38946d598ff072a0e4c5b2427d8cbe5cfc81393bf2d820e1c1ca8d1c829b4adc0a68f9b04fa456c413d4c10e464a14811427d9f364adc0a68733122e59f46ed93cb200e2dc4645824f00fa1f9c7928c5923ba62843b08e430e4631ac6438d19281e541c43e8015104e5b5c7c281b080fb00ac32280490c2e23fc4819121100a09f413f807cacfb3e6c95b967d231a408ab3ecf9b256e09948c68ac49f374adc0a689170ea21d2c8ad8dd50c9200749df902318b227740c78d9329b231e48ac8c6b06023e6a9dfc2fb04ca2e445948f1f80e237626eac6070cb618849df96ad1baa0b4c14a8f1ea77f181c32d861f0c425a248ad87512046316464591db2bea611c8d387010a32323c875c67f21d54ade0a68ff7122e05344e18dd908c63fea4e1d15b13864adc13291409387270c95bc01d0c921ae44c08fc1a56e3ff24e1d8bb0c0e5a246d3862f0eca158c3709682829b245c7e089c32d720534942c7e51b524774c2c82f7277d053648b8fc11386299cb5c84d3003a181c324826517222ca4b2980711e42383c3bc814d2d95299e26996b90fca299c6d498a123ba390c74096ce94cf5ae400e86070c925afc36785f11612497413297ff0041270e7e089c314ce6164b5d965294cf270c48b8fc1003a181c3a582652ca62b148fb819522b24544aad967d23b65364b468a670cb5195e3039689160a196cb568bc11b4e188433f9285178a1ddc32b49c39f82270c805d6bb0fce61643b0872320155aee3f398590ec21c8c5d349c3922e3f04269801d0c0e1d443a596bb2ffe450432496bf0d9e270c58491152d8627fc381961b0a2a3efcb63c5550ac62e5ab61cdbf2ed95afe3a58e2ea2834504b5656bb84ca3f02b5ccdb3053a0a7c708860715415ace17a955aad5b181c32d86212ed945062b18701114541ee6d491dd0fce616417a93be9f83245c3708fc109a600748a08b1118b22dc4128838918d6616430396a70c923c840a68a07991e41ec5034f218c0e369c7908242940f1d943bc8a0727055a9e303862f18b21b84b448b050cb6322c6d386210eca4a14b3f86570eee323a8a0c4d31f824504b315681acbe2c2aa00c07318c61f74a00514189a63f0448b96a7314247748a08adf2d522dec3f294c11c861c8c5b68b772d022b7c12887d70b9223a446792ed084a5b3ab54c6e12fa2239c4758907121e5a04479c3e111e655528a0c7010fce61643b091790e460cdc8a056a7922e134c00e8fc12d3f5a7c56f82510c0e18bc37b870116fe1f5c2e488eb101e243cb518b7b0c92264c4c092df05ee02e49968b68ad4719fc358569f8c0e007437b969f13265a22b4fc751003a5a7c324898125be551c1f9823912965b0ab4fc7010ea2181c32d86212a8e0fcc7318237047210b44a58bab1de15a763808c66ad370bd4625568b85f62dec22d848b16a15a1e473971d120e23ce3db88f2acf70bec370862f0c0e1d443a596890f9e1d94b3d968396f659fcb40c70116fd59fe1f0867f11e646fc358567b85f6181c32d861f0e061484b614fc1922e62ec269801d1f82408c5b887e70e460e243b08c6b0c0e59ea7e0d8bb1f8247742b18adf0aaa2ddc380872316fe53041f08b7b25ea487c5a885952ade2de27e0c01d3176158c56f870116fe15545bb818f0dee09443a587510c0e0f84b3f86491386) (ReplayFast.packedGroup 6 0x194c32a824290eb19346d38981241a21d41648eb529e23d8243acef129e23f3232bcbab1de20c948808fcc8c8f0c9419c8fce8c4b068c8ad45e98156081e17496b48347068c017864d0caa194c01087e7040e27a45b58c630ab206ac62f87231aca063c3ae941f0bca17a4633865718aa0c7433f8dd106ba36e2103c7e7034600bc32a862f0042081cc7f87012e3247fc3ae8e430e46209c530862516f5081e3f381a3005e19543178021040e1b8443a8b7b16fe19fc32388f290eb19540d5855910f617a443a8ca490f72eac7789101064a374243ac1ab26d20f8433f8dec840f1f9cb8c91ff0eba390c3919369104e081c5bd48278712156463741a3805e1954010844f0346209c5b58c630e02319c33f8ddf26fa069c7f685211da1209e0d18701005e1954010882716f6068c3a8864d0e66113c5bf867f1bbe21d429785e90cae3cac55a880311b215a243ac67f0dc221c65bb8833aa8e55da413c1a30e0215640d186e1005e193432a86530042209c5058cb3194a1bdc4ee83e10bd22c246398019034e20cc4ce8da690671954505864d0ca648343bc8c7d10ea32aa413c1a3005e1934010872d142a27745848fc08e5b19fc7fe466787c219fc7f141a3805e195431780210fce1d740d18b7b040e2dfcc7f8a610c4b2d445b9859f144a1a0443d4207ad46244c476932911e5068e3f3875d0e460084a87802f0fce1d7401087230caa18bc0d198ff14c236dc2ac8ca517f61a042cf86b1106608120d1c7e7005e1d7401087230caa18bc9b48559194a5a8c48988ed2652551c5fd4021805e068c01091dd279636a4c2c8e8108f61f9c83d9285227e081c17e456d90f65f42010c1a3005e456c6d9865509a60bf4172925d053a00820d1c02f0c4a1f9c2b6802f03464774c2c87610e4236a483d8e81227e0a2c23d820780260b94895927e8347199c38082650ada00bc32686670346081c5cd8b9f11465db48f4865705ea21c2103c38d104e334432b870119aa19fcbb641a384ca199c3a5802f0c9a194c3f382070bd255a40d187dd0dee1c046b28b9f11465db4138872d1b4e26f44cd8b952f622e02396c2070c9a194c3b2920d0ef22e3c3968b9907b60bd42ca93092ad9068e33387010ada06ac132802f0cce17a4ab482070ca6068c121c7c904861b4c4cec99b122f134c17e41a38bd2081c3a5864d0ca61f9c6d3920d0ef2359458481a30172245cab685591aea340c2ca8d08922f097417a811520f21cb49d349039d724b12396d2c5002a41e2333c62f0fce15b4b8c91ff0eba390c391872d2ad2209c33398ff16aa092c5308b930d02167c43fc87b2375199eab487e71c862e7c451866710e1209e1c68559199d1cb63f38e43070e0e4c5d4872d31fe2d5c1ef887f15ca209c94e487fb1fe2d5c17a8b830d1a27c45308ba28e5b0e1c3f38e4307262ea45d6867f0cce2b9497a848b16ad199e17a91e92ed915b601786250cce1c04132856d17361f9c5cf872d20f617f4438d56d25ea122c5aa472d84ca15b4333802f0ca6193445187e7132235945848f6c8adb199c38085590fce0994396907b1b5217f417e8b2f05ca15b2396c5590fce199c132802f0ca6193439685e90cae5d12396d569149a34246b28b090cfe3db22f4c6530bd257d4aad915923ee4544a4a94d90d3a48346d3466784ca00bcb8c91ff0ebe18bc32986550fce1d7472187150e4655a43968991171a2e5c4e581830cce134c571887106ce09c4ba2487190fa23b48e488278b225f32333c7dd173e228c3338b8105ea2b8c97a983916aa16542ce8b9926262e4a396c7e70eba1c8c2698f1f2ad9199e34682730d5e21fc1b346579d0257740414625afaa1954392827d94b236a20a6c52108fd00be0a68591005e1894b9f827d00d631645b587db049e1714475880f0cce0bec32b466796d6093c62c806b2e7e197c631955d1c225c94039868d2d362c2a13ec667005e1894b9f827d3159199e01786252e7e09f47ef4625805e0994813915b13f2209c03589f90c82409c32f85d9853a384213ec02f029a164413e973f0c4a01ac62c8b6b049e456ca7d85d911d60bec407865796160bdc039910f18951896017827d2e7e195c312915a8bb35cfc2ec4657ae7e27e48ad427d805e09f44fc8265204e5ae46d582fb0e5909f6017814d22b635244ce85110c5236a432f97fb269a495430386bb0d721e742dd402f829a09f432b875f0c5e199c01798bb16d621c463182fb2d0121c62c892790cfe1a0463385af18b500be333865704fa00bcb2498ac8ccf195c3af827d005e0994b1c8667104f0becb324667853a36cca6a925d05aa0b246c7848d1b85195e13e802f029a164432b8667104e62ec5b5824f10e20bec58580730b860bdc4758c4b101e443a438cb6b09a650045854827805e09f432b8667029a164441388710fce61643b08b6d0e462ddc4818b7b05f62b7c12885c311d2233c97684250a363802481d6a909a62b7a438d1dd31420e2443882fb0fca390cb2f8b0c90e30e24c2c8c7309a62c343ee88732605209eb338667a016299a32bc27d029a164431786070cae199cc5d8b6b2cbe2c2c17d968918c6369c93c879d0f2f19fc63346678cae09f401786672cf60074b4f46678c0e1d2c3a8814d003a158c2aa8b770a22137cc23823b046e090430f8bd30cb6277434b89168caf))) (q (ReplayFast.packedGroup 6 0x2da40d9841516e517d61fb8657029a0bec01788290bea20dc6d9839505ee2b8c96287db272a2e5414e94f8906f0fdc8ad45f590520fdc32b814d0042456c5b585f50fb60bec56f862f05ee556c5bb87172c6623a449383390e7d0fde0a68021106e20a417b83f7072a389caad86d887ef587c1fb955b0be921d617b8b8490e3099420848499ff60a846ec48378cae0534010802f106620dc17d974504ca260c5718b931ffa0c2c06182c9172a3d9cc6482e5170120de41997451ffa10541648477303e3d9a419c2fb2c3e2b7c1858b751ffa0b5416498c905ee2da2414c657004201ac1328b7c904f0bdcae44667867e3f7232bc14d0042195c33387f3049e209c1cb82fb161656dc47582f7101e398c98c8c4a904f195c333802100d60ccc81f4667a2b6195e0a6802105f21fccb0f83f70bea0c9617b955a861700749ca8697086a13c490b847701f6106c01242f99fba0b4c7fe41a38b2a504c4fd88e5045a236c933414d80420be4035814d0cae2e6c31e802f0346567418583250db21762192d55b2efa4e4c17a8b95084a6194571430b80d62e6c3ec830b1b66484c303925d11461a043f198ff172628ec5aa8b990496165c0eb89a911ce20bc91281410b5e59e2185cacb309e567403586d90e76556cafa9151292a181c865830b1145068e01082f900d6053432b8b9b0c7a3fec8ad8021309e0be432b8b9b029a00bc22786d90cce209c19281a310510c965cd8991064a20a61ce8b92904f2e6c92488a3173e404cbb686030c52484c27a85010c122e647f68595188e403c54b85131da1199e5718667105210542d788270a5a1c2c909974490532b8c5cd8b930d02030c72c98ff01b5209e57186670b5e5d1431485190f51199e0358b9b0c7a228c5cf976d307218a42ca85011731195e01082f900d605343f985fd8aca456a0d1c415295a16bc29281a309a2140406484a6864b1054a5685af0346268c26880c9019e2abc9979351094d0be6132814c840b145c2368fe8840304544a541a3882a4dfa0a6c021005e068c10098a9029a01ac4f48b6b2b3a093c10287e331fe2fc417c86e10bfa317c38b817d064a0f641f98c57046a09743bb91e316160bf417488472f920ad4212862f2292182c23d432596d6113c9be8de7203a148484a42f9b1fe2fc481f83d92946315a102cb6b3152113c927867f040a3bc429082f8840b19fc82890df00d61ce43c79278829b008410081a3005e053410298ff16a20f7cc568337064917f63f1955b0e5e57d48ac91f729b21ddc17687ce864b3b645a885190e16147c2908657064a17f232bd4f12842471c82645fd889e373c7da8ab71e36484c23f420591e6493a0a6c201005e00840d1814d040a0e5cc7f8c01028e0f7c3f185f5095e17f2312c597195917f63858a0f0fba2c74569827f253a32b4629859f0eea26d4c29931b309e4522102d8ff06720e5c60083df20a50536927867f2c9e384c7809249029908068ad81a3804200bcb0f83f7034617d4bbe955b272634541ae842505ea08045be8b7515be1cf4c3242018fba093c2b28c9f195a2c7434580e92ae216542cb8cb531fe30020d1c1a3040200841fb961f005e0d7410298ff0bfa2d441ef931b313227c42cf86850d164a745ba987f15bd17f6010835d04020fdc01785651802051c98d98990d02167c482420580420d740d1820107ee587c102866716fd08162b28cb50cfe40446ef81a71da2147c28c8521201e18a47f6859d1e56185ca8241a3840200841fb802f06ba068cc7f82050aca2d441ef8fe4840b2df4600824f263662642cf91bb23420812100c02107ee587c56582010bea57d4909835d0c0e0c2c927867f0672432a2fac5f516fa0e2c5b645f5872e55321fbc06b0aca2daa100c02f00420802121d01306860cbc76895b11f410806121961f0fc60fdc8ca820124110fde1218a0d31320d741cec6811ff90d76c468cb0861745648fb94a3063d090e92481a3834632c43338cb4834715945bd8b7f0dd219fc8094021805e068cc5088290486068c010830b18c62dac3af87e70ec21c84b4e87e70cfe0d741f2848b17e10d7612789e90dc217d441b85a10b2a316c5f88c6126261c146b2430b83461d7c380830b0486068c3af86e1004261645d5865716f62dfc1f0968b22f25f4412896868617090c0d1875f004200bc380830b2011090e0d1802104862dac2ac918d18bd090e121802f0346628441442438042068c3af870104861d7c38086e10fce61642fe8bab104e21c49b4430ba63658ba121c1a30ebe1b8401087e70bfa4da41218b7b16ee19fc419424383461d7c3f385fd00424da4c2c8559194a19fc8088ddf034e3b4488085190a423e848018fed289649a41fb41a3804200bc31786530caa19340d1862510f627a45b58c63049e21243a58243131e1a14ab242438caa21245b5865518c6319c33f8e13034a3bc44f4864d0e660d741ad8243073a146443a8881061643421aecc5522023f341ae8f552fea47a4aee82e505d6004c17a894725bd2126b8c87e70f461f9cb8c91ff1c86318c5b58733089e319c33f90df1c263bc4301802b04de212448c90df0c064df4a2290831f9a1474b12487b8c4a068cc568701005e00840d18625315a195443d8b7b16fe23ce1f0867f20a121ee3a586550cae59bc1218337064a21d2121c74b2cde) (q (ReplayFast.packedGroup 6 0x18a468a851116c20a7470b472d96be0f945f146f586ba03ac6d48e8105f2008414187090dfe1c3c1a5835d01d6116c43d86f508f6352431492170a0214446f5834f0642013c48b46f58e121454314872c86970a0c010834b0dea45641ae87090a422aea37ac35d01d60a0c6d480211d021c24290851908f620a2141c02106b20d740758da901d60be41ae86f50ee200841a8830f05fe37ac3af817116ca15640d582830f4a4e4cc0f88019b7e371a3d2cc3d1ae6257469a428386ba1d7c0758deb0ee200841a8830f05f21bd40b88b650ac60ddc00e958b0fc61e9417e828305da1f3c06f841908fd1bd639d873d0de91dc61ae80eb1b5200843b883588f8b47c411a91e28ee33a0417c835d0ebe03ac0108deb06a204c443d880108f635243e2862902e2144c2808771122f2d847cb480186ba00843af887b02e22004bbb487b85ca61723b8c771143d1f162b18565071a3472246c7cf13c61cc20f8c01303e23ae21f8c06126c10d7607582f9122e0d7430392132c850dd61848a4886bb0be4075835d1b610a6678682991b7d0d76010891713f2484c3048621309e197c246894b06b20d4401f8131127221ec17e835d2a8e095c10487c506ea0a3a1aec021122e197c909860901d627e4af3835106b200fc098887b05fa188449c894b309e12344f489f723ca42741bb837f015a0dd41f887cf141a47349a8835c93f3613cbbb94bd05ca55fa48bc0210e120be40758db10042245c8ff97190fce5f8472189f7afea47a417a94d693d3036cb5282f5258903b60768568922f03ac17c9777136a0b9448b49c393963de24dad76d05260a7416a8d8493534f3c17e499d856a0bf24c8cbc10c7a2f0a4c7c6070cb1252e176887b05f92416513866d0ce2369a479c2d31fb9228e11e82f28f4b3524616862907b2144c3d28d2e910b0e7c169908e910304d4190487b85ea20deae4847681bb02ac06e48298c523522400c517251a18a4acf872d88fa352222dc1ab0352116a37ac29d1c391bbe172802e8caf00bc31482e50a2638fc2e6c0ad09a1116e14f8da2873f3bc49fc439d8dea1734377435d88ee5d14102d4a7247103ae010839f2e7e0d7410280eb16fa0e74387931b31321a04872439d873e03ac5be820506ba5cf4b9f802106462dfc33f931b3132167487286e108b62d440b8839d0e7a60e470d8f0b01022004001439da1ca40446ef900f1da218d428d84111fd903ae102839f06ba587cb9f80210aca1cb465a80eb0cfe4c6cc4c8657073a3bc2396d61f2e7e1c3c98d98990cae5e8460046578d02167c4f880c5144a1a2c34688e7193e314c45a84350f56124e24084c481d7093c2b28205073e0d74b9f8021196a19fc98d98991442279c6ef88e70f6e069c4838ed101d60e760b88c00840b0e7c1ae961f2e7a5cfc010820516fa0e7439d84930e1e195cc4c86812195195e3878323082a16bc15795c116a22de42cb937d2111124e5be873b06ba587cb9f8b7f0cfe432c5bf95e7309e181c32c89d70c3e48242a593e3047613d4288851916f263146238b50873b08141cf835d2c3e5cf4b9f80210926195c1ce98988caf1c3c19184150b5e0abcae08b510cae2de2249c39f040a0d743968b7e840b18bc1cf835d2c3e5cf4b9f80210aca093c10281ab0352124c41498990d023694358817112263004476859f237520a63878323082a16bc15795c1180232b42cb937d1bf1124e1918cb50cfe36940b88c010b4238649be851d1bf508162b2839f2bce613c1ae961f2e7a5cfc010820509261c3c19184150b5e0abcae08c01195a195e2cb937d1fd50816af3984f196a19fc10245f5afbe465caa94493b1321a0410243fd8e1e2832102c3231bbe069c768937d1fda1824102439f804255140108493073e0ff441b802109260e7c451449396f61c242ac8880873f18bc010839f0f0a5c4c3918a611b6e1a04358891311da124c2fa958b0cad17d6c1c859f2f362d42249c24f0ab246ec2cf8828873f124cae2844f0c5e17d43998021064621ec08288f31c1202044018885073d23ce0d58e0890f757147048657035660e45b9859d16fd124e317802110f623cc5bf84150cfe11dc249842516ea466434580e1044e397c9f585a116a123ce2fa81ab11e6008243dc5f5004221ec4828b7f25ea56945a84905835623ce254844f082a0c8ca438df28beb0084aa280210bea0ff44518837906e2dda451c563106e408a414d3692f362fea32bcb1b15be2c4c340824f0ab21ac458b89130e4623b4b898a21163d17d601085f51052228c08280c32372394a2fac653105217d423688f30cae2dec1ce8b728caf00842ac8905073a282c652841b0cae611c041849d193a143cb8b91a9214a32aa482cdb70e46611cb8993e30a1e29d47fc48f396360e7458945f59052008445185f5073a2dea2fac44f064615642fa8ca50e465c4cac48ffc8beb1a042fa48a39b6e1c8c7fe97132c5d20a620a8828892711dcaa4849316a21c24ad485af0b4614a45bf8b7909ea311a440d4eb1949124ea568a03092521ee56f8559162e20de39187091ef120a6254844f00420c8c413d4871fcd195e37c98228beb4df47f644938df20b2c21c849307ef05cc8de414d85ee00beaad91e88043053401783f70bea008423e88271ea500862fa83f70cae053417d8021005e2b7c5be847f05ee) (ReplayFast.packedGroup 6 0x90e2ab838b18dd006600c82431eca3fc4470476b8dde195cb3086090042096c0e78187233e197c17e95bf08ed195e377802122fa096c0e781872fea1cb437a82f305fa04140e68d7f233e197c22795e704fa0484903980f152611dc32b85211e8a3fdc70190bd217e0124972465784b62b2c0b58657063a3e8c2e6472d8042096c0e681cf030e1bd44cf8e8a8deb08e49324063887a018a377c6bb120200822e6cac318bd0c9630f915684fb0084c1985cd04fa00848cf81cd0dde0c922e6c27d0cbe00840e6919f05ee391c2e686ef82d609947d344a1a3da062c12c93d909410ade15b82f284fb1bbc010917d04f91bbe010825b039e061c8be86f48caf47c4924464f84b620822ecce310be117366d9949e89434db423b44458c12484a202c72907010fc606280c315f10e7e02f898720090de637097c886ef0974090402180420d7685e82d3207d0d5685e82c91e1e5cc46e1428d8d460a321a5c39118d90c969e5829f0bb10c2e7c982d305923dca146c10105e506ae20a80da81d70e34692402f8a5214b42a2970c804300bc14680210356587c6d480eb25120a66172887b06fe0af488582ba81d703ac01781ab051a3524b0f8da908fe0bec895801308fa1dac84241ab805e0a34075829903560c2c314834b25125cfcb9e84150a2e0c94c4c434b85ca556c43d430b851a00bc6d4802103560a6407597772e7e1064185432585f60c9456f80c31c523a3c76f94731b190c966c182d5073d0c2e00e87e905ee1af44c996592d290a66017828d01d606ac14c86290a2e03ac146802f03560a6431480210a2a0d6214cc2fb004236a4b9f84152256036c054817106b205c428d98c4835700840d58629005e03ac00e85031156264c017984d01d506ae017828d1b5211fcb9f414d9ce604ea017c28d004200bcb0f814d1dbe06ac93f82e5297a21ec009828386fe0aea0d5d7452c3d0536141860701d60bec00e86bb0d72392c146802f1a92192c2f88021029a06ac14c83f108ed0a6691c95c9301e0404277911506ee0de44a3834e83573a04bfa8477002644aa0a6c2830c0e03ac00e86bb0d72392c146802f1a92192c2f8961f00425db40d5830b05320bdc0a6430bac3e5db4a14829883570a3401797432c3d05361bf9458805f053401782830c0e0a34b9f84a10c9d0536075814d005e0a0c30380eb05f6007435d86b91c96192c76f830b00421c3c1469777054e4814aa382f725b20c9473988910a42146c20d849d136a111453481ab03523682192d745313100be1418607051a00bcb9f921b2e890c3e056860e805f03ac17b82830c0e03ac17d801d0d761ae4725864b0be20c2c22780b9051a0084191802f2a8e036c20a847706960d7418782a7064a5d144428832864b590c1928adf16d263245ba430f899a14442c88ed52ab600bc38780b90c0e00741aa867523821dfc2a781772e860c3c1cf82c91d5d0d7626885250a8a44521aac70f06465d141928adf16ea2d449e28b7e8697036c28f85cd23c90c960d581a926fa3672187cb6d15be2da45b78b5116fe10145bc4283864a0a34075835505065cfcbfd8d4905ee545c017830e85070d5407586bb05f60084141954724060d62141c0eb0c96194435c86bb003a00841ae80eb051a0d5414186b9004217941a5877f05ee556c22dc35902be0c841a8430f85325db2141c64b0ca21ae435d801d00420d4436b85f108b602aca14830f0505116e17d802106961dfc1f8845b08ed0d2e1a5867486ab0c941aa84a1851a5cfc6a492890dde26d21aac0eb0d721aec00e80210ca2192c1ae83550ce25dda1aac0eb064a0a340108e2f06aa5ddc339835901d64b6417d8325061638bc397864b051a0bdc1459777054e1aec01095470ca200740b989b5313239cc448851d093a483c534844503563812222cadf16d22dd406198c886ab1794b0f924d088a0d541bb89b4888b0bec558961f02e249fc33992d9027639cc061851d0a2e483c2c394991d190c9676f80eb0d720a3417d8021064a1284b9f8d490cae1cb4afa9393032a4544222984b13fe603ca3589470a591cb61ac817129ae1bd6bfa97448caf5cfc304864fa4365d0a250c32501d61ae435d801d00421944325835d8be21b5c1a843259dbe03ac35c86bb051a0bec01085dd2ff60d746c987cf07e211dc22d84a1064a5242250c28d2ff603ac01082fb0d761ae476f835d1b261f3c1f884770bba116c21e844f003a0c8c0af817102e6009406d865709525d0c413440587d2076c202445b88b605c4a6b938f23c9116e1aa9491062215e21f8c4152a8e036a1aed7fb0bca17542ee86b90d760bec01087c7069648a4055912b08ee607c1ae8545154a14a21aed7fb015644ac2f280212c3e50a46eb89331fe204ec46f82af23c90d2e17d80ad154a0d62146c0210e1203ac3f2875d0e3e47fcb8c8e4300420a3417d835906a2057c0b881730642480c84e83ce851b03ac3af86550fca1d743918ec90e3e193c3248021251248141ac92a5051a39cc959428da54a1352141c2f7057503ae37a802105061c44387870906960d74075801d05f236a422d8deb069e0c3c39683f1272618a468a8061303e0a3428a8511043e3e5caa38257318a1efc4d780d314e212849c38593177d0fc601087091a9211fc384851b083663141f889d08e5b2d9439e85570e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c83e4f6d849249aa218c3f908613d9e3e691c09ecb19b4a14495584aa25527b0c56321e93c462ee8f108b37166c8174cf7846a33da50ec0ad1439210619888409ebb4c746a44e21870a3882795c6870d12210a792d61b09da0c5c07d4f21840e1cfa78fc6a31aef3c6c6ed4c419aee31242ca8c409e3710e46f54f0f910a53ea785d4d702be065c4da4f098016542a780c16f02ba0092778d5212ce935de2d085971aed07ee18e92e9063507d60fd81f49757086c0ef81e50a190c6609895b117560c62776d0b124e11cfe39f87ce9dc356f41464c5797e20f6462b4ed3a3ae11eca18917082730c7418d813923c539260618afc85e30bc4b2342c79c920b1a760c4350f553aee87790ff2496087275ac59317cd3ace0468eaf81120092333c66706723ffa5dac47508fe015c5da4e97adea3a5cb7b46678cce3ffa74bc73b0e7a4322568cad108fd397e2cf859318810c9e03583271dd9397611085269cb304d418c4e4780e24c32721cf03272640f45254885849e221221dc43b0a9538a676d834320b1389e21b869f09d5387670e94e29be7378c8238df31e5d38962ab8cf09c3b164c2cf8c1496bf2154276869f089524864908f0896b32d7c613855916b1222602a88889c3340fc8218737208d385e00d813f0a12129270ac23d1ed613b2709d0c50e6e4302705cc010aae2fea700c0fb0bcf26f442a41fb83f6179a6fcca4710a937ce3018abc9a230034af746178c2e17e46884deb81f613c24eac9d50b1d377e2b08563179d376e01280fb22dd188e31194689bb303ec4ed84ec9baf0074a4789da9bab148c6d9850c9b9f3b4c0d38de093af275c9c848ab841e22aa6e3c3b30cbd252e4a58adc9b870c6436d83ce9b7f48341e64dbb8b6243fa6dcc5571a0907ee0fc81fb1c5136ceb74852c9b631c642ab81830a8254a449f4dab9f520cf41958ec092972c1c4a58afe94672abca7a8a329b531edc93d476d80e21db26d0cb2f26ee2b8a6cec2571115365e12585c89b1f32d42d08c008ffb093c3fe4d858fb61d0a6c1d3f10b4a483a6bcc55925d935c611e8239042d34c66168557184d34a6b628d2908ba118c6f94d29a0ea117c70343c586d60db41e280a5048934966928d2887ab50f41ea96e3185d0f561f183d51a6134de65a83e3180134d62988d4a9a530cfc70e82951eb9349e6ab83e31859349619f82a1052e36ea68ec2971b2d2d7e2b1855516bd2ace559852a9a331a3447d4d038f1e1e6a667d1c316fd285e3ed87d70fba35e207dc0fb142d31b602c84f0989f382c14a8f4c988f5c5c12c812127660722545c1351cd10a1e00e821f21fe43bc0b79415050e2a2a61ec7c30c59308e6938d290e3635c25e9c68d0d16313a5e1ccb9172233a45948ccb18b2093472e4a6794ce153a5dfcaa52db90846108820b04892eb67d2832f20492eae36d93d6878b09141e2964c97530cac19f8dd305423f625d3c2a11bc52e869fb8cb297330904a684ab98e522ae25c7c7c114cd2e3614a82a121ae484c7a84b838c7a1ac25bcc63d2315266e0f2858891470074a2383c91336228a5b2d105063a06140e44a99ab62469c0e44145953205125abc28b229e4dc46e24b0987d66122569c0c102192b16562831b2d0a39f2562c3cf1eea08f4b4280209587154451887c726892ad62948ab38442262a552c33f1f852a6619f832b1fa9299e3e387cd0b7529869e78e810519047eafd811e94b3589c2c1898a949b49cc7408474949305948fa4a3f80e257fa337c66f20cd2856107903a940f0a2c6e28777140d282e2e985dd0bbe53d491a4a0785160a248a78dc5002600547d54a0387b20f94698473f8ce20f0c5598e688b1f1de42c746438092185c321433b84a228fa194c7db0e7d0c9e193833b06523aea193cee1064e3eca4ffc0df0f4527e639492d493ef02bc74b49e985923aca4f0c0d3019626224dace4d23c926be0988e56869732641a58b7281ff2154b0d80ff089523063eb88c1084d195e1e1865682c31c840b043f187e22fdc05f8b129303406481884ad20892576128842692971c64977494793c248f2499d25f2a9d245e2ce941a920302c425247e58fca319a470d8532af22e4c1ca8bce91bf1f6ca7c47a58f4a1352455c15d041228a4012488584a2092c56e483387ca0f6c5f9482987b234da413c3e507b6308a403c6830ed249823f2c3e517e11e96a3d94da8f07168454c4643a3de190a3b8d48f2ce9151e37d870b0be100be2948547005d1dae1909465312d1cb672680d68deb140c294405b80b660fa1e5c01d23a61f1c91486d7079507c600a81f08ddf2c4405f8bf48d4b0e3c5d146578ce21e0a13ecc8b0cfe323a010c1350639006601098330e5a008412d83f30f86006400e938b2eed0066396827d0042475412d917d233e0fcc8f881cf0f7e0f3c00c93650615006600c827d00420c2c0e6816b0b9a4e6c9238521264a11ea273c7e922bd128634b82fb301e47921aad0930a6242d2121c261130100660109833003105863e3871f24510066377865f089e579c565984f0042073437a827d04b645f48cf81cf1afe061cbfa872d0cae1a1430d96610be6181c304876b020a0bd425086a502c211dc273801922b606640b5831d06aa38540408807113e513cb6440198cbe113c565862f033205ac2e680190486300464c94bb1961) (q (ReplayFast.packedGroup 6 0x105420d8145089a155c39991d704b250c437082fb0e26491c2f69185145606dc53492491e6236d46528ca918be382c64983e30771113639992d704b2475c7a781c9030a3e3c0cc82fb020a0eb43899247249217b48c28f3114563d4c0db8a691f920dca0a2c521082a146c28a870f02890dce77e8e0f1f8a2a9c04041b7818e4ac20a2c08f23ae44f43ed873325ae09647a781c9030a3e3ca1883850c161b8417d986d028a308c0db8d85125a23b41b996cd1f9217141258c1686e730dc4a08d60836f155c68282651949051604791d730da44f4399844f03320bec08281451efe387477e8e0f21b23f14b9885ff1ea2514c909863d21ad051604791d730da1f6c12c9431070a06642ab8145036e38746098373144906de04791d730da096496b8f4f28620e1413281b686e723a44758927121e5f1c3a041b78aae1f6c3998c6f1946382c38c81b73115051631e8c931946164c3408f0722963f4a09fc6a90f0d00be120813f01f5008e56d8373004600742bb8fab005e54043f48145074e1ae42c141458fd2194432583b506da1ae48e989ae805f0dcc7d586510c9615dc011801d0fd20bdc29583ed0d7200bc0b281bb03860e9c4da8477089a148c26d8929091a29a40a284a118b512362808779091911361b9802f038611dc2bb8fab05ee0fb40b281bb136a0e9c0ac81690d721fa4328864b003a144c24d85b709aa35dc2268a67087a12644d2444d889a004c253860f0bca3f5224dc165037626d4c1a814d9cde5dda017c3731f56008c2bb82f70d720fb43f483b5149600bc6b58cdf24ae20dc02881e526dd00be17b80230aee0ed452583731f5614ac35c83ed0fd21944325801d08ee00bc2918db3149e1434c1a814d089a28cc0f28a28805f0bdc0118577076a292c1b9849b0b6208540178a912355126e23b82f7004615dc1da8a4b06e63eac35c87e90ca2192c00e8f09155e6054226814d129616da0a6d8350ef2053424d9148906f436c92b46f5857a5dda306c3d307c232021b9c01d06e61f8454945778caa52d2295d2d3106d0dce294852d003a0bdc3f483ed0c1a0dcc1d983a70a56626c37a8501245a062ca1889930112023435e802508e2294472693911b3a3d9c2bb85b68a5700747f5864b0d723e7492685f11c5e3b3488a877d25ae14ac23898cc86e7008c30687e905ee0dccc0d83b529661cbc6c98e4286e71fa47f5865506e51836328860c86e7008c1da83ed0fd214a42968feb0d723e7459d898b0db20dcc2d8947f292642c259dd1b307a23da21b9c7e9003a008c7f586b91f3a194432583ed05ee14a42968b2308ee0dcc295850d0b6e56eca9084d49647460c7314adb8fc20074549c7a312d72714bcf494ba5b220cec3d9776905346cc56d8f688a8b209ca0c44a198ca303c1f28cf886e70ed400e84a10ef20f443e7914906e639bc8db849501b65dda295cd7b2c621432250c5a72cb614aa1e8d17506da60d2157ce2500d5081635d9114829b081454984ef21f900be09d8e62804700743f483a1075a0534011817104ae14b429486f5005e192c32886b906ae3bb4a32820d23a61c1c9ea41738e32617a017c7e9003a11d435e86932bf25e22011c14d0fd20eb41d083af05ee0c8c1c2844f003a008c317864b0ca247a44ff802f068e05cc74580b92306036c90191e509424274ae080ad07a213442c8830b055e20042a28df3104e20cc5bf482785a65d9a2a2c071313a53cc2b28cc71eda209c4148c48855f0abc3fb85450aca2b7c572827315c1151659d896b16450abe4a583e5167900be00e80230ca2192c3f483ad029a27fc35c83a10a5a14a437a85010be216dc017918308ee0d5c2a291d30ed500be7889776804705341d687e92f3e11fc23a80231f561af4920918123061a4ca3e802e829b1fa47f5814d02e20abc12b852d0a521ae42d38a4f1af651fca498d70829b1fa47f583ad07420ebc17b83ed0d723ee47858ff12eee61ec26a814c9fe30eb41d087e907da3fac35c8fb91e16398a7dcc7e907420ebc7ce924d1f713fae23f847500ae4e827f4c7d70b913f7eb2d89d89a670f641f28d3292d709cc58e42cdaec625ac166974c952746dc1c182410322609454945778aee14a400e8477038a022404693d11fbe37ac248850b0be13f7ea168d7a9ddf05c497344b7896e12b47774fd980361414a134727a7261c9a109c0db042640ea7dcc3570e7e53325d6cfb917593f563e7924d08fd285606d803f14293a0e74185889757077c10d4b3d92960f6459e4103814e040a295cbab0a553f3e1ef83e118053f363b49600891b1b542464bf387be0f4c5f94f1b8012005478d4fc38ab234227d0cfa100d5282e9678a0b28813e969d68fa51ad13ed60448a2a968f155c5a34c3d8f8230f27d9c7d30f25299653296990b26343a7d5d62917693ea62ce859f1805058e0e0803f0376058c3964fa5a75a167c6244fa18aae2cba7cdce970cce01aa452d04d1f5a412c8169055114a3cca424d4811349059e11c824102ce072a14ec849053a0a7c7034d6593961d843268d64886f10dca684f939f2607dc7cd4edb9f263b6a7cdc32d1c9d3e4e1968fac9e2317947884a7f8faa29fa4b4c39712d13e165c795949baf51b46eb4f798166521221dc72b08750ade07c82b685e319b417844b38b2212ca7bac26320653dcea24973e84bf) (ReplayFast.packedGroup 6 0x40e21b9c1c9031220ec5b241b78516281c9234145828a059422581b7023607320dbc2590896051498a816501160214445414f931226940e541458f0e046c0a7844b028a569a0a7c787022e112c12c8787010a022c04781b728c2176c95585d70baa0bec0a7814506e6145c720848d1ed653d41dc91d90c4e636a1b9c01b0396062c0c4831d077106de17d8787011e053c2258145036e14741ac83398ebe3e6a0dbc787011e10740db81b90a2e0ce48ec87c1003a0dca19cc787036e06e4225814505f6023c0a7875f083a021412c8117067209121dcc75f0b8a1d7c1dc955d21750ee632397c486734a9405a89a504c225d496f41b785f61e1c047814f0116112c0a282590396149c1ac801d131206dc24b84d6836f0624110818b030a1d7c0cc850d0bbe543419c8fa7036d0ce63af85e307720ce2223c4472b0a1cac8ec47878896006219cc92106721e1a225c94b0236252c045844b010a09640b2888a9297112c4a0c16504b228240e446a98b3e306a2bbc25905f60e9c17a83ef0aed112e22581c3003a05a43548415188e06ec12c917e8d530514225851d0386007462387a902d205644d8816b0376096417d86a9129645fc4b383a70766371c17a83ef16ca25045ab874927ea36d4ba3496784b20e9c17a849b06151aa622581c3003a311c0a2851d0f5205a40b585170376096417d917f083a0d741d98dc707de01ac7d38a671daa1aa4709494b828a2efa3bed42123be0b043be85869283341c9d5457789364dc456244e5a88e17c2235c4e518b1112e00e825908d607240c292d723ae3d3ca1881450aee010451580ab089644ec1d6891f13160c2c1d985450b99112e0a2825908d6475c96b8f4f039206142bb801d008228ac05583ad123e262ca18844b061611f41d98e81059a173248fcdc316c9112e12c801d008228ac05580c90392061c96b91d71e9e50c421185d30bae5434225802113160f241668c5918ae4f7a3ccd77710f644322bbc46b2515142634689f088d70eb4235449b848a04d47bc446b85f6023c0a7846b0a1e06f40a28199074e0ecc2bb94610bae1e643c287e3093614243d1898b0f8e47647d34799803a045c4dd85b68aef007423581bd04b2133c0a6c2f5022e0914246814c829f18240a7446b875a0514293808f011606f412c819905f60ecc937801d074e11ac110898b2aba01ac0db8fa70a0a26c44d988b1015215dc3d486a98ac230a22bbd05505a23a7a0dbc1b7155214262f1955d21ba3bfca678fca88d70964284891f1365051630585210a3605140e6896708d603446be446b85f6182c2908145039a023c0a789670a36145420386a908d61bfc1a7860b039a259c0458259039600744c480c90312061419083f30f7e527426b446b92f609640e5818503125b5c0e6818b0476023c04580650dc2066417d92470e263cc48c285770f3230a4235978d0f06319c5d095e48aef06dc2bb87871f4e0a7c98f4799831625d49fa81ed131115deba385768f0f3e7c8068ecf1e4e452a354c14509a5053ea2d8f18828b146c2908145029e1aa40a781450a42182cb399460829f0ecc0a745eda0820cf477a448d83d64fa20a7c3ad029d0dce8ec98db06e6299a0a7c14f0c161c4c3a481450a36145429082fb0c161c4c36785ed2a560e143708407091a0194042808b203611ac2e2cec51f4d11ae0db8c29188211ac61f448d8c161c4c2f6825925ae12320a7c51b0a4217140a746a9a9520344a1b45c5b0da07848eb811b132915de77e90cd21ae3f240939456891b048412c94370082032451541b78cbe3f24aae90d6829f06dc0a743738e56561402b84910c4d06de28d85150a4244f411d823d23ae00744dd414f84b21bec3878701028a146c28a85210c160bec1b983a70fc6371c246814f0aee3f2476291d931b650c43e387cd0e56015c31384cb21a64b8c0db4577874e096424d8b64829f09640cc82fb2aba01ac78290d521ae049c0a78fa70aae2054a1888c30936512c7e8448d828a0bec29085150e021c3c37d8373083e371c1d3848d2aba01ac3cc85770ac2339c2cb8c0c8aef066477f90cf024e053c40a91b5118615dc24d8fcb0d960c34a4b83b72156132c8ef92de8aef096451580c91d35123638785210a2a146c0a287010df60e9c246849b1efe0ee4250d35323b1126e12c8117004112361d3825928622d947bf83b9891a0ee224ccc890b2e2fd2235c63b08d61d12246c5610aae2a72226c59719550ee61dc94fd0b2e5af21dccd4f0aaa35ba1b9c60b04b2451ca309374836f3c1c1968fd2828b148404791d70a3661b41b981b7028a148420a851b0766023c12c91d728623e941d6808f0dc20bec923806b24923cc46da8e0b1a6e32d465883b919310dce290808f23ae146cc3681450e1e1c04035851b0a42023c8eb8515227a105417d844d091a0dcc1328c98891b0994658437386e609946004373944a239c4178265195a0f7cb2241b7828a148404792d704b2475c7a781c9030a3e3c20d8415089e146c28a860b033212340db83230e125d547d282fb020a383c5c68372836f023c96b825923ae3d3c0e481851f1e0ecc389806b0bda46147e48a2b036e3102246c1450a42023c96b825923ae3d3c0e481851f1e105428d85150e021c3c89e806b30da3f24226ce5f1ac505161d6860b0a42145428d844f011e))) (q (ReplayFast.packedGroup 6 0x4df480e412f803a003c12e807b00be04bc1d48c41042a045473b412f825e0854100412f84ba01ec17a801d00be003c10581751cee5424096812f07ed082e007825d00f6057410589b120de31ba02fc07b001e144c12e9151076a628c26f984702ea26c402f93ff18af311c0904c4180f6587c73145c59cde0f1c059866d2af9054e22781530a2e148462b8c4102a6148428e844f001e0bec2e2815d18de0344063801d0f5255d4b1788ab2bd931be12e801d1ead315e03d82fb2e7e3b243f397db28e2611a2e2c44f001e01ec2e28175075e5cfc1ae45c584ba35fc096812f02620bd412e811507ef189cbbb4153889e003c03d82fb02a6311c32f83af07ee2abc0ba818f0de90fde623801d04ba05741fb93ff041228a438143f782ba311c00e800f04ba3d5a0a9c00f1a52113c03d809700ae3d8a007c00b007e0bd4731800f0b8a0fdc1f7807b05f65cfc764872318ae05bc2468c6f0eb2054c28f93a304fa415a637c2fb18dd315e03d83f7001600fc01d82f50b8a003c02182fb19262dac0b78c5716a1324e01f85631cc5315e1ef8c6f2e6d17ae03d82fb16e2322c635817b0bd5312611d82bb2d6a624c6ee834706d600822e2c5c51891189652587ce8b8b002c01f80430076171423f43f7807600fc17a800b0012315cae483f7221a171617a825d05f6171421a9777057e1894c2743f785ea0fdc525977687ef0fbc12e908d0891003e007800b00120fda62bc03f05ea002c17d8c4918ae31bea6a8c6d857e5dda62bc03b221a00fc17a800b001252bcbbb4c498076010c23b4625857e19c431246f98df213c2623c11b1d15310608d8e62987f59bc1be86d30be127364e6907e987b046cbbb483390661352611c6292656152a60fc01d00490e4e1c993ec897312e48734bf3807e01ec068817493bf194c4ef4bada35a42f25d4c16f043201042924ba7a23204325d0c09900312e465a180bf1859143636a85bb0a192e361989580967b16d410f4291a8ea31b41484b3b801a005404a4adb875a0262017c23d005d2b161b8828a95872dc46468c6b0ffb1f6c3fe4aada3be1362119c3710465080603d8200954f2e4467696cb29ce339254ecf2131252a4e00e8f00949f0afc15d867121e5292e33882be947743fc8f08e6e9467412471141f783ee38ac74c41f79db239940fb904c941747ccc1a85b694131ee4ae744238c12108a4ddcf4b2e6638224d9ce590042078c3bd8585079d2656851897583c651624b3c4cf0f5125460558b9c9297384c85c494181a2023a490cf2d2e663782047c255011d20ee02f8196904f0da401047f79f3239bc7cc8dfe81170dac04582448f0f61446b4867f1acd195e36b86570f9d183ea6d83c8842328ec30787a0830b50d41084157830a055a395d21905e5189eb2398911cdd12362468c588c4b1934b958dbc86e7189460040b5a42a44b2052c0b506e60292059c0b3014a19c47dd45d7988a2fd4616863d18551616a8b90a30bca00822bbc63d1b61074630281d089cb2fcc62b4307a12e382418390c687830b247c643738b0a129212cc0b3026a0f04894408b81660f04a5b964c810b04d4313407b86e6022c042807b02ca096408d888a86e7250403d42efa21a3432047cd71024101ee047811b00f508ce17787ce836f2e9c821407ba2fa023c08d807a828b0f0472c40cfa266139203dc019003a023c0a2825903320bec0828115036e113c23f84771d02187c8c980cf02d606ec0b48d811c9a45fc4d284a9008e08cc21e83b305ea15dcc27951706e615e403d88008af30b141698f808a130cac19f8dd286e71e1c1b985cd0fee0a544004373975a0dcc03d832f1bdd0dce5d6807b1b91033e047811504b205140db847f05f611dc30f919326923a04227801d033250c40e491d70af2033c1d683b305ea0fbc1b98ab511ae1e8c284882718ad1426556969318c6045cbb941b7811e04540a2825905f614240b581bb02d205647268d810766371c17a83ef1a521cac0db8749220a20ec2eb955d1996316465c82731e91175e886848c836f096417d85d7091a24840db8b571751175e035955d1996339462c8cb91f4e175a490c48d1ea60f7c698472b828a0bec6e38d290a1200740dd8259011e39344d2804702d245fc2548199020a1caa41dce8110f62b0a3c3cde700f64072395d01900f6378a284c14504b250c40e481870dea023c00e80cf23ae0bec1d68dc705ea0dcc14490a3059a142237acd29289a1c0a354c7011419033e06480cf1311175e3ed8f5e891b0f7c5fa414d829a0ae62ce86a8829b44dc67c41179b7201aa047c14d003a023c12080f101e6269408b9222811f175c00e814d04b20ae40c48f4f039612340b5808f0116007412c83f305ea1f0450591ea8573175c045814d12a2007412c92ab057222c405997768573053412c89510bae022c00e92ab00360bd4a2083f30f7e0bec04798330cbe1bd40b59065069e569c38881cb064208eca4e83cf0572545461e85f08deb053412c89510bae022c00e92ab00360bd41f987bf23e260cc04781450e561bd442497768deb2ad4a3b96d72afa1bd2395cfa71cc5191e5018c2f07b6307a313c0212d0a160a284cc83189a2fd42848c8a829b00742eb81bd04b205322f1cfcf0fc9175e00e8c468b8b187c9b6449791f241fa225c7c10f8e53749a943b99cb6) (q (ReplayFast.packedGroup 6 0x68c62d807b16161f7c69880bd024e07cc0cc8003102a230c12885c311d2249c0b282530fb6013427e86bf12d901360d18c5b00f62c2c3ef8d31017a27ac036804c817b2814630406d830208ac11787db024e07cc0cc80031036246c40a82510b8623ac40788e511b623a4493806d08121fac05e848702164aec23084df0ab501b629c81770e2e1f6c2e188e9124e22a423284670c6e0194118974f04d62922026c7170fb634c409384f503e6066400188191136205c441881518b601ec58581a304a21f7c2e188eb101e239c45a88e9124e233c47889eb0a8210ac1cd85b918c20764061911d0982043c036804c873707cc0cc8d3100062054461839b229a23021cdcc6718b601ec58581a304a21f7c2e188e9119e1c5c2a0842908561f6c698812703e6066400188191136205c441881511ce22d449388f113d613dc0ec88c10dce210c2428679097d076620494170fd61d1c07181d9073620e2118c5c311d2233c47288db04ee13dc3b388a9045608c429c857513de11942428611108534de032911c9a6305940d18ef292db1b0c27b874318be0e1476148c183e606640018815024e316c0d1807b16161f7c1288c6709fe1b1c46044ff918613fc3b388c18d0623023efc59d0b26319c2d68c608347068c2b0806a8347113c0d185630aaa2dac4b68c5e83471f7c6338c630ac615545b58c5f00f6094c0b28723031660345859431277213d41288065034631823efc7df0ac6155438085b316d6317c12981652fb650c4a31852c9a2f42bc4fb4ac58f8e1f046e28ac49a0f1f041b68582913b1f9c1d4889c99ef039c673c7db0ac201d49804cc7a3ba6284a8346c9847209043644a158482285481d803925ad328e29191730a4d324e5c7854a98af0cf481f4c498036002c1598ebe95ab0da456a445f88be4df2620c3850031024e02b846f01252fce30f846d0cb52dbe62384712f492db61f6824484030804778415580f60554a9040978d7237aa04ac09500f6025a567c1a708be2a5a52ed0612301282ec0c8f1893eb2abc028800919ee083c6e649ed8996451a4e6c1c1037626d24e4ceb92fe91e7e3cf8cf4936f56dc2b2966a933f1ebc4c1cfd925f124fe3e09614924300744e6479faa862caa2ecc79f0f3a392c2ec48c7847a077c4fa486f8956405a2bcc073162512de3048aa089635fdc25b8ee709623b8a255c5791f2e0b1416984ab1f0d211610e81e11525207600e8eba8ca3105434b843508ea13acb2886510c9656ca401cdd11b921e346e94789874e096c010472b9e720cbc78a46c98076072a300c07b001e39da2aec03b0aba02422f5c23d03c61caa2aec1b913910f161e280208aa71f5c2ce911e89bf00d4300915287ef0884a1093aa80470bec01141b182361c1a0c8c18b00ca60f20afc7d714ba057ca0e415d82fa06443eb8565049e172447488cf2c12249c41193770e2e0574ac395a307ea40dc9f780690bee522409397d28323159403883992c7d0616475822f2525057e117822b04624ef20aec17d0aba4ed20a9c553273904be3ee928324f903d63f493a081e7019400c405f801e00740ae89b100be03c412e807b01e6004c0f08e710752260c73140f385ea097407a851d01e503d617a825d01ea147c07940f5803a003c0ae89b101ea0fbc17a825d0a460614624977681eb0bd412e851301e728ecbbb405f82e203d408d801d04ba03cc02f939881e703d417a825d1b9a014c02b81e3010603ca07ac00f003a057412e80f5018e3d5a07ac00f003a05744d8825d130e4ff412240f380f652cc1da40f19d16054c078801d02be003c1c2811505f6322c3ee807b16e2050412e8d7f1cee33dc9ff853d03260fd464340f1803a057c097800f04ba01ec0788d7f1cee26dc17a83ef27fe031c5f98cf7023614f44558191189211f41da83190792194c32680f31fbe1b8a079c07b04ba35fc73b89b7018e0074455811b08ee145c67b8bf305ea06c47418d1681e3003c07880f31eea03d411e811531265dda0d8c07b04ba35fc73b801d05ea26dc9ff80c7115633dc08d84771c6614845df81911365057e00783af02e2057c0d8807b025e0fdcb9f989d003a26c41a6825d05f6137c08d87a90bd66264b17859f218517ae96e89ed25f1137e12e8c56887b167c75043f78362003c00e815f13620bd41a383a102a6050412e83850bd6398c08d830b0532428c4cf823b087a5b4a0d8c3af00f6587c17a83470742398c18583ef214659b4a8b90b7016504be0978171025e0ebc17d81b104171f74b1041b1825e311c007801d02be06c428e83f7069a0c8c0a98c6f04760974082917f019200940e8804722d506c62c8812f07420ebc40e800f02be0fdc623820b05ea0d1c191815302820e140d88c5318021a341f289f1196a16bc64c41b184ba00744d8824502ee164403d810503622da45b68b5101020fac346824b10062464364961f130e27b450584de8d931c64a7d88e911ca21e449388f706ca24fc6c286c90bee1e2437941b18aca093c56781b0903b01ec17d8b7b196231cc2b2824f0f9653ea26fcb5107b22dba1fbcc47041604bc1a68347075e0c8c0a9807b0a3a144c40e937d1bee372c6fa8dfd313a587c301852f10de512c4638844841704bc1a683af0646054c082820b0a3a144c3148c4706464df481286031241082e03d961f0a3a) (ReplayFast.packedGroup 6 0x17a1e8c757068e36f44d78777068e04c44ff90ad135e0f4432b4353868e04c44ff83ed06a60fbc6ce435386d6022c4fb923f05ce358435d984e80bf0d1c130835307520fb402f8e59197a0bf26ced105215a1ae45654a09ae4a18ec5044d93a46e2e4a6c3c2532069360639193b89afb1b84a514d7b9bbe5c52233c03d08cd179eadd85e69adf2744c3a488b84a6222a6b4c131007e0d1c6c34277a79e61ec13b4d678996605a312d4bd05ca004c562862497e718245f94d63808654225c8cb9105a20b5482e4b919d4a0b4c736487b817e2ffa377c5d7017e1bbc43d8b909a330fac68c4d6185e218926a7c5ff157934de27880109a630bec00c8655013131be1698d3098af03ec2764bd387da334a03bcb3f00ea01dc5754b6985f601ec5bd4b598c7a323a5a5c3af0cb1085e12b82169477458c503c11b14b925d6623809088a7113cbd284528a7b420429e821290f718f45a0486787da423411946b3a3be61ecc1a8b4a893752acc1a91de88cf015c23780948467003c119897488ab0b4cba6423384ba0bd41f7801d04665724359800f05f65ddc08d88011f16119c4338455096e3df2119c2fb093621ec52582328d671acc00782f500f60bec0828a0707420ea432f8e8b12ea219c08d80d1040257241b48dab060d281e359800f003a0fbc17a825d00f628ec11d89752b922b14a2091e910f615444d1830b16b2281c54f83e5036d28ee17a800f04ba453c4bace8b02361512359c00f05ea0bec3598e8b0236219c32f83a923d21512433c11b05a606da359c00f05ea097403d86b30016006cadc8c6f0152219a359c6b3001e0bd412e8e8b10cf046c29e97670f2f0dbc8a746b39d161acc00782f505f6046cb528f8b057e52bca6a97628d6708f411d82f504ba37fc7378f8a893701ec005801b2b7202ac7ab400f90ce126c53a80f107de0bd412e807b05f61acc4ba8797001e36aca998a3b247e53fca3b4a3b811600824bac3af074219fc5bf8cb50ffa31da3fbcd710fed1ace53a849b10ce03c48228ef9067a03c477c904505ea2f4c153825d00f61f743598913121223b48d28c5716d246ec2c88a3b12ea086a5b4c227049e0b845b44c5797a61f74359891311da1f94bb083af2376315c0fc989c90cf0bd424d8bd314ea03c41f7825d00f634dc2d985910b5e3a2cbb081152cda22f493d87a30d021c3c380810b18b662647bf449b94ea0a9c1f782f504ba0bec64e8c51268621944768893093632cc69b85a50b6616bc6558bff192e120c3d6449b85f632741538c512686219c34887d71d160bec62883eb30f601ec08a966d117a51643e787150f7a1d9c655983507a24bcc95385a7026a126c28085a3228534de1f782f50f4e61849508a749a630b1475b49e9834e27a253acf711f1527a64f48ef890c34cec430400f977e047c00e83ef05ea097403d82fb0262003c4d8817500be29d404248f991f2341e380907e98c356dc47489270aca1f6c72a871930c64f9a62bcbd32e392ad6bcd8cb49287469443b894280bf097402f4ab383a6478a547cb83126e313253ac0c70412263429e4a71871a09cc15249798fb225e252cc0df0f4d29261b48f8e816302c407d84a2946f0b4c8214005a8a6001403c426b8cda09aa3c4c3ad0f11194600e86509427311c96e4a0b988e576a4ffc7cd1a0d024e01e809293df311c547469d988e026215bc69d056d27ae1918a58850f5c14143407d853601f24c4c323156525b61918ab481ff26f407f491b84c63c92460c0391bb122ae01f88aa915300746df480787b6201a02dc61f00b5220e00e89fe90870074b0c483984724c2c07d48198496167c062962d2375205e0b28ec2902b27dc15f47ef830a4f723efd59718b108c67f282308e530aa41ec92a28de3352473146e78222468c51b469f8e0a194c3af43c18782432a221c02b0066367a21fcc571de5009e01380d521d103d6277869f09d610fc22182cb01e919e6a2193c281eb187c07a82fc8c6f16c483944ff815a007401c8dd709fe26244f24205840a54d2308c055012918066de80188b73042c4c5455b988e282a29cc04b0fde515227fd6ef28de014402989e489fb177c00e8729282a1d8c18f44f78ece165493144df8f9255acab344c1a306006225fca710b3a3ad2242d54710d21f0c75f82fc88270aecbbb4035806a05448e88412878b094c0e581cd078a173a233d029058a3e0a232d54f2432085a215c253003a42a48588eb323ad10a6129801d0436087c8eb80a903be00e47574409811a196a1e2c07b003a00e44f095928737164c53a4003800631621a9c0af05e2292c6de4327803a265c4e0427789d60bc4276426b85d25dfa118c353064d076635f843083470a5c05e405f80be18020c0c2652c3d049e00e8a1282171b5c1e240bd817a0b541698e34817b3cdc1688e3c80db50e4035404dafc2318a001cc5b03461f7c0018c670b6642e2001c44f18b6068c129807b1616059412887df0b8623a44678003009a01ac47288db00da317c38b827718c2169c85c406d98b6094c03d8b0b02ca1f7c3eb8d372861013603d8cff18aa256462f94312bb23b0a001c1f3033234c4001881b1236205462d807b1616068c12887df02ca113c27a8127017a0134035980d18be13dc0368c6709fe1b8437885290be6451ca30935880db1c042d98526809b)))) (q (q (ReplayFast.packedGroup 6 0x9a41c98b5b17ee0e54607816b1d510e4e766826887130e24612826907262c0c17d807b186e29bc7678b5a87270e24134839314de33dc6124393871230941348251141233dc61b438987260e2458182690e662fdc75d8b5b0aca01c446f84352f96466c6038241101a30743979144901b0e6438c970102f609ccb01439387263aec5ad4393986e0e2458182690e662fdc76e82c2871309a417d8c3700f62d6c39983892b6e23a44938bf71db225e21c4c07b16b609a448988ed2b6d09a61348c3917ee0ebc76242e38ba617544ef42718b2229a4566850108761de2134cc3909a630e43f382e3183a09c45ad8b0301b609a42ac8c330e4628e42b187610dee1c246128c0f120a0e2471f426984d230dc1388b5b05c630740bd87dd17ee0e3472342e384e20b8c00c8c4716450b8e1388b5b049e09a461b8c390ab2158c6198c252726454468a977d3156109427a8c35186230ec53487670d16504cb76988511c909c6c198c3884d330e41718c3904e230c41348ee701e60bec5818251184a158c1c985c91fd2170c3d88c3b0b220bdc60380e7221e2024c3091a5253e30821c9c0f305f62c0c475880f1dda0442138cee701e630e413882e3b0662d6a138cc391dce0bec5818251226220248d28bf714f23074392880d104603a417b8c070d220b8c9a18271055257d41c08c21186605dc1bf85590726303a53cc2fb14f22c0a773c2fb160630e41d983a916b630745fb80711dce0bec58182510d321a5c6038c312fce4bf48984ee785f62c0c61c8bf707662d6c03883a9183a094477385590ac630cc61297d9186244c417d8b031012469453cd7e714f13b9e61c83a9183a0ecc5ad817b05f62c0c5fb8071070a4fb4412880f1dce30944ff8eed81ce29e2773c2fb160630e45fb83b316b601c41d48c1d02f60e149f68825101e0944898826918613b8e2ab97d09db31ee43538edd18720e642b2912c9d9f093c5044a6f9d9a29bc5ad4ecd87322fda537cc2514de309461b863b0e663b3432f8ffa94df01ec5818cf7186e3b3c5378c0e99ef094417b8bf719ee301a767d11118761f6c03d8b030ac25044475890f0c765a8a75dcbf70316096c76681cb04ca3aea766cbf7075a3b161328c0e9d7705ac6074571846a15c275bc01d1f0a187c4eb4eb597fe2fe457c825131d93abe3df83cc9d53096c0c4952e9d4b10943d5413380f600740c5919d23b2072c02b8a7302653a7e62d868118c537565c9868117353656676867f19d12e9e50295588dab2e9cb1941038a461b546ea405980b2040a33cc7db0cf121be185886f0275264e00e89932819362e6ca82d31b153a6eac88e131d524ea26afc4f10482154269ccd390aaa15846af4e99803a376a741c5af2a592d363e787792ab11dc62a58d4881af00fc06b877095132a242d0859716991b3eaea96ee8d9b1b3c3668e2e9187230cafb47bb9dbe3f0418fc0ab27750b0e12887db00e215941cc956527ba4d543dd822f04564ef2131c3490116557a09cc07b06921b4c3f183ed05ea04e41b58e830c16098c28d8233238a618418f841b082a1dcc161917f2eed3a0e385807b07da0bd409c83a90fc60bec1a486d304c608cc6238ad084c7098c4de80f7021504e61a486d32b1e04e41da94ff102939de0828f7d270e2004a4180491ce33c347894e6d8032397e62382fc9cb711cc00c4e438ab60062720c607244d38f62d9831f8da6095c3f183f330c20d249ab831e9c774464be84e3799722ca413f8ce89c6b05946a44e3380f6059410f98d30852298ca8f91769c57046c00c4e25a69e24ca2ddc6750b75388e20a8e2c896312c419e90169c27014c9d44e0f8312361a6fed80f22c537de3038e4b0be137d612d94309be700744554de7803a269226bc51b09ad035e06b81bb038239325c7cb8f27c52186280899a8d4b218447144bb89763cea075c0eb07321a92075c0eb179d31066238c409bc35a4c67a86831a25377e00480131f6937660b284289ba7094c03d983b0112023481d888a885742a40f0842a9b9700e41068e44836b01cc12688e911d6208c40781b5045e27fa6e3c039240d28a651494b89b8b3ae489f4dc38cfe49ea359c6b32eed36fe3aa865e9b734d4c3168a589b6b0f7c6d9c1471dad25ce34b89729b3f36cc79149619b3e258225dce3709763d2a6d9c293053e3d226d8c293053e3d6a6cfc293053e38ea46fcb031872237c6184c89988e484263cc7e10eea38c2566d3b90a025d92547c0572a3d24161308904942f285c6478c8b191a36c458882511b66095c6cf8c79191246ec47488eb10f2243c13e9555122a5f7c54787b90f6e3164642941b06fe0404370873918d637fc0bb8171159a0d92644c1e304ae16442ca821b19120594a1085192e7e1e4481f4d9f9b6636c45888251191e285c6cf80b91b6a3fa4a0985c72e7e32242c8906c9b6b322c4738907028616442ca8279191136ce6d88b111916323c97a85d69b6301ec5b8824f2e7e32346458c8f142e09f42e488eb121e0bd45474d9f991e322c6cf92811899367e64787691916367c7d7867d0b3a0bd458883db2611367e17a8b1104a2322c647827d07b629fc9638c85255a3222556d54f15590b0e4fb82c29b3b02fc61549ff849a4c5a4d7c1392441195e03d82fc87a31f1c89c435394ba5bea02fc35307a20d4c33682e92a2e) (q (ReplayFast.packedGroup 6 0xfcc3e0864f3066007474583d502ce04cc0c3416782ce007412d8e8b0462061c1ea80131b9a0824815418782ce547c745416784b6007474583d5138202ac185825b039e061c0e6919f306638d40b3816b0dea3e9c290866687ab002c6e3424980f607342b88e448267004c4e0865f00aa04cc6cf97468463006403d8a732776398a0b3c23102ce193cc19807b0cbe00648278a730dde4eec732423182ce096c1f987c1306604ccba383d51f4e00640b3825b07e61f0411884530076092430886e688a718aca1c43d5b066193c32f825b02ae05ac0e68ea91e6a2474832944105ca147c190416787aa5dbc03d8a733066193c32f83d504b625ec17e86472776059c28f829908a622c43dd8e632e8e258416b8db08a3f096c1f987bf079e114e0b5857087ab60cc4bd845304b60fcc3e0864f306625ec1ea807b0266147a1eacced07ca3032124d8330c9e197c0a0825b07e61f043e8897b00f600ecbd28e450c224e440e983d508a6147c62c8b2919963394606955d0492173e1c795a28a3f147c37483e31602309c2eb8c2b0aae5f2228fcc8f072a2a348ad44539a4e01aa1eacfe507a904ce0c581330aa108c6118816504b60fcc32798330cbe01ec118803b2f4a025402a801d14e62cec4cb81d302821f444bd83d51fca148428c851f08a622921eacd57185a168446e423184b60fcc3e092310c9e60cc32f897b00f607342b88a731d5e173c1ea87df1e6a47e492382308b9f073400e85cf007240aa22eced71d8e3dfc22e96108dcf01ec88096d71676073235fca471b111a96c3791548d333f7439e90428d2301ec4d340178012005c00a96a51ead1a3e7ca89a488a701ec04a80550cbe3cd422993a28c2345f430892d48c730624ac7462b84b63aa46c4955e8b7302240468f6e8b0f06ec0e088148af33924033455f9dc20b9453044b7afc6211a0a7c01d04b6053a02ed88900ba44ec11b823b297a006462387071c7d0f2e34e8018874b146c5684077967e01dc2bc8b728737094c0b29430868b062c99b4317a39e38c2188c55517c509c6bff9804840b0bec5f9413d8b0e55ac1a240dd873632542ce8cae812f0c8c2dc9438809f013c06e8171040a025c239835706b22b541ac8545001d037602784152d4a52340208205023a45fc04b883f01ba09c400e820500f6013c23686090a3a143c1ab835906d604f40cb4271809e1054b52948d0082081408e917f003a037403d82fb08e618243d48019075e0e8432c81970c3a09c4c674205809e08140b58473075a0732102c2050d761ae402784150082564c32584730c120a3c06d949300320f2c0b88357074239a2102c205009e1054bd080da840b013c20a9511009e1054102801d012e11cc236844f008202e4304862f06460d5c1ac83af0742111432c8acb0c3a0c4424e843b0ed6143c18b826914d10c5e7028ef51e8e430c0d38d4e8623577c1ba8ab0840b013c20a804102c3564c185413d9ece152a04bc1610c12013c23683a5009e11b430480971c4e63345a540978c120104027846d02c2025c00e84cb068a02b40b8835706220c5c09e9217137a149c2d3987d230e36f42ee87310409025e00e8deb012e0ebcb3043a580820d641a8891b099602b4777428f8082359a0b0c04f08da608c30d860905f619643e187cd15ad013e027805ba48a0104304982b051e215402d8891003a18aa027c55f00220e94020804f096e197c30087bf02c2126600784ae82c30bf4bf0856e809f2b1c1d2924500820bec35d81610932013c04d81ed83c629ea027d2a705f61ea402781ec89330eb4ad341edb19e200424c8a8900e6333a0b0c2f705f62b1c3d48609228e4914a2c81610cba4d3471891cf30de07b41ac83570742290a0f6c51702e207b48f241618c120ebc0b0945106b118ce822878b208118ae0c780fa874b156c1d280188adf548404d8ebe874b156c1d2817106ae15143048621096e486cab18369294a1d5c3a78699002a48ec4c943a58ade156c30494d70a8a486c1d297f48adf156c17d84b70cbe0ebcba2455f8c12198a147d82b09d507c60f8828e877709443734393afce215c53843899da20b4c765426984ae4daa12fc74b222a37da030c62b00c2097a12ad0c30f1a43120eec6bb070a551a0ecc1d9127e1d6a0ecc01d2849060e6238f56825309549ab801d27fe211410f4109a30a0424329864d13b1042623f847d08324fea05dc2f730f5019e0338b5b04d20e24619855f0e5e0bec5818bf700e20e4c12692c3103e232ca0584f5104623a4412880f22ca10940be87170e66273c46f94fb23363a742c880e1047a301c08483eb017620ac3ed96df025253942b786bf077618cc31c8c3511921fd489e81dd0ba230ec347943e80cf1cbc17d890504d21ccc3f489790c5e019c8af88de80cf09a45fb89790c7218cc320862f0e5e0bdc60382fb120a2c0c1c9838918661c5c033829b13be30740c1940f0d4a21f443b86910d1e234c491895925da076481b49df80ca0e9c14e497984b61cbc3f482690fb60bdc6038bf7071230cc4828f5f183a0e9c1f94905871230cc2ab82688e5f0e2461982690aae09a43998bf71dba30dc1c9838918661c5c896892d11da1cbc7718b028e5f30dc1c98269071230cc38b873317ee3b74896892d11da01ecadb8b5a87271cbc1c98c1c8e5f09a41c78bf68727) (ReplayFast.packedGroup 6 0x7665b98159179a0a4431e863f179e07645dc429185220fb42018bcf129a061a201c18702b22f343ec8291070a1f8c1d08ba30e32100c17a8b850d1a250c139890912461abc3a082c90dc2517c3b287a288072bac14883a11746100c5dc870f092d0a4614898ff00ce092c0ac8bcd0fba1f8cac58aeb0c922f3c0ec8a39177201dc95997c31d0e4f945c297e3178d19260ac958b15d61f8cc7f806704962f343ee863d12ae1e8c3d48bcb0eca1644c4589fd2a864c9c2408bc709de2e1224bc159179a07645e78aeb0c7a1f8cbd080672fe61f641c289570f461ea45e587650b2253244fe95432b461a342408bc717923b045c242918e1e061a0ecc7011342125a0acc159030f2e4c1328b7282b3061c17d8aeb03b22f3c3ed81592f361c3c03386fd017e360c5e5929b07b24fcc5d7415985f60a440ec8bcf15d62dcc1d08ba30e320e145e887db04a2061c17b83ed170a09cc42f8baf0c8e05c49b5859102b1191e06d8e6285232f440c387e905f62bacaa380db0522019a0ecc18705f62bacbf083af0e12019cb1d81d917a20a4605f83e51cc9061e3f48187256635ec1d7897e830f1a6435c81870032191c2388bc709e208e441081878d32195409d86b90c962dcc1d086491746061c34a8bc7086a5f2c1488277170a09cc73846958caa2f3c3ed82fb15d6094434a469996e61fa417d8aeb04a2457c5e38647075e0e845e7813b17461f6c32481870d2b171c47291a52fce21d2324c7e90e1e008c20c97990a1e10ec441464785f62bac07487e92a8e019c17b80bf06762e14c648bd1054e0aa43e28bae830f26842c884bf1a2a140421d9421030e364c20c87110a45061e25f818727c117762ee91150b1d188e5a38b488c2b02acb5b46119b160b541688dec8be7006c0558ebe8baf180c2ff90ca8acf16cc0b290728a4f1f8c9a991fb043e41cc71282f28a3f046c06d450b87120cf47f14327b06601aa0aac0cb2056094c1048155064d141633686711b79140e23d8df10fbd13fe325940689db1e8cc4744eb988e3ef2223c6b91bed0ef639086490d290dc60dd81c104890dbe0dc8e128597007478d89750d1e37e2121cc47211908ce9488755003107e63e791dd04861d720d4c563036a57aa0d0c0d30089061e3bc956e82b31c6421388e910f2249cb8f82ff280a1d0a07ac76906020f5c1de400580f6001417a823330f603dc4a88c432b72219a002cc3d01ea08cc07b82f504ba01ec17d80050c5e2c1432f8755075e00840ac80f1131631646258b6b18c61a3412785632ac9056611980f701ea0bd40c38544800b0bd411980f701ea061c166893b10ce0bd411980f701ea061c1f780f102b20b2c6378005251a0dba002c80104ba04144a081a913da50dc18585f3012e069c002415981e224ec433807b05f61a144008c6f03f207cc4a081591efa5d649c3841116e2322c64181a1111907e649d80f110ce31bc342807b05f60dbc0ac84cf319e47ec0fc93a31f9e1f945ff8b511ee20ebc543856686df01ec7be93872ba64df20acd4372c4e05620d4d7591ced061eae4977509e103d661e82f507520bec32f83a701ea0b340acd73f061504f608d809881eb0e9c1d4836f06e25724b90830a812300744b591c4806727dc2e2989280233a2c08d80910a2a00cc01e801d1476119c52e84151fe6222404c80f5002260cc81f977b2e8d024601980910127311c74581c31d36105451d4091988e119c07a80110122222476b903f2086047c70c902908ae061a048c415006628ec7454033812203d4008875f0a36148476b87010a2a477401e801d207e3f7482081a9006611bc02b84470126406c0948b60806703d400880910ebe1484019409181ea004409e85210a3a311c275803d0122056482044eb82d63e6a0acc0f5002204f4290851d1fca1ea402a8f35196a411c3c59044827b119c07a801100673b5c8149043207e115c01940f581ea11bc20a8473089e00f400e813d1dae056404484eb09da13c434d8f6b20be00ca275c0f502b211bc9e78473003a1afc62382fd07de457a0acc0f508de311c239803d003a056494a816189da445c278415981ea056400e803d08de10640b08c4708e60244b0f80552ef50586c1489bf0a0a37aa0acc415188e00f40b09310827b03d420c846f082a311c01e801d0a42145c09e815909d603ec6f594d10d3613fc0ba965b2302129227fc0f508de007401e85210832145c0ac8415188e05c46eb83d489d7007401e80f508de04f4229cc4723f905662758c5702621b7a09ec08902b21a3c62b40f5807a007467585d701ea1f343e187c908a6107428180950026014445d9559023613fc09e4503803a33ac2eb80f508a6107430487c30f9a00f428b806d012a046c52e835311762e9c04c4453807a27b456089bd1176114c293850b0a0603ec5af445393da22ec8a387cd007a145c36f851f0262188c46040f599d6175c01e801d01ea51842ea8467003a13acc118deb230e375c5028d1081eb00f426784cb1176114c2758ddb0a4e141407a94688baf33ac30589ed1176547a28fd1d9284e0324367445391760b2c42a8a4727510f5689a97768463586c27686d10da600ba019d03f0d3200ca036c35900d900ce82190291fba08c419b80330c2908c6821829f1fb901b67f2875f00d9061e53e904282cf1244b0d413384b6))) (q (ReplayFast.packedGroup 6 0x5762332d3d703c61b6c1e444fd8ba613f2313ce9513d5171611a85c48a731b5c54c43f987f214e22ecc627048904fe355813e8b8743e454545bd9b6219922d4c2391429157630385d88a4f078446344fb803a1572067c01d019d121e34f8d64886f177c21b416380f6058a0a2c2350289096611a825884c30984a76437384c22122158c2b11e3d0dc60028098867707d4494806685c322041ab41df817e2caa09cc0c50af103ce07981391b1e32d460081df19620bec58e82c186764ca41168a2d11cd077e09c8cb501e64e34600413983be04e42c89860850b02fc94b815ba4ee4e0209cc1df02b632c40798c0102722c7494e83df00d6093638794a28273077c3f1825d095e003c17a8c4701ee42344a892210272528a0efcc7f02b632c40798c0103be206464c41df98fe03cc2d781df04ea0dca0efc0f318020f640ea815b041632c451288dd11ce0504417960d017207d20cdc1d71cf105b6b3486fb2865056e0798c0102da32b40ad83df00d605ee3ba85a5143d056e17d8b1d02b603cc60080db017e39820b6c2fb163a056c64c80f31802167c05f81d702da3db4073824c82db03cc60081d705f62c7405f824b07be0f640358c7f22220dfc5be8c7502f62c24126415b85f62c740798c01017e092c0ad8c9f01d24e04405880f105e23ac0b68cad06e6622c0eb96570b861ecc41e81ff07be066c035911116f905b63f087750b521e9a0adc2fb163a1f8434b915f05ee314c0b697fb03be32b43ba815a83bf03cc60080bf04964cb440788eb1012236c39487ad18fe12043bb93c710a905b63f08697141e25ac1af87ce82b716a44b940f3941e095c0ad8c9902da32c40798681196a63fc0ef807b05ea003c00280f716fa314c623824f2cba0484b0f80cd018e261c35b41df81e632d43f1815b193205b46588681163a463c12880c305c232b493d91bb1aea60e43db86890d0e239447388eb11b622d440784c7098a4f0c2308e890bf200b4243822d01ca23fc27d857281e7056c64c816d196228443eb868303be0f841ed806b18fe0dfc63a80f3075a0e145be824f02f6279c1bd87b90f6e1a24343868d11d223ac48b8c5310f2243c17a83650d6217ec58e86c103521fc2079c15b193216743eb816d196203cc03d82f516fa28f462940f3963a03cc88e41df82b632643419044836b0944964415b82b632c40b6c1b510d1056e0ad8cb531fe05b406880f1167905b60ad8cb50b6a4d4cc7f87e30fba1a9c12b82fd02da07840f181df2eee0ba416087730f9d077e17e85b526a6283c069820913a2149c17682850f9e037c38596ae82db283c10e821b01a6032c4e98141070a283c1228371130e2df41fa8ca682b7095c33f869518a60bd458e825102b6077caf181e302d9077e128867f141e02e406980cb13c229fc64f810120c609140b6cc7f03ca0f6c9638cac82b71a5462982f5163a09443ee8257141e2df40ad80b901a629fc9818c9f191a1a8c0808d7709de35fc0ef84cd0435056e34a8c5305ea2c74128867f0d4e095c50786991b8660e490f89150d0a1a2c1ed806b193e31fc921815b02da35dc2de8c8c8d3316442ca827919591a5633f9281126e31fc48981e311da1a5458e807b28562df42c8824f23751a56346861929de02e42c8934085c3167c2c98c010b5a32b20dac2fb163a06d464c82510fd20bdc62980c301ce4cb4404880f234a23ac1bd8cb5231e32b42c985c70f620b8415382a926ba31fa1bdc7d72e1506d617b8c53036a31fc34c85b1259a0dea0dac2fb163a1a6c34a81b48d371a6c2d881e305ee1fa4134934111ae59b402f86bc8d37078c3f48a0f27ae4ce43e4877b09fe1af2126c2f718a506d65be82fb245e02646468385163a0934b9f81b502be170c65a859105ee471430888bd10011a661e983db156a01aa34aca0f02ca266434a86371cea31fc1e9889900d51a563248a0f04a605942d88105135629cc3f497a304d23aa417b806b0c6e004463f82bb1312557c63a93cd18a519260b285b1085116f6b9f820b282223ac407849700e64c0c4ff80b9045e3d840a0821f018616c47d7449796f62df431d8b7088075d7c4c842ab96f62c6c0398c8a83b309c4c018c58830f37344ba415983b22f440ac8bcd0cfe100c57592f500ce0aac5d7876907b64c242c884bf03ca29ec0c342ab85562e140ec8bd102b22f342018aeb25ea019c4d08497056616f42c882692682298c78045bd83b22f440ac8bcd08062bac97a80670b7a60d417f82ab170a095c128867f23922454c1c8dc311d22e4c3db868b10f25f841bf941b178e2f3c5d181010e7255cc0bb8dfe8b7b125c1558b8503b22f440ac8bcd08062bac12884bf2956370c34584ef178d125e0ec8bd102b22f342018aeb25ea019c33f94c3097e2454c1c8b9316e65f84a9c42ab83b22f440ac8bcd08062bac33f868d05564a04a7782a7175e530c25f440385ea100c0338b7303b22f440ac8bcd0cfe2e1449b92811212242c5d791a5120e078c24b8bc701de4d0c8c482a71746530c1e7940906fe12fc3b28bcf17261ba47d944978806019c0ec8bd102b22f345c29281175e078c2de840300ce07645e88159179a2e149408baf03c62dcc620825d0cfe3ff43cb8c472ecd0e7e06380cd01ee0974a618dff31f61b8c4c6839e880707645e88159271a2f32148d6ab06ad) (q (ReplayFast.packedGroup 6 0x2c6c0d4930310d621ea047c08f17fe04a46598b6907ca031c26980f305ea5a841828c5118c62394443932318fa0dfc63983911fb9031e0948cb3011e2ffc1f280c716d2091c03d80f11dae05fc1d780f30aca109a063c08f17fe04a42d08cb2811f3a2c04782f518a22da426980f30aca093c25787bf025232cc06880c7019a045464b962f03661bb47e688e518fa4694ac682a7173a4d0c64e408f988e03c40948cb300f6007417a83ef093231444a0808f01ee58bc4a8839f055a31f2094c7e30bce2ffc2d698ff0b66090c00281290932034421c86e28bcf179c6318b6907be051cac580f11dad1a3e88485951955180e3e98247060a15943e54427874231cc2f38cb30fb61f2c21345e7ad1e01ecac58a5305ea090c0078005022a61fc4a895d106150a0600480130502271a1ccc5650732179c5a243998732180c6aa43998aca323c1cc915b00e20bdc662880d1a3e0e84316c26519d9180e1618c8e8bcf00148ad8399191d177634587dd274904f6c19813c8b97281c9dd45799cc6553c18544fda4e6331a26fc6af09731d7c079431b88b60c6a259c07b05f646c2255c26900b24d02250c5e729a106460c88ad2890b1c8c38487e715ad0d9e39196768547171c9788e7885370a8c14d8366889316bc2d982fb03be2cac06d82f7197616bc2d980670b4a33cc3948cd90eee039c62d82512946341c288806b1cc65ddc67391af055e0a9c67198db319257320efc5790272077a0c1c01b001609740c1427993961d820d9c591095206cc13c98ff0fc6095c9a9823f0892016410e81e12ab2306425944498b2206cc13c98ff047e4d4c00e82570fc612a4c69821f1c9a28743d491fb08921c047128041061638cc7b94449a6a647ec80b8e2509550ef61cb80f284f306cc25480dd140a0ef211fc25703ca08fc13c43bd8b2206cc25480dd03ca095c1bcc2790362095c00c823f80b2086a0d9cfa90b22167c5fe877503662d4444a989d049e49645ff960711d2249c44a80f308921b843878bf1072e448c3dc888c836716445fe859f00f62be411f80f30eea0de48b383bd17ea158417b81b317dd0ef6254807b047e0ef428085151c16036c25c43798b222ff42cf823f0eea0de45fa83bd0a02382c224851517590de62cf8bff0b222ff403d8af9047e03cc3ba8561188a0de422443bd8eea0ef4224c7e30f410ef64dc94b10eea162c11a823b039e0e1411f80f300f62be412886e12b3212845fd41cf839e072c044868e863347f48c0803d00aa0092165c03b059509c620a82618b464b42121d58b04ba090c007421180f627320b0d39f220e166207dd84f157102be3f1821080bf18cc823405b84c2121202cc20f042a4d5c0b8801d0412059401f81b102c2016c05389d301f626c4455805900be11f488680af16d631642b196ce815f2efc13087271d91017e0b080af177e017c53a4261a17e0cfc81f40af803a00fc107821526ae016c4d889d301f6016405388ab02e205841048165036209843f3874f015e29d2130c3b500d60d6c9c99513090a42fc7018f452e92424427a860304e22af49bb88a680b70584107820902ca05c400e803f048a016c1da8195131a0dac0558bbf0db20c2a02dc20f041209140b08165036208549ab817128121f9c130851700b6589ca6997db0b06371441d847d221a2efc764848480b705c4a04831902c22efc02d431980be0c6202dc1652812083c104824504c2145c0a0803f042a05c49ab81610fce5e8402d846d308e42bc3a785cb082a27240d8803f01b23784bb380f080b718240d8801d070a016c8a38005248a198c51480cb1336160c7f98bbf154e09c49ef82ef85a63822130c261015629d2130c7e72812083c104824502c205940d8821502e2007401f8f011156261c75c8477000a09843a78a75040e24ccb15810284c3083c104816503621c0c23b8171042a148c1109357007e589ca69875902060f3496091df26b63afc5df8bc282c3083c1048165036208549ab8171003a00fc2908519077a091427e94090fce1c0437b87050eaa1d34880847f08923c044558eb90eaa058410388a104c105863aa801d02c234a423f874d31f60bbc31687c9224e137c268910d0bb90bbe00e89dd12e20bba224c01d002602b405590af13363804c7d854b1f7e473c22444fd803a0ed40ca898d019602b4055886e877b146429086e1041e08240b281b1042a4d5c0b8801d007e090405389d301f626c445580591fe611dc38183bd076a38d43688f530cbe5fec9a692910d7213f492a46d181e6321c5b88a6d18b10ef6107820902ca06c4290801d014e22ac3818477007e08549ab89b113a603ec02c851928121f9c88082ef077a0bf22eed56b1a190bbe3a687550e0a00744ee8261222a1774c7d84d105dd1216ba4903f1c0642e485f90b30056340a0abc25302ae01ec1e284848d9f00746ef44b5895229dc25a46b78a2200ba2eccdff1cb10bc611e82f10b061762357d0e51c42456a307c25119cd176ec57860e82db00740b642e38bb60b8a161c63d05851aae34b8e98815f02bc6b046a78fb22de21e8c7bf07a1018e0c9806286a7046c1a9469f84761e5a2d4c07b0b51149e11d8526814b445405245d38236460a21bc5d3086d17ce00585f28d371954275426b8d7209aa34cc00515b5051611e814484b308f412c4695800a) (ReplayFast.packedGroup 6 0x1d04495890f24fa0944076417f82fe356a076cd590b9e356a01bc1990106181c0948b6f188e0074a3180650c5e1ccc3aa87090dee052c0c880ed006e06d664b8b1302fe3242076c6f70e021c243a587510eaa181c00e9463246606241c0951d0c42015496982eb2a0e2774707877f0ef216dcb73403783520e1c7f3915b1fde00dc22880ed0a623fd428c8221146906a60ff8b3883231afca684083832206a40b5812912ea01440298c47013206a4644918102b206d40c88b6f003a019431781d5010610b449086f903fa36dcaeb817100ce07fc1c680bf1dde394a0ffcd2302fe34820fed15b217a42fc81f99070f1a326a0eacc47036a460409481a903223bbc7318b6f027662649c980eb1dbd06d60d48c471ad63a2c02c946c835306440949463188e06a41d083af159606d48fe8bd306ae0c840f194a306a615ec19d41b583220eb40d4c3590321069611e82391b12334a0c8c12916de311c032862f034a06a40da93cf07da075408f8cf5165632ec346819083ab070c6b58aaf19be3ac445d41b5a8c6311c67781b5038635ac557883717a6078c2918f69177d06d608f8cee835306940949463188e18bc0da91fd17a606a455188372f4207940f185231ed22efc532879e836b0694a318c470c5e070c0d4c52d0b22047c3cf41a582522dbc623862f0cce052e00e806519ea2cac0a5817f19de4f3c35f84f119761a140c8c0e7077505fe074868b0775052e3ee8c5b00ca05644ba82c300a601540358083085a33c4666838d12f904a601c8e8a819b080476b40c794ea030605582bb2d6a32f4c0e408f80b2480a026c08f1636030465980f1018e0134079812916f603341d087fd18e5049e2ca895c819b049c0948b7b009a0332094c12717fe095c0638171009a03cc1d68ec3194a155c8ad4127818e2ffc093825702e20134079808f16360e140948b7b1d8632942ab81cd00ca1b52094c08f018e2ffc0938171009a03cc0608cb3163615941c88c7306fe31f41ed8ed7034a1b52093c0c717fe023c58d80b901865c0c64b40c797fe01340798c63018e0e5c1c58b7b18e604460b28ea8818f03046598c6307c2013407986e9011e2c6c12880c716f615944b4859519561ffcacc8c731a2a3292063c0c11966318c1f08bff009a03cc0478b1b02ca031c6558767036a325c2d88ea904d231cc0a58c7c818f013407980c11966318c3748bff011e2c6c12881e50b4e0d14acc8ca4809b030465987d7011e2c6c12880c7192e58bc0d980c306f603c44738bff10b6241c02682d9276250ec1538cab298631f2063c111045a031a088c127018f031c64e808f1636030465980f117fe1f5c12b8111191604a4a7c85630aaa2dec65283b3102d04462d880c11966023c58d8251003a105496d84d1017212049c08809101e22dc47584e128261094655894f2626596c51340c7811e2c6c0608cb301e22ffc2d8801d0222105496d84d104c212446558595018d04462d880c11966023c58d8251191604a4088880f11d6504c7f48cab0aaa329424788608253023c00e806513560aaa093c0c1011e2c6c65980e101ce03a46288c9d0d461a3c0478b1b01d232740738c510d46038409391091955049e0608cb30fae023c58d82510b8e239446d80e9193a039c6289379257503c62d082c0818f1f9c12b848700b209a423298ce809b32cc1f0804c8183031c3548c970366023c06080c7024e60cc04c82ab1c09030604785b30b5e036c0638bff1636325c060801d306623e4047809905563632063c0c716f644440638b7b01e203dc5ff820b18c604a41ef817f225e31f463183df12f60e9c8e287a918e651743ba8301089a3eb20bfc08f1636094464b81b301820a8a094c08f018e2dec07880f717fe082c0798b1b04a216442d785a5192e32ac06085c703ae23a447583351cf25a44493880f02820d0481b8191194903de0b285b3085103c60638b7b041603cc0478b1b19161584a0888e5110e03c464b85af2222318c07b816504a64dac63e98ff0b5a0e9c6558c7307a64e7a07bc0c716f6023c0798c8b0ac203c464b911118c62c6c105941111d6203c473882f04a22ffc12d83df10f6595c33c86d5270232ac1168065193a2cd40fe823b02820722078c0c716f64444631808f095206cc0798c8b0ac2031c5bd820b163603c45ff80c101ee169445c8caa81ef036c74640f198c606cc0b285b30bd9031e079808f163606642b280c7192e06ccb1988e9104603c4a6280f71916026415597071c0a16cc0bf40f7811e031c07980f118c6027c6398b1b0aca58cc47288b7192e03dc6528d1527265df46558425193a120c27040f781e253140478b1b01e60664105825107ea56640bf86e12f4103c60478b1b01e615940638c9703661e14191870f01e203dc227812900d242e485f937d0f3641c428790b282534f9c1d08c7281ef023c58d8c970366066410582ab223903c6079856522b6023c58d80f30aca031cb1988e7105e325c0d9825110d62ffc0bd80c119561b540eb81a503fd031e2d79799018d03362fe80f2818f00740478199018e033458d887b17fe318c1ef801d011e066406380cd17fe03cc0bf856504162c6c128912f18fa07540fe91a12821033620a85af05fa095c3f1979b31fe0ed4897935723f65e848e28e570e161dcc06f8aad2395031e1058c8b011e))))) (q (q (q (ReplayFast.packedGroup 6 0x96c1c2807b001a1d14041892305fe3e3c43b8b3b01222c349af9431162d024600486e1070a0ecc079825b074e008c001800b001a1d1449688ed2c65020e7bf800a801b01ecb58818b28622cecbd28f8f2ffa4a44763400b80460eb41d383b3070a01ec035800b18b22c2c62a87192dd5002e1d983ad00d60024370802305ee0e9c1c2807b001a2ca46658cb90e32039c139800b0e82248c49291a510ee241c47182dd06c61edc15382c505520b2417f8cd70f2a4884676400b875a0ecc005400d87660eb403580090dc20bdc1d3838500f60034592871901061f6c3a04083874e01ec1d68b2505ee2c84139825b070a248c497887710b2503c1528b2f00ca50c2006c06b196e039c307400b8fb601aa004c009075a008c3f483a70766096c005825b07660e9c1d6802300120bdc3f4807b037a29cc59d80831cc5002e73192d728623e9cba380970d721e62004c3ad0006008c17b83a70766096c03d800914ee036c2d49593286226cc4c5809080130eb4001802305ee1fa41d383b304b601ec00485cb2a42535c84e809b28621aac144891f13163e9cba4846a801301ec00e89e122ee3914bd28dcb047a078c4d98e6f1316032c00e830b1f4e1ebc29687c70f9a0a3c20e85ba8007008c17b83ad074e0ecc12d8009001600341448003038606f401c803d016103b634986bc81630bdc3f48e6301063e3cbbb82070fee61ec52582bf0f9e5feca3b835f24b202c4076844900ce0f7c22e40ed896a0ee475180bd05a60a5c19e82d1267a39ea058d77730f602f466083b9091a0a5c7514083aeee2e4410382bf05e25fec04b806b0e6e3a3a02ad5172cda5fec35e40038106000c06984a90082096c0b4943105ee0e9c0048289001a008c1d683b323ae4b5c2c2891f11ae0154ba384e51efe2a0c80e405580aa25b4048cfa706150156166934d0466495463c8e828007020c020825b02d250c417b83a700120a24006800b00461fa41d683b300f6036c50280031f1e293cc7d80552b96491c11982cd0a05000e03d808301b6010412d816928620bdc1d380090512003401183ad076625b4a3f80031f4e4d347a9408385ee008c3f483b3010603ec00580908107002c01182f70766020c048d7fb18d9020e0b48045083e0bdc1d383ad01064d6400585b70f02104a041c023001a0bdc1d38169008a107c041842104b650c41d683b3043e328c414810a8107096ca1883ad074e0ecc28d8f8f26b2042a011c08300460eb41d983a7012211fc0418023075a0ecc094947701620bdc12d81bd01d904a604187e907660e9c1d68023012203ee0b686bc81231fa412d801d0c961ae46fb8e4b240223bc048924d08961444a1898db011a2dba041c0b1075a0bdc3f483a70766096c07d864b23d21ae42ad846d0a7204a4900808326b2105403d801d28621b3c4c5814d03be052c7318e391b220a542e6414b8832106c20a850f0b6e0f544ea41298122146c84c40fb81620bdc12d80fb037a1fa435e869301d903ee05882f70fd2096c27380fa8217398c3cc8e0b0b9a178c7c98ed6810702c417b87e9074e0ecc12d81bb0a2e636c041977681f711f4bcf86bd13c61a4c99280ed902a5dda058c07b0162105420d959314e902c63f483ad0766007401180b1016e491ca3b844709ce11fc23a935b293602345038982816f16bc04840b180461fa41d683b300f628ec06d847f00aa1ae490040839cde4ebc40a40558b6645dc0b298d2806f0e5c8ad40258fce09e200dc11b063d005600a803928c6311c06d825714760364a498a6320760bf4c7f918109f606240c5983324e62b2c0ab925528fd005601b8c4728c639cc4948055004a006c00a984f1352128a00acc4728c600dc739892900aa009400d91fd002a00341d9814e80ab311c23894cb29aa197c53980992af66032012c037188e0074a318e731252009458294d50cbe29cc04c955130fa20c412d87e7132e3904b054025a8c600dc4948e73188e007404185e515961c7caa88025230261f4abd84a330524f3c96980550fce1f3c274906f07da121a012d463004a00da041d463006e39cc0419273097602c4329864d240a5dda058c03728c646ac4948e73188e0074c279551004a4604c3e84a52af6128cc14961f0b4e0a4cbc383ef07da482c4cb84ec804b39cc00e808d0112009405b97768107518c01b939301064b4ca7497768107518c01b8e73188e007404186530c9a1ab45138725230219ac3f38b4c810700dca3189291ce6311c00e984f2aa2020c1d080b123020fbc41b987d2416537a058c08d0162417a041d84f28c600dc25d91ab003a5e1c14980f32c3e1cec4fc86071d25015632983a90e4a22741be842d0da62e6201bc1290106181c01b897500a6015402880ed01f61d5421640fb803a613cb3080fb080a0e841f783ed021503b60948037188e4604041860716de0074076984f1e2e04ec1ae40ed825200dc62391fd01062dbc31787550e121bdc0a5831d21d900de041803701da263c30e86072cc2484cc27801d03120e041d1922b0386492471e855d00ce0d4c0fa40ed810600dc4c7861d0cbe02243039661309e2b2c0948b6f003a03b4a68961b03220b2c6f58e150482240470b83ef075a45d4a2e40ed8106181c623801d02522dbc01b984f13ae1b84032862f035206d41ae8d5d0c4605fc1c787d90e32) (q (ReplayFast.packedGroup 6 0x10ecb0f814b024207d4017843682430974a93961d0241052e3aa8055131e05cc28a843b2c3e106c02e861f0c0e484c01384a9002a0e8437f8a41003a06841c286e10c5e586c0fa82f504ba07acc1a83ef14d2482c0a598ce83eb577c558976703fe0d5425e837483d709741f78317002e4e5a0b9c7550c0e009c2548015019f2b4402a405d8eaa009c254828900a9009e02a8755004e263c30f805d03ea613c50984150c3a181cb30827302e60d2400e8ad100ca46041f78e3107da033c0d884db28fa16446af84371562577c07089fa819f0f1c45182fc804f07d41a4817300aa192c13b801d0c0e0f441e681eb047a074c06782a705f660d41a6832300ba113c0d087550dc218bc05886bb0bca19cc25083a1275e14bc20a870f25b2134405c831f0b2214440138477084a080c1438279313a0a8c0388aff160e24c457d42a385460a941698da4854b5d4c54a42a385a637ea143ced71b9e069c2068dc91bca225c36588c284f309e41f28565169d09e62b280f300e20f946b68d2b07263322101c20304f20f945a98b5d31922b7213ccb8b15ee63245ed420384062b7457b8af104960a8a101c88504f221941438203105a20bc45b88e7297e2f6c5ea82a38fae166a143cb5326862d7213cc835102254ec9c08b5c84ef007448880b084e705cc0fa83490c0e188413982e5019d09ce02a805d082a14aa10bc3a1159105ce3aa81f500ba085cc2782f700aa05cc1a681a1082a09cca2c94e084e708c42e99776846327a44004173842e07d402e805503421d541c283a1309e0bdc11882fb0e1e3b54328827302e62dd2139cb6104e62b7457b8ae110c62b9a139c0e904e62d9c5db8b8b17ce02fc39442738fae366c05c8e8a82e72e945ed8bd9170e05cc5d842318eaa085c0fa984f0fd20e847b28a74842f0fbc0fa805500ba0d3400e8607082a1bfc38784ff0be2482c18b85a30a4a160426841f580ba1d5409b81e1a49206363aa9477248e08c209bc055082a00740d087550c0e16bc3f191fb26a6618452c93f12dce187c31083b507064e4c11b8241031a04dcb3a84da80bb0174056c1a10147036c745405d80ba187c3aa8607014501de3aa92592bc20ed202ec75500ba1c3c09d9393076901760d0806700ba146428a807700aa11dc2e981f480bb01dc52081a100ce015400e8755070a181c056834d0a4a518c20d8f5d0a96153424e87c7047601744f983cd313234cc63240ad8eaa4954b28813a80ef015400e81a10eaa181c288851b0b6e04ec21d9651242e153411d81930b1e481423b89db2eed01563aa86070cba187430f80ad0a22152c6a481a11b7e0bec32380ad0eaa181c32e97fb003a186c2ae85a300ee085c0f083490d760c5c2ed84d506160bdc02a40ad80ee09cc10b81e1069a1d54303865d0c3e1874bfd801d0342149432f8e2f05f609dc73180db09a202b42c084a684ef35246bd8b8f09a2446c26d407784e607841a487550c0e197430f869d0cbe0bec13b86110d66135c03b42778c0e1d540d0865f05f6197430f861d0c2a14543b8830a84e71d54303865d0c3e187425482730a2a50dc2a586f084e7085c3aa86070cba18740d0865f09520bec06d8e2f1ce6127c494421783c20d243aa86070cba187c30e85df2ff60074a688277047a09041e497210af107863aa865f0eaa181c32e92470c36187c30e97fb0ec60ed4b608578834307840d087550b6600749239477016249220f0c1a10eaa181c0f08659003a1d54058824328ed078612b81a10eaa18841da84ab26ae5364a0a828700b2634a0d0c7550c0e0d2400e81a12ff6197430e861f0c36078410b855d0a22169c2a5825707423e4417b91cf029663ea10bc21703421d54303865d069a087cc6990732aea476c12b823f026d085e0d0869d0eaa181c32e834d0b625f0413c41e18eaa197c0d0c34d04e6087c0d08755051209cc1a682171d0a078417b84128513181c00a83a484e706841a687550c0e09cc00a865915a2010428d82798a4e6312139c34905ee265453a4247803a01046b741a1882a06842d884d1047e536c53a4231803a02c20d0c01d069a181c12381a108da105c11884c90996087a123c34d188e11c49e782fd08e24e548cd8d451ae1068600e8607069a0d243aa81a108ee187c56886970c0e1aec0588e4b0922128435b84d084171a2c1054243a6a623ba119c68d04171f6435a4201a90e0b4ca0c4121a0ce04820ffd5df0cfa35cc4db8be283fb0e8417041dfaa7e44c20eac555282106ee0b2842a836b1c641c88d84830b09444ad81851ec106a62ce911c83231f5c2ce8ad8831302e4975416d82da2a7a0bfc165111505b6542831082af535cb7790612775053e02c82110401052e68b8a4a825322d4085c49309dd03eeba590ba81db2e6c1c68cd081631aec223409187c636ca041c5b30e021ea2005cde32086118c81f40038006059412d807b037626d40059776801b3494ba6400b8006008c17b87e90766161cbfd80ec8007008c17b87e9075a0e9c12d8009000618bc0068a750d7a5e7c349957d2d29000e00582650005003603d8f8f2abe2cec96b40038012008c1d383b3070a000c0798c6b0e3201ec58882f7189a1b8412d82510fb61d0449688ed10220034ba3943100ca443a006c0f30fb601eca088b1080070ecc079800b00121b840018023074e) (ReplayFast.packedGroup 6 0x1ec0b281bf037226d40e1813301120dccbbb4099b066031c1e580c709a6195417e809914aa194c32a87e7018e0fcc11c848b09a600bc0429833003a00644e184c1002a5384af44099805e033c04c889d28c902660178099010a14a2067c0c7005e1954329864d0fce0fcc11a84d30132021400e920d079e14a44ce86dc818f031c3a783af0752026401780850fce00742948221019e29d428282bd05d23a42067c0c70e9e1f9c00e88431152483411d85c505d236f2063c3a9013200bc042896d010a00bc0e8800530661a741d783a901321ccc0ec85290442200430885052a9e0edc06780d501d6031c1698ed681d70b4c6f740d585a63722067cda51c3e3744063cb8d118a5114401839c815b0164b3a40a785de378a04cc02f014e0ebc1a897e1306602b46988098815b1f9c1f982350262134c901889d2e3247fc1e78e68813300bc05383af06a204c43f383f3046a021404c85e5015a005444e83210efe4ce43368600815b179426a94e1222a4ce4392831a8133029c1d780ad2eee0ebc269802f06a20214c19801d09aa20cc8ef82e9062a0f0c51380990c01029e05398330916031c92b8018818f029c26940859c8602141d780a7829e3a2a042ce43010a007405382f7018e033a053ce43010a0014053855b0c122a84b44865b07da033c17e85f300820354293821a810b029c721855b07521d5432a846d1d1603ac17a91e9010a634cb698954810b3a2c07587e704ba045417a87a9075e0ea494696d5010a262c20a814d1bc2430a075c1ab04ae634c726912a814f390c2ad874f07521d543f3801d01d619542368921014e0bd48f4812103064af454e97768243097417a83af075260cc2678041022a143cc2395ab0b4e26cc371898b001e3784bb340a781d611b432a8e43075260cc74584cf008244acac9850f0426029c17e8c23215d03fe174873e81d7182456080cf9c8600142ad83af0eaa1824c1987e707da198c30881d92eee025c282923e817700740218517284e153c6dd8f08816f087c0b7881c816341dc22f8e0880ef29d4a8b8e8a80df1dd499a405380820362017c05300de00bc01386072cc21964c2792130032390c03b861f188e460400a93cf28fa130401c82570bd6334a029c6bb0d7202dc05d82fb005e009c05880192302014c0ee93bb1c96007427f80510ce65dda029c01d0d761ae472580b109fe00bc05b8027003202ec02886731f81014617d918109a213546a2805300a227949dd40bb817602dc07f8e73004e00bc03780cf1dbe03ac1a540cf817602dc07f8e730162009c00c847100de00bc9c980cf024204ec8ad412185f6460447082f7050503fe00e86bb0d72392c05884ff0ce6033ebbb80bb804e006401782fb2b5d02de0138e4281630bec0178027174101be013806f005e34c2037c06f00ed025622c8fee80ef009c736406f805e009c1e58077004e1d2c140809500de02b600a8018812b00bc0138d45003101be20a864d09aa0b6c037874b0ea2009c303825f222a0bb461f407780ee193430380ad2f2e4f3c04a802705b601bc3a883f3047257a424340958e961d44013826b03f101de0178027079500be03d801d004e00bc0588077039a00e404a8a732056535a03bc0b1005e01dc09e80ac8163009c30380b1005e187c32e80b7039a1d2c3a8801d13ba1bdc28c9115301a03fcc1f40b78c3e2dbc34d84088163009c00c802f00f6009c303855b0cc629cc05b80b10d36369c2be80148163009c01786070cc602dc03d8a730ab60074bfd865f13ae02c205bc07b2f4e1b2427840b18c0e197430e8e2f2ff615f42518e731a72398a056c027003100bec19802f00ef096c01391f10c0e05ac92486cd0e2500bec19802f004e193a017c027039a023423980891b1201ec00e860724260054b30825b03964aac4cc82fd0ade0bcc6249582804f009c1d6802f0eaa181cb308755005e492403b8755005e0074c27855c80ef1d54017865f0eaa00bc0138077075a492203bd1c50c0e009c0178755159601dc07b870f002a484c3ba844f03322b4429092d7015a17b48618f471a9e3812056ce1d0f1236aa03bc0270eaa181c017807b082a01dc92480f715a2172c26d4077875a009a02ac7db0e8248542e3402f8006009e01782f5005e1d5417d984f004e0c2ca8b8e62805f009c02a801d03421d541c286e10c5e00bc03b864b016202b405d8591042e0c2c731831f2e9202dc07940bb882a134424a849129b60c2a05bc745242a3c3a03bc7550c0e196401781a107da009c02a83a100ee02dc20d85150876398ca47946d032e1cb205bc077002a1d5430380ce80ef1d5430381a1004e015420a830b1cc60c7c568405d955a0c2a017c02700aa06843aa860707de00bc924920b026e1dd43ce801515a2148485c843f1c3900be3aa83b5004e015400e81a10c9602c40c680b711de090c06d844b06da146c8d58f7f0891009e02a801d0eaa009c387802f138a01dc548402f8c0e1d54909802700aa1c3c1da984f1e062a42013c75503c2009c25481a1005e0bec06d805d1ce602ecbbb405d805e0bec0d080270952015406d864b003a181c28d851500ba405453492ae80bb0154236802f05f6068401384a901b62904359402f8dfe0d3452080270952015400e8755070a181c370862f002a484c4c7984f0c3e01740b9841b0a2a))) (q (ReplayFast.packedGroup 6 0x2cc137884b100a02040d38f4481670cf479740b19d16047408a8c47009e110c00b810503825cc40c2835b2abe36aa00bc0171d160c8c0278ef9067a4112027c14f0371005e85e8e8b0372005c77c8059001e311c0828307218e17ec70484630226013c94685172b3d013e0078c47026e02c200bcc471c1200ac0078137218e17ec137884b100a041485e81a708c60202007ce8b002e101c00486090372009c10285d7020a0104027814f001e2b04267853d089e44ec0538f41023e45aa007c1b9002e101c004820501665b5400740b38372009c027814f05f64a34265953521f661b200bc11b01661a04059818301d606e462380270bae3824865801703e6016477c8343159e42f200bc1b9004e432c62380b30306047425485d7002e0bd400292c5089e411419f8112830712a40dc8c4705f639cca9a961d06ed02ce74581b901d607040e68183029e0c8c059418381d607040e68183016706e453a80b3188e0804bb341cd8372009ca438323029e047a0e0c1b9089e00120dfc2151df1029e62380a6830b3ca49db411b94ea06e417d804d1d16046c0c280b32219061604c8184837338ac745418585f601340c28009080e0bd4745811b053a443423c8004830b0bd417d984f00ed0486987847e822704144dd40a181420fe2043c03b02360464043897502ca06e40df89b4818f0cdc7f0834320b60c8c063923f0ce653fca3b8e3d01b618542f740c787da098a060ceb9022502ce1728ac5018d014e3028871159d01461f783ad074e160a001c185000602cc74540039d16048417d802f14ea023c055811f0006101c029804f0012133c4b3805f18cd000e17b80eb00063a2c017812105f6023c08f86bb0d7229d4312801d00ee61ec06097fb089e01444c08ee505a6432cbb3906a80a307440758443081e227c42682010381000e53a8e8b0242156c51d82f730f6000c02841c1a1965d9c80041219d160bec53a801910d20c7a059c12112bd017e059805e83431a4410782090361046608c8e9a831b00742c692c129ad06160c28a74823305941b78119277506163178e8b024302ac0904175880e0022042c1e51b024d4411b930a80f745a45994043966e16545984025876605d4919807b003a010c04286cf039a362401e847325561d7c305801d0fce009417e84fd056d010e0c28043007a07320c2c1852f0a06347618571039a36241928d36830b1d7c290824882eb05d40c2818d880e00ca0c2c3b302ea148472d875e82eb0ecc0ba86d303961c2431c417582ea072c0e68d890ebe47fc0c594cb1a6d05d667f8175076239720bac3b3222614742ad81cc82e736a4a0d416d86d6557a09ec68110fd04c62d192a6825b15ac3c185971805025631d863f01e5024e0398184806703ac00480330a42147404980b30c65024e28e80330a4202cc82340338a3a00cc29087a9012a3f7481f90470e76024a04ac521012a0b4c86540959f8e14843d48033003a04b402d86090ab6145c05381310e661cec44897fb1fea3fbc04a8c931a6904c629087a90127145c04980f2825b00cc290862f0e6e12e2047ca75011e3a2a05bca752b263a2a02dc2d3218d00ce01980f30a42147428b87a900b63f1cba3973f31b60594448894b0ac24e8a02dc0f3207e3864ba3973f0c125fec75b403380661484021812d13de108c28b851d0d5202dc02d9047208a41043c58092825b1484a5a94d320fe147428b80b70022002c13e9044816f3f1c04980b38f220952049cc8f0ac615545bf980d195100ce0b98521006603cc042c521010900ce39980331d2d0216721875e8067182490d402394d210546144009801203ac04986090ab600cc05b808502ca07040b58023075647a43ab8621003a0bb41728dbd0a7204f43bc81f0804718242228023243502160498033031a024c019808506160b9405940858066024c01380430c4244ec0968bbf0a2e18a404286d8825b04c41b495091272095c2ec40bb9f862e7a05bc00901d6024c01980270ab6010cbb394192e92068462785170f1a07740f0851d016e358c0ba8bbf025a2e7c05d846d082a153467c8d0905720d5205dc56319d902de01381e10086016405b842302da625405d40b780b214742ad846d07da02da0eec0930066009c0ee81e18a3a1ea20eec0930ab600ccbb394190f1a068428b9749004e18241f7809900060e9c4489661215a636c5df806b0aae34220d0c0330126063601381a0812700cc049818c835704c41a383692942177c14582ed07de160a0c6c033221a05ce53a8e8b0532053a063c0ab02e500ce721829d1b3e3224290816b0671002600480eb018e00ca0a5ca072a6d031e2ad8011018e0b4c4bb403381d600cc0a54183805e047a063c2e514e900ce00480c7221a0b9401982c9026f4ae486340c7801203ac2a2860905ee031c90940339f120a846e04009803a03ac09b8a75029600cc8869749010a0024c2782fd057e545c0c1400980ee00bc0048085023e19c4717818d0343013c745418db12a1b62019c14b158a0fb41f7813b0d3e00ca059c3ef07da2b1430480851206484c35c80b282e717a452583ef0f9d052e721829c827b32f44218aa082770da41f683ef16ad04de53a80eb0ab6007472f82fb026e51047548318826f0bec6cf8a5102431fa410386bc81d741dc169901881ab06fc0e191f0819f) (q (ReplayFast.packedGroup 6 0x1c5c423822f06410d2e3db9388838b1c0483f809929a500960e2802486834e14026416187ae058219fc403092d06a63eb81a882ab034c0aa433b80b235a219cc1650789090e00182428423059410841678baa059a06bc05901ad0a660b28298866b05946e9415f80e6057a09cc4a90271059e2f28166859b08f416642a385462792192cbeb07b62eca190ce3b27850c7e06d8e8a863300bc23f42f98c7649e2177c5e12fa1035606a869c85cb34f4061815c8527165490f40a38146323a135d5610d49061e01781870526000c2388a0a830f0a4c0018e8b048600e4503814b279e0fb404c8a75309e0a04135846505ce17ac177818685270be42ad80eb2872000c00a84a915060a4c12183191e9a0b941e04319800650e42ad80eb002a12a454182f90526090c18f873b01320c6218fcf4505ca0c2a18dc75f06330d640354313a7ce081200ed49d0626007218bc03b12e90c565e28311991e01c40e0430f8cfa16648df8b82860f140451884670a510b868fd82e0860b443456142ff86563af200ec01d1d65003e00795ac8087003c0214085803a021203dc00f00f50636007818c811f003c04740b7801e02da17ec01d133d076600781d8834b003c0d242fb801e38da0e7c01d039d0bde007801d0631055600e81548273003c09c4167803a059a17ac00f0c290a3e007828e85e700742dc42f1801e1eea06bc00f01ad0466007811885df007483142ed801e3ad2084c01d02110b8600e8db885bb003c1f842d9803a361a168c00f0ddd0b3600e88388597003c5e942c5801e5ada160c01d0a190afe0078fa0857b007424342bb803a35da15cc00f17690ade0078da0855b007470042ab803a299a154c00f2a410a9600789b4854700744f0429d801e298a14cc00f21b50a4600794d68517003cab64289803a4c12143c00f15610a0e007909c8503003c892427d801e564a13cc01d145509de00788fc84e700744ed426f801e524a136c00f2f49098e00e89be84bf0074706425d803a26aa12ac01d26a10926007920281bf007406f409b801e026a06cc00f01b1036e00780da8487003c17e4239801e258a11bc00f15e5085e00789528427003c593420f801e2cda104c00f165108160078b248407003c5974201801e2b8a0ffc00f161507e60078af883eb003c58741f1801e2b9a0f5c01d0be107760078b2083a3003c58a41cd801e2bb20e5c00f15ed07060078b448373003c58841a7801e2ba20d1c00f165906160078b328307003c56f415d801e2d0a0abc00f15c105260078b2a826f003c57e412d801e2bba093c00f15c9047e0078af4823b003c58f411b801e2b7208ac00f1661044e0078b18820b003c57840e18b4e08fa068d54f0cda24ca066c12d0f0632ba064c75d018f00bc3b040b383463a3a058c26928b102b60388090814f174c00c40a3801e2c440788bf481231fbcadb407989a20c3c26d404f81c208bca4540379aae0e645e2400580f2013c01b8c2b2f1e024400280ad168233a46ce83df1cce053ca9081571dae3b6c71498cf1bd2051c0a4826d04ca00bc52480c70c863cca048c04f01225e6401b80912b162d046ce897b178201e4bc78c2b009e33a41ef8147019a399a048c079006e5e3c615804f1aaa0f9405880a3014e04cc5a08ce9178236740488ef11ccd02c601b8c2b1aaa0f943eb824b00f2353494d82d509ed029e0538133178102b601b8c2b009e0ebc1d683a12f32354c5e08d1b0c063552053d5c30ab212146a34037809e02b4719804f1782029c696934103c609a402c8a7b091633a46a995c3006d029e0568d3b009e01e4053821f01621f8cbcd8a1d19d212c4a1b87a88163013c03c8d4d015a34ec2c98d551a7e0f6c82b40a79782029c0b883d319d1029e0b88ce900f235340568d3b0b26013c05395c3209902b612b804f003a02b46aa808330c258dcb5787730a8e02c45e095c30af102c63b981651332195c2b3967108ca03f40698d86815b00740588257009e02b40b2899904d234b40598ce914f60eb42b840b383960ecc1d3915c8163311c4d140ad9782093c03c8d4d0b2a1d9c12b804f168202b467481712fc24dacae18d2d024e0f6c4729383110e1b8414840ad978201e46a6859504ae013c19183e112d2354c3f380b11a5a4d04134954726ae02b2058cbc100f235342ca83e112d2354c053c3b70646095c027935728124dcc68d4081a79238f43d4404f809e0202051c00509a612ca040c0791a9a02046aa87670fae16445a08251014634ec05898690aea350424084ef1986039c05340b184a208b4053c0c30321028e2d88c2b168202040788d54810302045a080052b1502062d985af020a028a03cc079014e02046aa40a78eea16948e24081810203c4615408180f207cc0f285a7140a08fcaa38a7b1782122c3df8ce91aa655bc1cb815d1a8d01e65a0804f988e001400c40178d861b1c47b400f85ea06e4002804f0646005c082844f001e5724053973105a63cba007c00f188e11f2027c04f188e06e400782f527820012027ce8b009e01e408f8c470372003c88680171d16046c17d8e9f0d0203240688a8301d64c3c0024079801e311c88680811e92311c0078e0700923a2c0278ef7002e17fc08280b100f2069c85d40b19dee0cf48214081814e3a2c0078c47221a005c02784430bfe04140588eab0382) (ReplayFast.packedGroup 6 0xabc85e413180860524098938d026e06241008e33306601ac15f856104d608340dd820884d74d2c2d490688313010c0a481310b3a19fc0cc824f0aca0a2c09e817300d618bc37087e72fb504c62ce938d026e19fcb2588071eb249e447488eb04261ee4345868d10f2243c0d181dd0202095c6ff81ff02ee2e0c0359833091650241008385040a0a6cb1f40438cfe4e343c28043208a0f6c0c481370426078c85e813104020a2c2b2806b08264b6a098c5b104f5010e9c68785026204dc104826b0402010c14282938ac20c9a142c26b040219fc93c863b064d010e2c88a01008509ae33f87dd12b623ac487979303fd062633f8037208a0f6c0c4848b04d616442ca823f0956336a135c67f0139062633f9045031204c4035863d0383113c2548415031b521c07541898cfe60e4863802f0f2104c633f8037208a04c40c4806b204e02741f1878f2f910626245869505e104c633f904507b6059404e85910b2a09ec13481e519b502762d890c2806f094401b8c1b0cfe02740988591031a304453f81891501063601b8c1b013a04c42c8867f2552302c1ed90448263306c3ee82512392370c99f868b180a4ab4608409d806e306c33f87dd04a2305455494131b8605ccc1c88e911d64cfc34586e10c5e233c4878c0518222fc431f8b83181a01acbe593cf30664584609842516aa35e460440378fba02fc97a809d0262343c0eb8597128a555c6ba8141197e0194633835d00ea00dc0e398332f964f3c66a806b1a1210941c785768263027497a848f031a04c4670418d813a4bd498392ad197d027697a8a5f017e1f742548d0103821a2c14280e926f64e04184815b266212046cd867b0cee100c40488130c5e10942c88597116e0dbc687826b14b611ec95380392a6e006c670818d013a0f9c1ec87650ff2286c36287bc84bf48743e485ab03ca4b2c247930b30de097a10cc2930431097e166825f09e50a4e2c4851709b1076e0ed8d01052633ea0edc68b068a244c0ed95551a1d0d163ee825111da204445f85c90b8e4e048989553252e164453280b908b2120452d96ca83b703a434587dd04a2223c48995552fbe1ad452f8ce10cf619dc1f381db0ede4b848bd88fb059e1b1430981c102b620f42e887350a6e0d8438e42af855e0d148d7431b8e6625bc1cd9026807700ec00c42e38a02360411d858884c75f64beb82e304c50c562da82ef26410bc60ec8e0884fb4404b1390ac80ff540c024807e848302641dd40958c8202520b6c24102d909ce268827309b501b613e86af05a601b213ec03b1df60c6a01dc03b11e6142c18a8edf11e609f4227937d05e216f218ac03b030d0bc601d827d080e29347549524807700ec16a82d3010e394201dc315007605c4178403b807625d47f189f524b50c560b282f0862311d452695c6860f09a48ef42ef8b5a63fc12b8409238a47ec05283dd051e034c02c807917560aea052d35323f616b43f18257143a029410e426d801201320e0c383041e638c680416996ce19fc1c34111839619fc11b40c9805219fc00240c7840202fc5aa4075841e01d46334029806e0c5401b8bc5000a1f740e0811129f20bbc6a1822f261a07040738cc50d460e1412880052c0e23a446780290fce031c6a580c90e2a013a063c723018d044601b8bc5191e00a454284850c59031e0638a38806f60cc014cd5702d20e54546803722a214046a88029022230ba0b4cd571a3e0c4468f8d57038200141288c8f18c218f442e8bc5016a3314546841700ca29ac6a186a3020213c40e0800504a202d4546818b1a3e1c64547826d08ce05a41838d51005230bcb20855e860f0c1c28086e10a4a164402a4417831607040029177185e00a46a88a31084a3a0420b98651a85105e14684410316096c6fa89f71bcd0e560e080051aae09441ca8b5901690e560e080051aae323c1ca82c319da2f141d6813286230e3c6474029800a1f740e08aab0b2e622c47488e711d6233c417880f017e4a744a48d751b36280c1ef814100ca00a407180e519da0dfc68f8311178a60cc9ed8d5703162a346a5895909f24a62209c723081b034c06582fc812b025402644098b5e0c962d285b32956036cbbb400380060c92012c00300490d060018340800b000c002407b800601ea076c00301d900560018014809b000c02642fb80060bea202c0030f0d0cfe001833e8807000c6ca42ed80060bb21fcc0031ba90fc60018a1685a3000c16843e5800658ba08bc003022d0f8e001955c87af000cab443d580062b2a140c00305010f4600194c4878b000cc2743c38006577a1e0c0031ab90eee001865e846f000c11b43b98006305a1d8c00319a10eae0018cdc874b000c5d943a380062e221cfc00319f90e760018bd68733000c5f44185800606121c9c00317350e360018d048717000c5ef438780062d8a1c1c0031a250e060018be486fb000c4d64377800633d21bac00317d50dce0018d0a86df33b420a8cf886ab000c6a48f7f03b2557470841eb81be19d40f5405386aa014a05ec29501790db61f08cee86d314246f1436385ea0c2a1afca3705420a5c6d784ad1b590d765cf820f00e2319a15cd629057109f613e8fed05a63f6a13ec0191ffa0b4c0084163808209f206bc16301ad02d6a6396070f7202d21adc0e91b350d560f980da82b7056caa943538aae)))) (q (q (ReplayFast.packedGroup 6 0xdc02782012b6e23ac48788e5116e46942b2824f022a1a040a483eb0d1a1a9cb91812303464bdc9a1927501de5c9c1538a2f0ff62acc1094017805a07140358037009e0804adb88eb121e239445b91a511d2233c4768565022a1a040a48239008619dc33d87dd04060adc0be87172c121094025807303ba0fac34682331a325c8c00b86310eca23d42189637115e4d0c0779347026e5a5ca33407383fe49f49e781a2809f010c01b802d038a01ac08a825100e61b64be8827f11d223ac467880f00ee0fe45c080bb172e2e54351806b0e2e076418a804f018e043a03bc037005a071403986d92fa223a4467806b022a1a041618c5b0126317462f9609084a4f3c03b4093805a0714035803700e61b6408a86810586316cbe888eb121e203c2ee93810416120405c8e2307c501ce0218037005a071403581150d02024cbe888eb101e03dc03982c318b6048c62e82d52701048e09197cb18b1048e17d843500ef059c03b40f784fe01ac5c080bb172a5f2c0ec40bb84a204bc5b540938086019401b802d038a04543409027235e283420a8318808700dc01681c500d604543408043204e544c2b291af141a08040178251129e08042128435256a2e52021c037005a071403580430402093cadb831311d6243c05d9393084a11a404982088177010c01681c500d600dc10095b711d2208c12781150d02052410182b702fa56d427a81af10d6050409b85af03ee0d8c2924093848607fc03ad7cb24fa068a021c02d038a01ac43986d4806f01d40218037033200b40e2806b022a1a0433d809310e61b54190806501ca398c1b180bb080203aa05dc2510c7a00641c280b4812700b404980751d160a4415480bb0b5e2834017841504e64c6a05dc291038a3e9c0c585af141a4d4c8ec851904b6547c0e44093863e01d608a868100ea00b401b80f719c501d60b28043005a071403596af0b6a2cf437098d326a601d40498fa706362a3c2a84093838a01ac1f197c880eb01d40164043806e00b408a868104120524021813700eb16d46ec4043822a1a040a48037041200b40e28043057e48b42d78a0d0e16037c8e24043838a01ac3ee8d9711d2249c4bd83a703fe0e14102863d2b4100de01681c500d6010c03a8137049600dc5044075822a1a040218149005a0714035863b2d5e16d49a98165005e087c8fd8f770fc63892021c02d038a01ac2b0863b04a202d401bc38512f500b608a80430fba083cb498037005a100c04980bb04a6048c149820f2fa223ac40780750219048eb49820f01720b5c167821f248616442d58ce12392440c68740bb8806083c3ee8b9f260601cc16b869d1bc5024e107814102ca024c5cf402d8086083c08a9693006e1a0433d844f0b62105409484db27a603ac05c840b112e00b46ec8b9f01761594131806a805b297c10797d104fe0c844758cbf01c6039440782b1021a048c01687ea82530454b498043041e00dc2d88d01027202e4094821f14b628140f2816f0902177412a80ba8273010c10780e9022a5a4c01b85b127020c8440488b71bb24a5c5cf80bb0902159452d841300d504a6021820f022a5a4c01b80b905ae4d040ed4115822a164409c81bb0252376402181bb041e070412898ed1a025c743dc827f197e2e7c09c97cb1a1205f425b41c18376010c5cf8115025204e42c88565017601ac39181c10e4602149dc8501159a0b8c87f96770cdd07065328415081a136a0ddc1150b224714c3087731d160536aa78a74827304542c88139038a1ea401783e3218d04e6021820f005204e4035863b0ac215b209cc1150252010c0148c6700ea18fcc19848b01320dc470d41298086083c01b814c822b010c09c9839022a04a40e280290c7e319a094c11502720f8cc1c411582724724475890f29de1a2c34287b70f7209443ee933f022a010c0dd81c1038a01ac5c18c5b0086045409c82510fba472499f94ef0f721edc342868b037604a40e0c7dd197e340467c92ad2f964f3c0808d0f1a12109442a8847090208ac2ba41bb827253bc345868504a21f748e4933f022a010c0e0806b038a32fc6808cf9006e5f2c08080bb10aa430c26681ba838304e48e488eb121e04545c181c118b504e608a8043041e0524094c5af218504560218131041e071403581ad0412045405c8139025249e431e81fe825315940dd8200822b010c098820f038a01ac0d682090952045427a81290aca0afc100922d23b2636c3a487cd127e4d4c21a83250e16003c0f5851b214d04a60988f592c0a1a2c34688e7034604a40ee41ad8ac20be208ac0430262083c0e2806b095206b408a826b026e0bbc1428f590aca0afc100818b06690a16342868b0d1a068c0ee810109e6109421a8203057e14ecb02426b869627c20d6c0430262083c25481a901b6169475041a985de58d2098c7dd239253bcc1c80c3223a239447387b70d161a243438d9b11b622d411680e301ca00ac26284c708c217e40c4857307f604c44594189943222b41fd4131909a546a021c7dd271a19fc021813104a206248e4921f29de60e40b988e911ce23ac99f83db0f721a2c34486870bee208c43c88b5121e06b406181a9157e131a0d6c067148a32ec66c836d04ae040462d8dff170605dc0359833091650240ac8385199a06b4420836483131e142c8859d029a29940f2823f0916) (q (ReplayFast.packedGroup 6 0x22d42ba8573098e17e40c440438d020004128837b0b3a24544758017121e5f845bb8b8317c100de340803103e600042548043006e233446888b5101e243c08686b100ca18bc277847f0902101c26140438d46094474584ef279e0a74a8c980f051e0364212944d257e3824075803f06a6431c8868f4b0bf23be4230841100f900de3518001006212a422780370b2216742c984ef05de2f9c0f297e3000209441a98bed1d1637f408440378d024dec12887dd239204f488e8d9b29de239c11780e301ca00ac3dc86890d0e22d426384c50bf206242408ea50a8500c6254831e8003000418f8001023600c408281d7046e092c3ee859731164e3447288e70396221c41785af30c207c43b783d9251e0efc05c82a7058d00c6000811b046e00c49c681ca806305ec01881cb0b4a00dc11b80010236092c511811f008607343459725034e1054037801707be012cc5285250efa07a4b3a8e6a809700c40e58001046e046c1258a23023e010c0e68501050e04bc0c140438062072c2d280371446047c000811b049608dc9b181a714120e141e540378002046c11b815901b60314340843c8063000408d938d046d0006000801f84ae07942d383788003012c0008083039500063c28111020a16540258237009e1b843f3801f2fb600043179278803f041402786e10096010c3b3889d024e0fa43f382370fba04b438d801f006216c420a81028063095c02786e1009600dc00b889d024e1f9c11b815902c207c40f1954701323774a6983cd063a441413790b0803f1a1433040018096010c01b8017020a013c37586e50b2a1ccc2278217046e14bc2b488d511b21fb4795889b00d6015426e8367086a1c9c038801f1d4e0004018842f1cfe427c10a8eea80e31b84038850f0a263edc1988ee880e3630c28b908680d7113c25485b1082a102c8434055839a041411b87dd02a60562027c595013a16543b3941b044608dc3ee8793127a224c93384f511da1704a178481045224d4025804302b226140e68367025a14cc47b868d09de055a025c043046e1f7401b8017023e012c0e586e900aa056433e859d009e04143b38985122e3ecc0e68223127a23b4449942f0b82499c240828709ea10d4b3b854d0f9a0ffa027c04b039601540ac859d046e19f401b8017023e1ba4b2d85a721c6495402790e080ab012c0e5811f008608dc3ee85b100aa04b4143871700d604140f28271039a044434598ed2aaa0894114890d121223dc46787650a7e13d42c5406b823e01541438037002e012c0e586e9046e1d9c2ca83e114ad015601b80170b62095c02581cb00aa04142ca83e10222415a02ac5b103ca14045d482548097047c11b804b009f18f40c1404baf4200bc2d9808103e200dc00b83d32085010e01b8017046e069c02181cb01060eec08f863b208616cc04083d303e1010e02181a7006e005c11b890d124e012c08f86e90ac218ec19487b52cfd012e48988bf11da012c1138257034e08dc3ee804f2c9617040ac85910b2a04140f28085025a4a1c0e6825f091e032c10c404f8fce242c483804b0446069c11b87dd0b7e1554096804f02b219f486185a7020a1d9c3c986e101325f6a027c18f0e46242444389131126095c01b80170b620214082926709ea45442a781270476064c07a930b03e2307c06593408097069c11b804b0ac2155408f812d0086244c476941314420414042815880973fa4475890f00871e140d3823702225e4c0c14037806e010c08881cb04ae05c42d88a7b26d607940f894030209010e12b96af0b6a58dcc7f87e30e1a0d340409353318e087cbe080df0486034406580fd183d00de01b979b039500de0b8823702b21f74340859d04ae5f8408f81ad034e00dc1ed81f106fe078c1348e85024e169c137829d07d21c6408297ed0ece1984345868d039a055c3d58101086a065c6ff4037846e167434090570b4e04141878182805b395438c83e92392239c48388e9124e21e441188e50fba15941c8960f2e02494c0da95fd0d82049403486352a06214c428881b123221b40a886f3061a04fcc6b40178486005c0c2804d005a0ddc01b806b038a60cc1c18553072500de00b8185005a0ddc061804d04a21ccc3ed804b072600dc1dc80f10b3e0e0c2e38d9b223a25ec47488e7045e0e141d38879105e0ec4b09871905360eac6be8054806f1f6c399818504a2059401b88e911d621e4493880f021a043c032822f038e0ec41cd8719071e0a6c08b8746806f1f6c12885c70b2238ca016c017009a0614128802d073e03a401b804300d61f6c307800500960e4c02788eb101e44c49c08065073601ea027c017030a09442e385911bb20ee4078988b070609d41b9404b809a09441e880ac808706140748251038a60cc1c1839301e20d041dc880f091623aca0980e106e500de00b8185006e0714c19838307260f5c51f4037830a01ac08b87db2c6653e4475806500e2203c1c9938104ba01ea016c017009a0614016806b038a60cc1c183930fae03c403883b9281203b40af897d000a5f2c1c6402d802e01340c28733005a5f2c9e7838d022e109427787172c661db44748393119e096c2a092ed02ee0ec41d381ce805b005c0268185000a5f8c79e4017805a071403580370086013c10095b711d6243c00b804b03ba07fc03a81d88097005c01681c500d6) (ReplayFast.packedGroup 6 0x17c02a859100d601bc02f80550b2201440408d2f00560eecba680f280df017c02a859100de0144121869d238a09ec8fd87730bd501be02f80550b2201ae54d8775143e018600b826501e5017e02880c907760184079869d0b7a0eb402f406181920144bb180f280bf00a4064801707c2411202ac15d000a4724475890f0776015451b86b080ab18bc02880f3221a0574002806501aa35d405c82d1167a0b92028c28100a25dda029c349104d0146000952314e9013e1a78a35002d012e06c80db01526312021d3cf048500fe00b87f30779008604780870031000600081e3015254dc00c823504760a940f78a75078e5e0c01083af002e081c3a9898a804300040f781e314ea5e0c0549537003208d411d82a523ae0b1411e80210646262c7bf83b507de081c01392511575008600081ef03c629d4bc183c7015254dc00c823504760a948eb80db09520b140f3801706ae009c010824307de081c15a871105820aac6a480fb28f1008600081e3015254dc00c81ef14ea5e0c11a823b054a0d5c0138120801f36ac00b40018002006400782572a8e06c43df8339079d003e0008019014e006c12d8535079d000e20a8310800300040198a748003000c000824906760f22000c00f0006036c254814b000200fc01383ed048a00841bf836b032a005c1aa8f7f1eba11fa010c14b05520ed47c783c905ea0304010403f94ea000c15482910002003c01f801707420fb4122819707de090c1ab82f50a9203fa01fc32313160ed41b58b6c801f000c0a582a9075a096c1d38211002e003c4c5891f0bd20142007c3ad074e096caaf83ad002e08446d540038002003c12b84ab00b2164453a8003002e00fc1d383ef018217a401980970b860a8c458905f0dc2009cc3a8f7f09363b1c02180f307ca09dc026855704a205cc6544043aec610141af863d078100fe001801714ea0164255825700020ed401989e5011606540c08f7e80670b9c121400394ea090c17384ab0b6229d412b80c1095627941d681b107420164000816300060d5c010c02708fe34a4182400384de0eb41d0829d032e058c1f7824301fe0d242a440018fce00fc1d483af029e000412b800331f6199402180210c6e09ba001c243029e005c2f482e70b8636aa000c03f075e053c00b83b307521f9c154814b0086090c1f685e901320a0417381c50b8660d40008db504ca178c0668c0303f2487c026400180060004019976316a1010e1d7801707521f9c04c83c91f1e189a01fc7e72a8e60cc053403382d200065b08000806350e41ac8016800300041ef929c801f1ddc00791c4800f00c40ac85b10006000401f80070172010c1288033170e186497f867f176202045ed4033808600c40ac85b1000e02e4001800101d21a2c9c08809116e138c24084d1080e105401980b114e9010e0188159007e16c400380b90196000c00080430c5e00bc1848b750012101c26880af00be2f6a021c03102b200fc2d880070172000c00080430612431c5ba867f00122f6c20385ad00f258da021c03102b216c401f80070172000c0218b750c7e002431e8bbb080e2f64268801f2636449ca6d84532be5010e001803102b20004074868b2702056c190880908ae22dc271848109a2101c20a800916e100fe018815927a616c412b80070196090c9e7810109de01846f983070519001e01881590b624b6c26d8407006659c2001c03102b200fc1c08007070e16c402183750b2a41041ba83e1000607b400b40438062056401f8381000e0e1c2d88081074a00ac435800104a25abc0e293530dc200bc1cc959920860e2c19f841505de1034716402b87a65e6400b4007800202fc0eb8597000e0e7407493c51eda010c1ba400789ba000405f859703ae09441be815901e20dd42d7804330c255047b6919124da0e9441680e301ca00ac447876f22f64b8446d82df091215cc459812b000d00fe0188159007e012c154804f0a0e0984247841d083e0ab2027c03102b200fc02583870172168c000839d278a09d41ba404b8172168c000825103ca4c4c11f80d3019616b412b837504be1f5c1ce9381101e23ac2e4825507160f0c0ea87e7057a001201fc03102b2168c26d840704d900c6018803f06ea012c2cf8593070e16b41c0404b806200fc1ba84a9009616cc04083a504ae5e6cc7f91c5014a005cbd0877307a60c0c80b829d00b2091a025c031007e0dd400080c309520e1c06d8043038a399c1cc85a50fb6066c1c0404387be0f6400b824d074900fe000803104a2030c1bd859d0d06064447380e701d222d41d1810b073900de13280168063000406182430062000412880370086113c025803f06f5012e018803700860004745868126f62f6c43581a91ffa2f5402c85931df2411419e813080871a04000937b04a22eec9b38b74807f1a04475890f0d62239c45a8e8b03e609442ce891502e6430c26385f7152e06fa01bc681006212a401b803f086a1eac24082ef0952000402191c92b3612fa021c00111ce23ac45a880f121e130c08686b1080e0194a11403f8d463a2c277829d2a32603c14780d91c1203ac01f8ef900a642f201bc0310002094401b804317c621ac0258083177a28245f0404b8d0200049bd803104a21f7422781a917ba164caa5813d223a366ca7788e511ce08b407180e500561edc344868711b6))) (q (ReplayFast.packedGroup 6 0xfb41f7802507aa0b9c174825901fe07f41228c4900020112018c2430006001400c83ed07de00b400383ad074e14e417486a10d465ddc0a78ed2805b0144001910c8057000c0db401d80060072012c0031efa39c40398ab71001007ec2c827c803b01ac1508d1c802b000c00c4011865e3ec2001c01f002e000c005801d000e070c00a80112bf636ac3058007004a090c237805f0da654ac3c4851b0fc60bac1704015803a000c00381c30016022404681bd002a28ec0a5863705b10056001801d000e002c00f802d002a0224046817f005613942f182f323e500ae00f8017003a000c00381c3001600b400a8ed7208a0cb40154015805e001c0e1808d0da600c41218ea90f120054a2e89af03f603e408092470f8e0bf4a4d40318766001a016c01d0006001c0e1801f002e57ec4c598bd1dae3aa41218343059200547bd401d8016007c00b803b0052033c00e402b85aa393a014c3330055007e00f816b0039007e00f83ad0039007e0c3800b00da007c01e84150a36012c745401f801600ec0c38003003e0074227832322220f94c1980f326fa420c39e908a803f002c001844f064612a40c6401d8006001a00ac2e7028a417a004c0091dad000e1328051003e005c1d6825b0052000c1f987c125aa02cc1d6825b07e61efcc198015005e09041ea84d500c2007422d402980a2000c02f80b2803f000c00f805f05ee02ca00fc01f1912000c059801f062e015c00180152eee010c3d2401f8006007c01780510165007e01b845300060d641ab83ef07420fb4bbb824301fe0964173906f0a92091200dc01b067a584200dc2ff1dad00261968f148007000c005803b089e00e4043814b147607cc32484531a8a0b2ca92804700ae079410680372cf20c8c254802f069205d4bac826700360b4c99980088037410c76b9021052e00d40928f1480135d64004840f112e1fb400d8f5b08663d0a00dc29722da4282004cf3f2115000e001869d070a04ca001c009053e0e140019525146e16f2001c3850006147c0d080711d5209bc0274003848600e41c281550136096c0448009010e0a0c0d28ea91162000a004c385005e00840184007809a00243ea801b000e093c005803f005206cc016801f00ce033420a867f04e20bb45fc989d03be17d404c94f6803f01340048007003e5f8407985653211007e00b8009005216540d985910016113c01f8007009a014433f83e1048600cc07987e70132616400f912701ba31c402e841518f639f41808fd71f6e185c78e40338aca4142016c0090052165400d81f9003e044a014c0090036001c127800b089e013401481f904ae014433f824305b600b400b97e101e61594c768fcd1eaa07444a381f50202426c02a837f1bfe35fc21a883a805b013433f824f07c2415c2d392c7022500a60048007049e01348e488eb121e239c48387d5122a19fc0a1933f2d46005c0b9862f0dc2137c1d783a101e615940168e63000231a2004c01b000e093c005803f009a300c3ee82570052014412180091902078c0008055043a050414c8019070a0fd4bbb8ca9056600cc0318a928013090c034811d009a4724475880f11e223941db80592702002202cc3b707ce090c08e8059226200260048ca080b304740328107003261ac3fd83ef18ee067c4b2805880d3074c1168257009a04743ee8d9b0172030c10e85b1193500a600d803f1806095c2c8805d19020f9c01481d30436008410e405d80024d02014c03f0036300c003824f001600a4034805d01e501a601f81b31936164402687dd0036300c003800b013250242458c77070a105498d80652c2e4da420984da80bb005c08e8565072e027c0488c7700ca016400c40298366326c2c88257009a04743ee97e1318e5f0407985652b6e1ff447288eb18ee22dc40789650f860aec65080e92262554c94b91e70ff601a40ce8179005100fe01f831f31fe01740e283b500b2587c02890f10b66618202cc24304ae005c1858e6305ce022c02c8f7e80bb5e6c18f803f87fa44bc003803f0b6a58dc0e2877301e61594005841500b900fe2d781c501e6001c01f87a900ea0ed4370824f00ee56645fd805121e101de2b28017028e139476b814f262101d600380f30aca00fc8ad4007800e2d4400dce8b0002006c04c83c50299006e745800b03e6006a022c045051101ce118830a803729d400d82f508fd01c60b2805480df14840f0406b9d5a0a546d1405f8482105420d80b6804708841fb852300b6008a027c04f0061016e227800a809f5ea4027402984a20c8405080b480170014121400980a25ed2002c00500121ccc1dd800b0051001602d81b900121ccc1dd80050fb200a453a8e8b05ce02e400080ab2a9e477c33883f118864714642859106b5016e00487330776001431e802980b6410a005c7330129002602f8e8b0012046434a8031005e3a2c004811900be1a5402798a10fce60cc0009859203e39a2004ce8b00be0714014806b1a52002c00c840700020ebc00b80090c1901ae04c805e80c30d447d1801680bf01ac030824100a203cc22a805e80c31a64030406b80a20eec6cf80f280ab0004742402b866e3b5a014c02b00d6020c01482432fc20b6c00b83e10916090434a805480d700ac0e284eb0146032402fc05104825d8a02ac051038a410c6f180c91e6e191442795028057) (q (ReplayFast.packedGroup 4 0xd5c013802c802300044c58011004e0a8476340098002001c0cc83ad00b6005c00d80110c0a100402880490011004e010805f005a003e0008007075a003a006c3ed0486003400f8023075e0e8401683c5004a5fd44e48e8100264f3c2bf4025800602f43084023806e003200fc175001b000400383ad002e007c0138005001a43da00fc007075a008c005801700b6090c16d962900a2007a011c4150015007e00381990002000c8748ec7002201fc004401d800a0da414a872a80130004004833d0cd100260008008802300040018de3067a0cac6cc400d800a00045c882d5002100165528001800600640018001000a005c02f83ed001a1b4c290801c801b0034002814f07da000c00680010082001400b805f2bf600ac00383a723ae4b5c13c81350156247a006c005002e000402f800d0a4200a400f862b0712001c19e802a803f000c0008005001a1b4c290801700be0fb400ec16d0392001c00e813b05d6014a006c0030032001400b800100be00940d5801f0006003200fc51d00de0fbc02f801f000e03cc1d381650046252a012c005002e57ecc5e82d514650076015833d00390016000805f002a0eb401680068003000c0188001002e099400380190132096c1d383d516c90006018802f0486000c00a834700a2001422783af0742) (ReplayFast.packedGroup 2 0xa80050002000c028802d004e0074000801706ae00840124005800e003400580270012001c002800e8017003c00882b900150046003800d0012003c2908007000b035c0b28001000a0b7487b400d875a005a004c003003212a4000800d0042004c0048011002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41146 : (runProg 6 (evenMask 217) (s41146,get4 s41146 0) p41146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h48 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s41146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7673 u108 108),(R u1 Z3 1)⟩,⟨Z694,(R Z4224 u84 84),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5071 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6851 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z166,Z3581,(R Z7760 u108 108),Z166⟩,⟨Z960,Z4476,Z960,Z960⟩,⟨Z1871,(R Z5257 u84 84),Z1871,Z1871⟩,⟨(R u22 Z2769 22),(R (R Z7009 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1236,Z4758,Z1236,Z1236⟩,⟨(R u106 Z2110 106),Z5565,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3003 106),(R (R Z7165 u108 108) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z530 15),Z4046,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1392 u95 95),Z4952,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2338,(R Z6677 u108 108),Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z7451 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R Z7694 u94 94),(R u65 Z31 65)⟩,⟨(R Z723 u94 94),Z4324,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u106 Z1758 106),Z5129,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2624 113),Z6889,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R Z7794 u118 118),(R u1 Z201 1)⟩,⟨(R u18 Z986 18),Z4568,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1919,(R Z5291 u84 84),Z1919,Z1919⟩,⟨(R u127 Z2850 127),(R Z7032 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3855,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1287,Z4799,Z1287,Z1287⟩,⟨(R u106 Z2182 106),Z5617,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3049 127),Z7333,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z576,Z4086,Z576,Z576⟩,⟨(R u96 Z1421 96),Z4981,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u48 Z2364 48),Z6744,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3224 u118 118),(R Z7576 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u65 Z68 65)⟩,⟨(R u79 Z751 79),Z4376,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,Z5185,Z1809,Z1809⟩,⟨Z2667,Z6937,Z2667,Z2667⟩⟩,⟨⟨Z262,Z3688,(R (R Z7827 u40 40) u104 104),Z262⟩,⟨(R Z1074 u86 86),Z4644,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1946 u40 40),Z5464,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1307,Z4865,Z1307,Z1307⟩,⟨(R Z2214 u47 47),Z5765,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3093,(R (R Z7363 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z603,Z4134,Z603,Z603⟩,⟨Z1490,Z5018,Z1490,Z1490⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R Z6786 u40 40) u104 104),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u127 Z3249 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R (R Z7734 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4420,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,(R Z5230 u84 84),Z1834,Z1834⟩,⟨(R Z2699 u84 84),(R (R (R Z6985 u40 40) u94 94) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z300,Z3739,(R Z7849 u118 118),Z300⟩,⟨(R Z1153 u24 24),Z4736,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5531,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2965,(R Z7127 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z496,Z3994,Z496,Z496⟩,⟨Z1357,Z4916,Z1357,Z1357⟩,⟨(R u48 Z2259 48),Z5808,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3122 u108 108),(R Z7418 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4186,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1518 22),Z5045,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2532 113),(R Z6829 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7640 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R (R Z7680 u108 108) u118 118),(R u65 Z19 65)⟩,⟨Z702,(R Z4236 u84 84),Z702,Z702⟩,⟨Z1725,Z5102,Z1725,Z1725⟩,⟨(R u113 Z2570 113),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z176,Z3591,Z7765,Z176⟩,⟨(R Z964 u84 84),Z4490,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R Z5272 u84 84),Z1894,Z1894⟩,⟨(R u63 Z2811 63),(R Z7014 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3826,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1248,Z4767,Z1248,Z1248⟩,⟨(R u106 Z2116 106),Z5576,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3007 106),Z7169,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4054 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1397,Z4963,Z1397,Z1397⟩,⟨Z2343,Z6719,Z2343,Z2343⟩,⟨Z3184,(R (R Z7471 u40 40) u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z729 15),Z4346,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1773,Z5152,Z1773,Z1773⟩,⟨(R u113 Z2635 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3654,(R Z7806 u118 118),(R u65 Z225 65)⟩,⟨(R u22 Z1025 22),Z4586,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1924,(R Z5302 u84 84),Z1924,Z1924⟩,⟨Z2860,(R Z7057 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1292,Z4816,Z1292,Z1292⟩,⟨(R (R u106 Z2186 106) u108 108),Z5650,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3057 127),Z7340,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z581,Z4100,Z581,Z581⟩,⟨(R u96 Z1427 96),Z4988,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2382,Z6767,Z2382,Z2382⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R (R Z7581 u40 40) u94 94) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R (R Z7718 u94 94) u108 108),(R u1 Z91 1)⟩,⟨(R u15 Z760 15),Z4390,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,Z5192,Z1814,Z1814⟩,⟨Z2678,Z6942,Z2678,Z2678⟩⟩,⟨⟨Z277,Z3706,(R (R Z7831 u40 40) u104 104),Z277⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4686,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1955,Z5508,Z1955,Z1955⟩,⟨(R u49 Z2930 49),Z7106,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,⟨Z1318,Z4874,Z1318,Z1318⟩,⟨Z2231,Z5777,Z2231,Z2231⟩,⟨Z3097,(R (R Z7380 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R Z613 u108 108),Z4142,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5023,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R Z6807 u94 94),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3254 127),(R Z7623 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z152,Z3553,Z7742,Z152⟩,⟨(R u22 (R u18 Z877 18) 22),Z4436,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R Z1843 u40 40),(R Z5235 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2719 49),(R Z6989 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1159 88),Z4741,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2019,Z5548,Z2019,Z2019⟩,⟨Z2978,(R Z7135 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u106 Z500 106),Z4000,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1369,(R Z4922 u84 84),Z1369,Z1369⟩,⟨(R Z2266 u42 42),Z5816,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3128 63),(R Z7429 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4198 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6835 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R Z7647 u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,(R Z7685 u118 118),(R u65 Z23 65)⟩,⟨Z710,(R Z4247 u84 84),Z710,Z710⟩,⟨(R Z1736 u42 42),Z5107,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2595 49),(R Z6875 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3596,(R (R (R Z7777 u40 40) u104 104) u108 108),(R Z188 u84 84)⟩,⟨Z969,Z4502,Z969,Z969⟩,⟨Z1900,(R Z5277 u84 84),Z1900,Z1900⟩,⟨(R u63 Z2826 63),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3830,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1264,(R Z4774 u84 84),Z1264,Z1264⟩,⟨(R u106 Z2168 106),Z5584,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3011 106),Z7304,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z555 79),Z4066,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1404,Z4969,Z1404,Z1404⟩,⟨Z2348,Z6727,Z2348,Z2348⟩,⟨Z3197,(R Z7479 u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z736 15),Z4358,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1788,Z5157,Z1788,Z1788⟩,⟨Z2652,Z6919,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z233 65),Z3668,(R Z7813 u118 118),(R u65 Z233 65)⟩,⟨(R u22 Z1032 22),Z4600,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1932,(R Z5310 u84 84),Z1932,Z1932⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7071 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1298,Z4821,Z1298,Z1298⟩,⟨Z2191,Z5671,Z2191,Z2191⟩,⟨Z3068,(R (R Z7348 u94 94) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z588,Z4114,Z588,Z588⟩,⟨Z1436,Z4994,Z1436,Z1436⟩,⟨(R u106 Z2392 106),(R (R Z6772 u40 40) u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3234 63),(R (R Z7586 u94 94) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R (R (R Z7725 u94 94) u108 108) u118 118),(R u65 Z115 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4402,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1820,(R Z5219 u84 84),Z1820,Z1820⟩,⟨Z2685,(R Z6971 u94 94),Z2685,Z2685⟩⟩,⟨⟨Z288,Z3721,(R (R Z7835 u108 108) u118 118),Z288⟩,⟨(R u22 (R u18 Z1093 18) 22),Z4704,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5518,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2946 113),(R Z7116 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3974,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4904 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2240 u108 108),Z5782,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,(R Z7388 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R Z617 u108 108),Z4156,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1499 u95 95),Z5028,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6816 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3264,Z7627,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3561,(R (R (R Z7749 u40 40) u104 104) u108 108),Z158⟩,⟨Z917,Z4452,Z917,Z917⟩,⟨Z1854,(R Z5242 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2744 113),Z6993,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1171,Z4746,Z1171,Z1171⟩,⟨(R Z2028 u104 104),Z5553,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u42 42),(R Z7150 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z4012,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1376,(R Z4927 u84 84),Z1376,Z1376⟩,⟨(R Z2317 u47 47),Z5860,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3151 127),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,(R Z4204 u84 84),Z669,Z669⟩,⟨(R u96 (R u88 Z1652 88) 96),(R Z5059 u84 84),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2540 113),Z6839,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R Z7660 u40 40) u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z27 65)⟩,⟨Z719,Z4314,Z719,Z719⟩,⟨(R u106 Z1752 106),Z5113,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2610 49),(R Z6879 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3633,(R Z7788 u108 108),(R Z192 u84 84)⟩,⟨Z978,Z4510,Z978,Z978⟩,⟨Z1907,(R Z5283 u84 84),Z1907,Z1907⟩,⟨(R u127 Z2841 127),(R Z7027 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z390,Z3847,Z390,Z390⟩,⟨Z1282,(R Z4779 u84 84),Z1282,Z1282⟩,⟨(R u106 Z2172 106),Z5611,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),Z7324,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z565,Z4074,Z565,Z565⟩,⟨Z1414,Z4974,Z1414,Z1414⟩,⟨Z2356,Z6735,Z2356,Z2356⟩,⟨Z3201,(R Z7567 u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R (R Z7710 u94 94) u118 118),(R u65 Z62 65)⟩,⟨(R u79 Z744 79),Z4368,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,Z5163,Z1798,Z1798⟩,⟨Z2662,Z6928,Z2662,Z2662⟩⟩,⟨⟨Z247,Z3682,(R (R (R Z7823 u40 40) u104 104) u108 108),Z247⟩,⟨Z1069,Z4620,Z1069,Z1069⟩,⟨Z1942,Z5421,Z1942,Z1942⟩,⟨(R u88 Z2892 88),Z7095,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z1303 18),Z4829,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2204,Z5755,Z2204,Z2204⟩,⟨Z3086,(R Z7352 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z593,(R Z4122 u84 84),Z593,Z593⟩,⟨Z1452,Z5012,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6777 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z7596,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3515,(R Z7729 u94 94),(R u65 Z126 65)⟩,⟨(R u79 Z789 79),Z4414,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1827,(R Z5225 u84 84),Z1827,Z1827⟩,⟨(R Z2695 u84 84),(R Z6980 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z296 u86 86),Z3729,(R (R Z7844 u108 108) u118 118),(R Z296 u86 86)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4728,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z1975 u118 118),Z5523,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2955 113),(R (R Z7123 u94 94) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3980,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4911,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u48 Z2249 48),Z5790,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3118 u108 108),Z7392,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4178,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u22 Z1508 22),Z5034,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2528 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7631,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z162,Z3575,(R (R Z7753 u40 40) u104 104),Z162⟩,⟨Z934,Z4464,Z934,Z934⟩,⟨(R Z1867 u104 104),(R Z5248 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2761,Z6997,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),(R Z4751 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2096,Z5558,Z2096,Z2096⟩,⟨Z2995,(R (R (R Z7156 u40 40) u104 104) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z513 15),Z4032,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1387,(R Z4932 u84 84),Z1387,Z1387⟩,⟨Z2327,Z5872,Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R (R Z7442 u94 94) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,(R Z4216 u84 84),Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5065 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6844,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R (R Z7669 u40 40) u104 104),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R Z7676 u118 118),(R u1 Z5 1)⟩,⟨Z695,(R Z4230 u84 84),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨Z167,Z3582,(R (R Z7761 u108 108) u118 118),Z167⟩,⟨Z961,Z4478,Z961,Z961⟩,⟨Z1873,(R Z5268 u84 84),Z1873,Z1873⟩,⟨(R u22 Z2773 22),Z7010,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z349,Z3799,Z349,Z349⟩,⟨Z1238,Z4759,Z1238,Z1238⟩,⟨(R u106 Z2112 106),Z5572,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3004,(R Z7166 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z531 15),Z4048,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1393 u95 95),Z4953,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2340,Z6713,Z2340,Z2340⟩,⟨Z3175,(R (R Z7454 u40 40) u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R (R Z7695 u94 94) u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z726 15),Z4330,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1761,Z5136,Z1761,Z1761⟩,⟨(R u113 Z2632 113),(R Z6890 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3644,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u1 Z207 1)⟩,⟨Z990,Z4572,Z990,Z990⟩,⟨Z1920,(R Z5298 u84 84),Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R Z7034 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3858,Z406,Z406⟩,⟨Z1288,Z4811,Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u108 108),Z5622,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7336 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z577,Z4088,Z577,Z577⟩,⟨Z1423,Z4982,Z1423,Z1423⟩,⟨(R u106 Z2379 106),Z6745,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7577,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z753 79),Z4384,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1810,Z5186,Z1810,Z1810⟩,⟨Z2670,(R (R Z6939 u40 40) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u22 Z263 22),Z3697,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u22 Z263 22)⟩,⟨Z1075,Z4648,Z1075,Z1075⟩,⟨(R Z1947 u40 40),Z5470,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2926 49),Z7101,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,⟨(R u18 Z1308 18),Z4866,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2215 u47 47),Z5767,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3094,(R Z7368 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z605,Z4136,Z605,Z605⟩,⟨Z1491,Z5019,Z1491,Z1491⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z6788 u108 108),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u127 Z3250 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z139,Z3540,(R Z7736 u108 108),Z139⟩,⟨(R u113 (R u65 Z857 65) 113),Z4422,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1838,(R Z5232 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2707 49),(R Z6986 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3756,(R Z7851 u118 118),(R u15 Z302 15)⟩,⟨(R Z1154 u24 24),Z4737,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5542,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2966,Z7129,Z2966,Z2966⟩⟩,⟨⟨Z497,Z3995,Z497,Z497⟩,⟨Z1363,Z4918,Z1363,Z1363⟩,⟨(R u48 Z2260 48),Z5809,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3123 u108 108),(R Z7423 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,Z5046,Z1519,Z1519⟩,⟨(R u113 Z2533 113),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7641 u94 94) u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R Z7681 u108 108),(R u65 Z20 65)⟩,⟨Z704,(R Z4242 u84 84),Z704,Z704⟩,⟨(R Z1733 u42 42),Z5103,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2575 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z178,Z3593,(R Z7766 u118 118),Z178⟩,⟨(R Z965 u84 84),Z4492,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1896,(R Z5274 u84 84),Z1896,Z1896⟩,⟨(R u63 Z2814 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3827,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1259 u17 17),(R Z4770 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2119 106),Z5578,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3008 106),(R Z7170 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4056 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1398,Z4965,Z1398,Z1398⟩,⟨Z2344,(R Z6720 u94 94),Z2344,Z2344⟩,⟨Z3194,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3449,(R (R Z7700 u94 94) u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z731 15),Z4348,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1774,Z5154,Z1774,Z1774⟩,⟨(R u113 Z2636 113),(R Z6896 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,(R Z7809 u108 108),(R u65 Z226 65)⟩,⟨(R u22 Z1026 22),Z4587,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1929,(R Z5304 u84 84),Z1929,Z1929⟩,⟨Z2870,(R (R Z7061 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z426 1),Z3862,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z1293 18),Z4817,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 Z2187 106),Z5652,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3061 127),(R Z7341 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,Z4104,Z585,Z585⟩,⟨Z1430,Z4989,Z1430,Z1430⟩,⟨Z2383,(R Z6768 u94 94),Z2383,Z2383⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7583 u94 94) u108 108),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R Z7719 u94 94),(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4392,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1815,(R Z5208 u84 84),Z1815,Z1815⟩,⟨Z2679,Z6943,Z2679,Z2679⟩⟩,⟨⟨Z282,Z3716,(R (R (R Z7832 u40 40) u104 104) u118 118),Z282⟩,⟨(R u22 Z1084 22),Z4688,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1957,Z5511,Z1957,Z1957⟩,⟨(R u49 Z2932 49),(R Z7107 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3886,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1324,Z4892,Z1324,Z1324⟩,⟨(R Z2236 u108 108),Z5778,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R Z614 u108 108),Z4144,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5024,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2510 49),Z6808,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R Z7624 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z153,Z3555,(R Z7743 u108 108),Z153⟩,⟨(R u22 (R u18 Z881 18) 22),Z4440,(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨(R Z1844 u40 40),(R Z5237 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2738 113),(R (R Z6990 u94 94) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1161 88),Z4742,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),Z5549,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2983,(R Z7143 u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u106 Z501 106),Z4002,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1370,(R Z4923 u84 84),Z1370,Z1370⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨(R u63 Z3136 63),Z7431,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4199 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5055,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6836 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z7648,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R Z7687 u118 118),(R u65 Z24 65)⟩,⟨Z712,(R Z4248 u84 84),Z712,Z712⟩,⟨(R Z1737 u42 42),Z5109,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2596 49),(R (R Z6876 u108 108) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z189,Z3613,(R (R Z7778 u40 40) u104 104),Z189⟩,⟨(R u18 Z972 18),Z4504,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1901,(R Z5279 u84 84),Z1901,Z1901⟩,⟨(R u127 Z2834 127),(R (R Z7021 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3831,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1267,(R Z4775 u84 84),Z1267,Z1267⟩,⟨(R u106 Z2169 106),Z5585,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,(R Z7305 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z556 79),Z4068,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,Z4970,Z1408,Z1408⟩,⟨(R u48 Z2350 48),Z6728,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3198,(R (R Z7481 u108 108) u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3455,(R Z7706 u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u15 Z741 15) u47 47),Z4362,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1789,Z5159,Z1789,Z1789⟩,⟨Z2656,Z6920,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z237 65),Z3670,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u65 Z237 65)⟩,⟨Z1063,Z4604,Z1063,Z1063⟩,⟨Z1933,(R Z5311 u84 84),Z1933,Z1933⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7075 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1299 18),Z4823,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2192,Z5679,Z2192,Z2192⟩,⟨Z3071,(R Z7349 u94 94),Z3071,Z3071⟩⟩,⟨⟨Z589,Z4116,Z589,Z589⟩,⟨(R u96 Z1439 96),Z4999,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2393 106),(R Z6774 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3236 63),(R Z7587 u94 94),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R (R Z7726 u94 94) u108 108),(R u65 Z116 65)⟩,⟨(R u79 Z785 79),Z4404,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1821,(R Z5220 u84 84),Z1821,Z1821⟩,⟨Z2687,(R (R Z6975 u40 40) u104 104),Z2687,Z2687⟩⟩,⟨⟨Z291,Z3722,(R Z7836 u108 108),Z291⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4708,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z1972 u104 104),Z5519,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2947 113),(R Z7118 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3975,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1337 u94 94),Z4906,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2241,Z5786,Z2241,Z2241⟩,⟨Z3110,(R Z7389 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,⟨(R u22 Z1505 22),Z5030,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2525 113),Z6817,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z7628 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z159,Z3563,(R (R Z7750 u40 40) u104 104),Z159⟩,⟨Z922,Z4458,Z922,Z922⟩,⟨Z1860,(R Z5244 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2745 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1181 u95 95),Z4748,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2029,Z5554,Z2029,Z2029⟩,⟨(R Z2990 u42 42),(R (R (R Z7153 u40 40) u104 104) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z505 106),Z4016,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1377,(R Z4928 u84 84),Z1377,Z1377⟩,⟨(R Z2318 u47 47),Z5862,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3152 127),(R (R Z7439 u94 94) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,(R Z4206 u84 84),Z671,Z671⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5061 u84 84),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2541,(R (R Z6841 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3323,(R Z7662 u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R Z7691 u94 94),(R u65 Z28 65)⟩,⟨(R Z720 u94 94),Z4316,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u106 Z1753 106),Z5114,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2621 113),(R Z6881 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3637,(R (R Z7789 u108 108) u118 118),(R Z193 u84 84)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨Z1911,(R Z5284 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z7028 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3848,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1283,(R Z4781 u84 84),Z1283,Z1283⟩,⟨(R u106 Z2179 106),Z5614,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),(R Z7327 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z569,Z4076,Z569,Z569⟩,⟨(R Z1415 u32 32),Z4976,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2358,Z6736,Z2358,Z2358⟩,⟨Z3203,(R (R Z7571 u40 40) u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R Z7711 u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z747 79),Z4370,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,Z5164,Z1799,Z1799⟩,⟨Z2664,Z6929,Z2664,Z2664⟩⟩,⟨⟨(R u22 Z250 22),Z3683,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u22 Z250 22)⟩,⟨(R Z1070 u86 86),Z4628,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨(R u88 Z2903 88),(R Z7096 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1304,Z4836,Z1304,Z1304⟩,⟨(R Z2210 u47 47),Z5758,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3087,(R (R Z7355 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z594,(R Z4124 u84 84),Z594,Z594⟩,⟨Z1469,Z5013,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6778,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3245 63),Z7604,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3528,(R Z7731 u94 94),(R u65 Z127 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4416,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1828,(R Z5226 u84 84),Z1828,Z1828⟩,⟨(R Z2696 u84 84),(R Z6982 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z297 u86 86),Z3733,(R (R Z7846 u108 108) u118 118),(R Z297 u86 86)⟩,⟨Z1129,Z4732,Z1129,Z1129⟩,⟨(R (R Z1976 u104 104) u118 118),Z5527,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R Z7124 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z491,(R Z3982 u84 84),Z491,Z491⟩,⟨Z1341,Z4912,Z1341,Z1341⟩,⟨Z2250,Z5794,Z2250,Z2250⟩,⟨Z3119,(R Z7395 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),Z4180,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1509 22),Z5035,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2529 113),(R Z6824 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7633 u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨Z163,Z3577,(R Z7754 u108 108),Z163⟩,⟨Z935,Z4466,Z935,Z935⟩,⟨(R Z1868 u108 108),(R Z5253 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u22 Z2766 22),(R Z6999 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4753,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2102,Z5561,Z2102,Z2102⟩,⟨(R u106 Z2997 106),(R (R Z7157 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z518 15),Z4038,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1388 u95 95),(R Z4934 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2328,(R Z6497 u94 94),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z7443 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R Z4218 u84 84),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5067 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6846 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3327,(R (R Z7670 u40 40) u104 104),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R Z7678 u108 108),(R u1 Z9 1)⟩,⟨Z696,(R Z4232 u84 84),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5088,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6865 u40 40) u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨Z172,Z3585,(R Z7762 u108 108),Z172⟩,⟨Z962,Z4480,Z962,Z962⟩,⟨Z1879,(R Z5269 u84 84),Z1879,Z1879⟩,⟨Z2806,(R Z7011 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨Z1239,Z4763,Z1239,Z1239⟩,⟨(R u106 Z2113 106),Z5574,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),Z7167,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4050,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1394,Z4957,Z1394,Z1394⟩,⟨Z2341,Z6715,Z2341,Z2341⟩,⟨Z3177,(R Z7463 u108 108),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3436,(R Z7696 u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z727 15),Z4332,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,Z5148,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6891,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3647,(R (R Z7799 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R Z995 u24 24),Z4582,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1922,(R Z5300 u84 84),Z1922,Z1922⟩,⟨Z2855,(R Z7036 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3859,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u18 Z1290 18),Z4813,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5623,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3051 127),(R Z7338 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,Z4092,Z579,Z579⟩,⟨Z1424,Z4983,Z1424,Z1424⟩,⟨(R u106 Z2380 106),(R Z6746 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3226 u94 94),(R Z7578 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3488,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R Z87 u82 82)⟩,⟨(R (R u79 Z757 79) u95 95),Z4387,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1812,Z5190,Z1812,Z1812⟩,⟨Z2671,Z6940,Z2671,Z2671⟩⟩,⟨⟨(R u22 Z267 22),Z3703,(R (R Z7829 u40 40) u104 104),(R u22 Z267 22)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4676,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z1948 u40 40),Z5472,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2927 49),(R Z7102 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z470,Z3882,Z470,Z470⟩,⟨Z1311,Z4867,Z1311,Z1311⟩,⟨Z2229,Z5774,Z2229,Z2229⟩,⟨Z3095,(R (R (R Z7378 u40 40) u104 104) u108 108),Z3095,Z3095⟩⟩,⟨⟨Z608,Z4138,Z608,Z608⟩,⟨Z1492,Z5020,Z1492,Z1492⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6790,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3251 127),(R Z7618 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z141,Z3542,(R Z7739 u118 118),Z141⟩,⟨(R u22 (R u18 Z875 18) 22),Z4424,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R Z1839 u40 40),(R Z5233 u84 84),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2712 49),(R (R Z6987 u94 94) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3758,(R Z7852 u118 118),(R u15 Z305 15)⟩,⟨(R u88 Z1156 88),Z4738,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5545,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2972,(R (R Z7130 u40 40) u104 104),Z2972,Z2972⟩⟩,⟨⟨(R u106 Z498 106),Z3996,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1364,Z4919,Z1364,Z1364⟩,⟨(R u48 Z2261 48),Z5810,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3124,Z7424,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R Z4194 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1520 22),Z5048,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2534 113),(R Z6833 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z7642 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3394,Z7682,(R u65 Z21 65)⟩,⟨Z706,(R Z4244 u84 84),Z706,Z706⟩,⟨(R Z1734 u42 42),Z5105,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6873,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z182,Z3594,(R Z7768 u118 118),Z182⟩,⟨(R Z966 u84 84),Z4494,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R Z5275 u84 84),Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R (R Z7018 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3828,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1260 u17 17),(R Z4771 u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2135,Z5579,Z2135,Z2135⟩,⟨Z3009,(R Z7296 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z550 79),Z4062,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,Z4966,Z1402,Z1402⟩,⟨Z2345,(R (R Z6724 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3195,(R (R Z7473 u40 40) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7701 u94 94),(R u1 Z39 1)⟩,⟨(R u15 Z732 15),Z4350,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1782,Z5155,Z1782,Z1782⟩,⟨Z2645,(R Z6899 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3661,(R (R Z7810 u108 108) u118 118),(R u65 Z227 65)⟩,⟨(R u22 Z1027 22),Z4588,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1930,(R Z5305 u84 84),Z1930,Z1930⟩,⟨(R Z2880 u40 40),Z7065,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u18 Z1296 18),Z4818,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5669,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z7343 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,Z4111,Z586,Z586⟩,⟨(R u96 Z1432 96),Z4990,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2384,Z6769,Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R Z7584 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R (R Z7723 u94 94) u108 108),(R u1 Z101 1)⟩,⟨(R u15 Z763 15),Z4398,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R Z5212 u84 84),Z1817,Z1817⟩,⟨Z2681,(R Z6944 u118 118),Z2681,Z2681⟩⟩,⟨⟨Z284,Z3718,(R Z7833 u108 108),Z284⟩,⟨(R u22 Z1085 22),Z4692,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1959,Z5512,Z1959,Z1959⟩,⟨(R u113 Z2940 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u42 42),(R Z3907 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1330,Z4897,Z1330,Z1330⟩,⟨(R Z2237 u108 108),Z5780,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3101,(R (R Z7382 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R Z615 u108 108),Z4152,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5026,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2511 49),Z6812,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z154,Z3559,Z7744,Z154⟩,⟨(R u22 (R u18 Z882 18) 22),Z4448,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1847,(R Z5238 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2739 113),(R Z6991 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1162 88),Z4743,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),Z5550,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R (R Z7145 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z502,Z4004,Z502,Z502⟩,⟨Z1371,(R Z4924 u84 84),Z1371,Z1371⟩,⟨Z2300,Z5837,Z2300,Z2300⟩,⟨(R u63 Z3138 63),(R Z7432 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4200 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5056,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2538 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z7650 u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R Z7688 u94 94),(R u65 Z25 65)⟩,⟨Z715,(R Z4250 u84 84),Z715,Z715⟩,⟨(R u106 Z1749 106),Z5110,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2597 49),(R Z6877 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3620,(R (R Z7779 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R u18 Z973 18),Z4506,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1905,(R Z5280 u84 84),Z1905,Z1905⟩,⟨(R u127 Z2837 127),(R Z7022 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3832,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1268,(R Z4776 u84 84),Z1268,Z1268⟩,⟨(R u106 Z2170 106),Z5586,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,(R Z7321 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4070,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1409,Z4971,Z1409,Z1409⟩,⟨(R u48 Z2351 48),(R Z6729 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3199,(R Z7482 u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R (R Z7707 u94 94) u108 108),(R u1 Z44 1)⟩,⟨(R u79 Z742 79),Z4364,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,Z5160,Z1796,Z1796⟩,⟨Z2658,(R Z6921 u94 94),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z238 65),Z3672,(R (R Z7819 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1064,Z4612,Z1064,Z1064⟩,⟨Z1934,(R Z5312 u84 84),Z1934,Z1934⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7077 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1300,Z4824,Z1300,Z1300⟩,⟨Z2193,Z5696,Z2193,Z2193⟩,⟨Z3079,(R Z7350 u94 94),Z3079,Z3079⟩⟩,⟨⟨Z590,Z4118,Z590,Z590⟩,⟨(R Z1444 u84 84),Z5000,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2394,Z6775,Z2394,Z2394⟩,⟨(R u63 Z3237 63),(R Z7592 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R Z7727 u94 94),(R u65 Z117 65)⟩,⟨(R u79 Z786 79),Z4410,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,(R Z5222 u84 84),Z1822,Z1822⟩,⟨Z2690,(R Z6977 u108 108),Z2690,Z2690⟩⟩,⟨⟨(R Z294 u86 86),Z3725,Z7837,(R Z294 u86 86)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z4724,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5520,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z7119 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,Z3976,Z486,Z486⟩,⟨(R Z1338 u82 82),Z4907,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u48 Z2247 48),Z5787,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3112,(R (R Z7390 u108 108) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z621 15),Z4168,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,Z5031,Z1506,Z1506⟩,⟨(R u113 Z2526 113),(R Z6818 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7629,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z160,Z3566,(R (R Z7751 u40 40) u104 104),Z160⟩,⟨Z925,Z4460,Z925,Z925⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5245 u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2750 u118 118),Z6995,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3767,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4749,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2083,Z5556,Z2083,Z2083⟩,⟨(R Z2991 u42 42),(R (R Z7154 u40 40) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z506,Z4020,Z506,Z506⟩,⟨Z1381,(R Z4929 u84 84),Z1381,Z1381⟩,⟨(R Z2319 u47 47),Z5867,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3153 127),(R Z7440 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R Z4208 u84 84),Z688,Z688⟩,⟨Z1659,(R Z5063 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2542 49),Z6842,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R (R Z7667 u40 40) u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3420,(R (R Z7692 u94 94) u108 108),(R u65 Z29 65)⟩,⟨(R Z721 u94 94),Z4318,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u106 Z1755 106),Z5118,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2622 113),Z6882,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3639,(R Z7790 u108 108),Z194⟩,⟨(R u18 Z984 18),Z4556,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1917,(R Z5289 u84 84),Z1917,Z1917⟩,⟨(R u127 Z2847 127),(R (R Z7029 u108 108) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3849,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1285,(R Z4782 u84 84),Z1285,Z1285⟩,⟨(R u106 Z2180 106),Z5615,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3042,(R Z7330 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z573,Z4082,Z573,Z573⟩,⟨(R Z1416 u32 32),Z4977,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u48 Z2362 48),Z6738,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3209,(R Z7573 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u65 Z65 65)⟩,⟨(R u79 Z748 79),Z4372,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1800,Z5181,Z1800,Z1800⟩,⟨Z2665,(R Z6930 u118 118),Z2665,Z2665⟩⟩,⟨⟨Z251,Z3684,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),Z251⟩,⟨(R Z1071 u86 86),Z4632,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,Z5429,Z1944,Z1944⟩,⟨(R (R Z2906 u104 104) u118 118),Z7097,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u18 Z1305 18),Z4848,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2211 u47 47),Z5759,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3091,(R Z7357 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,⟨Z1470,Z5015,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6781,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7611,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R (R Z7732 u94 94) u118 118),(R u65 Z128 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4418,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1832,(R Z5227 u84 84),Z1832,Z1832⟩,⟨(R Z2697 u84 84),(R Z6983 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z298 u86 86),Z3735,(R Z7847 u108 108),(R Z298 u86 86)⟩,⟨(R Z1150 u24 24),Z4733,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1977,Z5529,Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z7125 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z492 106),(R Z3984 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1343,Z4913,Z1343,Z1343⟩,⟨Z2251,Z5804,Z2251,Z2251⟩,⟨(R Z3120 u108 108),Z7396,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z643,Z4182,Z643,Z643⟩,⟨Z1510,Z5042,Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6826,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨Z164,Z3578,(R Z7757 u118 118),Z164⟩,⟨(R Z940 u17 17),Z4468,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5255 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2767,Z7001,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4754,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2107 u42 42),Z5563,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2998,(R Z7163 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z519 15),Z4040,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1389 u95 95),(R Z4935 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2329,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z692,(R Z4220 u84 84),Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5068 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6847,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3359,(R Z7679 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨Z697,(R Z4234 u84 84),Z697,Z697⟩,⟨Z1712,Z5093,Z1712,Z1712⟩,⟨(R u113 Z2569 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z174,Z3589,(R Z7764 u118 118),Z174⟩,⟨Z963,Z4484,Z963,Z963⟩,⟨Z1880,(R Z5271 u84 84),Z1880,Z1880⟩,⟨(R u63 Z2808 63),Z7012,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z354,Z3823,Z354,Z354⟩,⟨Z1247,Z4766,Z1247,Z1247⟩,⟨(R u106 Z2115 106),Z5575,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3006,(R Z7168 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z543 79),Z4052,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1396,Z4958,Z1396,Z1396⟩,⟨Z2342,Z6716,Z2342,Z2342⟩,⟨Z3182,(R Z7466 u118 118),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3437,(R Z7697 u94 94),Z35⟩,⟨(R u15 Z728 15),Z4336,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,Z5151,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6893,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u65 Z221 65)⟩,⟨Z1023,Z4584,Z1023,Z1023⟩,⟨Z1923,(R Z5301 u84 84),Z1923,Z1923⟩,⟨Z2859,Z7055,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1291,Z4814,Z1291,Z1291⟩,⟨(R (R u106 Z2185 106) u108 108),Z5640,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3056 127),Z7339,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,⟨(R u96 Z1426 96),Z4985,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2381 106),Z6764,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7580 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R (R (R Z7717 u40 40) u94 94) u104 104),Z88⟩,⟨(R u15 Z759 15),Z4388,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,Z5191,Z1813,Z1813⟩,⟨Z2673,(R Z6941 u108 108),Z2673,Z2673⟩⟩,⟨⟨Z275,Z3704,(R (R (R Z7830 u40 40) u104 104) u118 118),Z275⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4684,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R Z1950 u40 40),Z5486,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2929 49),Z7104,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z471,Z3883,Z471,Z471⟩,⟨Z1317,Z4870,Z1317,Z1317⟩,⟨Z2230,Z5776,Z2230,Z2230⟩,⟨Z3096,(R (R Z7379 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,⟨Z1493,Z5021,Z1493,Z1493⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6791 u118 118),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3253 127),Z7622,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z147,Z3543,(R (R Z7741 u40 40) u104 104),Z147⟩,⟨(R u22 (R u18 Z876 18) 22),Z4432,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R Z1840 u40 40),(R Z5234 u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2717 49),(R Z6988 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1158 88),Z4739,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2015,Z5546,Z2015,Z2015⟩,⟨Z2976,Z7133,Z2976,Z2976⟩⟩,⟨⟨Z499,Z3998,Z499,Z499⟩,⟨Z1366,Z4920,Z1366,Z1366⟩,⟨Z2262,Z5814,Z2262,Z2262⟩,⟨(R u63 Z3127 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4196 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5050,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7645 u40 40) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3395,(R Z7683 u118 118),(R u65 Z22 65)⟩,⟨Z708,(R Z4246 u84 84),Z708,Z708⟩,⟨Z1735,Z5106,Z1735,Z1735⟩,⟨Z2594,(R Z6874 u108 108),Z2594,Z2594⟩⟩,⟨⟨Z185,Z3595,(R Z7774 u118 118),Z185⟩,⟨(R Z967 u84 84),Z4496,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z5276 u84 84),Z1899,Z1899⟩,⟨(R u63 Z2821 63),(R (R Z7019 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3829,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1262,(R Z4772 u84 84),Z1262,Z1262⟩,⟨(R u106 Z2167 106),Z5580,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3010 106),(R Z7302 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4064,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,Z4967,Z1403,Z1403⟩,⟨Z2347,(R Z6726 u108 108),Z2347,Z2347⟩,⟨Z3196,(R Z7474 u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3452,(R Z7704 u94 94),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z735 15),Z4352,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,Z5156,Z1787,Z1787⟩,⟨Z2647,Z6917,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R Z7811 u108 108),(R u65 Z232 65)⟩,⟨(R u22 Z1031 22),Z4592,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1931,(R Z5306 u84 84),Z1931,Z1931⟩,⟨(R Z2881 u24 24),Z7070,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1297 18),Z4820,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2189,Z5670,Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z587,Z4112,Z587,Z587⟩,⟨(R u96 Z1433 96),Z4993,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2391 106),Z6771,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3233 63),(R Z7585 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R (R Z7724 u94 94) u108 108),(R u1 Z104 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4400,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1818,(R Z5214 u84 84),Z1818,Z1818⟩,⟨Z2684,(R Z6960 u94 94),Z2684,Z2684⟩⟩,⟨⟨Z286,Z3719,(R Z7834 u108 108),Z286⟩,⟨(R u22 Z1086 22),Z4700,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1968,Z5515,Z1968,Z1968⟩,⟨(R u113 Z2943 113),Z7114,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3915,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4903,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2238 u108 108),Z5781,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3106,(R Z7383 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z616 u108 108),Z4155,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5027,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2518 49),(R Z6813 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7626 u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z155,Z3560,(R Z7746 u118 118),Z155⟩,⟨(R u18 (R Z888 u17 17) 18),Z4450,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1848,(R Z5241 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2743 113),Z6992,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3763,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,Z4745,Z1168,Z1168⟩,⟨(R Z2027 u104 104),Z5551,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2988 u42 42),Z7148,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z4010,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1375,(R Z4925 u84 84),Z1375,Z1375⟩,⟨Z2302,Z5855,Z2302,Z2302⟩,⟨(R u63 Z3140 63),(R Z7434 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4202 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5058 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2539 113),(R Z6838 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3319,(R (R Z7653 u40 40) u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R Z7689 u94 94),(R u65 Z26 65)⟩,⟨(R Z718 u94 94),(R Z4252 u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1751,Z5112,Z1751,Z1751⟩,⟨(R u49 Z2598 49),Z6878,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3632,(R (R (R Z7780 u40 40) u104 104) u118 118),(R Z191 u84 84)⟩,⟨(R u18 Z974 18),Z4508,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1906,(R Z5282 u84 84),Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R Z7025 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3842,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1271,(R Z4778 u84 84),Z1271,Z1271⟩,⟨(R u106 Z2171 106),Z5608,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),Z7322,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z562,Z4072,Z562,Z562⟩,⟨Z1410,Z4973,Z1410,Z1410⟩,⟨(R u48 Z2352 48),Z6732,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3200,(R Z7484 u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3458,(R Z7708 u94 94),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z743 79),Z4366,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,Z5162,Z1797,Z1797⟩,⟨Z2661,(R (R Z6925 u40 40) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u65 Z239 65)⟩,⟨Z1065,Z4616,Z1065,Z1065⟩,⟨Z1941,Z5418,Z1941,Z1941⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7080 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z1302 18),Z4825,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2197,Z5707,Z2197,Z2197⟩,⟨Z3085,(R (R Z7351 u94 94) u118 118),Z3085,Z3085⟩⟩,⟨⟨Z591,Z4120,Z591,Z591⟩,⟨Z1447,Z5001,Z1447,Z1447⟩,⟨(R Z2398 u112 112),Z6776,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3238 63),(R Z7595 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3508,(R (R Z7728 u94 94) u118 118),(R u65 Z118 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4412,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1826,(R Z5223 u84 84),Z1826,Z1826⟩,⟨Z2694,Z6979,Z2694,Z2694⟩⟩,⟨⟨Z295,Z3726,(R Z7843 u108 108),Z295⟩,⟨(R u22 Z1096 22),Z4726,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5522,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z488,Z3978,Z488,Z488⟩,⟨(R (R Z1339 u82 82) u94 94),Z4908,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u48 Z2248 48),Z5788,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,(R Z7391 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,Z5033,Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6819,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7630 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨Z161,Z3572,(R (R (R Z7752 u40 40) u104 104) u118 118),Z161⟩,⟨Z926,Z4462,Z926,Z926⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5246 u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u22 Z2757 22),(R Z6996 u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3769,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4750,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2095,Z5557,Z2095,Z2095⟩,⟨(R u106 Z2994 106),(R (R Z7155 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z512,Z4028,Z512,Z512⟩,⟨Z1382,(R Z4931 u84 84),Z1382,Z1382⟩,⟨Z2326,Z5868,Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z7441 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,(R Z4214 u84 84),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5064 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6843 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3432,(R Z7693 u94 94),(R u65 Z30 65)⟩,⟨(R Z722 u94 94),Z4322,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u106 Z1756 106),Z5128,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2623 113),(R Z6883 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R Z7792 u118 118),(R u1 Z195 1)⟩,⟨(R u18 Z985 18),Z4566,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1918,(R Z5290 u84 84),Z1918,Z1918⟩,⟨(R u127 Z2849 127),Z7031,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3854,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1286,(R Z4783 u84 84),Z1286,Z1286⟩,⟨(R u106 Z2181 106),Z5616,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3045 127),(R Z7332 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z574,Z4084,Z574,Z574⟩,⟨(R Z1420 u32 32),Z4978,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 Z2363 48),(R (R Z6741 u40 40) u104 104),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3215,Z7574,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u65 Z66 65)⟩,⟨(R u79 Z750 79),Z4374,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,Z5184,Z1808,Z1808⟩,⟨Z2666,Z6934,Z2666,Z2666⟩⟩,⟨⟨(R u22 Z261 22),Z3686,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u22 Z261 22)⟩,⟨(R Z1072 u86 86),Z4640,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1945 u40 40),Z5430,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2920 49),Z7098,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,⟨(R u18 Z1306 18),Z4859,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2212 u47 47),Z5760,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3092,(R Z7360 u118 118),Z3092,Z3092⟩⟩,⟨⟨Z602,Z4132,Z602,Z602⟩,⟨Z1471,Z5016,Z1471,Z1471⟩,⟨(R u48 Z2467 48),(R Z6782 u94 94),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3248 127),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,Z7733,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4419,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1833,(R Z5229 u84 84),Z1833,Z1833⟩,⟨(R Z2698 u84 84),(R Z6984 u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z299 u86 86),Z3738,(R (R Z7848 u108 108) u118 118),(R Z299 u86 86)⟩,⟨(R Z1151 u24 24),(R Z4734 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5530,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2961,(R (R Z7126 u94 94) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u106 Z495 106),Z3990,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1356,Z4915,Z1356,Z1356⟩,⟨Z2252,Z5805,Z2252,Z2252⟩,⟨(R Z3121 u108 108),(R Z7412 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1517 22),Z5044,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2531 113),(R Z6827 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z165,Z3579,(R Z7759 u108 108),Z165⟩,⟨(R Z941 u17 17),Z4474,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5256 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u22 Z2768 22),(R Z7007 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3793,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,Z4755,Z1235,Z1235⟩,⟨(R Z2108 u42 42),Z5564,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3001 106),(R Z7164 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4044,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1390 u95 95),(R Z4936 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2330,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R Z7448 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R Z4222 u84 84),Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5070 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6849 u40 40) u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3351,(R (R Z7672 u40 40) u104 104),Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41146 ok41146)
