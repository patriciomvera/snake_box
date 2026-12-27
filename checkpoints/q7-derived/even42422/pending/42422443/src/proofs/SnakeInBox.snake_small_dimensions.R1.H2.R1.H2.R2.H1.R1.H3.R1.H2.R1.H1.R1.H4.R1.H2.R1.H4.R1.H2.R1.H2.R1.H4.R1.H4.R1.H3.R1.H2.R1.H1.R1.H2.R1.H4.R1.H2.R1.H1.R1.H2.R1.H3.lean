import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s26842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783715955561054232) (lf 57349) (lf 57349)) (node (lf 864779649611399312) (lf 8855401009271242670104) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 120960574963908) (lf 14965571604) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846250203) (lf 120957419880486) (lf 16846250203) (lf 16846250203))) (node (node (lf 92919001325701) (lf 138549404860460) (lf 92919001325701) (lf 92919001325701)) (node (lf 11142328850567594819598) (lf 864783491727196200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138553297944788) (lf 1826932) (lf 138553297944788) (lf 138553297944788)) (node (lf 3260675) (lf 8117513256112264724548) (lf 3260675) (lf 3260675))) (node (node (lf 9346855575561) (lf 1117009268907638868) (lf 9346855575561) (lf 9346855575561)) (node (lf 516151) (lf 1080977167783411756) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 111059801817096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440955)) (node (node (lf 10537361547) (lf 8043483061248158040088) (lf 10537361547) (lf 10537361547)) (node (lf 42336231399437) (lf 1080980466318344268) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 8707854071681992327180) (lf 16040714415) (lf 16040714415)) (lf 3309929))) (node (node (node (lf 1597575) (lf 1134996726496591896) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 9150341751067296202780) (lf 30239724216359) (lf 30239724216359)) (node (lf 1108007568553951382) (lf 105014769303588) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050861) (lf 14093533234) (lf 17249050861) (lf 17249050861))) (node (node (lf 11476787339) (lf 878307492667850806) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 7896071247040891846696) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1044942878508122180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 990907374527807570) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 7895891089861657165840) (lf 1204243) (lf 1204243)) (node (lf 1614019) (lf 7822257252446690033710) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 8707773004689676255240) (lf 136905372803241) (lf 136905372803241)) (lf 3293509)) (node (node (lf 10478164982626875817996) (lf 819738698689380376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1504245711217672206) (lf 9150548944137946316878) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7852679251) (lf 950292) (lf 7852679251) (lf 7852679251)) (lf 3342709))) (node (node (node (lf 4630814725) (lf 1080953531236483100) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 7822203199355556839452) (lf 57727112241189) (lf 57727112241189)) (node (lf 12765696388745191309338) (lf 12819152934) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056431) (lf 120959835799626) (lf 2056431) (lf 2056431))) (node (node (lf 81000834017453136398098442) (lf 927847087293972544) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16711606425) (lf 9298113868637915480104) (lf 16711606425) (lf 16711606425)) (node (lf 8929278100447367282850) (lf 115461539659858) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 10182981046450943836164) (lf 783705503087034384) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12027736550504854511682) (lf 864793388137316410) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 1044912086343516172) (lf 15772246187) (lf 15772246187)) (lf 3408207)) (node (node (lf 10551816850932691550222) (lf 7084369463003828371480) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 102158438020455122562727954) (lf 860264503768612872) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 11408850980) (lf 8121147479) (lf 8121147479)) (lf 89619861889040))) (node (node (node (lf 13355901063) (lf 100066497314860) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 8043735265026314502172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241869853) (lf 13154902084) (lf 6241869853) (lf 6241869853)) (node (lf 8658034753) (lf 990900775847247922) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154239499) (lf 116559171977292) (lf 3154239499) (lf 3154239499)) (node (lf 16845856939) (lf 1116994970222805036) (lf 16845856939) (lf 16845856939)) (node (lf 1892455) (lf 74770146295816) (lf 1892455) (lf 1892455)) (lf 3391789)) (node (node (lf 14429642887) (lf 1134986279256686608) (lf 14429642887) (lf 14429642887)) (node (lf 127556637982856) (lf 9298086860234290741312) (lf 127556637982856) (lf 127556637982856)) (node (lf 131957302051044) (lf 9396191244) (lf 131957302051044) (lf 131957302051044)) (lf 3318163)) (node (node (lf 1318945) (lf 927825091357147160) (lf 1318945) (lf 1318945)) (node (lf 5704933397) (lf 105012755857420) (lf 5704933397) (lf 5704933397)) (node (lf 8121131113) (lf 1044942872669356068) (lf 8121131113) (lf 8121131113)) (lf 864780748316999696)))) (node (node (node (node (lf 155655) (lf 837759151089598488) (lf 155655) (lf 155655)) (node (lf 352291) (lf 9298140881439586730008) (lf 352291) (lf 352291)) (node (lf 14765695172) (lf 4228268052) (lf 14765695172) (lf 14765695172)) (node (lf 68727732084845) (lf 7305793449980110340134) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11342585993) (lf 878307492130979886) (lf 11342585993) (lf 11342585993)) (node (lf 131403384971407) (lf 963862685005742120) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827035) (lf 111063492804658) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 990899677946413124) (lf 3326211) (lf 3326211))) (node (node (lf 1224988445433233416) (lf 1117010368419266646) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564855) (lf 1080980466318344236) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 129751499767816) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3350935)) (node (node (lf 12550627467) (lf 756688303235072024) (lf 12550627467) (lf 12550627467)) (node (lf 59929625468997) (lf 1117010363385823308) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657386792662171752) (lf 107756703219732) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342701))) (node (node (node (lf 1597587) (lf 89620667007004) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 837755296490553372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167513) (lf 12818202660) (lf 5839167513) (lf 5839167513)) (node (lf 1056891) (lf 108864805060676) (lf 1056891) (lf 1056891))) (node (node (lf 13624500363) (lf 1135007172595253302) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578646) (lf 927833887450169384) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876163) (lf 909835989198389318) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 5570207763) (lf 702640711807500304) (lf 5570207763) (lf 5570207763)) (node (lf 1613893) (lf 954858784151928878) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 76968230027276) (lf 1925227) (lf 1925227)) (lf 3227975)) (node (node (lf 14832345243) (lf 954846689523761176) (lf 14832345243) (lf 14832345243)) (node (lf 16040714443) (lf 9150548947436481200212) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 120952453480468) (lf 16846315731) (lf 16846315731)) (lf 3187075))) (node (node (node (lf 107761535877253) (lf 1134996726765027356) (lf 107761535877253) (lf 107761535877253)) (node (lf 1333122667058085896) (lf 8043645193033766928412) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 121510733373595) (lf 1004411579695415334) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 120960372670546) (lf 2023647) (lf 2023647))) (node (node (lf 86321394720901) (lf 963875884313002048) (lf 86321394720901) (lf 86321394720901)) (node (lf 1384601) (lf 9150666016837537234984) (lf 1384601) (lf 1384601)) (node (lf 7047258181) (lf 630578715964833800) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 1677910023) (lf 954842291477250064) (lf 1677910023) (lf 1677910023)) (node (lf 14430101703) (lf 8855419042361449857082) (lf 14430101703) (lf 14430101703)) (node (lf 62129722712141) (lf 7231871351402665394188) (lf 62129722712141) (lf 62129722712141)) (lf 3162451)) (node (node (lf 1564833) (lf 7084387477402337886232) (lf 1564833) (lf 1564833)) (node (lf 133605361361107) (lf 860280996443275272) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 13556596772) (lf 16712130803) (lf 16712130803)) (lf 102265520676922))) (node (node (node (lf 9739988966106397196292) (lf 10939367468) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 8043744272225569259548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241820749) (lf 13557555274) (lf 6241820749) (lf 6241820749)) (node (lf 17249050873) (lf 990902974870536242) (lf 17249050873) (lf 17249050873))) (node (node (lf 5301985295) (lf 136352529055820) (lf 5301985295) (lf 5301985295)) (node (lf 16980123835) (lf 963875879145439276) (lf 16980123835) (lf 16980123835)) (node (lf 7047274535) (lf 74770146426888) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 1677910025) (lf 9150539902853831098384) (lf 1677910025) (lf 1677910025)) (node (lf 43435877294091) (lf 9298113881832055013440) (lf 43435877294091) (lf 43435877294091)) (node (lf 1957999) (lf 8117450174931155845132) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 270365) (lf 1080947480969445400) (lf 270365) (lf 270365)) (node (lf 64327135158293) (lf 14966423564) (lf 64327135158293) (lf 64327135158293)) (node (lf 140754200477928) (lf 1044943972181000228) (lf 140754200477928) (lf 140754200477928)) (lf 954852740864573456)))) (node (node (node (node (lf 1106053) (lf 107212584878104) (lf 1106053) (lf 1106053)) (node (lf 24741763391493) (lf 756690502258327580) (lf 24741763391493) (lf 24741763391493)) (node (lf 5839052823) (lf 108864469516308) (lf 5839052823) (lf 5839052823)) (node (lf 14020102025499227619420) (lf 108863060230186) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 2885787659) (lf 963865988708352046) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 1134999473395957800) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 843877) (lf 127556167467058) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 8707773038774536716358) (lf 3178761) (lf 3178761))) (node (node (lf 79724190736521) (lf 1135039058432458864) (lf 79724190736521) (lf 79724190736521)) (node (lf 1441222253865320480) (lf 1117010363385823276) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 136905372803303) (lf 945830694041829384) (lf 136905372803303) (lf 136905372803303)) (lf 3473729)) (node (node (lf 1286173) (lf 756688305382555672) (lf 1286173) (lf 1286173)) (node (lf 12249124504285601153092) (lf 1135026961187029068) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194349) (lf 11408850964) (lf 16175194349) (lf 16175194349)) (lf 3457393))) (node (node (node (lf 1409359877) (lf 837759151358033948) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 954848888547016732) (lf 127005338443943) (lf 127005338443943)) (node (lf 991317) (lf 108864469516324) (lf 991317) (lf 991317)) (node (lf 974959) (lf 129755526299716) (lf 974959) (lf 974959))) (node (node (lf 42332338626571) (lf 954865386523361338) (lf 42332338626571) (lf 42332338626571)) (node (lf 16577388711) (lf 1080956277062467624) (lf 16577388711) (lf 16577388711)) (node (lf 1892547) (lf 1044943978019749958) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 14161240211) (lf 7084306408210998558736) (lf 14161240211) (lf 14161240211)) (node (lf 11953940561512599404548) (lf 8855392014166615818286) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 1044912086343385100) (lf 16040960235) (lf 16040960235)) (lf 3195211)) (node (node (lf 14832345229) (lf 1116976278525018136) (lf 14832345229) (lf 14832345229)) (node (lf 1974479) (lf 9298276022413756923988) (lf 1974479) (lf 1974479)) (node (lf 68727597867093) (lf 945863679390810132) (lf 68727597867093) (lf 68727597867093)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 92363473387560) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 927827290380402716) (lf 128104447402121) (lf 128104447402121)) (node (lf 8191345281055680184474) (lf 12819185706) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 129757136912476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85771571798154) (lf 1080969474624847936) (lf 85771571798154) (lf 85771571798154)) (node (lf 16711688345) (lf 95662612267052) (lf 16711688345) (lf 16711688345)) (node (lf 7315693605) (lf 76974940848136) (lf 7315693605) (lf 7315693605)) (lf 3260709)) (node (node (lf 5838921751) (lf 837748700628860944) (lf 5838921751) (lf 5838921751)) (node (lf 15637995717) (lf 963875879145537600) (lf 15637995717) (lf 15637995717)) (node (lf 68726792233005) (lf 765688910251900940) (lf 68726792233005) (lf 68726792233005)) (lf 3342675)) (node (node (lf 1564827) (lf 864774696439644184) (lf 1564827) (lf 1564827)) (node (lf 8043744303020015894674) (lf 891817738707189768) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 15838576676) (lf 16577880279) (lf 16577880279)) (lf 138549404860483))) (node (node (node (lf 9740061028098951421956) (lf 116559171977260) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 24741897609229) (lf 9150566931048665137180) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241755165) (lf 14765514844) (lf 6241755165) (lf 6241755165)) (node (lf 17249018049) (lf 1044950569250865202) (lf 17249018049) (lf 17249018049))) (node (node (lf 13892722831) (lf 1080977171206242382) (lf 13892722831) (lf 13892722831)) (node (lf 1581213) (lf 113254932774956) (lf 1581213) (lf 1581213)) (node (lf 16040927463) (lf 1062924286098178056) (lf 16040927463) (lf 16040927463)) (lf 3277107)) (node (node (lf 10805780617) (lf 6198808653873847435288) (lf 10805780617) (lf 10805780617)) (node (lf 129207314768011) (lf 9298140903429819285568) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449927727) (lf 8117459182130410602508) (lf 7449927727) (lf 7449927727)) (lf 3162467)) (node (node (lf 4362346513) (lf 7896134288639582126104) (lf 4362346513) (lf 4362346513)) (node (lf 7852433477) (lf 891817738975625228) (lf 7852433477) (lf 7852433477)) (node (lf 8389615675) (lf 1062970465587003428) (lf 8389615675) (lf 8389615675)) (lf 981874338628845584)))) (node (node (node (node (lf 1597573) (lf 963877532842246168) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 7822176177757792567324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 135804116164759) (lf 127556167467028) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067180253) (lf 11409457194) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9597722763) (lf 1116999921649516590) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 8855274917277769089064) (lf 63225878470707) (lf 63225878470707)) (node (lf 942183) (lf 14966226994) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 8707809069770579001418) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 6420151563962208682000) (lf 9731940489) (lf 9731940489)) (node (lf 565315) (lf 1117024657037197356) (lf 565315) (lf 565315)) (node (lf 16175145189) (lf 7453367386077380771848) (lf 16175145189) (lf 16175145189)) (lf 3178821)) (node (node (lf 51129237020685) (lf 8855193843688383250456) (lf 51129237020685) (lf 51129237020685)) (node (lf 1695823) (lf 7896161339924160348238) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 13556596756) (lf 17248952553) (lf 17248952553)) (lf 3178869))) (node (node (node (lf 2483134469) (lf 107212853313564) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 1116978477548273692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51133398278219) (lf 127556167467044) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 120959567364166) (lf 2105583) (lf 2105583))) (node (node (lf 42333143965709) (lf 105558217064483) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499289) (lf 9298086847040151207976) (lf 1499289) (lf 1499289)) (node (lf 1925283) (lf 1062972121162809418) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 10182728842672787832836) (lf 8043537100045640073232) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14295801989) (lf 9298276001523035996206) (lf 14295801989) (lf 14295801989)) (node (lf 16040943819) (lf 9395535884) (lf 16040943819) (lf 16040943819)) (lf 3375437)) (node (node (lf 221207) (lf 7822203197156533583896) (lf 221207) (lf 221207)) (node (lf 16107815056) (lf 9150666042126304673878) (lf 16107815056) (lf 16107815056)) (node (lf 13724918087124272316500) (lf 1062958370958917652) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 981877088682983464) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 1080949679992700956) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810525) (lf 945860936517435434) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 15838642284) (lf 1056893) (lf 1056893))) (node (node (lf 1140973579) (lf 1135012670153392192) (lf 1140973579) (lf 1140973579)) (node (lf 32439015923739) (lf 1135002771930857516) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 14429659287) (lf 954842291477512208) (lf 14429659287) (lf 14429659287)) (node (lf 1908933) (lf 1135012667535753280) (lf 1908933) (lf 1908933)) (node (lf 139104396091627) (lf 111060070252556) (lf 139104396091627) (lf 139104396091627)) (lf 3391835)) (node (node (lf 1826967) (lf 8043645190834743672856) (lf 1826967) (lf 1826967)) (node (lf 1744981) (lf 990896930509520904) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 115454224252964) (lf 16577650871) (lf 16577650871)) (lf 756694357259911184))) (node (node (node (lf 10268778631) (lf 136347495268387) (lf 10268778631) (lf 10268778631)) (node (lf 1351139264859291660) (lf 9298275991627431346204) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 139103053766869) (lf 15571083368) (lf 139103053766869) (lf 139103053766869)) (node (lf 3187075) (lf 7453376426261984362564) (lf 3187075) (lf 3187075))) (node (node (lf 13892706439) (lf 981901277938794580) (lf 13892706439) (lf 13892706439)) (node (lf 138551351525532) (lf 131948912148524) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040911015) (lf 8707628889501600137224) (lf 16040911015) (lf 16040911015)) (lf 3506487)) (node (node (lf 3959644179) (lf 7084252369413516525592) (lf 3959644179) (lf 3959644179)) (node (lf 1053962173196812426) (lf 981897974504865868) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 8117477196528920117260) (lf 16175194319) (lf 16175194319)) (lf 3342691)) (node (node (lf 10805813393) (lf 8855392002071987912728) (lf 10805813393) (lf 10805813393)) (node (lf 51132995510293) (lf 1062972117002059788) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599019) (lf 93469628776486) (lf 16980599019) (lf 16980599019)) (lf 878287699444989976))))) (node (node (node (node (node (lf 90117) (lf 878297595049787416) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 9150548914451132366872) (lf 1335331) (lf 1335331)) (node (lf 120960574963908) (lf 105014769303572) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846119099) (lf 127554489745446) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268778629) (lf 138551552344108) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943849737030778894) (lf 92364077367336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510666338460) (lf 122608700391474) (lf 121510666338460) (lf 121510666338460)) (node (lf 3285391) (lf 8707809066472044118084) (lf 3285391) (lf 3285391))) (node (node (lf 18143082815497) (lf 1135023667417153620) (lf 18143082815497) (lf 18143082815497)) (node (lf 516143) (lf 1117005965339246636) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 115457848393736) (lf 1908841) (lf 1908841)) (lf 3473723)) (node (node (lf 14698127515) (lf 8855139800492854706200) (lf 14698127515) (lf 14698127515)) (node (lf 59929625469003) (lf 1117009263874179148) (lf 59929625469003) (lf 59929625469003)) (node (lf 8855513644349823500462) (lf 8707908114877520871436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342697))) (node (node (node (lf 1204363) (lf 1135014318682636312) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 9297915703657241051164) (lf 56628003282983) (lf 56628003282983)) (node (lf 1108007568553853078) (lf 516132) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050845) (lf 14764703794) (lf 17249050845) (lf 17249050845))) (node (node (lf 13624270987) (lf 954870335600754742) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 8855301938875533361192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892581) (lf 1062972120760156228) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 8707908158857985982556) (lf 3375377) (lf 3375377))) (node (node (lf 1543675923) (lf 9150269686876188377104) (lf 1543675923) (lf 1543675923)) (node (lf 1630403) (lf 864786791067549742) (lf 1630403) (lf 1630403)) (node (lf 16175145129) (lf 8560235080896750436360) (lf 16175145129) (lf 16175145129)) (lf 3342661)) (node (node (lf 10478164982626875768844) (lf 864774695634173976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1504262753983479822) (lf 9298140911126400680014) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7852679219) (lf 108856349179924) (lf 7852679219) (lf 7852679219)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1080971123422527516) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 819740899189112860) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510733439179) (lf 14966636582) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 127556905664586) (lf 2056415) (lf 2056415))) (node (node (lf 81000834017453136196747268) (lf 927848738507571264) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1581225) (lf 9150548923247225389096) (lf 1581225) (lf 1581225)) (node (lf 1876069) (lf 1062970471157170268) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 10182981046451145187332) (lf 864770297587662864) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12027664488512300269574) (lf 9150449853951027707962) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 1062926485121433612) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457359)) (node (node (lf 1319067) (lf 819738700165857304) (lf 1319067) (lf 1319067)) (node (lf 120410953392339) (lf 105012487421960) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147447) (lf 409636) (lf 8121147447) (lf 8121147447)) (lf 89620667195420))) (node (node (node (lf 13356032135) (lf 102265520603180) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 8855392004271011168284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 68725718605901) (lf 14966882372) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056881) (lf 1044943972181000242) (lf 1056881) (lf 1056881))) (node (node (lf 5301723147) (lf 116561319460940) (lf 5301723147) (lf 5301723147)) (node (lf 1126004372998013082) (lf 105558217064492) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449944167) (lf 882780298318872584) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 14429905047) (lf 7896134284241535614992) (lf 14429905047) (lf 14429905047)) (node (lf 1663051) (lf 7896161332227578953792) (lf 1663051) (lf 1663051)) (node (lf 138554573168874) (lf 7305793435686459179020) (lf 138554573168874) (lf 138554573168874)) (lf 3375457)) (node (node (lf 2214830105) (lf 954846689524023320) (lf 2214830105) (lf 2214830105)) (node (lf 51132995624981) (lf 105012755988492) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515496) (lf 1062957271447273508) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878307490117713936)))) (node (node (node (node (lf 155659) (lf 864780748853870616) (lf 155659) (lf 155659)) (node (lf 417827) (lf 9150666008041444212760) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 12818202644) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 8707854085975643488294) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11342651529) (lf 95668450983982) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 981877083783659560) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827031) (lf 115461539381298) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 8707908145663846449220) (lf 3350935) (lf 3350935))) (node (node (lf 1224996691971784716) (lf 1080983768276009050) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564847) (lf 1117009263874179116) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 9127755784) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3375425)) (node (node (lf 14698111115) (lf 6420223625954293252120) (lf 14698111115) (lf 14698111115)) (node (lf 51132458639373) (lf 1135024762163740748) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723052) (lf 127550328438804) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 107212853051420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 864776894657429532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 991319) (lf 14965686308) (lf 991319) (lf 991319)) (node (lf 1056879) (lf 111063828348996) (lf 1056879) (lf 1056879))) (node (node (lf 7453250302387237781643) (lf 864793393975787578) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503480342) (lf 954855485617045544) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876131) (lf 945864786217418822) (lf 1876131) (lf 1876131)) (lf 3391763)) (node (node (lf 5570453523) (lf 7822122127965194256400) (lf 5570453523) (lf 5570453523)) (node (lf 55531042086981) (lf 7822347324439237607470) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742795) (lf 9395404812) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 10805813389) (lf 963853888912719896) (lf 10805813389) (lf 10805813389)) (node (lf 13893197967) (lf 9298140914424935563348) (lf 13893197967) (lf 13893197967)) (node (lf 137455464243410) (lf 127550328553492) (lf 137455464243410) (lf 137455464243410)) (lf 3219847))) (node (node (node (lf 1105927) (lf 1135014318951071772) (lf 1105927) (lf 1105927)) (node (lf 1333122667058069512) (lf 8855301932278463594524) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 138003407855819) (lf 1004418176765280294) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 127557442535506) (lf 2023615) (lf 2023615))) (node (node (lf 702640716170477700) (lf 963877535526600768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2039977) (lf 9298239969427482083368) (lf 2039977) (lf 2039977)) (node (lf 7047258149) (lf 630578717038575624) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 3691192343) (lf 1080943082922672144) (lf 3691192343) (lf 3691192343)) (node (lf 15503909063) (lf 9150566947541339553850) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930637) (lf 8560036924712169029644) (lf 68727060930637) (lf 68727060930637)) (lf 3195219)) (node (node (lf 1826977) (lf 837753098675372056) (lf 1826977) (lf 1826977)) (node (lf 120410819158163) (lf 12818907144) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 14093533220) (lf 16712130791) (lf 16712130791)) (lf 107215269134371))) (node (node (node (lf 9740061023700435124228) (lf 13086851116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053937981793255562) (lf 9150548916650155622428) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8389369941) (lf 14966931530) (lf 8389369941) (lf 8389369941)) (node (lf 17249050865) (lf 1044946171204288562) (lf 17249050865) (lf 17249050865))) (node (node (lf 9731956875) (lf 138549404860492) (lf 9731956875) (lf 9731956875)) (node (lf 1532061) (lf 1080969471201902636) (lf 1532061) (lf 1532061)) (node (lf 7449927751) (lf 882780298319003656) (lf 7449927751) (lf 7449927751)) (lf 3506479)) (node (node (lf 1677893641) (lf 8043744265628499492880) (lf 1677893641) (lf 1677893641)) (node (lf 99740291179273090748661770) (lf 8855401031261475225664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 8560172032700990390284) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 2214797329) (lf 1116976278525280280) (lf 2214797329) (lf 2214797329)) (node (lf 6241820741) (lf 105012756103180) (lf 6241820741) (lf 6241820741)) (node (lf 2056315) (lf 1062960569982205988) (lf 2056315) (lf 2056315)) (lf 954870333050617872)))) (node (node (node (node (lf 1138821) (lf 927848735823216664) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 6420223628153316507676) (lf 55528357437477) (lf 55528357437477)) (node (lf 12618104419007622332438) (lf 111063492804628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020102025499227553884) (lf 120957688315946) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5033271307) (lf 981880387217866798) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 783718699239850024) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 942181) (lf 129755190755378) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 8707854103567829532742) (lf 3211529) (lf 3211529))) (node (node (lf 9731956877) (lf 1135043458626453624) (lf 9731956877) (lf 9731956877)) (node (lf 1441222253865320480) (lf 1135024762163740716) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175145191) (lf 990866690986622984) (lf 16175145191) (lf 16175145191)) (lf 3506497)) (node (node (lf 15944730714125) (lf 7600815246673852039192) (lf 15944730714125) (lf 15944730714125)) (node (lf 12249052438445024641036) (lf 1117024657037197388) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194345) (lf 93461844148244) (lf 16175194345) (lf 16175194345)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 864780749122306076) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 963856087935975452) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 696345) (lf 122608834625572) (lf 696345) (lf 696345)) (node (lf 14093889000144529899582) (lf 13154287684) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 42333143932939) (lf 1080966176089964602) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107989974220062870) (lf 1116985074618302504) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892515) (lf 108864469893190) (lf 1892515) (lf 1892515)) (lf 3293461)) (node (node (lf 15944596496403) (lf 756683907336044560) (lf 15944596496403) (lf 15944596496403)) (node (lf 11953940565910645915652) (lf 9150539919346505515054) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 1062926485121302540) (lf 16846266603) (lf 16846266603)) (lf 3244363)) (node (node (lf 990879889489084556) (lf 1134990677302935576) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1695889) (lf 8855419057754612645974) (lf 1695889) (lf 1695889)) (node (lf 112434676557187077582389332) (lf 990899676335603732) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506557))) (node (node (node (lf 4765048839) (lf 837761900606865448) (lf 4765048839) (lf 4765048839)) (node (lf 15637749897) (lf 954848888547278876) (lf 15637749897) (lf 15637749897)) (node (lf 9224371956933029675162) (lf 105014769369130) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 14764900444) (lf 2105473) (lf 2105473))) (node (node (lf 85771370446980) (lf 1080971125838446656) (lf 85771370446980) (lf 85771370446980)) (node (lf 16711491737) (lf 927837185984806956) (lf 16711491737) (lf 16711491737)) (node (lf 7852564549) (lf 7231754255613330292744) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 10268893331) (lf 864770298393133072) (lf 10268893331) (lf 10268893331)) (node (lf 13356277897) (lf 981890277923455040) (lf 13356277897) (lf 13356277897)) (node (lf 110016824881924623630630988) (lf 9395650572) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424599)) (node (node (lf 1826971) (lf 7600923333064909127704) (lf 1826971) (lf 1826971)) (node (lf 8929188018558074372242) (lf 1004411577682149384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 950308) (lf 16577880247) (lf 16577880247)) (lf 734170311808974864))) (node (node (node (lf 92918464454791) (lf 117658683621420) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 9298140883638609985564) (lf 59926403964965) (lf 59926403964965)) (node (lf 8389369885) (lf 14967079004) (lf 8389369885) (lf 8389369885)) (node (lf 17248952513) (lf 115456506216498) (lf 17248952513) (lf 17248952513))) (node (node (lf 11745222795) (lf 1117005970372755534) (lf 11745222795) (lf 11745222795)) (node (lf 2072769) (lf 116553870311468) (lf 2072769) (lf 2072769)) (node (lf 16577798375) (lf 91268592222216) (lf 16577798375) (lf 16577798375)) (lf 3309875)) (node (node (lf 87971199107208) (lf 702645107706527768) (lf 87971199107208) (lf 87971199107208)) (node (lf 1053962173398212802) (lf 9150666030031676768320) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449731119) (lf 8560181039900245147660) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 270353) (lf 8855364980474223640600) (lf 270353) (lf 270353)) (node (lf 5704818709) (lf 909832137485139980) (lf 5704818709) (lf 5704818709)) (node (lf 8255332411) (lf 1062977062656868388) (lf 8255332411) (lf 8255332411)) (lf 1080953530431176720)))) (node (node (node (node (lf 1138823) (lf 981891931351760920) (lf 1138823) (lf 1138823)) (node (lf 10773348921001831055364) (lf 7895963154052764991516) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 135804116066455) (lf 12818743316) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599021) (lf 990885382684295210) (lf 16980599021) (lf 16980599021))) (node (node (lf 10403029131) (lf 1135002774548742190) (lf 10403029131) (lf 10403029131)) (node (lf 63225878437907) (lf 9150422822457658785832) (lf 63225878437907) (lf 63225878437907)) (node (lf 942187) (lf 1004411581708681284) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 8560280153176907939914) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 6715299469142098378768) (lf 10805715085) (lf 10805715085)) (node (lf 581699) (lf 1135039055815114796) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 8707745983091911983112) (lf 16712016101) (lf 16712016101)) (lf 3195205)) (node (node (lf 10477894764999764770828) (lf 9150341748868272947224) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 61028197556295) (lf 8855392031758801862734) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731837160) (lf 14764703764) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3195253))) (node (node (node (lf 4630618117) (lf 927831143905607708) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1134992876326191132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 67626206978123) (lf 129755190755364) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105567) (lf 127556637229126) (lf 2105567) (lf 2105567))) (node (node (lf 42334217707533) (lf 105564055633984) (lf 42334217707533) (lf 42334217707533)) (node (lf 2039991) (lf 7896161319033439420456) (lf 2039991) (lf 2039991)) (node (lf 1990851) (lf 111063493148746) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 83418980732527781374738436) (lf 8855193839290336739344) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15369543813) (lf 7822257256844736544822) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 882782497342259212) (lf 16040943787) (lf 16040943787)) (lf 3391821)) (node (node (lf 221199) (lf 8855220865286147522584) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 1062960569982205972) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3473791))) (node (node (node (lf 11208351879) (lf 1080956280485314600) (lf 11208351879) (lf 11208351879)) (node (lf 58827026571307) (lf 1116978477548535836) (lf 58827026571307) (lf 58827026571307)) (node (lf 6241869909) (lf 105014769909802) (lf 6241869909) (lf 6241869909)) (node (lf 8658067521) (lf 1062957271447273522) (lf 8658067521) (lf 8658067521))) (node (node (lf 1140973575) (lf 1135014321366990912) (lf 1140973575) (lf 1140973575)) (node (lf 11585104751532957909018) (lf 954863182198259756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241477) (lf 8707493781512778776584) (lf 15638241477) (lf 15638241477)) (lf 3424553)) (node (node (lf 12282159251) (lf 963849490866470928) (lf 12282159251) (lf 12282159251)) (node (lf 1613961) (lf 7822347334334842257472) (lf 1613961) (lf 1613961)) (node (lf 139104396091621) (lf 120955675049996) (lf 139104396091621) (lf 139104396091621)) (lf 3473755)) (node (node (lf 1564815) (lf 8855301930079440338968) (lf 1564815) (lf 1564815)) (node (lf 6241820755) (lf 1044940126038065160) (lf 6241820755) (lf 6241820755)) (node (lf 9150697582724241866934) (lf 120952453480484) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 89619861700624))) (node (node (node (lf 11342520455) (lf 136350381572140) (lf 11342520455) (lf 11342520455)) (node (lf 1433647) (lf 783718697226567720) (lf 1433647) (lf 1433647)) (node (lf 121510733455517) (lf 15839256684) (lf 121510733455517) (lf 121510733455517)) (node (lf 3195139) (lf 8707755023276515573828) (lf 3195139) (lf 3195139))) (node (node (lf 13892968591) (lf 981901280086278228) (lf 13892968591) (lf 13892968591)) (node (lf 1564735) (lf 136347495530540) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 9127215112) (lf 16577781959) (lf 16577781959)) (lf 3522871)) (node (node (lf 6107127827) (lf 702645109854011416) (lf 6107127827) (lf 6107127827)) (node (lf 8634058124478159274122) (lf 1135020364117164108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 8707773006888699510796) (lf 16175194287) (lf 16175194287)) (lf 3178857)) (node (node (lf 10805780625) (lf 9150539907251877609496) (lf 10805780625) (lf 10805780625)) (node (lf 64327672045589) (lf 105012756643852) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599003) (lf 11140481062) (lf 16980599003) (lf 16980599003)) (lf 756694357796782104))))) (node (node (node (node (node (lf 155653) (lf 819744752580083736) (lf 155653) (lf 155653)) (node (lf 303139) (lf 9298122867041077215256) (lf 303139) (lf 303139)) (node (lf 14765695186) (lf 1564692) (lf 14765695186) (lf 14765695186)) (node (lf 9298289549712696230074) (lf 129753513033766) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11342520453) (lf 837765199141748782) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 927833887449907240) (lf 96218744414351) (lf 96218744414351)) (node (lf 138553297944732) (lf 108864469516338) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293443) (lf 945863681672626244) (lf 3293443) (lf 3293443))) (node (node (lf 10035172900632860393480) (lf 981902379597906006) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1581247) (lf 1135020364117164076) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 120955406614536) (lf 66528037642281) (lf 66528037642281)) (lf 3506491)) (node (node (lf 12550627475) (lf 9150287705672744402968) (lf 12550627475) (lf 12550627475)) (node (lf 51132458688525) (lf 1135023662652096588) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 294932) (lf 1974385) (lf 1974385)) (lf 3178861))) (node (node (node (lf 1335435) (lf 756694358065217564) (lf 1335435) (lf 1335435)) (node (lf 30239321546759) (lf 783712100156801052) (lf 30239321546759) (lf 30239321546759)) (node (lf 9076798001593970114710) (lf 1564708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980484317) (lf 15570108466) (lf 16980484317) (lf 16980484317))) (node (node (lf 11476885643) (lf 981884785264377910) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258007) (lf 9150449844055423057960) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925349) (lf 107764958265412) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 1062977063193772136) (lf 3457297) (lf 3457297))) (node (node (lf 1812111379) (lf 6198808649475800924176) (lf 1812111379) (lf 1812111379)) (node (lf 1663171) (lf 7822284274044454305838) (lf 1663171) (lf 1663171)) (node (lf 16712016041) (lf 8707854069482969071624) (lf 16712016041) (lf 16712016041)) (lf 3162439)) (node (node (lf 10537361549) (lf 83567984345112) (lf 10537361549) (lf 10537361549)) (node (lf 1504262753983447054) (lf 8043744303011894837332) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7718199347) (lf 111055640870932) (lf 7718199347) (lf 7718199347)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 1116982328255512604) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 864776895462899740) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139091) (lf 122606686978086) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 129755928952906) (lf 2056383) (lf 2056383))) (node (node (lf 81000834017453136398098436) (lf 954868685058244672) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1581209) (lf 9298122875837170237480) (lf 1581209) (lf 1581209)) (node (lf 7315726437) (lf 127556167565416) (lf 7315726437) (lf 7315726437)) (lf 3473695)) (node (node (lf 1237015) (lf 79169937834000) (lf 1237015) (lf 1237015)) (node (lf 12027736546106338197510) (lf 1116994970222952506) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 6272640659568023879692) (lf 1941613) (lf 1941613)) (lf 3490127)) (node (node (lf 1319063) (lf 7822239225953552613400) (lf 1319063) (lf 1319063)) (node (lf 133605092925651) (lf 105012487553032) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798647) (lf 13153894436) (lf 7986798647) (lf 7986798647)) (lf 10939293740))) (node (node (node (lf 1122313) (lf 105564055535660) (lf 1122313) (lf 1122313)) (node (lf 129204361715851) (lf 9150539909450900865052) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133398229021) (lf 13289119814) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969217) (lf 108859436351538) (lf 8657969217) (lf 8657969217))) (node (node (lf 3154239495) (lf 131952334995532) (lf 3154239495) (lf 3154239495)) (node (lf 1581243) (lf 927847081589604396) (lf 1581243) (lf 1581243)) (node (lf 7986815079) (lf 765686706262540296) (lf 7986815079) (lf 7986815079)) (lf 3408175)) (node (node (lf 7896026202252887867526) (lf 7896161305839299887120) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 50033081294923) (lf 8855392024062220468288) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371817700) (lf 7453367388276404027404) (lf 138554371817700) (lf 138554371817700)) (lf 3408225)) (node (node (lf 2214830097) (lf 963853888912982040) (lf 2214830097) (lf 2214830097)) (node (lf 64327135158341) (lf 860280996711710732) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130793) (lf 107759924707364) (lf 16712130793) (lf 16712130793)) (lf 89619861962768)))) (node (node (node (node (lf 286739) (lf 878307490654584856) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 9298239960631389061144) (lf 1368227) (lf 1368227)) (node (lf 5839151175) (lf 14965686292) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792889672658419804) (lf 11408916522) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6198790635083801870468) (lf 954858789453594670) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 855780147877691534) (lf 1080956277062205480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827023) (lf 122609640030258) (lf 1827023) (lf 1827023)) (node (lf 3482023) (lf 1044942873474957380) (lf 3482023) (lf 3482023))) (node (node (lf 1224996691971784712) (lf 1117012567442522202) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1581121) (lf 1135023662652096556) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044840) (lf 891787497708077064) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408193)) (node (node (lf 14698373275) (lf 6862945483724127797272) (lf 14698373275) (lf 14698373275)) (node (lf 59928551661581) (lf 1080983764853276748) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723048) (lf 11140382740) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375473))) (node (node (node (lf 1089541) (lf 783715955829489692) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 85767007600668) (lf 100617059377319) (lf 100617059377319)) (node (lf 712729) (lf 107764957872164) (lf 712729) (lf 712729)) (node (lf 1007735) (lf 120959433146436) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 878307492936286266) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 963862685006004264) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1925351) (lf 1004418178912763974) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 82814444134824463330082835) (lf 9150287701274697891856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11953940565911115702338) (lf 7896161322331974303790) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315742763) (lf 882782497342128140) (lf 7315742763) (lf 7315742763)) (lf 3342663)) (node (node (lf 121506840682637) (lf 981868287690637336) (lf 121506840682637) (lf 121506840682637)) (node (lf 16040714439) (lf 9150666041026793046100) (lf 16040714439) (lf 16040714439)) (node (lf 66528306159701) (lf 7785037844) (lf 66528306159701) (lf 66528306159701)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 92361929850915) (lf 2617319431) (lf 2617319431)) (node (lf 11342766217) (lf 9150449837458353291292) (lf 11342766217) (lf 11342766217)) (node (lf 120410684874907) (lf 1004423674323501094) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 14093811794) (lf 1958111) (lf 1958111))) (node (node (lf 702640716170477700) (lf 981890282822516800) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2039961) (lf 9298275998224501112872) (lf 2039961) (lf 2039961)) (node (lf 7852630117) (lf 6124949611188743929864) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 3691175955) (lf 1116971880478507024) (lf 3691175955) (lf 3691175955)) (node (lf 8486466157489704943750) (lf 927847081589702720) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 93467883945996) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 1269911) (lf 7822257240352062128152) (lf 1269911) (lf 1269911)) (node (lf 133605361377491) (lf 14966390792) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 14764703780) (lf 16712130775) (lf 16712130775)) (lf 105564055560256))) (node (node (node (lf 9740061028098481635332) (lf 113260637044780) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944578863022218) (lf 9298122869240100470812) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241820701) (lf 14094426194) (lf 6241820701) (lf 6241820701)) (node (lf 17249050817) (lf 111058459639858) (lf 17249050817) (lf 17249050817))) (node (node (lf 9731956871) (lf 138551552344140) (lf 9731956871) (lf 9731956871)) (node (lf 2072763) (lf 1116998268757737516) (lf 2072763) (lf 2072763)) (node (lf 7986798663) (lf 990866690986508296) (lf 7986798663) (lf 7986798663)) (lf 3522863)) (node (node (lf 10330320810210796666888) (lf 9150548910053085855760) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 99740291233316286277107722) (lf 9150548936441364922432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 8707745985290935238668) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 4362346521) (lf 1134990677303197720) (lf 4362346521) (lf 4362346521)) (node (lf 7852499029) (lf 122604942147596) (lf 7852499029) (lf 7852499029)) (node (lf 8389615731) (lf 1044950569250865188) (lf 8389615731) (lf 8389615731)) (lf 963859940119330832)))) (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 1204357) (lf 1204357)) (node (lf 10773096719422698307588) (lf 756690504405811228) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 135804116164807) (lf 115461539381268) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675347548) (lf 127554758180906) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2885902347) (lf 1080959579020197934) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 7822203205952626606120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 827459) (lf 129757338239026) (lf 827459) (lf 827459)) (node (lf 3260681) (lf 8707908146763358076998) (lf 3260681) (lf 3260681))) (node (node (lf 9731956873) (lf 6198790635077291409424) (lf 9731956873) (lf 9731956873)) (node (lf 2105537) (lf 1080983764853276716) (lf 2105537) (lf 2105537)) (node (lf 16712016103) (lf 1044909887320375304) (lf 16712016103) (lf 16712016103)) (lf 3522881)) (node (node (lf 18143888187405) (lf 7822176175558769311768) (lf 18143888187405) (lf 18143888187405)) (node (lf 12249124504285601153036) (lf 1135039055815114828) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177961) (lf 13153894420) (lf 16175177961) (lf 16175177961)) (lf 3506545))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 981870486713892892) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 991257) (lf 111063492804644) (lf 991257) (lf 991257)) (node (lf 2105595) (lf 111063962566726) (lf 2105595) (lf 2105595))) (node (node (lf 15944059559941) (lf 1116999922454822970) (lf 15944059559941) (lf 15944059559941)) (node (lf 1581239) (lf 1134999473396219944) (lf 1581239) (lf 1581239)) (node (lf 1990891) (lf 122608835002438) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 15944596496389) (lf 7822176171160722800656) (lf 15944596496389) (lf 15944596496389)) (node (lf 97926681115943859833552900) (lf 9298113871936450363438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 747674506507878412) (lf 15906726091) (lf 15906726091)) (lf 3293515)) (node (node (lf 270363) (lf 7084333434206809341976) (lf 270363) (lf 270363)) (node (lf 16174932113) (lf 9150566962934502342742) (lf 16174932113) (lf 16174932113)) (node (lf 13724936103172250681444) (lf 1044942872669356052) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539325))) (node (node (node (lf 9597689991) (lf 864783498371137576) (lf 9597689991) (lf 9597689991)) (node (lf 127554691580040) (lf 963856087936237596) (lf 127554691580040) (lf 127554691580040)) (node (lf 9224371956933029609626) (lf 891817740988891178) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 129757942218856) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771571798148) (lf 1116998271643877440) (lf 85771571798148) (lf 85771571798148)) (node (lf 1116998272919339160) (lf 954858784151683116) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 7852564517) (lf 7453115184498247565320) (lf 7852564517) (lf 7852564517)) (lf 3326245)) (node (node (lf 10268893319) (lf 7822284257551779889168) (lf 10268893319) (lf 10268893319)) (node (lf 1908935) (lf 1080969471202000960) (lf 1908935) (lf 1908935)) (node (lf 110016382146554406048989228) (lf 107761535320076) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539287)) (node (node (lf 1237135) (lf 7822284261949826400280) (lf 1237135) (lf 1237135)) (node (lf 8929206032956583854226) (lf 909832137216704520) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 108856349179940) (lf 16577781975) (lf 16577781975)) (lf 878285499884830736))) (node (node (node (lf 9731907719) (lf 119857706909740) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964941) (lf 9150666010240467468316) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718556749) (lf 15570108479) (lf 68725718556749) (lf 68725718556749)) (node (lf 1157563659344281792) (lf 1044956066809086002) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 13892706443) (lf 1135020368882270286) (lf 13892706443) (lf 13892706443)) (node (lf 16980123805) (lf 117653516156972) (lf 16980123805) (lf 16980123805)) (node (lf 15638257831) (lf 93467615510536) (lf 15638257831) (lf 15638257831)) (lf 3326259)) (node (node (lf 3959660571) (lf 6420169582758764707864) (lf 3959660571) (lf 3959660571)) (node (lf 981897982089117834) (lf 9298239982621621616704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 8707754992490189996044) (lf 16175194347) (lf 16175194347)) (lf 3260771)) (node (node (lf 532513) (lf 9150512885654113337368) (lf 532513) (lf 532513)) (node (lf 7852433429) (lf 945860934504169484) (lf 7852433429) (lf 7852433429)) (node (lf 8255135803) (lf 127551134302244) (lf 8255135803) (lf 8255135803)) (lf 1116999919636250640)))) (node (node (node (node (lf 1204359) (lf 1116982327987077144) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 8043537106642709839900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1108007568553951430) (lf 14966226964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599005) (lf 13153894450) (lf 16980599005) (lf 16980599005))) (node (node (lf 11476770955) (lf 837769597188259894) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 864783492532666408) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942147) (lf 1004413780731969604) (lf 942147) (lf 942147)) (node (lf 3244301) (lf 8707854105766852788298) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 684626313297985552) (lf 10805715081) (lf 10805715081)) (node (lf 614467) (lf 1135043453861691436) (lf 614467) (lf 614467)) (node (lf 15638241449) (lf 8560181037701221892104) (lf 15638241449) (lf 15638241449)) (lf 3227973)) (node (node (lf 85837127537679366701088780) (lf 9297915701458217795608) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 43435743043599) (lf 9150539936938691559502) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 15570108436) (lf 1990771) (lf 1990771)) (lf 3277173))) (node (node (node (lf 2483200005) (lf 963877533110681628) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 783712102170083356) (lf 1384489) (lf 1384489)) (node (lf 12765561280206010400794) (lf 12818743332) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105535) (lf 129755660517446) (lf 2105535) (lf 2105535))) (node (node (lf 42334217805837) (lf 105558217089088) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711688375) (lf 8855392010868080934952) (lf 16711688375) (lf 16711688375)) (node (lf 1990819) (lf 1044950575089516626) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 10182981046451145187346) (lf 9150341744470226436112) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1026937276495052932) (lf 864791189114060854) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 909804095509135372) (lf 16846250187) (lf 16846250187)) (lf 3457357)) (node (node (lf 188431) (lf 9150368770466037219352) (lf 188431) (lf 188431)) (node (lf 102157552558725185994768402) (lf 9298276023513268551766) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 990907372917112852) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3506559))) (node (node (node (lf 13355835527) (lf 1134999476013858856) (lf 13355835527) (lf 13355835527)) (node (lf 32438613270539) (lf 1134992876326453276) (lf 32438613270539) (lf 32438613270539)) (node (lf 6241869901) (lf 1564722) (lf 6241869901) (lf 6241869901)) (node (lf 8658034801) (lf 909835981346619442) (lf 8658034801) (lf 8658034801))) (node (node (lf 3154255887) (lf 113260637044812) (lf 3154255887) (lf 3154255887)) (node (lf 11585104751532957843482) (lf 1116992771199516716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676933) (lf 74769206771720) (lf 15906676933) (lf 15906676933)) (lf 3162411)) (node (node (lf 14429642899) (lf 981863889644388368) (lf 14429642899) (lf 14429642899)) (node (lf 15637979273) (lf 7896134310629814681664) (lf 15637979273) (lf 15637979273)) (node (lf 1135039063399416036) (lf 127552744914956) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490139)) (node (node (lf 1826959) (lf 9150449835259330035736) (lf 1826959) (lf 1826959)) (node (lf 5704933445) (lf 1062954524547579912) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 127550328553508) (lf 2039929) (lf 2039929)) (lf 819744752043212816))) (node (node (node (lf 84122371432581) (lf 136347495456812) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142112669538808283150) (lf 819747494782402600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 139103053766813) (lf 15839518828) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 891820486144081988) (lf 3219847) (lf 3219847))) (node (node (lf 7600842263877932630150) (lf 1080980469741125716) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 532543) (lf 138546787221548) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927)) (lf 3359035)) (node (node (lf 6107389979) (lf 7822122132363240767512) (lf 6107389979) (lf 6107389979)) (node (lf 51132458688581) (lf 963886874261880908) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 8707809035685718540300) (lf 16040943791) (lf 16040943791)) (lf 3211625)) (node (node (lf 12953329817) (lf 9298113859841822457880) (lf 12953329817) (lf 12953329817)) (node (lf 64327135043605) (lf 122604942688268) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980598971) (lf 107763280150566) (lf 16980598971) (lf 16980598971)) (lf 89620398571544))))) (node (node (node (node (node (lf 286725) (lf 878301993096364056) (lf 286725) (lf 286725)) (node (lf 319523) (lf 9150566928849641881624) (lf 319523) (lf 319523)) (node (lf 14295908548) (lf 1826836) (lf 14295908548) (lf 14295908548)) (node (lf 2072701) (lf 11141021734) (lf 2072701) (lf 2072701))) (node (node (lf 10268844169) (lf 864786796906020910) (lf 10268844169) (lf 10268844169)) (node (lf 131403384971431) (lf 954855485616783400) (lf 131403384971431) (lf 131403384971431)) (node (lf 138553297895580) (lf 122608834625586) (lf 138553297895580) (lf 138553297895580)) (node (lf 3318163) (lf 8707854102468317904964) (lf 3318163) (lf 3318163))) (node (node (lf 10035172900632860393480) (lf 1117010366271782998) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1564859) (lf 963886874261880876) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 127552476479496) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522875)) (node (node (lf 14698111123) (lf 9297861658262689251352) (lf 14698111123) (lf 14698111123)) (node (lf 59928551710733) (lf 981902372551442508) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 3355738132) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244397))) (node (node (node (lf 1597579) (lf 878294296783290396) (lf 1597579) (lf 1597579)) (node (lf 56628540153895) (lf 819740897712635932) (lf 56628540153895) (lf 56628540153895)) (node (lf 712789) (lf 1826852) (lf 712789) (lf 712789)) (node (lf 1153060609606910172) (lf 15838576690) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13624369291) (lf 1116999922186387510) (lf 13624369291) (lf 13624369291)) (node (lf 65424633159703) (lf 9298023796645367906344) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 122608700784708) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 3422724115) (lf 702640709660016656) (lf 3422724115) (lf 3422724115)) (node (lf 1728707) (lf 9150449847353957941294) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 8707908112678497615880) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211591)) (node (node (lf 121506572230797) (lf 927825091356885016) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893198023) (lf 8855401042256591503444) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 115454224252948) (lf 16577880275) (lf 16577880275)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 1116999920441557020) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667058085924) (lf 7600923335263932383260) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 121510733439131) (lf 1004410480183771174) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023663) (lf 13556940874) (lf 2023663) (lf 2023663))) (node (node (lf 86321394720907) (lf 954870336271843392) (lf 86321394720907) (lf 86321394720907)) (node (lf 2040001) (lf 9298140890235679752232) (lf 2040001) (lf 2040001)) (node (lf 7852597349) (lf 129755190820972) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 1677910035) (lf 927820693310373904) (lf 1677910035) (lf 1677910035)) (node (lf 12027736550504384708614) (lf 8855392020763685584954) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 91268860657676) (lf 68727060930667) (lf 68727060930667)) (lf 3539279)) (node (node (lf 1319055) (lf 9150404799263056248856) (lf 1319055) (lf 1319055)) (node (lf 118211795902611) (lf 1004393985495842824) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 13288128548) (lf 7986667575) (lf 7986667575)) (lf 95668450910254))) (node (node (node (lf 22541666230281) (lf 107215269134380) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 9298113862040845713436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725718605853) (lf 14966898758) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056833) (lf 945866977925742642) (lf 1056833) (lf 1056833))) (node (node (lf 5301723143) (lf 131954482479180) (lf 5301723143) (lf 5301723143)) (node (lf 12953542813) (lf 954868679756480556) (lf 12953542813) (lf 12953542813)) (node (lf 7047274567) (lf 9127100424) (lf 7047274567) (lf 7047274567)) (lf 3440943)) (node (node (lf 1253401) (lf 8855391997673941401616) (lf 1253401) (lf 1253401)) (node (lf 58829174317131) (lf 9150539929242110165056) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554573168868) (lf 7748515293456293724172) (lf 138554573168868) (lf 138554573168868)) (lf 3440993)) (node (node (lf 4362346525) (lf 981868287690899480) (lf 4362346525) (lf 4362346525)) (node (lf 46734814781461) (lf 12818939916) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018089) (lf 990900775847247908) (lf 17249018089) (lf 17249018089)) (lf 927831143100301328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620398833688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 9298275989428408090648) (lf 1400995) (lf 1400995)) (node (lf 7986667591) (lf 122608700391444) (lf 7986667591) (lf 7986667591)) (node (lf 14020102025499227619436) (lf 107763548586026) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1138699) (lf 954870335063883822) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 1116985074618040360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 193522637176864) (lf 120959097602098) (lf 193522637176864) (lf 193522637176864)) (node (lf 3383707) (lf 1062957271984472132) (lf 3383707) (lf 3383707))) (node (node (lf 1224996691971768328) (lf 1135026963804553306) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 175926223028256) (lf 1080981565829988396) (lf 175926223028256) (lf 175926223028256)) (node (lf 13282196226605860028456) (lf 909801896485994504) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3440961)) (node (node (lf 8043618171440365453450) (lf 7084306412609045069848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 59929625468941) (lf 1117012562409111628) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200706664) (lf 882796790993436692) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3408241))) (node (node (node (lf 872488965) (lf 819744752848519196) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 927827290380140572) (lf 96218610196615) (lf 96218610196615)) (node (lf 8120885273) (lf 122608700391460) (lf 8120885273) (lf 8120885273)) (node (lf 1007727) (lf 127556503011396) (lf 1007727) (lf 1007727))) (node (node (lf 15944059559947) (lf 927848738104918074) (lf 15944059559947) (lf 15944059559947)) (node (lf 12282290327) (lf 981877083783921704) (lf 12282290327) (lf 12282290327)) (node (lf 1990887) (lf 1004423676470984774) (lf 1990887) (lf 1990887)) (lf 3195157)) (node (node (lf 14161207443) (lf 756683905188560912) (lf 14161207443) (lf 14161207443)) (node (lf 11953868503918561476612) (lf 8043735274921919152174) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181262891) (lf 909804095509004300) (lf 7181262891) (lf 7181262891)) (lf 3162443)) (node (node (lf 14832378013) (lf 1080947480969183256) (lf 14832378013) (lf 14832378013)) (node (lf 8781650092016033906830) (lf 9298239993616737894484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329415253) (lf 909834881834975252) (lf 68727329415253) (lf 68727329415253)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 92369915838504) (lf 4764803079) (lf 4764803079)) (node (lf 15637749927) (lf 9298023790048298139676) (lf 15637749927) (lf 15637749927)) (node (lf 9224371956933029675210) (lf 122606687518758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 127558113624156) (lf 1958079) (lf 1958079))) (node (node (lf 79174300680324) (lf 981891934036115520) (lf 79174300680324) (lf 79174300680324)) (node (lf 16711688361) (lf 837765192095219756) (lf 16711688361) (lf 16711688361)) (node (lf 7315693637) (lf 6272523563778688778248) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 5838659603) (lf 7822203192758487072784) (lf 5838659603) (lf 5838659603)) (node (lf 1630405) (lf 954868679756578880) (lf 1630405) (lf 1630405)) (node (lf 62129722466349) (lf 765688905822715916) (lf 62129722466349) (lf 62129722466349)) (lf 3293523)) (node (node (lf 1269903) (lf 9150422813661565763608) (lf 1269903) (lf 1269903)) (node (lf 8929206034056162730178) (lf 105012487667720) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 15570108452) (lf 16712130743) (lf 16712130743)) (lf 119857706909763))) (node (node (node (lf 9740061028098951421958) (lf 113262784528428) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8633913991695749628042) (lf 8855419025868775440412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8389369933) (lf 14966997074) (lf 8389369933) (lf 8389369933)) (node (lf 17249018097) (lf 990907372917112882) (lf 17249018097) (lf 17249018097))) (node (node (lf 11745239183) (lf 954876383787122766) (lf 11745239183) (lf 11745239183)) (node (lf 16980074653) (lf 1135012667535654956) (lf 16980074653) (lf 16980074653)) (node (lf 6912794663) (lf 1044909887320260616) (lf 6912794663) (lf 6912794663)) (lf 3162419)) (node (node (lf 10268893321) (lf 9298140877041540218896) (lf 10268893321) (lf 10268893321)) (node (lf 129207314800843) (lf 9150566950839874437184) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 7453376395475658784780) (lf 7449960527) (lf 7449960527)) (lf 3539297)) (node (node (lf 270361) (lf 7822347312344609701912) (lf 270361) (lf 270361)) (node (lf 6241820693) (lf 1004410478438940684) (lf 6241820693) (lf 6241820693)) (node (lf 8389615707) (lf 1044956066809085988) (lf 8389615707) (lf 8389615707)) (lf 963877532305375248)))) (node (node (node (node (lf 1335429) (lf 963859940656201752) (lf 1335429) (lf 1335429)) (node (lf 10773348923201055662114) (lf 7600815248872875294748) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 118211661586583) (lf 120959097602068) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498824900700) (lf 129753781469226) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5033517067) (lf 1116988376039227438) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 837761894768394280) (lf 32439284424723) (lf 32439284424723)) (node (lf 876647) (lf 12818743346) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 8560235117180634153034) (lf 3293449) (lf 3293449))) (node (node (lf 88520417976457) (lf 684626311150501904) (lf 88520417976457) (lf 88520417976457)) (node (lf 1597507) (lf 1135026961187029036) (lf 1597507) (lf 1597507)) (node (lf 15638257833) (lf 74774575726600) (lf 15638257833) (lf 15638257833)) (lf 3547567)) (node (node (lf 51129505521685) (lf 7895963151853741735960) (lf 51129505521685) (lf 51129505521685)) (node (lf 12249124504285601103884) (lf 1135043453861691468) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248952557) (lf 13288128532) (lf 17248952557) (lf 17248952557)) (lf 3539313))) (node (node (node (lf 1409392645) (lf 89620667269148) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 1080949679992438812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794139) (lf 122609640030244) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 115462009143366) (lf 2105591) (lf 2105591))) (node (node (lf 24740957921293) (lf 1135009371618508858) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499305) (lf 7822347321140702724136) (lf 1499305) (lf 1499305)) (node (lf 1925315) (lf 1062960575552520266) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 46731190542357) (lf 7895963147455695224848) (lf 46731190542357) (lf 46731190542357)) (node (lf 15369674949) (lf 9150548926545760272430) (lf 15369674949) (lf 15369674949)) (node (lf 15906726059) (lf 765688905285795852) (lf 15906726059) (lf 15906726059)) (lf 3342667)) (node (node (lf 270351) (lf 783709903146827800) (lf 270351) (lf 270351)) (node (lf 1974417) (lf 9298140915524447191126) (lf 1974417) (lf 1974417)) (node (lf 13724936103172250681428) (lf 1062957271447273492) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3359103))) (node (node (node (lf 10134560903) (lf 92369916100648) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 981870486714155036) (lf 1400875) (lf 1400875)) (node (lf 9224371956382669815962) (lf 909832139498405930) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 15570206824) (lf 8658067569) (lf 8658067569))) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 1116988373152940076) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 8117197971152999383048) (lf 6778560549) (lf 6778560549)) (lf 3162407)) (node (node (lf 12282175639) (lf 9150449830861283524624) (lf 12282175639) (lf 12282175639)) (node (lf 1630345) (lf 1116998268757835840) (lf 1630345) (lf 1630345)) (node (lf 110016824868412175078228012) (lf 108861046964236) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3359067)) (node (node (lf 1564823) (lf 7896071238244798824472) (lf 1564823) (lf 1564823)) (node (lf 8929206034056095482002) (lf 945860934235734024) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 111055640870948) (lf 16577781943) (lf 16577781943)) (lf 734172510832263184))) (node (node (node (lf 92919001325703) (lf 131952334995500) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 9298239962830412316700) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718491165) (lf 15570821224) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 120954064437298) (lf 3162371) (lf 3162371))) (node (node (lf 11745222791) (lf 963886881576763476) (lf 11745222791) (lf 11745222791)) (node (lf 2072733) (lf 119852807847980) (lf 2072733) (lf 2072733)) (node (lf 16040911047) (lf 765686706799460360) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 6107144219) (lf 6862891440528599253016) (lf 6107144219) (lf 6107144219)) (node (lf 1053955576127045770) (lf 954876376337989708) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 7748542315054057996300) (lf 16175194343) (lf 16175194343)) (lf 3309923)) (node (node (lf 10805813401) (lf 7896161310237346398232) (lf 10805813401) (lf 10805813401)) (node (lf 64327672045637) (lf 1044940126306500620) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599027) (lf 129750157590564) (lf 16980599027) (lf 16980599027)) (lf 1134996725959720976)))) (node (node (node (node (lf 1335431) (lf 1116999920173121560) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8855193845887406506012) (lf 1368103) (lf 1368103)) (node (lf 999917328870719638) (lf 122606686879780) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224653533) (lf 13556596786) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13624254603) (lf 864791194952532022) (lf 13624254603) (lf 13624254603)) (node (lf 11289920815357025861650) (lf 7822284270745919422504) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942115) (lf 1004418178778546244) (lf 942115) (lf 942115)) (node (lf 3293453) (lf 8707908148962381332554) (lf 3293453) (lf 3293453))) (node (node (lf 720655664502898824) (lf 7822104113566684741648) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 16712081641) (lf 8560199052099731406856) (lf 16712081641) (lf 16712081641)) (lf 3260741)) (node (node (lf 10478164982626875818004) (lf 783709901133545496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1504262753983479878) (lf 9298113889528636407886) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 8255348851) (lf 15838576660) (lf 8255348851) (lf 8255348851)) (lf 3309941))) (node (node (node (lf 4630683653) (lf 981874339434151964) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 7600842270470639566876) (lf 22542605918217) (lf 22542605918217)) (node (lf 12765696388745191374874) (lf 14966226980) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056439) (lf 13288505414) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 107215269232704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711606441) (lf 9150539916047970631720) (lf 16711606441) (lf 16711606441)) (node (lf 1597603) (lf 1062964973599031378) (lf 1597603) (lf 1597603)) (lf 3522845)) (node (node (lf 10182981044251920580612) (lf 9297915697060171284496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630279) (lf 954863182198439990) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 990868890009763852) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 516111) (lf 9297942723055982067736) (lf 516111) (lf 516111)) (node (lf 102158438002440724053245970) (lf 9298276037806919712880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 11140382756) (lf 2023543) (lf 2023543)) (lf 3539327))) (node (node (node (lf 11208417415) (lf 95668450738220) (lf 11208417415) (lf 11208417415)) (node (lf 58827831877675) (lf 7896161312436369653788) (lf 58827831877675) (lf 58827831877675)) (node (lf 8389369947) (lf 1826866) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 945864778902454322) (lf 1056889) (lf 1056889))) (node (node (lf 5301739535) (lf 113262784528460) (lf 5301739535) (lf 5301739535)) (node (lf 12550758555) (lf 864793387331960876) (lf 12550758555) (lf 12550758555)) (node (lf 129757943210180) (lf 9126969352) (lf 129757943210180) (lf 129757943210180)) (lf 3309867)) (node (node (lf 12282159239) (lf 1116971880478769168) (lf 12282159239) (lf 12282159239)) (node (lf 1908873) (lf 9150512907644345892928) (lf 1908873) (lf 1908873)) (node (lf 1135039063399416036) (lf 129751768203276) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539291)) (node (node (lf 8191210140627507527822) (lf 9298023787849274884120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7852433491) (lf 105012488208392) (lf 7852433491) (lf 7852433491)) (node (lf 8658034805) (lf 909834881834975268) (lf 8658034805) (lf 8658034805)) (lf 837759150552727568))) (node (node (node (lf 9731907717) (lf 136352529055788) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594852366) (lf 837761893560320040) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 139103053717661) (lf 1564788) (lf 139103053717661) (lf 139103053717661)) (node (lf 3227907) (lf 7748542345840383574084) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 1080980471888609364) (lf 1187857) (lf 1187857)) (node (lf 516155) (lf 954876376337989676) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 108860778528776) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 10537361555) (lf 7895909108658213191704) (lf 10537361555) (lf 10537361555)) (node (lf 59928551710789) (lf 981901273039798348) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 8560280119092047478796) (lf 16040911023) (lf 16040911023)) (lf 3260777)) (node (node (lf 12953329809) (lf 8043744270026546003992) (lf 12953329809) (lf 12953329809)) (node (lf 121510330785989) (lf 12818087956) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315739) (lf 108862791794726) (lf 16846315739) (lf 16846315739)) (lf 107212584615960))))))
set_option maxRecDepth 524288 in
private def p26842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d862978f609e630c947984f33864a3cca78dc3251e353ba618c8ee89ddb13447764f25864a3c92785c31b1e153b9e0238ee69dbb0c2c76e4ebf88fa3afa147c30b051d0a561858294875f12341d74267841e099a135c20f04d509a61078268889f1224227433d86420cf21bdc32506f50dd6192837486e70c941b942b386120aca1e7c327079d0b8e18382e28473083411c4235841a08d211dc20d047509b6107826c87af0c9c1eb43d1864e0f42119c20d0465109624584248847122c211442189161082137c20f04dd0d36191834c86ef0c941bb4379864a0de21eac32707a91076245841c883f122c20f44578912115a229c48908a51146244845088ab122422a4f8186463e6a7bcc3271ef13dbe1078f6e897f12fc7c04ee389163b8a36cc20d0db11ade3d286b69f7309646e04291846608e427c82909f6f3ae411c84f506c13ed622381de8d871b0c0e04fb3807e0cca7d8cf5706651ace3b086b3027d1b6e3d286da9f0b05647c281728def1e9437b4ed79dae0a727d4cfa90b713ebe2bd859a9f5b16e47d5c3331f531c843cf4fa7824e3e2a7d2cf5b0f3d3e8e26e833c9f4315642ad84c09f3f062c76d4f9d80b2018c1b0428b8ca20a2c0ef4f9b80c613fc1a64f9981ee03cc015433386320cca7cbc3df07ea0fc46d84d8f87ea0fc46c74f9582b23e1a7c9c175033d3e460c580eb03bd3e3e0f4876f033e1afe38b86be8aeb15dc2ba84c09f1b18dc31f86269f170c6401f813f1eae0cca7c4c3270642101a7c3c48b0baa0d2c2114f8589163ae47bd85d5084539367198da107ce39327c1c3250a8213027c0c4b1004208e27bfc019004202327becf771ef7016411c4f798912122c1e74f7789fa13e4328429d84160a721e9c32707a53dd6273804f0a1601b47b9c7810d2f1d8434b472f841a13d411a46e38e5e1b8a7b8c0dd05013dbe2a080a904d90a4e18582929edb13242854f698afe15f4260432f86320cba6c0c2090122098a6bdc361075a0d3236ec2750db935b64c28923016e26c26b4cd7b1ada35a41bf8d809adb35ec7b4837d1ad93dae26483329ed30e0c6bdcd7b1af20e246b24f678cae18427b2c15908410dae18e852f06d63d82743c38507023a1a7b1c1c3039a05ca7b0c209012e098a7afc4cf06691b761c684cf0a5a0c6410480910076098c36e83348e431d843904f5d9dbe04fa7adc7610d653d6618c838b03323ba47868f578e461ad638486b49d7313fc75c4f558ada0c0c06e827e9ea7195c2f7854b08c6184c2c587af0f621e3a7a8c56d0a9a162a7a7c663091d3d36268852d0412024477682611e973b443654f498b460fd4093813f053a3d1e37786ac9e8b17942f386509e8705ac1fa813e9e83025c13046ef8f521bba79fc16b1b293a3e79f84d509a23a3a79fcde3099a379279ecdc5047e37f2154c30105513cee349871a9e73109c21689e286230bf41884f37806a0cc279ac32300ba03ec1a64f33813e0dd2798c18303020dd2797c48b0ace00ac0bf81de9e2b0bf43318f151e3a3cb63858f2b8f721b8a794cd85047e36320cec48f033a3c9e3b286b98f621ae22fcc72f0e7d17de2fc85f709812bde2308af681ab14e42c140d181a2004c06a4237841a08da792c09f06ed3ae61068eb89e4714f41bb8373004a17fc2604f2182ee110278fc56d0b193c762b6822105013c6e04f83789e33136429a85609e2f123c389876b8eda1daa78ac30106213c4e24483070c061942788c5150bd13c3e07781ff023d3c361fe81270281086e265821a9e1713bc02983469e130864783c06b0f571b34349c7ab0d253c1608c80cc9e070814365821a9e0317f43284eff8cd6189a77ec20504353bee3c386ce9df3091410c4ef78c4a158a77ac60b07f616ea776c20500723bb2779c52b0aa93bc616f81de9ddf0cc42ab8eeb8e3a1e1e3d18786822f06ac08b80ca8dbb3bac36e46838d061e742dd4eed84ee0872775c7a90e313ba6269803f07fa0cd2773c4bb094e0cf2772c4d504393b8e2ec816308413b860a08edf8da21ac63c586b09dbb15ec1494edb8bf6114a343c3250d0d1b6627a824f055e017c11c46878a8202a41bb467d898e1a4c34b867d0d0e1e6c3c085b90932142a003c007000a1b6276cc0330062361276bc6ef0f521e6276ac30b05213b4e2468581075d1b662d1829c8d171a2c36c472f8f721e32392c7a90e5d19e633c87248e7b1e4c39e4ed18f521b72767c3831c593b360ac81de9d8f1dec3cc8ec68e9b1a0c3a64ecb89ce0d12764c50b0efb19f43be4ec78a1612642d946f18d061bc2393c67d0e4d1cd62f08d6086d70dac39a86de851b0c2c14647358d0e1cd236bc7a90dad3b160878ec38ed21a963c986a48acf05740b0802a8ac7159c252856282bf057c0ad802a9d8305540a9802a9d7f17ec0c184529d7b03740864ebb8aa202ec1ca4eb980c608e20dfc1bf037617c416e86130d1f1bf43dc87ac86270bf4189468d8ada198c06e81f3091e1d8c3b4868f0d1a1d5c35287910882042c1c3858a9d6f02dc0824eb59a9a09dc70b4eb39a72374413a8dc09d6309dc6b04eaf886610c42138a029d5b25a421589649d5727ac2168b888433081410c4ea980b6017c0ef4ea7808e0cf2694c3dd07d636f2664cea7199200bc0198d2899933a9c66e803919913a9e0188037007a332a188c1f50621) (q (ReplayFast.packedGroup 6 0x6e416e508b83d240b2844c5ef0c25421e239846f14b542163a18768a107058c21150818df61dda0dfc259037d3fe632c8ff8a0ff3e64149507d864e0c94228507b8786059283cc0fb052541de2e382a89ed7195c0f2854d016e3daa83ac6ab0e8d41ce0c381dea0e301940864fc59f8a04325a5c5f10bde2d2a837c6bd0e091ed60ba85f10f6a06827c8c54d0cb23eec7c88f418ed218bc7a0506d82b23d42835c77d0ee141a61e18ee2a0cf05e416d4fc181f63f02832c6a10e45418e34286dea0c3142c82fc77d0e353e8e0238fa29e2f07d478b505d8eb21d9282dc3130342416635e8712a0af037c0854f2fa0260cca378c56b01be3daa0c0c54b206505260648f2e828f05240a3829d0de21a020bfc17f030200aa82ac1590845414e3ac8740a0a30cfc1d2503f8ada03743b187691e561a943c88f55207e042a827c5570f131a843c4504d8cb64072825cd5b1aaa0df46ac5049870238c2823c5d10ca141161b290438ae60e8a820c57304fd40fe13a858aa07b142c81dc77d0d9940e601d80c2a06f40dc1c583851c5540de71683811c8140d61e184530c7e1082819c0dd0ada3daa818c65b062515c60f28571205940be06e810aa05b11cc32c848ea0571da43c886a50ec63cac06e856d1e3e1edc121810ca05305d4813c5f105b9409629b82689d9b122c766502383de3fea810c65b203f0c4c309878b0e1940760f880bb1fc9406e12c82dca0330f0c7b25017801e1cb41a34f918cc63e447dd50058cca401280ac28d052615f413650138daa1c8a808cf2b0d45403e2fa8365088140361e58edaa01703a41d24fdd88e61e12788c60308ad1e160f480b71f763f743b481bb0d4a042a2e2c45708aa0f0c24345718be205d417f84730cb207a43b187650dfa1ae43c582dd05b6067c0d086130c223c44048852d0b46049c05c85550f0a3b4437786c904c20a742e285710ee540260fd811ea00f03747f2c3131fca042a802cfeb1f9a162a7f7c54b0cae11dc0bb85ef06ca184c7f784408f6b184c35f87b4a00705f42fa82dc820b08fc082500183423ffe35d810a9ffb071c0ea81729ff7196423785511ff33e442474ff79fca0c4a7fac18308a93fce0dd856b07453fc60bb84670bde11027f7c7090f653fb626882771dda3bec2ab4fdd83d23f727e5c1f703651eb62f88eb70ada09643c68f2b0dfa3f2c13f41bf8be2184c0df87ad1e5609fa2c7c18d0c0611522c4c58f0c5616227f5c1e71fd319941894fe78c5e162a7f2c6a70e253f8e24583c31d7d3f860778ed49fbf06646ce4fdd9f763c9c0d04fdb81de3f0a78bc6671e2e0c4a7ecc7910b193f5e0ba81a09fab027c0694fd383423c9c2474fd18bf611527e7c62906253f3638a87969f9706ec16e4fc9891e3f1e3b587949f8b1cfc3514fc38af63b527e0c5811da93e5e2b982809c9b3e5c7264fbf99fa0fc468546bb8d4a1aea7dec7790d013ede2f7843e9f23184c3c587649f0b3eec761810c9efb090c6e74ec583e602ec762848e80af015402b81de8d8b1a143624f719d8a3eea7b5c10b0b161aa43cb4f5f803602327acc4d31f593d461a484229e9b037c0864f499b8a134c6e94f43807e3eb27a0c7910b153cde2bd828e8e0f0b74383876e9e4734242678cfc9e23184426686129e07134c781428b86160a2a777c3191ddd1a3622e868c852308341484f0d841a3eda77ac20d1f093b961068f7c9d97082c7a4419d83d20672763c4c71d8d3af60188f429d6f195c7a84e87899a3bd23dfc1e51d6d1ef62448f908f770e1c74347b9806a3daa1b5c09706d51ede1818f708f630c647af47af84ee3d323d4c3191e6d1e9601f8f588f4714bc7a0479d86363b2a3c9c03d1dc9086e102821a822f010c08b476d864a3c8a3b0c03f1e191d762e58f10842b081410a427f860609fa131c20904c5098610482608e2f07c475e434186360d021a3c31b068d0aae18082aa8457081c1154229840e08a2140c303050109f6181827c855b0c04156428386060a0a10bc205042d0876102821c853f082c14f430f85fa0c3a198c31906610cb618c832c866b0c6419a43bf863e0efa1a1c31b06850d1618d8344877b0c7c1de46ab8e2e1aaa38ac7170e291c1e38b87068df71c5c37d46ed8e2e1bb2354c7170d5107063b681c08d7b1db435e47458eda1d12384c76d0eb91a9e3b686a6801f1c2400746d58e121b52350c7090d411a6638486988deb1c2437a46858ec21a1234fc7610d3d1d3e3b0874e8f231e4c3c847438f261d0a374c7930dd11d4e3d28752825b1ec4096478b8f621eba3acc7b10eb11cee3d8873a8dff1ec437f46e18f621b823b9c7b90ee51a263dc86888eaf1ee43ab473f8f721cfa37ec7b90df91de63c5879c8e671e8c399469d8f461a72364c7a90d9119de3d486768e931ea43a446338f7618ca3bbc7bf0c651dd63de86328ee71edc31944a18eea12823b8c77309411b263b884a08d8f1de425046c58eee12820e0c6c703811b0636281c08d571b240e046898d820702096c6ab0259003e344800e8d0b1a1400746818d02003a33fc67f001d19ee33d800e8cef19dc00742db85fe0b6a16ec2ff05b90db618e836c87830c7c1e04d2987e634a27d1c3211f453e7e2448f9e9db7122476d4f7b841a3dea753c3211d4d3d962458f649f07083c7c14fbb83e63d3a7cdc6670621) (ReplayFast.packedGroup 6 0x4362342c5a321e102ce10281270166086c77e84d5198902ce36586d30cee3d6c05981408a2f441c0eb830703920c24325830b067a00440098015005a01140238233047608f425684af09c2145c1378be306ee0de41cc83b3086e108c0b983d30d0a2f845fa8bf1178205ac20683e113ed1a1632581d708460f4c5fb831b12ca30645e18bff1806302c60a84cb009e0814138809102561a1410c496586360f4c4b2809117d6304c5e2496586360f4c5e48c5917d610341f080b112c9304e18d8271012208545f586cb17ae19e4206834097ef32c462a8c111862321465584cb04e2049c2d283e104320f045f2c74f0da52f8e0eb864b17c62f9418e809318262fdc5f58cb118aa30c464284cb041214bc138821908461b2c1e986c90b4a32aa5fbc31d03ae192c5e28bc917b62f3c102852f04e2132c211821907a61b2c5fb8bd698270c740eb864b18322ffc6018c0b099608142978271084608641e986cb182a2fde2d286c897d7013c5f58c2118520824093867702d61a440364beb809e08145f586790cee0d1c094812717e7102c1e98c8a97d71a44365806b017642da5f2cc131952315c5ea8c3519120c6c10482710122013c0938685216d2f8e5fb8be117e22fac5f98bc117c62f9418d820b024e013c04b821b0d0b1a14369510786120c2c882c4ff00c608ea881c51f0bd14406184830b21ff0dcc1ba90fd895a43ee00d823aa0b3006c066419fa0b2067a87ccf2f04393c6e2218f1aa1ef025c297836ca1eb1894879c1b105f143c62f083f50b7143be21783bea1db14d42ae50dfa1be02fa875c6ed0eed43a6183830b21b5439e183830b204943967d2813ea1c704fc7d285b88f131e2406150e18122030a86fc69d0d9d43762a0826ea1b7027413350d9827e3b7c10d50d789ce013c1a350d5807a04fc76f8efca1a7139c7b650d18b4a04ac1df50cf843a16e4866c7790da1432e2d185b8a19318f432585e8a18f0c2418590c580b208ca861c56d0b15430617f85f10ee542fe3328fe583e23f9285ed013043142ee107820d051d42e62f88612a16f00f410a50b5817207940d050718a0641c41b050af81d2410a250c74d094142b60ac8172a0f718dc323859a836b1dac384848f036a1102837c06d0f563bf2834c18d0c06114a82bcff70f7d40b60ba85f105b5409e2eb82b29fcf196422f848e9d6307cc82b4b458b8e054415547bb860a03bc3dd8b45051a0bc416190ac8e031bdc3804d6988be2e3a5a2c2f1056a2d125dec56b0b152d1616187bb013a03bc172901504da12b411c801101a52c5e0f4906e8f773c3c04487ba8e0f05d40f4902d0be21c1a535cd5d04ee373a507ca0f162e118451d4a0f88be11cc51a4a0582c610924c0c5ef1ff125fe6e98eb11cb104c621a8eaa825f04c409781de8f7b0f2c24247bb9e1e03bc4c086390ce619c431a865303fe42bc17983051ad20bc417280871ede03bc14982570f760d6c83d840908b21ef4382876b091e07a40f7898520d210ac4bf47bd86b641ec53587bd141e41a45024a0f836a07a44bb9027130d28165028b45140210ac5054a05941e10ac5024b45891e1da43c8854b1fce3fe2535c35b20f641a421a842d168a2ee4535909d177942ce2a7854b163941ee24290b3086a41ea539c46f08e2117453950b38ac63a743de8e511c1642c64d9854b135d382e705854f14191ef674e897b139642c44d247bb9ede158c02c8f7b095a1ef4242835b20f610d474e87bb169225ec4e590b193da07a42f88e0b1ff141ee2b18b4914b62e5c2398b44a0470f0c20e47bd9ede09b401180a50f7a41ec22b4e9d9d3a11bc239897a9d3b27b423889868f77158c4d289b30f7626ba6b4c2f11ad1382e2a8854d13d12d1657d8b93168a27ac5cb854d0be207bc7fc4d699e1e03bc8578d6907661a1a6b4cf0f06b62604339867105e6382c1798981090e19cc2b182c51ad1382e243856316922bec5c98b8314b62e5c2a6846d1ca12d2e237847108d2299a4c0c1ff01de3c3c85782f3060a0bc417282c5056a0b1c7b7898105263dec25184ad076e0d6c2af8b4b090e35a45a48b83086627aa6b4c43516923a725a5c409080e121422284891eed26067b7820f01de191c2b4864d0af60a1c29d857f202a006c0118027014a077c1ad835706be05942b184df083a13041e283cd090e26045a54b49a06e35a24c0c5631692382c21a898108e61eec74ec43113c51eee6b4854b0f763a724c0c9811ea625ea705ce0b086a261a705c431161a2e1405e8d6896932d245068433175d2d265a48e0b146e29648118982969317c42f78b489c1707a481687650f1611cc32f86110b622c247fd8b809697158c7058a75177e2e4c58c81e916963fea705c4871c16283c2198bb09c17421c5a590b11ff2382c7518df103d2090451050b18a9a152c57d50af9daa0a342bf82c3056a3dea856c2b5052242ae008801b01a542a60fa870b061d429e1388c24a0ef054483b500384b2400a852c2590bea05f418790a385ba1bfc3865061a0c20cc2850c53704d53cb6796827ea13f02dc69c506f82ea17d423082dd20de068284ec4770a96195c0f4902d1e833d047fc418183ca195c05c8180a13302e484c509b81be42660f29097a05a4256761810a8de3198c0f986f0a127010c06550918786108283cc58120f1423e29f826ca11b))) (q (q (ReplayFast.packedGroup 6 0x441c5e885e10a9109be0208319040a0c1c184830b047a09141198235218e2ffc008801b094612b45e7826f0b462f245e086cb0cf21b242978bd497830c1c185826f17920874138856517820bdc0694bdd816231825ecc5850ac12f5e2c28562885331040588c2517ae10a43c186d51dfa01046524bd7847a09148638bde885310a40588ca4885331048838cb309ce142462080b106ce309427380411dfa1b4c39083330d2e1b2c33c84290b0a0c241858bdf00b208ec5e1c4a3095a1582214c04f092a10a41a346458e3e168c3bc85b88b4b0ff47d3454980822f0c77e4495809e01b21b3cc610b4a317424a8c770a9230ec1b3864497871b343be90d286cf010427385a304160c64027824517ca2f0c33c86c906660cc41a283f707ca0e641b38cc3197e32dc22191008a9331dc61285a3060e0c241858549047a09141198235218e2fec00d84ad0a5a09bc5e445ad9e5e3bf22a4c041040a139c18c8efd1e061b4c36687210efa0ccc19890d30a1216b42a486c88b4b169462e4bc58e420cca2d2cc77178a309463085a50c8b2f7412690c68b4b19146348be30b4a14b462845a58c8a31a45fd859d0b4a0104184830b17d608f41198235218e2f5400d84ad17ae19e41bc871908860cc41c48bd897d72f8c020830906162fd45e48bd704e60864369872106620ccc1c4838d07b22f645f58bc097eb0104184830b00b208ec2568bf504321b4c3908c6d06620e241c68c711e362f9a5fdc64500820c645ff820b0ee21b1c39386d517aa08f410d4bd5a20e0c241858233046a431c025801b095a2f445ea837707321e72322c3630c8a2fea5ffd10706120c2c27084e7047601645e846458c8a0c1c327830906162fd425685430476006c1334bfb86fe010410e8bf78da61c841984bf5860e0c2c139826918a12f165e2824518792f168838bc497e70d1c217806c97d7110c04f83d506f20074256823a978700cc5e14be580661b2c10d4be3860e0c2c2a080a904dd2f16183830b194a32cc61e8cc700822f1462d8bc30f520e341bf8bfb1976027c86e4bc397861c8a5e2c4e7009e09cc10c86cb0da61b3433c86970efa0d1c036842f0a1502c66209107060e0c2418580b10946130c25284a709b6137411a823b047a012c00d801d00b209bc5e2833717c632cc6628c97187a331c62d831b09ce082c019852d04e6086436586790d920d1c2d2840b07a633025f1c307061609bc5f18c85185232446298c930636139c10280330a5a09cc10c86cb0cf21b241a385a117e52f8e0eb864b0416168c21183d317ca2fac5f183df19552fae2f08307061609bc2738beb0a1630845fa877a97cb168c6588c39197a00cc20683df02563bf45f283be97eb139c18d86790d921e74297852d07320ddc65b4bc597be2f745e88bdb178a2f245e7852d0636139c2f082050b4641ac2854bf1a07614225f5c4e70a161e0c36a86c097c732c46188c85196600cc2d185e10b72433410d40b181622f8a098c9cf026227925f1c35b17951bee4e7843513c902c605886fb00ca0d64357863d0c9617a44e74bc38daa086a501c0150679273e205842b1d551bee620830906161bec48cc24f0e5d1bee03286af0162192c620910703ae108c4f28195086a0b2c5c440b186b60d6435780b10329145e093868505f73e9475e40b19882145c1ad80b106b21abc11e86fb05f62f0c5ed8bdf09ce131c2f0850b0efe1de45e78685898e1a1217dc51706b208f41ec804f05f6306460d84e7098e1784285877b0cf20d1c2068c1507fe302c60b85a312310bee027823d07b200c40b5806d0d261b344e78cc505f630e24e7c23d0062013c0b5806d0d2a1ac40598c97024e04fa4e3c74d0e55246e265903d04351bee11e8c41220e2fc437d8bd08eab117450346fb9882441c608816b1962192c0eb84230c7a0c242f48cb30bc2280c4e385c702a2246c1dd84130eaa1bec5a2491b982205ac65985e1060e273c18589bd098e00c41ec8cab080a04a42d0891b0b663b1c3cf879b0e921a5c3be80710a1e0f04346c17d0bea1a3248dc307060a181c8794919898e142c3bf877908de16ca360c03304351abe0eb81c902e50bee26a8efc855b006c067428392da10b449140b19882145c1ac80b1180907463d58218832b18f4184864b060a2f8a059c4c70bc23dd2058c35b179607240eb8173006e31041ec80b302d602c411e8495009e01b434886951da219e435881d10d5e04940918143015a0bec0ca80b9017a246448d82830f3a30e2141c0e90ae6259436086eb0df21c143a18283055a410c31682db1ec1246e0ed81c90612047c48d496581d2070248cc1db03920c2c08f89188d5f00dc09f41d1806e074224ad10718c90746093806d0d2a1ac409f40b1a20e0c1c184830b046608d4025801b095a09bc0b5803707b202c46588c55190a08240488127027e1ab47ad86770f3e125424e90f1196502c60b5803707b20c6c0e8820b024e04fc35686af0cee1a4c058806883a30c6c27080371922314c104809103a2322c2068129202d0746056863d039207441ff81b3191e1d7464b81990bc22612059d10703ae18f40e483090c960c144b28cb102e602cc11e8be38bd20b52059c04f063600dc1ec80b31921259601b83d9048a25945f186d304352f8e02780370d2e2f860b5806c92cb09140b58c85024e) (ReplayFast.packedGroup 6 0x13248304b3b80722cea82bc1f120ad3bbe2678eee97d713245f5498188be260286eca6b1ca9401e0f890069dcb431c77250d987e241ca80fc4f1203d3d2e0f98f4a982b135c60a4c4f88c2313a5f1c03917c5434e01e8efc9f6713247d94c65860e319262bc20518ad25961818964a08b03a4822500f82fa403a841c1f1205d3c761818f1ca063135c841426184ea098277cc0331df12b6e0208ada8f73079c818431986321ee23c9c2050f253afe2448ebea1070104198507589921ea27eac0471fa90986048852d04c141ce2698332a0df110c1bc506ba02a099a832c5d92105417e27884f30ca1410e23d9042a0b7027404c8ed4a097123c84283a4a0870f0c820c18308a540f60fb8172a06f07340e281b2a03f14c426c84c0a02f01740ef43a181be0e827ffc2bb059608d260fc127183d3f66058823f17953e9624680f103bd2066106832309fe17da40bc8171032130237dc5dd0df5241e21689069e97037484a8fba9e8707a4333905a9dc3153432b858a9daf037c2b583a48893029c2248378982b010460a4cb7813a09b2659c6390c82189a656c6690bd1329e2449072992311747dd4c8787ea0fcc6534c4f82ee312a626c1f31fcd312e0f481a09893079c05b80df1ffe3f5a501ca0307a10a762d1829c970f122c244847108c22e1a534c48b0912295422e8a68988f117c4f64ba5881a0f6c5d24c4388562aea60fc03d1dc23bf2250c4a1077d2fc609385a31dae1a123d1c2050f263d2c3d14bd3891612346338f8118852f1e5f88efc940f0fa42dc435389ce13a46568c4f06a6311c6258c1e86a7301c5e384e709d2313c2f086490a0618ec2f48cad09c22f4c1a98a0707fe27ea503c489140e313465b8cb286a707640e5817305920ae41a98f7b18912f4e5e384e709d2313c2f08cad092212642dc879f1eb62f4c0948fad183d312e2f084910932312a5e3cc0709ce13a462785e1195a124424c85b90f321bbc270816b178e3d0c62383531892321c7d2812719213d0e2f0849109323d0a7d6c03d027d32b627384e9189e0fd46034beb80822faa625c0411f592f4e245848d18963e046564bc7891612345e98f81178d3e961268f7a9eeb12d42538564983f122c2468c1e9ee309145e64c538cf2314a7b6c6990e593d86026906e9e8f17842d94f2f8ef619e47854f2d83e63dc22a3c5470a0d3c6e0178f749e072a242168988998f331c38d4ef989963be2780c53704d9307e27484e7183e3e046194efba0ca0cc2763c46114b53aae31d86490bd136063058b84996b41d41d14c478916123427484e7188e3e0464d4c4f891612346278f81196933e62c283b8995f17845c14c4d8916123427484e7189a3e046574cc78efa141a662c489091a3cca661c6790e920efc1de849906ca0d023a6c43517411a063a686809407129c50146838d061c7a2a4c4a30a910cbe09f86b10e3e0cba660c48b091212341ba8373004612d41eb437b89121234054854106f532fe244848d06ea0dcc00984a5067932f61d28cbb8c56123a65bc489140e118417b89849967117c22e89ec996303a48204cab891612245c3845f171532a67ab813a994b199c18880e90ae63cb264bcc9706251a763318fbb1f8e163233fc69d0cfd32863328310992f3f643884c9383a201c2648c2a10539323e244848d191714d41b9400789a61e643cf86ef0e42001c1994c898cb617bc80f4c85a06e412a636cd2b1b320e046ca4c658cd63c0262dc1270b4604fc7a3829e98b3417c2844283886a0a0a5fbc4c721e11d3e7ad874f17ed08a6029822898af09dc3c94c5584e233e2629c009068d31062fd844e987b14dc2b24c3b8a6e0bb41364c398a6a0dda61ac43513c530c62d98c2d8a96141a614c5e10a0d30861358c1b895a08da60cc54106f1086681d8218982f12042438c038306115a360c2450d810d16273804f06892ffe29682751b012f66273850a96773d747764b1f8ea21ad409f4a058bb2281256dc0390066334a12fc02301a5081e5f38c2518c2081c12f8409060e0c1487a425f87b2097c63d46c58ef21a1212fd0e909ae01047978bd90439081e6308c25040e2f9a113d0310d121c2a103cc03040d08960f3905a840f2ffc62e8c0518fe049c26b8041063202c410383070616168c79787931dfa2b6c112822704422c8412e825f0d892b6e183830906162cec58f825915b5305619a87230daa0872609c4d700820872608c4d7008243e2605c9650ee9300e1f98c0497ff43a462847a78e2a1e9a5fdc29f0dea1b1a5e2c29d178a1bca5fbd0ef027d2fd683187a28aab14b42aa4bf3804600540674beb9e5e086a5f2c3f306652f8e13b821897bf1b5410b4bdd9df615525ecc27318a12f5627385088dbf1b7c34f90e097a304a409f491997ee3bf2058cc41123202c25e7cf3b06652f260208f2f04312f0601a83331e7601aa2d6c0410b592466184830b1231152625685648a5f0c1c184830b085309a487e826684df1a5c24a40b1816209bc21484cb099230b2214cca109ae30e2137c26f18ed0d9e256855c84df31040588c2506ce10a45ee8319008209bc77e86cb0da61b3433c86970e421df429787b907fa15247b68bc1009e2fca5e0cc41220e30422a4d10709ce3192297c367184a01041378efd0d9a1df4184830b17fe14bc02c823b094612b45ec85088a5f)) (q (ReplayFast.packedGroup 6 0x477c320864704aa45841178f690b5646641ff8d7aa3e306e41618cb308b242128f7cd391a5635846ac8d4d0f4709cc3d143cd879a3da28f3cdcf1c2a09cc72a51e59c1e09cc6e251e19b8e09cc708516b859618e416181b90c82189c22c897908f2421678b914492f33c5c4bc4b17a10a42ba526c46116fd162e332854f23c2162a4bcc2f705da25e48b58aec92f325e421a8b57164e2dbc5268b17168525e64e889b513b2272458b8978a2f345e457d47038e061ba46585145a28a10d48f24fb594a610cc4bd4ec38c9e193477181631f69312e00b802501a52dce12c8cb094eb2d5c5b9854f15d906e616481b8938313642b041b985ee06e24c2c4d71d8506e60dc91e701de15ec16185310a8a158416584dd0112047c0f089850c4a27045ab8aed149a02f42388d5a938315a47cd8f170e221e448f68a74930b15a44c28459138210d420491e49383198418987110f2210248f69122930b3c5c625865d138106e68f380890a6202b42bd82c30a8a158416584dd09b20adc12a821f130a06e48b9c459081106e62b481b91e2e2dcc8a3d1c51f93198c4e0cfc90b1506e678b81b91895261605685691382451c4c29005228926168b989849383448c32e858b0f2e1c5418881b9886a27044bc89d1238a06e28f6c6650b1547ae3128408a3cf16448f351e99f8e16228f3c531227215828f2c43113a9478e01c891a97532ea421689faa3c33f347f449f7886a10c44fb51df86460c841b051dda12212128cfc3c9090d461e8c3919ea3b711bc24743a98a720ea41b951d988f2189a7e9c1f3017211c47e9422b80a608aa814c54b21711a3e34790288f6b15143da51d7855e09528eac4350fa9474e842848e820f041c24751d1869241920e8c1d100d9473e1eb84068507059c14151cd88c22d4a5dccbb9086a10ac50051cb89ee0d326dbc3811b6d47262a58ff89e1300cc78451c780be46da537c47108ba29ba8e2c1f503d207bc4bc511d838a44728e1c4a3238535ee6bd84f706c1068e0f481a2a38712942c151b78c9e19043268639236d470629c8376a37f193c326828d813602640ef42898c9e1934143828905193bc6327864d202a45fc77851bd8a7609aa8ddc471155546e605281dea36f3ddc11d49f7885627da8dac327064210028d9c20f119a450c455468f8d1e42e28d8c1450565405629d826881ef006c07b9014a33711ec8cd51af8c8e058c8d88a05064646ba8d8c647064e46be7b4820d056546b631c864722052b4e06e8ad2a32711c457c43d188fe0f428b1d19322c626c276dc1cd1db546ae1a4841ca35314c42af51a7a34232ca8d2c4f10a4d468e0198f071df146862988560a33f4654260519d8032009c069519b879241028ccc6410c8e0f142d55197a10a0e7a8cac327064610728c9c43110ff458c4d447ff8ffa1ffc260487b90f621fc2605191885a2c3a8c7c34d00c20aca8c6c34d06c1462e107820d222146261e68482a30f0f147b25185878a10728c1c3c51dc54606234846b15f945be211916f083945fe050826aa2fb10d45664b1784b202f458b5053a01e414c822517b886a2aca844c3650bde42240da87b2a2f310d44d2447d88fa3fd233fc67f018545de0b182b2a243448480a517580ca09527c7cf8f091d45ce2198a649edb10b4561406b809e435c7b6806aa2e30bcc2b150818602171c8408b44a2df05741ea4693817a11c48b7467b8d2619ea8b7c1e91fad45b622a844f030e0f4a53aca7508e22e4a625cb73086a276a0dcc5c30cba11c424787670eca1bdc35c82ab0372312a8b5c4351345349e00d8d26851b0a340ef516989ce246a89cc4a5094644e25d3c42d174d459e02083349ee7013c7b98bd4a2cb2c342378af2a2c710cc21a8b0aa2c30cdc26f4c938066324a693c2b70475347e6938d1f070e33628afc0331df2013c7834bdf97be1e0a85ec0330072336a761c0412179041e7618106845313bc114515d886a44c274fce9f1b060e0474550bda17a40c2887d10f135d456e1688a38a2b310c458c515781722a0a8aac989086a2a3a0d1c47321163c9c0d14bb9941610b45dc515380be08e28a8c2eb01a544be04d912ea29f027c0674deba2462eb26a1cde31a860e046f5514d970215345c2514b8a9a2d628a4d123228f282c2198baca28b27742198b66a28706341715141808e44a289fc063046d3cee79d8070a25b017c896513d8a9a153c55a512181e64482891c435086227e2146c1cf22460a3289dc357084544e61d98582a0b3004482c51379f3a08e289ac42b135544ce2829131936210b4588512f834a032a896c2af047144ae1c383a2a253026c0d280d2a24f013c5e04cef99de362a892c03119d52f162d18127178933be0b58ceea2470b7c0529014a2430274146511f83621022062c0c5223b075408f4f739ee601aa88dc581077144660d880d0a22f04bc1eb4fa58c72191c2f440c5894a128c3279101023e3e94077858281832c7421a89b28007031400180c0a22b2a442a58a82a2272bac577854b15c54446077828ca21f10d458c45878ed21e442c3510d850e160a885d10b1bbe0e1c69d510b871a0dfc69e5109813a033a880c1c3039e047a87ec1190086033a87cca8d1562154456550f587523c92879c03f07fa43c62d18f5898b3316419850ef8016030a874c1f9023d4386093829ca0c3) (ReplayFast.packedGroup 6 0x23c30380d509e20d643d780c519920f3407f911124423efc2c1821d0a52155c6c7838d19a1031690a851d01aa06e427883590f5e023c66482f3079a0d541d98cb30c0e03fc1069221043a1b2c3688ed10ef203142ee82bb1ffe146c25f823904f63da400d859d238216d48f782611c31031627884590c8e149c06281fb23f2458c23c83a88f5f023c90a8fb481ab4854901851d196611643238cad243603541798d072402141478b8a7481ab0bcc9018caf011e485465984590a3a480c90d92010c8e32b41d981b90c0e03fc27c912d220203541a784230f5e470c907823500220ae419e847912f11ebe320864d0c72191c13d828b243e07ec8998dce81ab1ebc13d80d4a437023c90a921ca407147490a8cb308b206e490191fd0f76486c90c52038372023c90a8cb308b2480a90dd2170a9e3c5c551520385e648647daceb304e63ad228ec51d242a023c07f920306b233246848e591e9238c47da8d9ea40748548fad21b1ca9147690a83b31966116404781b90a3a1a1c8fe80ef0f760a1c08f911d03f63c8c1ac91f49e47191c65692028a3b48546598459011e06e41798d5f1ba2385c138921881ab03546688cfd1e46147467a40d5a43a32bc27c858301aa14a49118d391b8a442c0178eeea4472b6c745821d048a155c717837f1c85147601d851c8f5f48743d78dc11a72339c6e2852d005e0e3477747afa43e33443d78cf4a443370469c8dc50a3b0e3428e521f848a35743d78e14a43b43747598245199d47d68fa9216a43734241228dd099cb049c59d4ccf99ca333a90ccf171501485e78b8a9c99cb09d413b8ce4a3f707ec88e8172a3e747ec7f44ec38ad2120c76191f2a1e317848785215a3420ecc8e187bb011e03140fd91a109b213742a286250c8e32b4906c4090ad2482e8a4914524133e6c8fdcfcd23d9472e1f083ef1d4136f61fa83ed07be36f28d7c3f11eb146967cf8c389a97350411f8d4a9a6b13748d04ccd999a090466c42439a82090c69a518389a637d2818caad085a2642809c1fb02e53efe9058cfc811f0edc0474d1d82520f9c7c547ab9826404c81845ab806601a43d5821c811f3efc323808f06b232b21f5c4d51cb1023e0dc83eb1f7e0c8417b86390c82483431390ab18963a9c1ff85ab008e034c047860701fe46941a78d1d19ce36146e98dc71b9e32bc802c031016705ac0594d1da30640146858cf31a0e337c68184c71a39401682790051e7638128c1ccaf2412341a802d00523f63a9626a84cb1d4916ae3208647241e16ac7b44fbf87d648348c181b9235e13c429385dd01fe3d247be8d8f1f7d3df66738dc51b0a00d41f98f7c9b1f3d249058033200a381c6c68d8f1ef9462632086470b023da48e585ab233246228d7c2f305ee06e43238cad06c20ecc08d90ab239642b4678518389f206e417b91af09f206e432086390c4e460c15d8526a35f42ac11c518389f2477c7ce8d7b0226046c11c920f1d8646bc8c18482a427007411c5211899e13246f94e8b8996134426b8e8aa41f13e411b520d87d646827dfccfd1f7e342c67d804121e1482e6e290051bf947fe27491bf8482246a89cc0351eb13d267a484d509ae38ca68ec31f040a00f409483e9240e1e643d086770daa014c77e82411a39401611f91fe87d70fac31c86410c4e116417b82f3094e191c80284db066e011c7ea825f225232b4241845707a644e482a9084a2730d3c80251278b4616ea802d00507d6137c28d84a505da32dc31c86410c4e116417b82f3094e128c0dc83b32156097c2c191111e1a419415c908508f2473a802c3eb06aa137a7dac3f51efb0ccc391869902d601a40048f8a8f4738c47158e331c1e1e8c6ca4e039c660fd46ca43eb85ee0faa6f5ccaf1a0e48246734caf995e3df46df4caf848a08fc70143eb89ba136425490ab07d635ea3d4cdc7224e37121f5c4dd09b20d8412f84dd2272046c077864f0c9a0fac20384170786077c8df82ed031d0fae32384d90372137489c8cad04be046c25285811e4a03bc1798545094e130c07f864f0c9a15a4905841707aa077c8df844701a600b40b983eb0f52341467e8fbf1a0237ac1be9145200a3ed23d4c7a9048a37346c28dc51b92374c1fc837d195d1ea67178e431b3a393c1be83f902d6278a1f5c7a91dfa1b4c1f58d0719fa3efc5f547a99b9a37146e4837d0f510fae34b872100e23cfc19983eb02d6366a905d0ab094a3b8c786911105da32da12fc01504bd4826122824119e5481e2d085baa40b3424673827319e947ee11f91faa4070acc16a52019e2e2baa678d17705a9333e66782731995315666d8c5519e147fe0268f06a3fb14ec1768268a3f7013479d51f1850e46f23d4cce71b0a37140b587a89e771344783c0331e0e3bf23d4c7a9006a3cea8b5c03f07fa3d62827c04f009a37fa2abc6d30d9e1c843c390310aae09cc7074ce3807a338a28ec52d04ea024482780be879b133c74741b9876e0b2404482cb05ee47c41ac916b0afa16041e686390c8206e4313847906e611648f882c30c8e0d5428e91f9a23a108c0988bb923ea153c8ae91f79e2e268a8face311c8a0e046af451d85da15f465b824f22210f3631c86410372189c24191f10a3a45ac8c582c30ad20d541e691f3a38a458c8a281310b162ee21e6c647232a0f3420e51f1a2d6462c0dc8cb323e2)))) (q (q (ReplayFast.packedGroup 6 0x3762674c1290782271c9254c93898a00dc13b8ef9048a1b4c6498f5b0d2e02e40368009027530b6871835b06b20d3c68a8d0d09ce30b21a0c727068130b667484d11a2e3bb42f086d10d9a1de43be8c2d0b79438e1ad90e2a2bf110c1ea50e387ea345a85fc1f1016e4622851c24522bd411e24590468abb148c7d741b7894e15720bec3650bea05f480790290eb606dc3a183a28837168409490e2821f106c1a64109821206dc08743ef8602052c35543ed87de0fb46d042258cb605dc2338224a11b037c85f505d88ba0d948144fc581be3f1476b5029891e41742204ecf86fe3b3a4e6cfeb02ea428a13ec2f304fa247c4d482f112fa02dc4fe847301a227162438d5a85b718b416d47018cae40a213ec2b504fa0bcc4fe427d858626a44e28995058e0b943dd89fb139a26e42e1822104f915fe07791111daa077c2bf9152855747a47dd427d8be2096413e81bb037a0b7438082aa8dcf099c05091b884fb09642f8827d0dce1b9437b86ff211a0aaa935c22101ba15b43db9011021949a645f88bb00552046408880f005509262828248a4cf132c10b52658a6a0de2931c4b909561592930c20f0a3a21a28c1c4c92305497e2a78551175d42ce8598b190aa22efa92ec4ad094a149a92dc4b30956149a92cc4b7095215728efc20f23bd495e7718eb8a4ab15d42cd4bdd89a22f745f1525394a611cc5c252518412024433b524f86b231e2926c48d02320ee2925c40d21ad49262d083c0a077132c1228ef920762f62923c6730b3549162e6841c830f062c0c35235808648d2921c15920790dbe30084c106de11527aed0b7007a049c7ae47a78b9a3d422f1c7a70bc5061e0c3802a86e30f0c7d59023083e18fc2ea81cd0ace13041b88456a48317ec22b4f11831a3c42300c5ff0c02130291fc9c7068548f60538378a47714cc29a844ea4731b5436052378cde484291ac09f00550256768809504c605e433b436d8a560db209ec6cb027948ce39686790daa04f63bd8ef90a9e2f52074c0e9027948c618485cf0ca148be2df86470556087c1494c1981523062916c017004a033a754cea9047548ae2ea8422a4530c9c1e38f98a11f0b8484752218af63b74910828ea19f135486740f3803603cc11c8edca44f394472083871ab517462d485a70ca110962e886510b521092912cc390d0e488e0798ed4a44303cc136521f89ea08e290ec1e5016e06827cbc0e91f2d486e2b982210f6d48562e585c909813fde0f88ff6a42317342f4520d83e2019c7fbcff70219480e28a851b0bed3c7633486268dc7141432e80dd1e3e1b8c78e40718b9a108a037c071000201ba8fec4fb0ca147e67b181b2a3df42ec0158f9900b20a4a8efc20d0529470e7b78294a35f07c48f9428183e20c4a09ec573215e04f414050eb860615cc8758280a33700f477e8edf9dbe04e28c4cff7021d46164bc8e2d1ca60ff46cd436789460d9a8aece2d1c920f9c6cd51478a7a0dca89fc5330abd44d668283831a0144ce32086350b3544c631a863f0bd1050e65890af027b1d1437540058286001409e510d89b212b42998f450a4d3f7e7ef8d5c850f0a1c6c750f587fa304286ccd5d214b09c470a500b9c5e35741c08e4297cb00c45f24fff83ea42921d4c53b075134d62c88d349f7f135c90843cd8a8a0f327d5c5d123093b1e2b9900a9d8700d486c4be389a22f8a75ac5ff233511f62fd847c9d6713fc89f4e038a7243d25fdc20b17f51d3e094874e828f052c0a34d7ba3be35ea678d13122ba44d24d5cb93086a27a2483cec7171d20761fa8b3a8f471e8c483881c8f4710d42158816800f0edc003451d9d663ed475a82711abd13e61208e04800f0ecc0034449935210b458342b39c0606e61f883f31b41031621384331355023e26087ff085a21ca003c08f06b6001c1af808e800f191c65680c5011e021c28e8cb30372181c17b82f319e20acc16a81c503aa0a8408c8f7d000e04c4761838d070e11e47b68e2a818b023c1ad808f06be147406281b90c82023c31c864d1dca0a8415d8f7d09f244b465982f709be06e40478075241e15f413d86410c72193477282a1041a021c30386471f56419408c811d000e0a2c09884490f46442a7d5c32323113df66cf8e551c4e2fc472c4f6d8a720dca3d1c38d0f453c8e0b781de8a3b0bcc29889c11e46023c04381b90c8e32b416a85450a392fae1208bea8a3b023c04384590c8e32b41ab90650a393c8e04780870a6206e43238f2305aa2704656451d8a3a2ee2791c2bb011e021c7914e239c46393a791c545234213749064e239ca6388c5f88d9a9b1f01649074d49839a114a48cc4d7008224625d3cd491a7609046b54b6b89a600fc1fe8a759f5616f2500cd5d0482351a003cd551aba354c6b08d2b09920ff42d180070b7525e64bc8da107ee36524bcc3fb07f238ca159c2b305a9023e1db808e8567191c15947af81de047a2dac4f90469161e2168b6a8b0727442168b508aaf155c4fc84271401155e2198ba68a3b15a417b914689e313c44cd842b132d13c621a8f6c897f198c2c3848e875313e488640d58996013c78340c5850e47f2047d215011e06e407f86470a3a0314107853b23fa03bc3dd8287023e44740fd8f2306b20f34176826d0566332401382d50bba146c7b4859d1f7e3df46c791af1a15031628e92150766) (q (ReplayFast.packedGroup 6 0x1f8c06f88bf03e635e422c87390e7a233c6d687cb06420c9419380b9106a11f423d8c0311b6231c2f58659091e1d8c3b2873f0f160e841d184eb0ade0cac1c68e2a8657161418b8325064e0e44306832b07ca16c42d786c91d321dec2ca85071d2d1cf66bc84590fc607cc6d388c3117e037c1b28dd90a8a1ce46ed83948e731ce439e873f0ed232ec1d14dd99b4e230c45f83651af211643f181f31b5a037c6ec848f0ec61d9439f87570e760e8c80788671d7618bc45688db1e42377e17788349bb3194c32f8faf0a3e235a6bcc7e3117e36b40138019019e369c46183251bb2233c22e83651af2376e05d88669bb30c941938f111aca41f422788ad106a073c2fd8fc311b6095c3834dd7883e232a6eacda5119536b61dc8da78b02369a6d5c8ad0bde36a678888ce9b4f0c8c19280fb075d36962e691949b470c8c1938d9382b2107a6c3c2591a7935960c1907c9a870c841928b4911c534f675890111961345e21a842d1a2e24042e688f69a2f10b48ca88f69a2b03ec7694d13883e23da288c4a3095e144492a4d118a3e48da687c54b1f9134368858d42889719442258ce88c3f187c30c865099ef47742434ce98ba20f52670c61b0a91298622e847108d2298265ec5c50909324e23981e91ff130c66188d3d0076377a618c03900823592616c4450c09306e23784691581302629885330ca12ab62158aac97ff11ac55a4bc989ae2f2259dcf69098214dc76a45878862161a58fc5310a6e3f822c3c995086a2afa2bec58713b50996132857d1fc12b0e7458fbf1bc613146f049d5944210d44b849c78862109c5614915a2f6264240ec4fb0b9a0d323dec487090a110c20347718f7a121a2d6c5370b591d3e26985a48e9710c45a740f188562d42075c0f101d60dda395c4c909d2316236fc435122916ce82d80d284fb09f44ea43e187c21d3a2d6cf0104d2028414945ab89ae16b22a3c0ef052514a60f48461091d136e2a784711f91128629b8cb6893f037c65e43bd8cd63eba1a0c15722a50c7e7d88004841317648bb42058dbe2ffa0a7d2571f0102561c680951c3904f61bc8c1b025b30647e083748207006c1ba410181460eac1ba409584120e1c6d2835b06b20c7c1048dab19c2131404a8da7001a36b204ac31f009e00bc2628209071e36a4604831b0776110c60c8d871b26081413b8245012214b4851813d246619dc0818101012a435c0a7812d0d85003620684e7063617841ef85a1077a003400483470e5619e439387790ef61dc42a385b2863f08241a78da28413082418f8359069e398a18fc38f09b6082418f83d9006e13141ad834f1a1a2074732431f89420ffc8c4420989b60f6410483ff06820c7c7108129077b168427384cd081a17841df874b0e921df43cc8c30863f0ef418f835906b634521dec3591ce10d0626d820907fe0f64739831f06b6345a104c38f1cee0e3c1de838f04120e1c73480a91c3609d426d83d9009e376c0b585288413136c1ec8387071e0d04104849f07fe39a473b854102d6386c13a834f1cc2013c6ed8529899a16aa250c34f1cbd127e710820909b61284294431f82d604a418f8037093d14a60b58129063e0f6401b834f1cca127e027840d0a52127c24c83470e5a1ad434c800f027602bc03444a1841205ac26d83d9006e13342d0834f06b214a42508e628a5305ac0948037009e10341df8e5d0ea112862f0841a8413136c1c78341077a0ffc29483d9070e0d6c6888d0f1a2e0c7c0948541099a16841a78cf706b234341048d15081a139c25043bd86b6344a1a0c4db071e0d041ad83bd1a260ffc68843bd870e0d0426d83d9006e271c1ff8e6702d60ddc1cc83a71cbe013c1ac8e71077a0d124e3c38f070e0d0426d83d91cd239bc1bb8c93074e1334730816b009e376c13b85ab98ae16ac36980b91eb600121dec72d0d6a1a6403480b900090d0609484db07b20e1c1de835b06b20d3c68b8d0f1a2a34342d0837709ce10341cc8341077d0f0658f9248877b136c09483d9070e0e3c59d83bd0b4204a420683c1077e271c86b4b3b869e0d6426d83d9006e398c73284c5103b17840b5841a877b013c736837906ee103421b8399247e0ef21a0c3410e95136e1c3838f185a33a400a812100460cf425284db02d62cec40e8c939cda41bc73b4b3b9bb641bc6eb44db99d20054616833d09b60d3c090803702d62cec1f090e29677324c59d8ddc99d339ac6748c2d06b20d3c6498e711bba05ac0948b3a992700dc0b58c931baa3764027840d21ae04a43968e5d8d6a1a6409d80b900d133a673a8ce9185a0e1c1e9915f0816397273acce9185a0e3c8dc8e6f07a6102c73a51b99cea10348c4c34f1cc139ae6748c2d006e0e1c1c7816b07c2438c1e9840b1cea457c72ecdd709a20d641a78e6b2312397273acddb09a20d641a78e751cc24626122923321ad438e6ec827706b20d3c7388e5f1df20914137c26f0da533a66168387071e12d4253833d002633a41fa83e1069e39b41ac837921c639d42218e70a1c712d41bb83790732438c2218e76a1c713146ec8e5f048a48cc1a24ce9894e0cf400984b50b3a30b41c3838f19d20f061ac834f1cea39ac731906f06ee0de40278e71073210dc094840d247e0f02674cc2d02d6129c19e8013096a16741c3838f1926376c6eb8379069e10dc6ea8ce920de) (ReplayFast.packedGroup 6 0x204c32f847f06ca208c2f781b50df21dd42b9922f10051ce621a8323232a191c1928327083e07541d781cd0c7e115c6d28459108e243447987390ec61d5c80782eb11690f967c488f708b212ec25484b7096210cc218881712123c5c1f247d591ee10c448447cb9f12109c47147b5884e10b440a478f884e240a39ec06724d50336066866703ea23fc7a787630ed21cfc3ab86a50f221e3c3da88ef1fe61cf23dac0cd03ea23fc7a787690d4a0c841918da70766223c3f5856d01ba41c434e478f86ca23bc6d383b3111e1fac861838721051d661918325064e3a642068e908e8339fc2068e78833f067c140473d888210f4317840d073d1ce621981ef1a2e11fc7f389128d770c8c1938da31b4a28144038435114d1a3611f8cfa8cdb17bc32d86108b8f3e242e085c70c1b345c40a45c786460c9c16282cd0572033448088a30cc2170c188870f0dee0aa483b81451a25170619083271c9916c60d88f0487cb0b44066422b89de08aa1cdc0bb0211070e2a28fb482a3117482940cd82a200a4010802700320ecc93481c3119e033446d85c1039a0e6c23c88c706460c9c2138dd68387230c06688db026e222422e8365208a414c3a0873f115a1d643b18ddf1e4218a42944151819a236c1f2839b119e054405681370386234c44487e30052008401380191e96117493443e582a202b40e188d30fc604dc44484591e9505460e188d30fc604dc444815108b23d2c3f180cd11b60c9c2d888cf1d7e0f922d8c7e30b6210dc09b88890386234c3f180cd11b622fc241868d05de22b22d8c0cd11b611fc1f2c8bf017220d20a8c1c311a6033446d8321064e0e6c0a888cf0a8a0f9422d8401118d070e0148021004e006493485b1038517061928327248116c63f181f3026e2224192832710ce02ec8178d3d0d46096439f88ad208a36a2066c0cd117e154443341c38762230a066c8bf08de070c7fc80cd11a607cc1db87e2819b219c0668459026e222432c81c31d6e1e3c3c58612819b161406688350c0e3594467845f24b239421f2c137111215b43f1828b83e63f220e1c325064e17c46d540cd8c0e033492c83b105150336066828b03860ed4469428b83d2196445f8477026e222419283271186123c3b187650e7e1ae43c59045215e233c78888ad1fae0e1c85c40cd83d2196445f84770322181c013832100320c9419387e3019a2d2424784850eca3c4435c83911159070e45f8137111206041d987e2826f04dc3dd81c3106a369c461813703d2219c45f8471076e234c2b5854f1f91070e6d381370f76230c01384b7064a0c9c43381c311b60a2c7ed826d117e3c442a8846f0cb24224467428b826e1eec43381c311b6234c2a68da7118612a425b855f064a0c9c1458f1107c90a2e43388db11a6195c2b588ad117e3b847a9878f119e1e2c6b284590515070e25484b70b62158409b8027096e070a2d8c137004e12dc2d881c383863f6a2d8cda7026e1eec46188bf10ce234c2a7832508fa0f9646788bf06ca39120e1c2eb04d905461908325169222fa09bc13702a20f940e182f10586209c2d882c50ff116c60b38321064608f421a8f7f108e147c1b045af83d6019c08641c385e6070c22c82f11096210c7c8882a8adf0ac411c43e5826e05441f281c30ade16bc05c886a8b5f369c437909b110515be0e18da7016e064401380190196079422c84b70ade23d432c82e504da22bc3da851c8adf02dc25484b706420c946ac8d55213623b42b2837f1abd0f9617981368487090c1228d4a87471aec627428b8a9a42e20e1c2c70385054609b815103860b443ea8433236a1faa0e1c7f508561fbc6d191d482a304dc1788137004e00640668150831f09b476a41518386054425484b706560e6c2b0866d0c360ba40148021004e12dc258922104da063c11c8fc3038e07740ea82b105150e6e192832718810cae25484b70ac9070e1908325169220e419083251692369c46f886b016e426c0e1415186420c940a8832b095212dc179856486572d2447386730ab905460a88585095212dc2b08321064a2d240e1c2f311d905462c28da7095212dc19083250c0e157c5a4886b11be20e406f856b1ed504de09b857b1b5904de3f18da7118622fc1908323064a0c9c0f98d7908b21cf44678f11115a0cac09b88db0cb217c424787650d721e2c0e1839b02a2235c1c8883508f6231c2d8860d06fe39f21c8c0b91fad05466d388c31af211643f181f3026e236c32c848f0ec61cf446780df057622846ea8327064a3c4445682ff02a21a242138175118e11ec41a41c39af211643f181f3026e236c32c848f0ec60c9c192873d119e3c4445690c10386235c1c888cb0b8e0aec45043918b7e46520e1c323064e170c2e088a1140a232a09bc327064a1cf44678f11115a12246bc84590fc607cc6d388c3117e36b406f830b0cd63afc2fd8479106a194422b88c7017205d40e181cd0722235c32f8107033a019409b817310190e462e6842711950cae39e88cf1af211643f181f31b4e230c45f80df004e006419283270e720cac1c983910cb20e8a1c8c7e31b4e230c45f8d7908b2037c0f9873906560e542a2873d119e36b424787650d720e421d1c8db1d7e11e406688c707ba35da1c8c327064a3c4445684591fae20d423d8c03118e18d47d7851f0862235a195cda71186))) (q (q (ReplayFast.packedGroup 6 0x11264238172818b0314224489b93ee3abc5d4489980c2405a44bc46f1e9d225605b8fe4912705fc0d9454181521504135458b8ad6162a448c0f90055223e855811e911b031c064884691170f0c84884791db522266568f4510ce32ca443c17703d240a2287c1f31f090ed604f8047019e137429a83b50ac100060008009027d136e0f484da8a1b11bc68744918a1e1244286488580622f8227bc4f723f9006600c8b3a8a2300642884883803241fa43dc01924690dbe00c836e8c030064300437180320dc2439c01924a9061e00c818690e300648f74149803205220bfc01902fd21be00c920290d7006490a48678032407a42fc0191ed1212e00c8fa08aeb00642ba45f7803217da0afc01902bd211e00c8ec08acf00642b3402b803200aa260c01909810aa6387870b0dee1bf4154412d8d0e04b47b69222908716a422283d6907b083410788399c2a09046fc47a3897a12ac25c84b30f4520d601e882d8b46433a415c2f311011ffe25e84ab097212cc43082b90ffd1f3e0a08259113a1f3c175818d05ca20bc452882b113d1f3e44e82ed11511f3609385a317f51f0e3e187cd044a1f3a415c1e708ce089413a8c889017202c45840298ada00a22d8c0430b6120562fd91d885130a2440a410f89f6043a413cfd91849208e0f88fe8903f1724656481b803209ec0a08f98902f07a47c7410783e6041a0a3c20b028d205629d8ef0902709148d140d5848a0352408c3f523951fae3f588d88feb0bc4432408f803208341048873097a12ac25c84b3011e10ac3fa4553899e154a406c3f3063d202e0a088f9118a3ffc43843258cc60c92374c5cd195918ce37586e903820a943194807915605d441945bf82820c0c10686671f361c4c38581c10b7e1dca401c0b910d120062f585ef0be246ca153c70b1e561c4c18180dd03e21edc15381c08ff3196c14087b90fad1fd6160887a8fdf060c23d8fca8b7f16fc8d847eb88de22ea3f1d095091d119623288ea8fab079c810425d906202dc3ef4227a45a498c113414182820834107911104b91f2e01284b906ee239422e847108de242c420847d12211f1e0ac80708f6b103c3f6425d828209741dc820d041e3cda3c7c65b05011d66405842d11910c9e2b483268e73037c7fb46f988e63c5a23ac3d70809089e107822688c7141419342438486333466540e783e2039a12ec0fb0b02477a0a0c4ab004a12e4101820d041e1f1c42f888b0df222542b0854f0e72312c0d887590322226c7288dd11c2e38147138d9f08c611d401e8127112605040c686ad110a097433b804d21fa342239cc85f0df212e425585610e711d6617b8c4a8ea312e42558561041e48b428e46f991161be444387511e2e1164238846f08d21174416889b111a224c7f1818311223f2c21688008ea31be44438f17189648b44458025097211bc22e889b11260ed41bb847c8e8315ac8f64739841e1472336c4670cd90b6e2388f1685530b6c15446f9858e1be416288008df310d444b43e5a4c614720c6c18d07c91aee3308ff68c2f199c7fb46158c2e18a430a44f5927a10ac49b425189ea09447bd4681803218fc9018cac8cf707d42b583268c1b10c462145c789d2132c120850a8b83135c8c144a9807e12a225fc3ed1b3512ee3c9803d1dbd12de2e58500896300fc09484a999520cca201c0351ddd0f96107860305c50f760f381e50fc10f6e22b84510bf6121a195cd591c560e3472243278cca325a192c1f320650c8e337910286431c4418743178176042a180c0b704b23532113cccf18a906d617e8177044d04de7288ecf1c81033633d806c804f07b47f440218ae6302a00cc321064e00640108da30b8210043064021804e00641908327084e10ac0108403120100861668020804f00641908327004e100c47b4027804e20f400c8321064e11b40668e8107e23a82066c027107a11b400c832107ba0f7c744402780320c841938d651f12009c066890511ee116c8ae40cd884e0bdc7c480191aca23ec3c780cd0cb2117c00c83210646147c1db83610fd601941d881f3130223bc2a280df1a8602b408340cd9f12238c00c8d6511f61e3c22f82f10199009e7c480270fa9039e2b591f281c734a46d983db1b61008600c91b50041006607181b10031038e8ce8018804f109c2158900804312ec25484b709621ed447b8433102d006600c80270042189400c802706560082014c6650b19009e3e5801880430c841918327004e0084014838701c6359a013c323064e009c3ac83811afa10346ba40e3881a358a014c32106460c94193874080430e341bf8020804f0c8419183271d06103473d402186460c941938d6f081a35da00cc3e51b4a368c07180290042009c00c80e7102104ae2b584be81cf10d447440e38b8e0f940da8191064646543238325064e107c0ea83af039a18fc22b86bb060205146d18da508b20c5c190848307b21a040f18435121a23cc1b28c3101c61d6c3ab87430ec642bc24788990cce04da071c17704163c8421e862f0256434465a875101c6039c007468184160c5c1908325103e206c409865f03d205dc1b2852918621d8c3ab8689087a038c073812b0d0243420dacda31b4a06d42198431103d06d619191950c8e0c94193841f03aa0ebc0e6863f08ae1aec18081450b7e368c6d284590e721fe440a881f1036) (ReplayFast.packedGroup 6 0x834107801705da030c3ed87df04b205166fc8dc109da08fc072c2b9011a33d2061c60705e60bb406186a7004a064400b80cb012e0504106820f01ba0384180880301c904160a080dd0d4e08fc08640e59a7204146a340e1828203740128191002e032c04b820d10c6097484f87bf047e351a061c1410e26038406e80c307ca0c3c45540c3861e030a070c7130e0a05043ed87e101ca1f7a04bc141012e05143fb82f305da0bdc3f087df0fae1f6c0f3817501c21c1438980e59f9e406a070c6bd02820a8c07080e5037a051404b87f705e61f6c17b87d705da1f7c0ba82590fc2079c012801701961f042908203041e0adc18787dd0e1a0aa4370829705320ba469b81a10336354413c803d1f7a3a1a174c145012e1fdc3ed82f70fae02f43f242a3828a025c3fb82f30fb60bdc3eb82ed0fbe05d40a087e103ce148418183e505920adc3e987dd029607020a2c097028203742908025002e051417982ed05ee032c151839110520ba417b8661059621121c8c521012e051417982ed05ee009400b80cb05460e44176886302ea199c7e988688723148404b814505e60bb417b8025002e032c1518f9b0e2602dc0a086a721050a8e13f814101ba0c0c106820f0186201c41988ab016e09641f28d4f1a8a070415182b7113d09fe0f881e51065051604b814503e2079446c82f11091051604b8145116e063417582e5121e21240bb8881016e236418787130d7a11940d04145812e22040a080dd0a4209641c8817510920bc446c81450d461a94795871104fe18ac1404145828205148174391828203741f28141060607041c882b711510f960a082590dd61c1413f862f20350e460a582c91041030e4158864812f023c1d883e502820e442b68097018607cc28682f1106d030e0a0856d0ea221940618868812f025c0a043e58c0e083c3ed922d07c915c605b90968a431f6429087fb03d615c442e808f02820ec442d88570ada1432290c84f0282083c0b38521104a0bac42982591b22370470681272336135470c45218ae2217442787d9016e0b142904571909e1f640a08025041e005c17682f710a6032c18088248a430644303885505f208940c6885889db05043ec82210fb911f61c78e3088ef11bc78b443ba42218d48214411902a18dc44543a38ffa019c42743918ea221da177c1f3021508ae0f28477072106069319260811f33e4047417b8786107a061c54b235d025e2b680dd03023dac434408f8282025c06e808f018608ac0bd88291066199c174d01d106d05ee0f9814102f60a9c05b902f0d4a1da4388908b1f36236445585fd236505ee230817b1e2e219216cc6b9243908ae01280c3002e032c04b808f041e07cc115882910620634174883f1092070c4c0422b83e6050411582a7016e40bc352876921160b6417988b685b30634174890e854f218c0c68874845705ec172886282f707cc0a080b7074640ba04bc08f01861f5c3ef818d0fe211841728f170fc1023e01280c3002e032c3e5822b011e05ec0a08203012e096441487c50ae1025e0a087071962025c375422b818605043eb87e70fb607a40ba8259028632c41b186eb0dca1dac3a289650dfe3b1c80d86290bd617d424787f108b211b4208844f0fd20f0c3f6408f8282037401280c3002e032c115808f1076230443686671129023e0a082a7105221940ba86671f363c5c8038fd3011e1c4c3858461016a218435387451e56148438b42a78282096469e8cb1016e3cac854883284570504179817b1092228c440417b8282083c41d830110d9051605d88ea81870bc40a24097828215cc2f8865903e60374181876b0d4e1d14626848f1d623d348578ec708de00bc02780c302f6103c3bb86ed012d05ee785834709da43aa061c31d01260504101872d0e521a840078733018605e487b8703203505163e58141028a1f9c3f085730cce3e6c78b87130e1611643a290af1d8e0d8c0bd87f708d6117c3f487f10306063422887df07861ed4860417b82820bbc23e87df0fb63ffc3f8414584560b640a080dd0cce0514436901d11b905160a08667200e3e6c38986a70e2e00bc3858f2b0e8a3c5c0c88573215e3b1c6588f97070a024c0a2843b012f148404b4145809e0c740328f9b0e2a1c2c33381f30282037418182030eee103c785872d0e52003c39990f702f61a242df82a7028a05a481e880485b3050446088d905de22ac4328259028632c41b186e508fa1bfc80188cc84570b64115889f041a0824464875908560b0446a422b8cb206440a08f9b1e2e401c389870b08de117c35387451e561c5c46e8097805e02b40a0820d041e42bc7638cb11f2e025c87b87370d161a8411580c3195e165428e42d98282196416c8f9b1e2e401c389870b08de117c35387451e561c5c01788dd0a4342bc7638cb11f2e486c87b87370e621a643938495085a3c2a16cc1f30282230416c88ab031a21944668fe713021d8c3b48f2b0d4a32c413a8eb085b305042b988010cb207cc06e8303041a083c3f588d50a422154110921b1bf237ec16c86328fd705042b988010cb20c0c2e187770dda2dcc43245218cb207cc30385210fe61fac24747f3841a1da435291751e991f2e3f988410f960bc446847f38fe623c44508911114a23443e5c7cb1e2d22960a082e910ee22cc451c0b71b0d228684d80b710ed)) (q (ReplayFast.packedGroup 6 0x226c20382a9072213c2154cc01186e00c40b5812905521ab47ad87490f3e0efc5fb840d18660d4463c43f782d61d3a1f2c32f18be0414639848b03b2072c0b9889b07fe0f940b58c0687cb301c3a78c6286d7129c293418d865e041463981d90916072c24484930b3a168c2d08173181a3abc44d816b191a0f5c1ff81211f160632197c63b0c920aec165832f07ca17a4249859d04f2168c2d08515181a05ac1b58c8d091612241eb921318890cbe1fb85dd1d5630fc1ac832e87ef18ec32485e906b20f721f2c5dd0c7619242f4835907ba44e4617832f80660cba1eecc87183a321c1f88c0e874700cc48d432f99020cbc2d18c5e87230914927436b806608fc7b043458d322212197cc631eb23202190c08b11350c0613b838d13090ba6490842b12450aa661b8bd118010a9e01f832e85470d4c6144299807e0c7a14bc039219d09fe26a912684f3168c615425b899200fc19a422394be10ac5324213807a46fa0e9c4d31f52459a082c10503a504e68e68a44820b041411182f702721224109825a84bb258422f895c844704e4111848b0df5088e09c848903a6088c0e9845903b240f41ad840884b735a45cb422796a6117c5ac4225956a117c557422385ee065a0e9c1d3020a29a409c82250427192419141d3820a04e4324848908c22e1c2158323171d070e79c89e508662df20cbc19708d6116c5c84197970a117c5bf4145988e279a082c13908b2072c0e981c3036604140cb8a59028a10b44bd41458c86084c31d8459028a15ac31385450272041411191f3148a0b44112c42b14b5088e09c821303ea0bcc522419788b2074c0e581c303660514244813908c22e342b58c07032e084c321863b0c4e15148f982f316a5084e09c84890407084452e845f14ad070e22c81c3040604e4655842b085a084c22f8b97059a27b2109c489171e0b344f3421188c211cc5c842038c8618ec31341c38ac60bdc0d084590916122412f83d7080a04e424481b5836a11b452641b594ae116c52941a1896a129c2b04145827212242468b7908c2294209cc145027231aa0a2c37d036a06841aa8c9b0706328c26c8145091612242b084b503863de464f84391749070e8b981b586b2068609c8c6b06fa318c0d0834f18cd06860d0835b17990686603813918d605140188c79009e019418e81d90c76122c0e58649091205ac2f4817317721d542f08505110a3264348820b024e19e433b8369068904e66478138833713742b0414583361234244814506e631aa0cdc19b06fa0e0c326863b19460d642cd419b86fa16142ca819b18f206847b88c26834331e41a98bcd184e132c28492390f05066e1ad8c62828b051429a819b18d5067e00882ac83370e145f48145095a12d425c884b091612240cd83b717e60d3c1eb8c6718de10e4206846f176d066e1be8c62831b168c64141458c7604e40a2818d19720df4651418d87120e0c64e4145894a12e425a835910e504e6244848d19823ccc09c8cbf08b2101209cc13919460e3c5f7413987120e2c5fc4105970e29a2072c45d1e9d0386009801b014a02340b88f228187030c4dc80cb886a2cca061c431086626f204bc587157e10cc4cd408f9d664192012c02513ea10ac4f84025885a1d3200fc4d307ee0e2430586830f61005e0828145003e005c17282c51011007e0a2808f012e08341078df91b82383411f883d042633d41ae8e0f1c3216946c84017811e03940618017015a02ec0c04017811e005c0a0825b028a0414061818d033604e40124017812e050411e801f041a005c6fd8dc304421a3407087ce804b05140478105012e0504012820d002e34ac06582eb1b1a202411082b90f9d066e0a28105012e009400b819b05d6032c6b0419b8282083440482b9113a08847034139824e025c0a080250406083400b85a3053e1bcc37a8f5b0336032c0d881910272001410883fb1b99066e69c8d470426088c363418d8f921f440c682eb0f850516047809701ca030c11e801f002e059c033808d044d023e082814101ca0374061808f0732083c3e2888110c60a9c17582e5105209fc432822508ce05dc32d87f9036a02e405780b5033e1c4c38687090f163fc47db866d06d60fa42d08e0d028e316a082c09702820394061823d004a083c00b82d7020a064417c80cb0602051416283a2828b050404b8105002e064406182d705f208f400f820d028a088467982c501190516107814101ca041401280170322032c18080c305ae0be415a8860820b025c0a080e5047a007c106820f002e0514082819b04b237e467a8221011a0ae4162889e83371fd44144105812e039408281458282083c0338145044208fc7dc87fe828b0504106820f1bf237ec6df82590289041604b8141047a007c106820f002e04146fc8dfb1b7e33cc12c808d02ce05160a287fe820b025c0a0823d003e083c00b8221020a37046738259011a059c3ff4105812e03940f8830f020a1c4a0a2ce071b1a0a5c25d40e581ca030c3fb8141004a083c00b87db04b21f7c0c682eb05ca1fc43eb80cb0fc217bc23381c30fa9039604b823d003e083410780170289030e0618097047a050400f820d041e005c17682f7105220c412c8df91b82088411f80e5105d038615c808c8187064417982ed07ba030c0ba88070fbe038435283208187025c11e8141003e) (ReplayFast.packedGroup 6 0x3cf467e482b9aaa37141388e0e904301840ac834c901b30d45c14807899600cc4034809a0ca04c2283c50705f1201e1228f7284b3096454b4805886a2ec23d2c53705f101463d2805090072a745548ca5152520067d2859a8fff2f9c63d827718491ff67d791bc8ff7479471847f99086101a279c4f30bb511fe23f8408842713a410947f7a1ce1fd23e0c5590ab617dc3e045658c3614cc2b2460d8ab618323facc51214e2f9a3f9c21f016208ec670861e8fe313242628e308fdb00fc6c247eb9e2e2d3a1f5c4d107d51fa66a980951c4d1f9e78082ed18791b660ea86d905251f9636c81728fc310241b884848fbf12d465b45438a861302171c2e305f10f1e1e3841e8fbb263c2168aa08fb7467c24243cd89a6135c1e68df68fb3027c1d747d78722101a3eac09d22a2436a0ebc64b03ae108a373c6e707b9183643585e88abf112c2af4149818e0522301c53f0c1914de3019142851b428429b917f01c1034e14680d2804b00941a6460d85c209a20e4c1c903b6047a276c4ed13e5076630681d88fa70a7c11947d183f206ca3e7c61d0bf6451c5a447c385460dea384c61d0e1114be29781c70f851f2e08d811303b91f268b683ce8f8b490c2ed47c3a2fe12b41bd47c185d2077a147c30b051e3b5402d8750835b006c0d647bfa0f20ee23dac2e515311e8e01f880c8eef3ae41b040f780b203da3b0ca150e0e2a5a3acc3b70ac51d568be899c8ea30a8c11c474d8562077a1fcc3f901c506b600881ac8e6f411c2ea84c08287050c13e842d16c51cce1a58500828710cc0a1473186c20ec47c0472d89ba30f22e9c5d3123d1ca684781de8e4f0c2c2328f34825f04bc1e947098c46077a382cdb71b751c0e6968d3306fe34ba2ebc12f036210122e9c43512d10ba62eb85d309810a0e14182e88dff061c22a46fb8a7a077a37ac5db03bd1bce2d6828e8dd714dc26046e785be0772372c61b0c42077a370c0a101f9193e31e864f0b351b760538c388adf13f42b746c7816e2912361c09f06ee034c2568f31043e02c40ee815f06f512a611c817f02be07720d6c01d10e1069e0d681a703b90aa61548f130901001634a86b100090d161f9816b17ca12a4391800906891af616b8f008d1f05940ee468b8bc21242341c1f71d9919b627386488cab0ebc1dc4651808e033a326c047221119262648c588c8705c40b7828c8c7705c40b781dc8c670adc882461f854608ea309c28d019d17f60bf81dc8ba317dc31345bfa3c238f22d2cdcd1c2609cc728459d89aa434a2c3c2770a562f722bfc60108a9149e6cf88351c4d0cbe049832e8a4304bc01545078312061401544f789b243b2276cb17211512ee184815703b912e626e8018891b206c14a429f80be016c0ee4193848a16aa028c4d30076168c18d812707fa3ba43a784890e321c7c0f18f5903261bbc3bc90e1053e16ec0a585f10caa184c347878b24a20144361415ba04e056c1eb448b89ae3e9a244c3fd0ec23d5c83940a5814a0772233cdd31cae0914685421789a2085a012c0251131119601284f681c30094070445b804a2222225c025181110e6012844a884b009467443e5804a187a1eec0250dcd0f46012857e876b0094212428d804a0a321c8c0250ba10dee0128ea886a700948864329804a48c218fc02520bd0aa60128c64825f00940974057804a015a151c0251eed09e60128ee4840700947a241df804a19420eec02503bd07664e38abe831b00942e8911682fb027c1da8c388287109c4eb412b825610cc2168aba825726542138996820f29cc101410580763d62012c18d06be041c0128391065231e40a1817d07ba301c7d9871b0efa06340828c730916122408c812b01a22fcc1e8417d82860e4463c84c9020e00942068329031a18ec2458649186e046402080d10322301c643831f02ce17a4203889a8287301c1c882a918f23ecc38f8779028605f461f85e103b105f61c88fb30e461b547768c8107223ecc38d877d0e3e1de426485e116d61a14151860717ae32520a1cbfd0d0a2fb2095c3910652321c01f84c906a606340828c730912493424285850322141c217831e820f09e40c6835718f22f4c1548c3317d60e42012c025020e31ac245812b07ca09e43d1818d0c7612242468c8f06e6129425a8143011221cc1dc4143891a12241c8848b02560f9413c810506ea006c0098131198a323c1bd8c791d5e0094083818d0c9a0774278808d076e3b545dc86630ad614145da8b3702fa050c63e86dd17d10f960c6835f02ce31e4603839109920d4c1948c871f663e2c6298718873b08840744025820a122c2468025058e3c5c5ae4025891612340c681051742009432f808712c607cc24782c50ede2d7438a8f9a820f122c1ce8107025604c40c680650916021c4ad82c50c2e2d42154c39106520f72095c18d0c76192415441078722122c244838106fe0d940838bb502560b344ff412b89161224082863b0c9207bc2f483230a0604ac5d94107891612240c68065020a197c21a810713fe021c4b5439198c60d6c0c6432f9dda00e486f42a986be17a2012c48b091a009213cc35f0319076613c916a83971b343be8bd4831b2f3464083e5031a0cbc0ec848b039605cc757889b080e0aa401984d5072208f477e86d10ef216e42f0924e872306341f2832f091607640e581731d5e))))) (q (q (q (ReplayFast.packedGroup 6 0xacc1b581d301ee01647bd808d095a1384016826d05ae060408288c10f56126c24e8d851ba61f346e14181919225fc46584c91eb22dac2d1854d1c4d03de28e88d911da04143d587fc808b0d6c022407f99e20f1c8b14045822a03dc17882f3008a01fc159835f06ae137c0c087e0808b03dc1728045119a099c4768115056a43141af836b0bc2074a141c5410a3903de16a8045011e04c2022c0450f762152022c8cd022a014442a82b5062a0b9407b808d008a0d7c1b582830a3a25fc84785e104f2074e1598f4903a50dae86e8886852f12bc1b541d391e2074a001c8e706621eac3918d390d42000a082c2971a72374c0828dc4852f1eac6aa82971c650cb652f842d12f906261f684bf07ea394a08ac35f022904767008e4f0482373208ac35706b6238c02882bb0e42047408a85630cd232b4003832d0c9617342a384b92142409401181890d1d1c86471835706b6014446e8669195a0cb432584b90f7e0a3225cc5dd11d612e469c8dbf1b8a00ec27485c111e24182196c2bb00b215bc13c8f7b195a128c89f41d383a620e428587810e420cb46aa91e31b8923c647782b303a60cb438f877911e209046e990cb1b8523c66c68e070d0a37ea477c8db1c5d074e6e78e2f1cae38942d181d28fc320343f0813091db374c70c8d611c6609c43d548eb9aba373c852888691d3355401b8d9491cf1eac472c03b1a71238e42a88df80a245c246ec0510ac5236e6fe82411b89235e2448dc291ab2e0c55585051701221e71787ab1b9d0d4e1a989c0836f12d40db4801800e1b923fec5a31b850a0e57c8a830a0a2bea028c3b700a220041af88cd0ffa0a0a441cc6d20162fc43f44283876e01441af88a711060d5c16a906505060a8443890dd119202ec3f48bf11ac1220e0288801076e0d7c46688550ffb19cc3fe924690ab0d5c40482d48e53330c35641ad9c66391c1c08d6080a320042c88545076e0ec41ad835f06ae23342c290a1035a0234016872911aa177434380510566215480540518566215471d8e571c5e38946ce8c7500a2357242ac839099237f46e282131b2920e624c84e910a91ca61db88cd10023c0439482e505a91ca61db8591119a2004873859711060ac439444c98992331c1994801907219bc1af880110720edc1ab835f06b60ec44668c3911aa15142ee82b311ae402c63688d9007e221c69c8a010b55236641588c091af12e469c8dc51846370c6e38d8500a2374a46ac66f00b215bc2f448878702391c8788e1e9073221c41c83b707620d6c1af88cd05aa20ec17888d52266147492391c122c60bcc45948d5876e23341af835b076220e441d888705aa0d5c61c85910e660c141db801710963dd417888d70c7e22cc159848711a9235e18283b7002e212c339844b03be107415982e50c0a111481188d5990a2032443c83911070edc1ab906506be20ee678828309e204c405d8832907320ec1af88391ef60b5492382f30a9120e61ab9065107214746784839856220ec863859703be159426183b706ae41941508059011a00b41ad82b319e20a0c09880bb105623446a98bc51ac112e625c8e291c5e37f46aa84e70482478a25cc8390f550f561ea84b8874709141d144b188c2221a1f3c3e7096100661ea8018893f07b424f452f850a14ba244c03f091108462388210821f42ec441406180c2043a1ead18b002d021622183ff094a0de401184a707a901ee042807b0112005c015441b8ab615641db801709810a8e10f82a280430c0c01043e987d2106a1e8c30b07a1127e2b691f2801b131c006427583e6127a102c2750409234e13b8bdc8a6307dc8fc43538a620d4a468cd851b2209c469548399056246450082711071233e21a8b82919b004c7af486d90da2a3a465cdc51c6209dc6aa48c99b0a367c13b8d2a855b010c156808c918f33c47d591628a870edc00b8542918b03c45ab40e181420382461c407081211ec1eb48c19c6638746e288351b2922fe5ac8473148922ee22b845507fe121a1fcc6770e320cca1f1c3e307f23a12223c487090a111c203457f88ae0ffc2bf415193b227244da815113a5061e0c381dc8ec31d8455a48b798f60e345f3457596fa10ac5c143b582b2415432583b48a7f46642ba44f3896a14fc27981de916b0f0c22845438aea150a197c387065d22ce4228cbd081122c60f789d0915f19ac40048ad915a33541bf8cda915b0e341c08d2091573414700823f1b9922965a588a48ff31fe420448a9890e111420348a78cde2002452d25308d611b452e48a388de11c452748a188de11a45cf484b8ab619ac42585f7208d1cde39b81de8a2319bc288489f82b205ea43ac875134522766c282411b19226606380c9005522568b187bd08112226222848091031b6421148759e2e26cc23789a490e30b54432d06519e1218e4318865084e2c42431c863161521b62158a888a0f05fc2834869843e08d4151c0b105452196218886388562c1a047c08f041121868c0916490b326942168af490af11742388a1c830f061c91e48439e56210a42acd8d1bfa45ac7034849958a10b44ce48458812101c0d4844709091a3e02b868e908708847cb41b594c206d2420c83f142a11a450c483f88da46ea1dac3b52456130241ec5d50a010f1e0ae83c68e671754399483b8af6363a419ca011a7120c67838dc4905f) (q (ReplayFast.packedGroup 6 0x107255dcabb1a552b06510842b1435224675c8d1511212afe1ac8254957705ac668400582d6001255ac34f20c91f6e00b834f0fb60ee2556c7351ab92aa67278a059a0a373481d8e388cab0d3c32a42138566265c51f8213182228124cbc9970b8237942638de08a43005c07086e10a412a866e38bc91c51281614c8d8492d70b2c4b546c59b0a370c3628dd291db38bc5e48dce89f338bc6ce8e570e9e3892109ce2f1c6637141098d94822b0acc27c88ed14e604542f08a04953f38bc4c28dce8113022454bc08700052a4e18a8674893f29144bd8a59093e28f2539cd85182a3652534cf3f19f929966e98e07047e342a50cca95157a286449a8a9f0ada07948f94a619ffa0a4a52fcc850fd50016002806c8eef1ddc6f54a4d959a11cc5104a3f9b7e30446fe45e98bd21cda50ecdeb09e128166e790f51c5d28067e08c191a29056e257815a93ff00d401f8cdc80d701ac67649f79b8a38bc1228cfc917f37ac0ec46338c663aca035cde700d637ba451c8a3117d08b6116825493e7337c67e8cfb0912342a4f8c21f0161277624289d293b3461441f49d790363b524e9cdcd1c9e091468249c9814630e24e3c16b1a39224675982330b6a016c1d7472f84661cbc7ce47db81ea0eba3bac56d0ee9054678b87db086a054207ac0f5112126f656d84d5043a433413f473d8c72140230cd1a5191516a60f5873c8acf18642d48c2c815702ac2b349b58bc247fa4cbc5c109aa132c74645e98c8217a24b6c96d1fd1262e282858893030ecc528497d8a0a3c7a228c18308a125de7ce823292eb02e4084496d9f9a16224b5c2cd0005192e31f86470c961cda4b2c2b90005061e18583b91a2a14d41d5818692c72ca44ac8b3f17062e043718aaa92c32ffc55546c791f23c5c363457183e615c2258c5f50961029605080a4903b14ac7f646c78d8e254a3b0c81d003630e212cca9304b21d82499cf4d15a6043247bc8f7142a02dc499427199ce33d41388cd08fb302643ec492392461ec229fc3b7002e14fa4aec9191a7124c640d81dc925728ac05c894287970f2c82049239dd6154a490c80d086610c44f5491f96ae10d44e84417880e105c47a49179e2e24c241fca19153e20fc78b4913953a285455784611e2d244619e80150849243e4878eac8b6f41942db410f8af6043a1e2c3c5080d243e218842712d924365568ab2921744545464909921202f405d892a9213294c05b8958920b0df472249039af623941b0490182b241949158238908f027442348ff86aa195247dc5811a2a03ec8e148f99e2e2b8a47bc0bd0176249214ac58101f60a5247ac4070812105467b48f38b56339a478c98b132602ec69e48eba2321022474ce9d1e2d239e0d6813091cb077c23285da91c725dc3d6897491bf0b943dd90da91bb38cc6ca8c5b1c3923666848ce704ee3342460c00100d1225601a8068907720ec4f44839a0ca20e22ded14b16a916de8a98422892716f424985b68bf32ef42fc8ed6910f253421a89169107117c7f3850f0ec606ec3ab8fb690e314345414855885a46442a58b12907715344f648399d72454c038482d9dc63ae420e841f09fa454a0f1d13d21f100860f180208ffb132c12084e9178d025604a8e5a8fc3173400386690d02077a3edcb5f164e2dbc8298b428f9b3c5c57342138bc2084a3dfc56d0ad628fa3b6c75708791cce5608477153d1c86028821c8e0b275c21589dc887b05dc21e4703835e06a40ee42ad835606940ee41198262153c5dc40038006046415645f789fa1b941b345e98e6617da1f1c5770a010ab6156800281c7457407183fb07c5173e2e785e88df710b45964645830611ec3e845478e061c141c3838d1b5d0dce2a383728b8f41bc25a915e86f3151c1bc447d8b8e355423e8e2c8b8f171c1c4838b1abd171e728838d1ab50cae34381ad835a0caa29ec56923e514e629c853d040649722a3c5390df5149e293918481ef470407b45278886393227cc49d11d108662e384cb043113261208e06897320b46fd43d38fb6101a196d25d1381074e3fb8cf0822b3d2408a4181995a158a001c35b0005014602081d28007060400181ad0656014416382f105ca0bcc7b7851d112906b619690491abd060646f805081ef1db40ef4051835a000c028835f0bba03dc0c0432d86fe12e20c0c2b3118206041c68c111a7103de07b90dc80a3014400181ad06be158c65685cd0ac60acc77b82f70812050c16d832c850f0f4c72641ad850e0b54150800309920d7c1ab83b310e2147434381ac89930a1c02884c90ac513860478cf089930b5418488010c4a176425fc409113506b644181ac850f12fc1ab828689730e1c6aa428780a20ee416a906506be233418484c9211e20ec02c8c21050e12e41768674850f15bc14381de8993147443844bf80060b5446680510ac6189464284091872474444d44b99f823dbc68a449d808223921b5c4e71b8d0cd61758f6e83a700e401e8d2c830337442938e58822b230460a83351ba619146e141058c82001c17140f7856623244bf88cb22d6126407b408d80e22162001c35b000501d627c8dd0808b23241fa897e80070d7c046807501fe3d2402282c70576177408a836b0566074c2b78f7b195a138407b88c115c62bf437c800281ef2324465803f030102367a480450576177408a88cd06be) (ReplayFast.packedGroup 6 0x144c28c83d3090a1f3c2a1410f9a3634641c38cd281cf44cc9238673056a15ec434405d80ba061c1298997021e0934032823d0a8a0b0c16582b305d2064c18a85e105322c2c5b38969175a199482b80e701ba2e7483c8b328533043c8f5856283a743646e7410f8b0a074c02e8187049a094c0458065047a0d5c2c883b11a22043c15482b3107a16142058017062a0ba48a282990bc22d0c630896913f61ce4425865910090aa60e9805d030e022c126825300ca08f415442998b8216ac6e382991b7d0aa61ec83150816265c15482e90bc212443bf8779092619648b98f17123e3b144ab43159b9e16ac71742e99c6616ac6e942a9954223b451f82999e5e2f520e9c05d0596074c02e8321030d074e8f5805d0596158c2a485910b2e3dd40c3805d01160adc2ed889b0812101c88c829903a6077a14cc567088a0bac242428da09e2f02113cbc3034246842ed86e4830f061c02e82c90596089c17b828d056e0b0c06886250c3618842a282b322c6482c44d87f70ad2411c4068b271e323212149c95d1aa90a368f58227830e158a0cbc22708de2d420c3c05d059601742918017030e15642ad859104aa0d84335881906c21cc48838736830f017429183b10b22165c1b08549047a0adc146818704aa2d7488381db03be105460b844f01c6053c4b28196830f0a3402e82c90a460ec42c8859706c2043c11e853304aa2d74319818722c646142e98279029e24848a284711686037c149904d1e7e27f20c3c63f059208f424382a91112064421081d51f8632dc159818710fe174c40680bb1aa90a3602e85230b22165c1b0825516ba441c14681df082a101a149c5c10b560d146c2428d881201742918b5d06c2101c4108416832f065c0a7c14f1c5909e64798cfc84473fd41eb41dba44a14d487d83768327061c6e28d95183e38720c3c5ab11ae374a0a7c5ab1b9904ae21a8afa821f0b0c02ec05d06be043c02e85e50bce04ac087801700ba21bc28f84d91e3246840d0886703b6080a095c51f09b217742af8c6118fe2f2c1f884d31d861c7c3bc90cb18b901862c884b70835017608782cd021e017465685cd0576000c0308777025501868f5805d8ac6043c337801700ba1564306405d821e0b1c15d800307621644688866f0a920d8489b913121920c8c3b0834d029e018400d805d033e42846f59031190a1c0c472414f8e4e0a4a08ac2b3132e0b8c08a81910531043e087832d0446064c041807902de05c4087814f0c4a102415c8315230a15145e1818706fa44dc17b896314320474419838b11dd088e0c9814f0c4a0bdc18a82b308120ae41464193862a0b54087814f0a8a189420489f4829f158c087c14f021e156c2ac85950b22165c18a801703260ba40b8807901060d5c1be83b51126102415c856504f24614111883e85d3053c0c984090b2a043c18a82b905ee4614146c777107d064e312810e829f043c2ad85590b2a164418a801700060b541b083090f820ba41a583e5097d043e0a782b9021e10240a785490b2a0ec418a8017032605c40b7807901060df4283889305f20c1c0ee89c90b1e041c8c28a5e83271024012877703ee2762087c14f057216541d8814f132e11640b38f750a9216442cb8315226e064c03c808306fa043c243819105d616b415982990f99043e0b88167080e043c146882b11ca1fd40c88212821f1bcc3b8810e9057101c1ec89970a4223940c882130533234414c882a91cb1e94242437d82e202b41038b1683270d8401286af03ee2394243414f8b2a000c0a7840916760c541d885910b2a000c0a78409124215247ce8237244a32140688191230a421404b89f713e60df40c9414f862a0ec42cb85910b2a000c16a820906120d8415782b10e62053c0ef8cf710430bac2b34315858a0c521d6c36102e611941d68820844720cc111890f016e218a18ac2f30ac60bc417982b500060c5418285910b2a3dd41b0877711ca025a5b5cdeb22a9239620b840911ca101a379c2b905ee0bac2a482390de5064e6e481931c85235e2d588d71b092d8e1588dea96bf01e4224495b8856256a39ec6370e792d76291873104a92d46113845d16e1288e2378471144508261048a1c87a70f4c2434291852237aa5a5ce531c9e1784554496f880a226a12ec96f04b914060ef85010c012396242844511c925be237845d12dd1cce3998aaa815702ac20f4a4988ba2922004c697001201b2569c4cb17be142a4b2c45d08de2eaa3e0c3090f81192e3259186865f09dc19745d58baa2b4a2b3c5330acd0f2e23d83ca8fff1fdc3ff452f839e14ba288c4b30a2123f615b89648dd7083c37548a9802e0edc47e4877802e0edc43b485b802e0edc42d47cf8bf622a2361c20d0d8512a610684a88aff0794800453b8c0215fa279c53b09e51f0633587c08deb186c3e7428da1ce0a320dbc1b7227e19d437a49f5913647448a4920b0ad62d0c219843113e92d2621a8972968727bc21a8b9c815707340ea80aa804b1abc01248ff8176090a433c01710ce23fa4a4c0b912911f6e29a87da967737ac04b4b3788f20f5a012cf6306c242b40124187802e0d5c0c34b2786c20ee41d6834911c92c5e0b780830c252c4e42f8ed4941311745044b07810601e4015464b8c6e192a538c47108ba29c2573cd711afe34fc81d8cd6957f0d6c55f4ad38696))) (q (q (ReplayFast.packedGroup 6 0xdea095cd8519ce374c8028dc680ff00346e5406b9a12035471e402d84aa08f415b82cb00d61ebc117823103c203bc874911d076601fc1a7834d030e23d42038409000e00b4384407f876633241068361054e061c8b0833900fe43744bf88c90bc204ac5fb86850932370c1d18cfa82571e843cd86d50efa3bf41b5850a80ff0094463807f0255061e01283b722c624848a2914921ba25fc464858b0bc20fd45ce412b898209940154103820e038a035c2550c660b2c15b8cc9220208f41db80ff02060bac176867500d6147414186030c3e0a8c00d826b23e212d40ef85db0b8a12140838dcd030e09dc6ad406b876e19d488080ff076604ac30185410752187c15181df0096006c13584b50bb6102c2e28485020e089c03588131a0904ae88080250a6e23940ee810723ee489c0954103885214743199101004a0edc08181f90fa20bdc1bd834b095a12bc3e186050c8a458a081c3b30852147488e8025076e0be48bc836d035a11f437a810310fe149c241436d8a3a458c1b68cf082070d2c23c81030c3d0db6211841f07fe3e32195c025076e15f2088c48507fe14ec45d873d0c7e04420fdc10f02d6151a0aac4cd098a395a071cd051c9e394c6cd80b31c71021e1d9918c805b105427d85a70bb5009604382c901c60cac01280c7019207ec1db8449059a496a012c0870766038c01681fb02e647ec064888d096612ac19e8024829f274c8ae814e81c7021c35780e306b2038c1ad82b9059a3ff407182c903f605cc7b1836d03f605cc0aa90ad005a08cc45f436d84f605040ab81fb20120f44023884681c7021c1db82c906da0b3492e829705720ecc01681fb23f6044c8558f25243e42b47b1812f07b6120c0da80e31156053a1b6c2c9005a07ec15c8777059a42b40ec4367a0aa218a03ec04d00f9043e456810e8697188c549434581260db2196c3cd1d1d0636251833c830f34946f88e9301aa3a8a088c4570c821402016c08703f600b48fd80c9018e112481e8153030e42b425e88c281370ea40ef402d857200b203ec895006a2f3a016c32b005a04440ea9012805b0cac056818703f600b40b7807d040e034a016c32b005a027404d8023015a061c0fd90ad040e0b1420487f9031a101a107c4611e8500b619580ad030e0f640fd8167076e03fc85682c9040e05cc7b1815302aa0b341628409080e1fe40c6820f089200b419682f905ae2a4c3a88f4911ba01ec19983d30e46240c34c8355209e2252196c2ed0fbe101c59b840884b30964541432b810e47ea0c6c2e3020a188c23c818c8647153c5744321898e3d1a183cd071caa3cec6e742a787d637442628dce8523215c48942279afe37bc751832f1d3506de18291011e1e1f4a0c3c2c505920b340fd808702e605547fe8f6309761abc19c8359030e06dc148421395da28e4100c2db15f5077617187a5228d061e19b81fb1ffa3d8c25d90ad0d5e059c1db80ff03ba0d3c0c3886d240a479c2df806f01aa1b1434a4187844e061a0eec339036f07ec0b9820f0892027488e4187a3520d9c0db415b94e2241a09cc13908e2292208ace311cb2389c2448d9e820338c404ac5ab1ba101ee67d8cdf0e9e342a028c07b0812101c028835f0b2616647fe86af012a07dc23d92430319025603d840908b20b140b383b107b2017406880950d8e039c78b892a812b34e46aa808f9a56122c6a94051811e18f431a807b0812014423d81f708fe064415c82c50592059c1d883d900ba13e43f881930eee211488c816f00f2020c0ee8101035a0454370852f1036236c1098121054e2322047c07b0812014423d847f080e01740fb82c50592059c1d880170c9e44cc83d859b1f5e0dcc1d68b1700f2020c0d6817f0a420452028c07b0812116420382b9058a0b2402e80d100a218e431e866b0f7a12141e1808f12ee06b490b86c71065023e04a817102de020c04740958e622982028c05d002e01441e2916110e5023e22387711261014602e80d100f6102422c82b9058a0b241d8859b1f5e16d40288d7b003647040d692170d8e090a028c07b05720b2402e8faf0b3616d483d91330c9e03442048459080e0b14166816707620f640b8807901061484047881506e606b428e80511225023e20482c5088e0b8a03dc3b100ba025403d85230a3e0d5416a906505aa0c242cc859308121f5c047847b1186008c5f9837511cd023e203840905aa0c242cc859301a208040478815031a0404473408f81a20c8203dc3b1002e01ec204840708f60c1c18482b711fa061c31b815b02c64464381808f009248a20adc3610e62056c8c7430780f6064404a83d9132e061c33782d5047a064a0c3c05d114e017426f807b08124464175818680f7017403d88af00ba01ec176866b01a245840c3c59b1f5e061c80a851c80f70254100805d108a0be420488e500f60aec47e832b06c101ee2038409090a0f0c3b8830720f60c8c16a807b16b90cae0688409082e0c863de88e6830f166c29f8cf0812b017400b8305058e0b0c33982b505e60bc400180950b2614642898409080e1f5c3de84850982061c1e184f2855311341ba40e78656147204ac2c30ce60bc41728faf248e039c0688deb202a14748aa4051932e014478b88c480a3151c6868c1100a21c845d386d31eb604fc093809480f701ec050868e85332d743988a1c830f) (ReplayFast.packedGroup 6 0x25cc1698a1105a228ac78a82c1144d08460f980df086a25cc32f85690c8e10ac2188a3314623d9482a83c3067e28d4825820988ba28b20eec1ef03ba10b451941dd94620edc51b81db945a198c2b486470a1a28ec656888b0a0628d42c68fc701c907461628b48836f11bc32c892703e6123c3b2878b0e020b9451441af8cb211bc1db8025146e25cc2a581ef1e82123a039c02500e6000a0d4c52d04c5067e4d389a1073a267a0bfc03b1df640e20bec1f51161040e28d921081fb0edc07e8103127903f61db86df076e10c449a80fd126e056483d9091127241541628357207a2494230891682070edc07e8d11126d03f645383b7081613d207cc03303a103ce07980b3816602c410f805d06b62afc3578194816702cc079c35900b9038e2c8884a816700141ad805c80ab015407e4005802e0014068819f17e601741a78d351f4613740be80470ca205fc04c83af0772165c88c82f70aca0ab42028f7503be115420c83d681570994683409b9c4a33ec1228dc280c336741228cde800b001415c82c91ffa018407c859700ba137404d85651f860a8c39680f31875026e11a8ce110d1018600282c9058a0b3415c801700c2165c2c8805d069e13746648deb0aca077c04d85590c4a0bdc17685e90b5a21b448688d1158202cc071409b8aca30f47b185491eea1f1417140619ffa017469a819b0a6a1952002c0f90b2e164402e84dd0aca077c002806105621d44434801b0fce0a3a030c05d01f216442cb84dd0aca077c002834f199237ac04d9237058e172403087dd206211dc424409b81360bc48aa88f7036d026e16a8ab509e1001607c85910b2e017426e856503be332411e82b705960b0c12a82a307620d3c0ed809b0156064417b8f750e5a176c4688103206e3fd40c4841f12220ce41e389d70fe6012c002827082070a8c22c81af03521f0c1ea81d5083e0ffc84240ab9992005c055872d0f4a239408140ab8c4a106c425839112dd026e15b82550b22165c26e856505460ec40ed834f05860b2c11e801722f2077417b8f750e5a21d42ed916307b20ce405583ff1992038c04d83851575026e7238e430bc2026a0eed179110e137400b81dd0172458c19c88c719e2106c3758371042223947298ae70bc235fa07cc56305e601741dc8d35033614d432a80f9039e0d3c68a85630a662f0c0d084dd002e3bdc17b862106de33241138abf03c737ac14880e2836f358469c8d5d136a351a0a8c2b1046902ce05e8fdf1ac233440598d56829f34e466882451ab904662de855102a1044688e811f01de0f72076c1e31215034e20489d88137387c6e488351b310086010802d03f20bc417b82eb004a0b5404d90e9223a03bc1ee851d09c1026e0648113018e0ab4157815f1bd60504429885d10b61eb4427406b804a4552010c02d004a008417982d5041200b4012802105e60b54150800700d60ac438491851efa1024711883f101a0e244fb402180d600b41db809b03fe0ad43dd82e500de08cc6f583b300420acc0f18100804300941db80211311026e1db8a93005a009416a82f9051a0b841d982090562026a037c0ed111d01ae035802d004a0bcc16a82a1076e2ad47be811919e101ae016806b00de07fc3dd88df05ca44741ee406f876e2a4c01280ff05aa0be416f82e100de150413c88bb020e12146e68e511c820cbc6ad406f804a01bc3438ab5117613c408389dc80df41e42c0874c80d700b4012828d03fe0ad43dd82e507660d3c03581b70a3a2daa035c0ff004a0edc0238c4b2156097c8948fd501a608cc0b28deb04b2053c04b806b22c243e48598111227a01ba146c0250f4a239408389d30b4a455213cc0470fa909ae02385b280432a3c53f8a7d1522284453d8a8d150a19742e185f102ea052c010410f821e0914686426582d6367211dd1311e3908c61e1810683c3197c0f0422f9ac20e34719422783be0ac430f421388562c620f0c663163100b6016824f06b208f407f835505663d2413c904f051a20c2062d1630dd203120eecb491471061e92f914c82a3153c5ba406b80d637420a7cd071c76013c183412b87fe0cf2016c2b7005a053c1db825503ba006c850815122022f0c1bd91050ac63bdc2a2823d05960bb41d98c391fa20ecc0ff81e122021f44664821301c604ac468818708e21efc8f98a48830f00941db849f120e3f7c0cc873482a3053c01683b70ac6061c12a414f805a0edc2b1862102a2440407790e9163e066c77b82ed000e3f847b7826d1fa2008c20481b5084a053a0a8c02d076e05442b141dda36e17dc11d41878c420adc17b90ab0fe50546176800709423f82095c025076e26ac537815080df10141e1843500dd04168598b970a9a2e4a06ac025076e382c01283b7107501be01283b7134a25cc4d689b3135e3fbc4d3402d858608f407f802d069e0acc18a827905d2178433e806f02d63cfc2d58d84805b0a9c16582b7005a095411e80ff020a0354159822681ab046c089820d004a03fc02391290faa061c3e5829f06f60cf427e81dd1132059420e83ff0426479c90285bf01aa04aa109c02522f2084c5a5847116910416165802d04aa0834117810506c1089e18a82790f5216ac06a8e28820b046c0898025008e44a43e5810502ba077444d4105a252226401585b3013a04120eec5d704bd061e25184df2282)) (q (ReplayFast.packedGroup 6 0xdd41bb8e250d7a316a1bbc3751b9e20cc11e8deb00060d0c1ae83f502ce0ddc72a4375868620cc01b823d1bd6000c1ae83f502ce1784263837d00ea0dd46e190cb024e43921bec23d1bd6000c1bdc02501e50dde6728e2486eb090413b84b886bb374c2648e56868722746ce43098162184a182c35b1bd5002e1c58199001508264848209035d086e18187748433134475242078af6446a058cc7f184a301426a8309060a0fd40588c77040e167436986d11eb61de462e81272196435475e85dd02ce2f2c12982d4840f081c1ae882681633094602803d0162090410d86d10ef21a1462e420798fe081c3ff8be7184a0d0c05885e10431081e0568206868731dc1a1820718c202b445b859506e90d0e10380ad180a318461287ff068630521bacc6107160e046388c690c4a13da0cdc19b076230e21b9d0ef02750dc61db8025133103f607e893a86df0e1c779436d80a20ee21b4c12907810d0e1f98c60863b09a406742fb855e1f4a074cb0501d22b62147c4af057208e2105c34f1c7504fe266828f18ad021604283ff067a004c00a85c68003151400090dd1c860dfc1c380011ad604fc2688d3106b60d3c66c8d7302d6013c0a780f88003390c1bf80011c5d002601e859d21aa00243694069881a0bea000ce5706b636741fa813f007a1514105834f063a0d0c3c986d30da23d6c34b87790002124c2ee836901fe01a40b588c080d32f6c01040018c0e000469183ff0362121a000c3f50f261b4c7ad816b00021a5c01e806901fe44621b4d11904150d0e6ce834f063a0fd4105854f22320edc01280ab1c960ffc4fc431d827e0bec2068e3a85f70fd426881290b420a3c1df87930e9215443cc836c8417390c1c18e4e827f390c1c18def1c860dfc717813f06b6341a09fce431b1604fc1a78de8827f04fc6fa84c30416168c6ee420b80ca33bc6fa83f5009e00c4295831d05f6177c6ee820b024e3b2c75e86ad1eb619e436486770f3e13bc27583690b760d0c304908085f70fd46ee85b9024e0bea09fc3871a82011c19e812b069e0f646f68de9025200c40b5840d0e5204fa1b6c3df240d0a3e36887790da600f42d083e1051d035606a8025076e42c21b5c46912c90aa605382a8869b08e4257820d09462c4c119414983f205221a5c989004a24ba198c1bb1fa50ca647b81af22ae24ba18ac23d00050a1e0fb889282ff0f64143400b806e0cc439186b502fe002c09d430b8086453a02dc21f0162416402d805f034d0c1e0d7847115ed071e0e781c703650ba61c48904828b05142378a0885c7094c00142e19b9a356c13b8e50853717cc14d906685bf07dc0128017010601e40b7870311250b46023914e84bf07c418787130d4e042c06f825f08ee117c5bc425f96f611745d142259e2e25520f1c45d0449024e1c38ef301261e220e4d101032b076c04480d3039200941688195076e02240d08bc30c42076c31285610a6a112c1d98fd105e60bdc664840503c617342ec828c83c70f5c00e856f069a078a0edc2d10112097c8648309004a076c146425fa3d60bdc12f8625076e068419c912903363f444008475080a10643e542d18c4a0d6420442b182d60fa2150c025056215bc0a882d521563c3a0cdc5350335086601c824104310a462b5920882a318fc31b82a302a10a3e2d08a06851b0bcc16a427997b2435c21784948397132c12281cb1df109c60b587a284d3190c46642638be2324a12cc3a706c108fe026823f01f1089e00b8015003a2fcc4494193a30a064a0e4c1c90059088601c803319a108463398fae8413252457940d381e6075c069856283b700b44f8825481a70bcc04481db03ae137426c8ef706c2034c104802d220e0952104c40905e6009416a8309230a20045b1883e81a70aec165877701a5077617b856283b70bdc2b181d7876e03ca028c3b700a107466e1868d1bf506de134851c835f08440d781b7147106be0d78973004a249c0e88a2b03e2076c51b8fe90e261dac33281d708561ce45198a2f02b20d240bd8a2d192228d20edc1d11456075c0d78973004a249c3338739076228ba0e8c1af12e607448ad41d7835e25cc0eb8a33085607720ebc1af12e6088482a863f042205640bd81d7041228dc7c3806502e607f451581db10523c5c22c8a0f10963bfa110c1af12e605640328025124e0cfc1a48a2f02e607f45158f9b1e2e1c4c35387451d62089c1d04209842206dc51c8209035e25cc03290ac841319740d7897302b2009449381fd14563c5c41187130e221a9c1108a2f069205ec1048a3484431e440d78973004a249c7588bbd071e28b2108ca31035e25cc21881dd859a28e20dbc259035f084451b81dd147619640f781af14560c4c389876b112e28b20d7c211146e077451d81af036e28b20d7c1dd147606bc516421183b610d451c866f076e147c059c0b30b3507760ee8a1103b620a421a842d147228cc33486810b9a0ca40ef8a27061602c41108a2483bb10d42168a391466149437441db84c6076c0ee8a2f004a08444934265a3e61c4c35387452256042a131c26314710776323906d03b9076e0ed897284c7076c12cc2cd12e5089e1c28a2c83b710d41138a37147210cc51881ef085a076c5194227886a46b451c41dd946615e42c0842b1472089c493802512e610cc0ee4227947228dc51280dd085a) (ReplayFast.packedGroup 6 0xebc14a817b183107f60ac81731ec607f45228f17073a0fb4529439d948a0e7432391ad04ea41521cecf9502b220dc22c9035073a041a13aca5b0cc2009449481f106261c4c3a2876b067e0d2452880df07d60e941d0827500ca10c42b4836308b2294c7b183fd116a041a1fecf95106e0e761ce866b00a20cdc2e8428194b2056401289290f8e0cfc14087a714a10a063328ed70e8e1c5414043eb83e2037c39c8f4d0d7618ac3518a5b0e7e41443e343db9c623b3c715423f9ba6342c11f8e0687ab15d4218842717110026263824500110a662f0803d0b3a246c36884990ef22fda142c7630ed21bf435282dd037604320b1c34d0085045628f809783ae229a02ec3b701a20d3c1db8097047a064402e911907b5025e1f5835706aa0d3c1d883b707fa0a64178805d05ee064416a816305d6101c319809713ee44641ea88eb050a458c49085a50712045204bc36d012d101e6f58051012d0ff61f5835706aa0d3c1db82b90592490c75c8deb11d607621f5c1d706aa229a1f4c41b0c4d0066069801881f305ac07c43e782d63d72139ce5904e638621a1c03319c506061a189c1030108de151823687cb26146e843e184f6050442f43dd8e0a10b421a8b6c836706cc3f68dc48367010401e8d9480ef40dc0fb81730366073c03b43db865a064a12cc2590359094612887e48667178419943d789ce37fa1a5c43306950f5615682f887a707f485643cf817606ba1e6c2771df10df62c891a08667134c8398f590e361264764432783b63e8a18bc35f008507b650183ce8197004400d8b5e810300f476f821c80ef009400b808100ee033a061c0cb164a0b1c06140cb819626e437d80cb137203144a781eb018605042e6831716560ec459881ed166a19a43408cad03be140c19343178cce03144a780cb1372030c06f920d05962a52186c6690d02077a0f6c4771651032e56a80cb1662030c062894f028207b459a8b290a9e0c3465685030a3621bc155820308b2469a186c1ed166a030c31f86470406030c31f866905820b4c54a8869008507b60658b31018a253c0f98ad51fba29041758b210be23fec59440cb818a253c1d88b291656037c1628b250cce2b54062901d129d030e0618b2501960b144dc40c3818603144a781f116663e6c38986a716523c5c238845d085629045978b2d03060df406b831715a9050e0688209114a2712005c5030015031613e8143018a0c34012899503da0edc55e8aab0b160ecc55b430d861a050c06283cd06660ecc78b829111422dda199c3b707a90c3619980250286050406283cd03ea0c342a783d3076607d48f9856b173210b44f743d38cd21734340853d03bd0c3619986690282050c13e83b7061a00943f584590386173434083d2866700940a180c5079a3e6c1eb87110f220ccc4c543d79f361c443c88b830a9e1d041d98b9c87ab153c8a643cd876e050c012827d02823c5c8a4855708b217341e68baf0d0219a41e9c62706a632b21e6c3b7078b11dc5c040c582860edc5848665004a26a418887130ed607b406283c51619031601283b707662c2457f867b0a0603121e2c89715e50efe0a490e88667153c490427d811200b20a1c141077e0ccc163802502860ecc1d4827d16b50f062a68fc884fb0edc5b2856b16d2009413e81ef0a1a2d3a1dfc025086a09f2199cb670f762cca0aec5cd0b023d441a48d1502ba0ccc922436786ce458a1dac8111b7a36820f3c1af03ce07944a1426f8d8200cc13742fb8c660952058c0b105f50eb6058863a85bf02c416f40a581620292071c0b101c500160588004805b02c4016411181620442010c0b100410d4e0588352834f02c40d3437981620de21d4c0b10fc105260588148874f02c429c412f816204ba156c0b1055903de05880f6873b02c4425439181621b921c5c0b110010e1605886e6870702c4384438181621f2a1bfc0b10fa50df60588682853f02c414f4377816212a21bac0b108c9038605880e086d302c422d43438162112a199c0b108710c7e0588ca6863b02c418f40578162015a0efc0b103bd083e0bb820e861742441e18d48860b11cc0f4908b1e4e3f5a132c1f10ad6037c1328822840702c4101426993a2019c54e4241816209a4849413d8df22bf208ec3390091033e05881f70bf9016e02d80011caa017402d80011caa01d6058807480b7373c02d8e2f019e39541ad8d9d023a274c1c782d11ab904761a78e3b010a392c0348e56819f02c402d8e2f00eb0d6c002405b847a016c72a80750616357472b838b1c9e367400181671b9e01041fe80cf0152074c87a40cf8a6a4994837843706d2392a03ac0b100b6001472a405b8b82010c11e838d07123574727805b013e04f46ce84431c9601d44e38d0680eb027c001909302ce06441f34043816208f46f58003004a002c1be8e5500860d6c477838d071220cc08e82690b61010e067800b06fa373c8f38343060a23bc1f98c148017033c1a1823d1bd6000c012816700ca010c419831d060a23bc4cb80f3006e0ccc38e87870e461a8438c8ed10482024428e807500160e341308555017e0d7606e850e863b0d0c6f583f306b623ba021c0b11bd6010c11e8003004a0c72120cdf904823702067c0b11bd60d74021823d0006009407080ce86bb02c411e8deb00060d0c1ae83f5004a03840b38833006e)))) (q (q (q (ReplayFast.packedGroup 6 0x644041924302e6004416280130a620bdc0238f0d230a102439989f30093299441781d107ee3ca2009c083248607dc0b98011059a3ff400980cb057206c4175811d00920cec1bd837f016208e414781c9095a063a1bfcffd20d6147443140cb804a005c065434386fe010a19ec309050d060e0c1833c866b010c0ec42f590c21f32158c36502ee0ac482e84410c561d6c3a1839e856318a431791970a5109ce1398dd2848319744be41cd952e0902058c1cd01610106020834283273d240c940878112021a018c03105610b760f9888285b3009401682d4856f11cc083417d879e253405e892c828b041457d4117951e045c0a28a4d159a28840be8ac9076e24f4107c571211606ec16c876482fb05145668117144242745594145822e288455984711e2e0bcc5524117828a2a9417b8117159905165598a8f05ce0bd454d8acd0be219642a8846f21721ecc3b58145127a00944cd81ef00e905160f98ffa822f11dc55940e388de472203ac65923b5001603a83e113a223a400283e101c5001608b825707c2274417e800513d201d44f6865708b2051423589e302fa0e642b586871fea11442c785eb0786272c4f28f9b0e261c2c3a286fd0ee60b7420781bb074905f603a89ed000a27a4107800513c20ecc48e807513da051422c811707c227444f486571f3646bc38687110c5e1e2c3c8860f0b12178428189eb22620cd47fa411787c205f44e8800513d20adc7cd87110f221d044f091f30ada045a1f0c9a500ea27b400289e907c224747ee82f1020d0f863dd807513da00144f489a5136e1eb417289ca879707a4239854d078218bc64942b780ea27b400289e9041f15344d241179f8226da03ac075134a00144f482f313a2045c48e82f7020e02dc3c2820f08b204c449089e705230f0c202411780ea27ac00289e905e6274433282f7020e3fac389876b0862278c09883b3022e14a42a2841113cd01d617b810700ea278c236800513d2203c4d28785123a07c61d481c280eb07c403a91ea83e3203c3408f1d08b20bcc071cf1713a10016002851f12420d64028400583e2264407183b7123a07cc1d889e1058e0ad44f581311242270c32f82f30522123c3b187691e561a9490d8f4d136e0194002821083e30b0c071c9d11f361c4c3b58667076e24740f883cb02622484071848f0523203c22c81450786175415b83370801038e1e5813113a2203c78b8459052215dc0718cb285230a4433581d783ae166a1e5c9d10522203c33783cb195a207c34085cb07d2116478b43cb93a23e6c3898d11038646b44f2866f0e8a1c3c37b829107c2116474e81451d6a44c42e7875d00a20f2c7fa89c306720cdc1b18f83168a0ec410f89e1091a42bc4db43e18e261dac4e88667076e24740f8848e8523147c4e8880f0a26146478b8131124211642ca82b70cd60a4215bc145080e3a72148c5190a2617420eec7d9077107261f0920e80eb07241db835900e905964ad895e822f27a44f0829113a101ce1db81dc8077374c72c8e331ac2119c180401580762b6c675802f1a75004600a801105920adc0b240578036004408b8073225e015a1bbc52306ed101e300904287fb198432e8aea8383035c0e0400982d60fd400443ed825a43fa1e7c0b9079d0e4602e836086eb01044ff403d807e00f4892433d82b240d2193c669102908de11b804283c7078c557846f158d076e60d8960832b06540ed91008393158c69a835b06b2034c77b80f305ee0e44179802d03920cf4008856f1bd6062441f41c986b603cc2b1832703910c7618e837506c10dce34f8f5b03320e3c1b943eb9c62365470e8dc519ca35521e3c51f06ef15ec1db866f016509be122826e861b436c088430b86aa2192140cab519e109d611e851f0a223ebc11a8042807700ec01a80411995018e27f806306ed07f623b8afa820f07f452a842b020d07f6083827503fa10d44bd427587d610d4083c83714b60f1c52c866307da25ec0f7842d0866295452981070f2a1e5c3b587151e9e0c441858a44820f09d452d83c707da25ec2168a550866294c14088370b9a2964331858d0a0632b40838f17061a291213ac275078e29642b58980861b19c490842818b9a146c19b8cad0ac6137a13aca5b04ea0f1c52c892914b60fb44bd842d14aa17342198a5303de198c41b8067061a2944140856b1e9a037c52286a70a1e19c43ca81030b1a041c2818cac861b0fb44bd8067078e296452d842d14aa17342198a5303de20dc8e891ab14860eec1e185a914ae28f44418581061a29721f6c2cd14b50c2e33881030b9a0b3c22c8107195a1d741a985d0820f1164083830b0786175430043eb858a25ea1e3c3c7058e296a1e3c3c7076229421e3c3c70596296a1e3c3b71252037c522866714b6285490682cd12f50e7606f8616850324a452c86650e72294213ac2cb142907f6522839d148a07f452d8d11050107f652286610bba009449481f106261c4c3a281fd067e0d2413a8a511dae29620fec661004a24a40f883130e221e44389876b1f2a005c0ac90550c8e10c452983c702f607f452c8fbb08b2041c1d0850306c20cdc19c8f8d0fb6192a1d0c5890a8a3e321cec025125201e4045806502b20fac52887a720da0d2452d86471202009449481f107d6294433383130e261a9c0ac86170e2e10c406b8a3d14a6) (ReplayFast.packedGroup 6 0x1de17b8bae80b306e42d5402995e623840148b8100b2041c1e58b8500ee009400281f1119d01de0148b8115e601644ac820900ee002c164892080ef041c1e58b850cc6002c3348077169e42348038b770186057416981c280ef0b3c005405980160b2c49083d50116490a014c02905e22d3c1db89590016148c17b83b1170a1fac5bb865b08b2037c7f280ad00ee248491b81c280530edc4ac8107041207940148b4f061e1c4c353810b01be0ec45bb40298586002e0598003001601640148b4f028a2d3c7cd87130d4e339c072895901e63424084827715e503961db802d01ca2e020a2cf9b0e1e1adc333800503de1774470860705ee041c15d8d0b167e339c26a849302961e840b681c30daa04d41d4821d217e2562014c2c700b1002e02c800b058e2d3a005caab016600140338959076e2e040628ca10e221e440a2800b0051051655580b3000a019c4ac83b7170232843858f2b018a087c7cb83b316ed02ce166805981660edc4ac8b8315560ec45bb865f01be01641af814480b32aac021817300b20d5c001890107a905ce55580b3076e25641d88b7701be2e0c32f8145828a019c00282c5169e3f941ea8159207a08220a2cb830cbe0ec45bb83b712b224841628739169d02ce5c18b810cba23545558921004a25641dc81f3028a2d3c78b882301660f5422c871120da1e444c583a11b010516162892081cb039468440a9826e3c9423e40a1814202a41d74137826e0ba41ed407582e62b2c32c8145127607cc0948ab101da006403a81810eca1dbc50f878b0e2a1e3c85c8aa305ce2a620c0c473041d05160948181143e05cc56581451546422c3b286b915621a4c3da418182e62b2c0a28aa306e20b9c0948a990be207bc7fd8ab082e705141798aa2828b2ac400c8f1682871164024408fa4ce304c85b8db480f705141ac835f0762147c2ca8523076e0db4159814302ce0b1403d80d12232012203dc2b3065a0edc1f5807b02e60bdc104808f1a7105ce17a80e7119209c45c284730fd5050e14682d505e2050a0a2c35907620d5428f83b7057241941b6889a81a70c2c16a407381e600b601682f30eb100b63ac8089032a1d640398089005a0514012838b01a60b5415085d9117d034e1db81a10eb20e2c03986250c36022401681450b9a034c2b085350f9245b41da81b513a620fa0a2c3b7011200b41a94129828a26bc0949190828b04a458782cd042504a60948b0902e64562094c18305ee05140c089af030600944a581af025211e458a8af9031e17340f085290ed21a944ba806507a648020c7c1af030226bc012894b030604a457c8479162a05140f9815908460cfc158906d160104a60d78145030226bc012894b01a204a46ad414583060bdc0a24183830226bc58d818f08b211cc235845f035e2c240c18b14831f48040c082c5135d06060b3910f02e705cc16381810a4a145428d887715d63c5c22c8af906a611bc2e88b1a830318d431c820282e717346568b1b02e60b1c575417388ee2be20a2d193035d04a61e780b715f103ee0c380fa820742cc0a240fb961203960c38b0d0a962bca059c50508c60c4c31885e28033006417b8c1b08de02cc00c845903c60bc40728acb01f60a4442440fb83062b142158115022d0396072899d03062b1421582cd022d039649f81670eaa059c5538849078617348d58265157102ce00c802503b6078c237885d133a10d442481170786410c2ea86350206180200cca2308b211c442b88410bf600640598f1d13a902ce07283b70cd6156c2ca837d016503964b880e50bf610b450d83c308a631041d986dc81cb287c2a28971124a0ca43788325142e284c072842d143503961e1882d069241a447d401988b2215c2388841003203941e18ac081cb00640728f8d20322b02072cc411f3e066c2004019904a17ec3348f1d0032310420086192476137443583b1030100662fd8f1d004a15143348925104a0f241b485cb07d20ca450f86f1064a285c50980fb0031003e22c921905e6003a06cc65906624262007c1af1522422c3b286b9001e24bc541822b05ca29fa007c00f035e07a41db8a8d01b22a443dd8a7b0ada21c206cc479150e03fc1a5400f835e07a45458485001e24bc1db8a8d150603943b7871505e63fac540400f890603fc0d78a8b02ee1164541832901a2003c31486670cbe198c5408117151a0364790875f0d7e42d206cc17706c60d9454282bd112215fc06b80dd1dba29ea007ca8307b203fc545817703d221344288459033a123c3b387630eca1da43a987570e761a9408581091d62035c0de80db01ba036476c8a8514f616040b983631a2a063c1cb81c90252003c391831905560ec454641c9867e07220c7c33f06c611640c781c9887e18b420983491511063e2a28a83109a214409483b100ca19540fd80cc82e707a424787650e761d8c3ab8177033a0f6421e8393072a04a426783f882c708f40b141538362012208ed1d107710126009816f004a005c00881f701960cf2009c025002e07dc0658011050e0ae47fe8449059202741a682c9004a005c00881f701960a1c224809d013e05cc0a982cd24860bdc0c881670312004c1ac8043022e07642028337009215947ba82228093010c15380490bc209cc11f40499b3a373c71291e71eb9004e4f98049032500460fb80cb0572)) (q (ReplayFast.packedGroup 6 0x10248c28f1d011a17ec405409d804a002c044809d00be00841aa8808813b012c005809d004a0014179802b01120ea404685e50b963e340438459215603a2046c00b0cd2001c046886f03bd02766259260811b32b4005406f99e22ee41ee854f12d9002e05f800b011a01bc3dd82c700960b94071406f84fa0edc04687bb03fe0b1c00580bf009600ac0448025076601bc05e809d1306282c059800503d2448c7fd8363177217ac45940bd8f760ad4119409d83de00b413e83b700ea0234163800b017e00ac0448025105e10cc21a89ab013a0dd472c8f590b3e3fea046c00b017e012c1db80eb0796422c239808d0eca3c5c39d878b01922d546498615017a17b40d18397086a45aa075c025238a0edc0758a4b020e14342b580f281d703bc78b400b809600ac01280f701d6002c4c38a4f1e2e1164219842d14ce03fc53640eb876e03ac5ba400b809603dc012800b11d2277a005c0f7017e09f4025802b086610b41d9800b08e2136c78b856b16c1002e5ac800b17163c5c22c80ff82ba100207bc0bf058e012c01280f7130e10d453c40f78f7600941db80f70222283207bc7bb058e03dc21a8b390ada136c5cb40f7858e043a05fc04b004a06bc05f89b301ee2bbc163810081ef3c5c2388afc817f02fc02581af21161dbc38a87b905ca2b8c0d7908b0ede1c543dc81e9076e04a4286856b01ed02fe13e804b035e422c3b787150f721da43c883b70252198c07f909d05f207fc05f40ff876e04a453f8adf058e1eec5708241159d02fe84587650f161ae43b186fd0ed611cc0f4808901fe0bfc1318707060a17c40ba8f93205a02b40488f67006e049c08f80bf01ae1a6c3448ed10dde098414e82a50435044601289bf0ada136c002410f804a0edc5df84351419038e01283cb11c607bc087862f01c6041a087c1ef086a421c1e04101886a2c7207bc3b315c903ce1d98a4681d703ac78b847301df11bc08340eb876e29dc16d8b9481b30adc78b40c9876e0462046c025076e260c37c89da80c704f4571404b876e018c178804b05ee036407682cb0119012e17b82eb076601cc031802b011203fc064827b01de05048748dd11a1238c489084d71e0e012c02781491f0238f2064c06303f200ac044830d019201cc031802b004a21d42198100819301cc3fd80591ba1018e06480630056447a031c0c900561024012808900c60bc4002807308b203a604588f88193018c01480c905e20bac0fc802b011204444bc80f311f1032601581b1230a00a2063c0891bd5018e11e8063018e01cc0158089076e43a40d683a701d5031e031823d018e0bc406440c780e6018c2f385e5018e00ac1d9851b0a2a03dc0d881368193031c064811300e600ac01283b724ba0b5492d83b302be069c0544063847a07e4015808901d2044c06480c70086018c1b040e980e608f40fc802b0112043c1758f6f00420aec074804307a21cba074c089220100ae1ac802d0056022406ad1f500d7374472c8e550532367a02fc08905e60b62015c025076e00ac02f827d00ea24542a7806a813b0edc06c808d886a040a02fc02b004a0edc13e807500be40c42a78f0280bf0d6413e802b076e1ba4076402b86b2010c1a7802b00be01c40e283591f4a08f4044820d016205840ea911d077e09aa02fc02b156a08f41a7835900be07fc02187bb046a02c4915405f956a022416c402b805600941db805f1772153c678405f86b244c4015802d004a0edc02f80d91e3a0b1c22c8f1713b6153c4d1405f80560edc046805f0a9e15440b6408d86b244c4015802d1e3a11642168f17058e0c8c195402b80560094002808919ce05ac6c2405f804a21641db80d4805700ac0168359031d00ae074808906b2010c12280ff025e0544680802b065e053a015c359005a0d3c11e80e9048a02242338043025e0544680808d0a5633fc273831b041a1344023809d0236017c896802b095a026c090826d0b460b5c5fd411ba2520e02046cfa5011200949028fe10306046c058808c83070224012818282a30d3c1d9802d01120094343920502a2060e88e808c82a30d647d283b30d0e3f84089811b008e1b0a097c3591f4a03a412283b3005a02240978687240a0542097c0e9011209141ac8467069e33fc0068d03008608f489a8d0107fe0e1c0a7811302363a9c773812f094620e20a8c0e9011209141ac8467069e33fc0068d030bc2010c11e83b30d0e0aa40428fe1140a0e3c0a7811b01620e02074c23d076600b41ac8043043e060c0c3854f0a9600041b18687031e3e947f08151195a03a20c7c0890041061e1ac8089004a061a0c1c359011200940c18001030f02ac0024183876600b41ac83b70d0e479c09441739b920914680416d885a2eea0aec2311149052e33283fd15d9043e087814580023a7a085cd0902d6367a06ac85501a90426048906304c103ce039851c81b3009406a8004818b019c54140b39306283427689ba811723240b588d8807b00f46c44077805201dc5318471016601dc531808b12ce0bcc06c8bae80ef01dc1e280c481cb07cc3f140c585e22d92059cf1716c9022e094808b016600a406282f7175e061c1d9865908de2e6c2b981bf05ce2d1a045cb650166022c01440b381662d9401282c7229102ce0128557016600944fc88a9075210d45d640b394c61be45d7408b88ee) (ReplayFast.packedGroup 6 0x1b2066c1f7207a490c7b18157118a008c16983431539004e0538b55017a07cc1ae8fc508b22d340518013016b01cc08388a3027211b407d802901d22312053c33f016a029c05a80a324860b3446240b5867e02be0028b550ada02f40f9891f0b0610cc2e690650052408c59e85a9153a14946568b59032e0f0457140a782ce2d5403980bd014e1774057845901fe228a057c56d01ba198c0f9848f0a1e039434e828b205603e2053c167020e02f406e830316aa198c0f988b9117a2d5c462874b02b204740bd8b3d16a604e4371852902ee143c07287630d1200bc02780af029a0332036c52d012200bc03680cd0d223b44364829b0351028e041807916aa019405e816f021205bc0b88b550cc6019405e81f3117222f408380a30242044408983ad063e06145a98139168214a4796850f06ba17d43c280b5015e036c5fa82848147028c0418b55002e029c1d680f5018d029e03280bd031604e4287835d01be2c8c5a683571a29028e5aa80bd06c6043c0898017014e028c1d64113820e05bc0b88b550cc6019408883ad063e06145a984b11681044608380bd01ae073c287845908da228c09c900d0051043e0b7808300f20194084c0cf01ae050c2874101816e2b8a07fc1011e3902a623880b901523f4a074c349113d015e0e382df0a6100f62398fbb0eca1e2c35c87630dfa1dbc32c82ff217240b40ba8fd70be21c1c05786110b46051c02b80ff0d1100ee01d8025195a01cc7c6835b08b20bdc01e83cf1aba34e46688d61001234aa01ec0e9000900ee0128cad00e63e3422c85cb0cd2173c30382f705da0b2c4b5803d007600141e79137048626344b8898f131231244c9403b80e625ac01285dd0c0e00ea01ec0730bba042401dc03d15860acc01d8a7514d1042612c800481ff036c08440fb864e00a207cc4c51e3503ae2c2814a80d719bc03540d580e60ef2065c0731f5d0326039855c818b01cc89940b1806e0dca035c07304e900c613480bc802300c416482f7207a00440fb80cb0092490c16682b9004601cc062847b00d6010c75c80b11402031a062c0c5066900c602481b105920bdc22c903d002207dc0659243059a0ae401180310fde218c06280530e66052447f8028818b3c340c6834080a701cc0224031809206c416482f708b2004492182cd004601cc240916100a204ac018886d00a623e423385e100b500c615390dd12fe232446c85e1001200c46e54023859a01ec06282c906be497414b83590092004403981f72486043c01188c310c60bac0d881b6818b07dc15c825120f2031a061c16d020e2bec05b80c8815306ec072409f80e6084204ccdd31ac239645f1803906021b2c36986cd1c6619e434b877d069e0d6c71f82791a15025e68f835b028901763378073058209d202bc30301ba1aaa029caed03fa2c72023c005018a02ca020c2c5000500f61ba80410079009602e805700a6009402f81b10322011c1c8405d82a6017a02bc02500be06c4204807300be06c40129185005204dc02982f700ba015c07d80d480af015c07f405d836206ac0a04047808e000a029c07b00be00940d8918500e610240148137013e380c02985250bca179c10185150a360e9c1bc85ff01d5014e039802500be06c48c28409005204dc701807b00ee140c0c88047074e02a41d58663055a1b64061856d0b1a1e5c38a8ca105e201248a24047847a064a012c35906b6017402f81ab008e04bc8eb811100a6047c12a823d036201cc1a780251b3638e46e68d050b4a013c10c80f8804b017c0d5812f05ee06c40568073012e05f43ec92472266009409e825f032d025e0a891c680bb017c17b807300ba025c035c0ed00d5025e02f81a50356010c14f8043008e047c088812f01320abc0b1405d80be06c40c482f700e644cc83d805d0762025c7538029094a129c7928ff522de0dac0f68e391ca2393c729800d1c91025e02f81b1066e012402e807320f644cc04b805f008e0bdc0d881ab0226047c029812f004a02647e180b100860f8c0f185430b4a231a0bfc3e51c61005e00b8b06800f001c443402d800e00b2012c007004905f600381dc823b001c08e416d800e05f20b2c00702c9057e003836c82bb001c0f3405b800e016a067c017019d0546003820681fb001c07e4149800e08920a0c007044d04f6003825c81eb005c07a413b800e24aa097c0070611047e00386508237005c4494113800e1932070c00701c104460039108821f005c2244101802e1a0207fc01710f503de0038d6c81e7001c49740ef800e250a075c0170981038e003894081a3001c4a340c9800e257a063c007077102fe0038950817b001c4a940b3800e251200bc007002d029685e8efc813b153c014403f807e04ec358871f04b61ec472a404b83d645e4033843500962c0c56b8add10861a8a046c073226608da044d03d22f1021e291806f80e641ea02fc00701a101560cc8f1680a7001c168404b873624ca016c0a500aa0e12015c07321b9009600b86ff1fea4162010c0530f39007627384e91c11002e336872b1bfd001e003802d013a002c025802505e6471404483b700be0084281835520ca01ba003c02d04fa002c1798007009600ac04486690576023430e8383063a080c2e485cd226e021c00e817f0166031c41f40b3864e473a046c00b005a0bb4179802b1f1a))) (q (q (ReplayFast.packedGroup 6 0x10c2db91ad19e1012600d807b00520d3c037800b004a0b1482a8049150601b457a805d029e10ac0614049858a006c03d806f018a077c2bc85770196002c0128073009e010c8fa814f225a0e1c81e80910275006e03d806f018a077c2bc80cb0016009403985850a3a236486e8257237a006c04680fd0092012c162880311921fa428b897e809723c4002404980e60094045402980e600ac01281ad00a20acc014404180160102015c3b1005600940188049058a012c22c847100ae06ba025c2cd1e2e2b940778aed01be07cc32f848f01ca1da41e786a51e9a01940084049805600c400580490096013e00c92188097012c15d806a8097002c02482d500564554001803100f6009403991f5029e0e3414089f6809301ec005802b06c60b1c15a809f009210d40cf89888093001c08b804b136100c60058031000a011c21a802f058e2bea018c2c5059a004c0178afb08623c5c032842b0052116457a804902b23d8c81a8306805f004c059839d15e100ae0158073004a1472015c3b10d0d002e012852300160954031822d005e0ddc06a809f00e60ec401580e7035a11f41f6868708b23f0c06b8f1715da03bc5779099086206bc23d87cc80570ec4005806306ee148c06a809f00e6004c01586871f8614740ea8afd01120362015c52300c6027c00982fd001600bc00a80c90ca600ac11e80730b0a013c46588d920ea192418887190e461c7424b84e509c61c2c39286d50f0e1dcc36080730b0a372469c8dd1006217bc2a9404f8a46018c04f80130762002c017801500e62b0c064865301aa08f42c28af1016605fc57e80df1fca1be402780931b91013e4c28d550b0e38aa017c34f06b600ac01784c500c609ec11e85850762028c027808719a1028e6ab8dc704ee2f8c36586cf1da21e1c130836f1c221a1c71a4087898a08f45ea87830daa013c3608d38809f139c051402f80c60ddc015823d00e616146848d5f1c7a374401784e7009e132c40381cb17aa02ec3bd87810cf21a5c1a3849502ce273a031c02b047a01cc2c2800b00c6021c1a78e3d1ba2132c5ea87830daa0292043c087001600ac05384e7015e02b46ab40af8056139c11e8585015a38d41c385871b8d02b629182fa814f00ac2628063001608f42c28509069e1e0434b80a319a2355c02788851a55028e11e84c50a121e0c36a87810d2e2f8c6e38ce7009e22146c2409789d20f5a043c00b0a460ec412a80c5010e075c1518d272381021e03980630016148c1a783b105060954037866f06ce0b246788ab520460fb2031c00b0a460bec1b0400b86b60ec41ab8063005608f40398585049a039c465849d0015018e1ab82cb0a4601bc028836680771c4c38587451e563b1c7858f9680570094015803b00c6148c038c23d153d00ee031803b0a4600ac161835b00db004c78b84590a6245e491b88588057148c01540638762148c039806300e21a1c03640638a4635742918063071a021c1a78e2e810f148c031838f1c9e148c031838d000238bc04282c9059633c4043841c80c7148c0398e54807700ec08380630a4608f403985851caa3574721852b11a6373a031c3b10a460d8c343807115e2025c8578ad1013e035403140978e8e1cfc38a87631f36422c00982f315f900ee01d8523047a01cc0008097028a360c1a783cf1be63a5486e804f04323c2201dc3b10a461a1c01d809f025a03543d2403b87621a1c03883630a4600ec6ae8091835e07a405c80e301a2199c23891d3215d00ee1d8868700e200ec161813a80e3148c0e9406d8002395201dc5231ab900c61c38344802701b45ab874b00da2d5c078803b006201c47b180bd002601b45ab865f07622d3406f81592486041c048810101c9024622c9035027101c600983b106b6057a036c03b00622a7402e80128077004c01d811516ad00ee2ee82c9123d004e01d80a300262c8c5aa8663017a07cc0368b57118a1d2c0ac9243020e031c1a480b51b2634540bd848f07760d8c5a9876d0ec501b6166803b96aa198c05e81f3000a00c448f85830866149401d802900e2123c287876f037601b2038c5cd195a065c21d88a280770014032816b15c6160c2e680310a4a00142198029195a2d645aa80bd023200ec04886a900da06ec05382ef067e02b41b0924500e20ce41ff81c502c2046a053c66300e602f42fc8b4d069236e2048c663017a07cc3b787971fce2ef45a98b4d0692408a01dcae3017a041c0c08b59123e149401d40318062160c0638005086a34445ab403181220ec40098b231a2a02f400283b116aa10d45ab80310b0610cc03885cd23a2491401481610776408c5a98c1905ba0a545ac921f195902461a4858280db00140098b23017a07cc48f858308661734014806d01be2d341a49023140101b635480bd07de16bc59e82bf1539004e05e81f306060374009800500da1aa4048810d02d21aaa036c013017a2d542c180a70e8e01b2048c013000a02f445e88b916aa160c48f85cd0ada037433181f30dda1aa47aa87b70b5e0bbc0868091009a2a740178525195a2d6405787630f1a422c8618ee1040a05e433f40af802602f45aa8583014e1cfc036ced7169a0d24057401382ce2d542b680bd01ba09ec33181f3117222f40098065018e033405a848f01ca1a741458763207e40ac2628f2b0dfa3d543db84e9009a) (ReplayFast.packedGroup 6 0x92a019c0051b8900c60028246805f00146c24027800a3732012c0051b8500860028ce6803f00146e9401d800a34e200cc0051b7d005e01a8389003e182c24d8402802b0b2c0174013858600ba002c0730012006c2688013004a088410e86d10ef21b4c7ad8041000a005c1ac801505661fa4117854b1379005e00984670136005c1fa8685024e02ac7d6401780260182002c005005d00560048013056630545398e1d1aaa29a46724005847a0164009800519fa002411e8005002a387415983e6802b3654002c015000a005c00983591a0d005e11e8009042e1b443bc80050026337c67d86851a1500560398018800b01cc00c8359047a00140048d9d1c4a005472b40058066002411e82150d9619e4366877d0da61a5c268827905920004002816b069e365a00ac3f507cd004e018806512d6004c16482c500920024015801101e605740d78fe90e261a9c4ba8a8280270d7c018802f05860d5c1ad896b049a0024009804100e6005c0d9854b002a017c17b80c0802b01cc1ad8ac306ae00240188015012e246c2f08098802700c40178009011e1b2c36b8679049a004c0028919004201c401c8037004e0074217803a804300241268031123201c471480211bf900e60188919001209340d980710ffa37f201bc9191c5208a46fe401d803a2b4a00ace2f002a1eaa018c23d00620024020831502e200ac03282b9059a00440d78feb0e1e1b6c37b8317008208f410f8ef504922c445a28adc80630b1418a402f80e600c40174029801200a2018c2f3001200ac17b8a8305b606ba011c0731f1a222a00ace2f071a3572008c00900820bdc0088073003603042a591788023008c004804100e6006c17b80151b3a002402080eb005607d4189871300e6006c0b3819105fa05540088dcf010601e40b78081019e049409181c0805f00c400d402b8056002407782f7001201040d786630152004a015c073001200bc00d400d82ea195c239800c802b010c2828030801b00340998816801b3eec3b286b903e600f409a8f9280170104004c02500e600541668015058a00ac00688cb093a25fc1f8801502ce006c004802305f20b5c4648c5b001500ae4bf801b001229ac2f08038801b0d6400d8a6b002a059c4bf88c9008a002c3428127001a1e7c01b86b280130024039897f0036059c464802b11961d3c005402b80e625fc01585e106b24372015c02b00e6232417b80c306b20032015c2cd0011005600a801b00a6232c4bf83f100562364761871f0ef200fc6e183f7119100fe13b827f1aa500ae4bf83f1093a000c171823d0666437200ac0531196127400d854d0aa225fc1f887b10e361df400a800305c608f434590dc802b014c465801b12fe236446483f70017370c13b8d528013002402780730036009417088c912fe0fec005400985ee017c0048073009e015c17682f307b2006c17b8607009614744bf82e1002a23644658257003e004c08380050936167c49189cd017e02dc033829280130094039804f00a2015c17b86070a3a25fc464802b007e08ec004808b0bc203da015c2ed19663e340158351110100ae1a88267014200aa02bc2f700e6013c02f804b020e0d7c17088c903320032028c073009e0bdc02f804b01fe04c2027c04f08f201cc17b805f05e6116428e8c1900a606b4028405380020d6c0458004809f01cc00d804f0017027400540519e2e004a027c2f700be014a016c2f700e6006c0168b968097000423e400b801601da024c00b00e9010e00581028083002c094403980160412018c00b01d900b600590b2801b00241ad8d61155a35548798d52801335746688d3900123582000c00100e6006a000c359004a00340008d39004a2ab4016835b19a100b61228033069e45a46ab400d806200042628387008200e40068245079a1b2c36986d10d9a19e434b87790efa09e40168085069e38dc71f85e10b420f7c248854b064100b61a78e34801b0e1c018800d00860d6c0428d00801b00341ad834f19fd00361ac8025000213142a2800d0059010e1ad8d0280830e1c01880010082374c03f834f1b8d01060428dc880030d646e78031041600040428e4b1cae01a46ce403186b20094018834f1aae35741ad8cd1155a139c1d18d38806315141c782e11c9e0d3c01885e106b62aa201fc02500e6006c5358dcf1aba395c6ce80ab027e315c1fa803f1c961b4c05880851c9d00fe000881d1c8500c66b0838f1ca500be0059112805b395c04c835b08cd00ae00580c68037005c6848d9f003238c472c816b0e9e389a00cc01b002e37441ac8e551a1209bc00c401b802e042a00cc34f1c79005e1ad8d9f003238c41f9801680330d6c0b38d9f1ba238c41f9848b1c4d005e001823d0129002e00c835f0032002c001816f00de44ec1ad83b102e2059c02080650056009403981ad002600bc28e88cb11920384144802d07e6005c0eb83c70242194c0b290bf007d0066005802b004a01cc03d80190cde19cc335801b21ba25fc2f0811723ea053c0248013172e182c78b401b803219cc005801b0053013c541401b801600a403d80190cde19cc00d802b004a01cc02191f5029e0ae402488910061012602d838702e5006e14082d4803301ec062806f001600a40ef834f003601240258a83001600ac0128073009e006491382f1001d012e2bb806f0016)) (q (ReplayFast.packedGroup 3 0x1dac1f88015002200740108017004e003c018802302ce3eec03e402380320024069401580020d64019801f07e20024020802b03ea3fa438786db0a06177400a80352272168c012400180320024020802b000a000400881af004614141004023803200a2000c0190012007401082cd006e0004023401d80320024015896b002200bc0e681af00aa007200cc2c9047a008c1ac824f04a600cc00f801900423b0c02687230d3222140174023803e00241658073000a178457680090bc2006c67891631e2e11643058b1d005a008c0ad40398066007c017802507ee008201bc01512d60aec1658776800b00146e74035800a) (ReplayFast.packedGroup 2 0x416280090006003c003400380020b14000800905e6000c16380c080070024000800b05e206bc172800f001a0b0c00980030a0a00e41ac8004801f0b1c000400d8012002c43c887d15c200344d8400180020d64281801900120104015807303ea006c7f48033065a007c38787130db6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26842 : (runProg 6 (evenMask 217) (s26842,get4 s26842 0) p26842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h94 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z810 u112 112),Z5044,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6104 u74 74) u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3164 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z181,(R Z4310 u86 86),Z181,Z181⟩,⟨(R Z1154 u24 24),(R Z5197 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R (R Z6400 u24 24) u88 88) u122 122),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3323,Z7755,Z3323,Z3323⟩⟩,⟨⟨Z354,Z4668,Z354,Z354⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5394 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R (R Z6798 u24 24) u88 88),Z2645,Z2645⟩,Z3593⟩,⟨⟨(R u79 Z646 79),Z4916,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1931,(R Z5799 u102 102),Z1931,Z1931⟩,⟨(R u127 Z2852 127),Z7032,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z5071,Z922,Z922⟩,⟨(R Z2238 u108 108),(R Z6174 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u94 Z3218 94),(R (R (R Z7495 u24 24) u88 88) u89 89),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u65 Z232 65),Z4428,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨(R u49 Z2524 49),Z6558,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R Z7839 u122 122),Z3380,Z3380⟩⟩,⟨⟨Z406,Z4745,Z406,Z406⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5447,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2691,Z6861,Z2691,Z2691⟩,Z3639⟩,⟨⟨(R Z695 u30 30),(R Z4939 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5826,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u49 Z2920 49),(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4178,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z5095,Z974,Z974⟩,⟨(R Z2319 u47 47),(R (R Z6238 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3254 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z271,Z4522,Z271,Z271⟩,⟨(R u92 Z1430 92),Z5297,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2540 113),(R Z6670 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3460⟩,⟨⟨(R Z484 u26 26),(R Z4784 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1786 u36 36),(R Z5654 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6914 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4980,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z2108,Z5954,Z2108,Z2108⟩,⟨(R u63 Z3024 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4262 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,Z5173,Z1046,Z1046⟩,⟨(R u48 Z2352 48),(R (R Z6362 u24 24) u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3271 63),(R Z7601 u89 89),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4594 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 Z1482 94),(R Z5361 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2594,(R (R Z6735 u74 74) u89 89),Z2594,Z2594⟩,Z3528⟩,⟨⟨(R u79 Z556 79),(R Z4875 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5731,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z6958 u24 24) u88 88) u122 122),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3756⟩,⟨⟨Z758,(R Z5021 u102 102),Z758,Z758⟩,⟨(R u44 Z2140 44),(R Z6030 u74 74),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u44 Z3085 44),(R Z7254 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5050,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R Z6117 u74 74) u89 89),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨Z3182,Z7353,Z3182,Z3182⟩⟩,⟨⟨(R u100 Z186 100),Z4328,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1171,(R Z5202 u86 86),Z1171,Z1171⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6418 u89 89),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,(R Z7765 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4688,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5400 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6804 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3613⟩,⟨⟨(R u79 Z658 79),(R Z4921 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1941,(R Z5805 u102 102),Z1941,Z1941⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7043 u74 74) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4126 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5076 u86 86),Z940,Z940⟩,⟨(R u44 Z2246 44),(R (R Z6182 u82 82) u89 89),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3232 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4466,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1364 u28 28),(R Z5277 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2528 113),Z6570,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3399⟩,⟨⟨(R u1 Z415 1),(R Z4759 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1712,(R Z5474 u102 102),Z1712,Z1712⟩,⟨Z2700,(R (R Z6884 u74 74) u82 82),Z2700,Z2700⟩,Z3645⟩,⟨⟨(R u94 Z707 94),(R Z4945 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z2006 104),Z5841,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R (R Z7103 u74 74) u89 89),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4186,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z995 u24 24) u28 28),Z5143,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨(R u127 Z3258 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z284,Z4530,Z284,Z284⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5310,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u49 Z2544 49),(R Z6713 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨(R u15 Z517 15),(R Z4792 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u100 Z1796 100),Z5699,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2756,Z6922,Z2756,Z2756⟩,Z3697⟩,⟨⟨(R u79 Z745 79),Z4991,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2115,Z5970,Z2115,Z2115⟩,⟨(R u127 Z3045 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3927⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4278 u86 86) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1071 u86 86),Z5178,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 Z2359 48),(R (R Z6370 u24 24) u88 88),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3291 127),(R Z7608 u89 89),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4616 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1530 94),(R Z5367 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2598 49),(R (R Z6751 u82 82) u89 89),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3540⟩,⟨⟨(R u44 Z574 44),Z4887,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1875,Z5737,Z1875,Z1875⟩,⟨Z2806,Z6997,Z2806,Z2806⟩,Z3761⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5026 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2146,(R (R Z6048 u24 24) u88 88),Z2146,Z2146⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7262 u82 82),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4088 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z876,(R Z5057 u86 86),Z876,Z876⟩,⟨(R u44 Z2198 44),(R Z6134 u74 74),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3200 u30 30),(R (R Z7402 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z200 1),Z4346,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z5207 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2509 49),(R Z6438 u89 89),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,Z7774,Z3351,Z3351⟩⟩,⟨⟨Z380,Z4726,Z380,Z380⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5406 u86 86),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2678,(R Z6812 u89 89),Z2678,Z2678⟩,Z3617⟩,⟨⟨Z671,(R Z4928 u102 102),Z671,Z671⟩,⟨(R Z1945 u40 40),(R Z5810 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2888 104),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,(R Z5081 u86 86),Z950,Z950⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z6198 u82 82),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u63 Z3241 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z251,Z4486,Z251,Z251⟩,⟨(R u92 Z1376 92),(R Z5282 u102 102),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2532 113),Z6590,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3417⟩,⟨⟨(R u65 Z450 65),Z4773,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1735 u36 36),Z5491,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6898 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3663⟩,⟨⟨(R u94 Z717 94),(R Z4950 u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5852,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2977,(R Z7131 u74 74),Z2977,Z2977⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4191 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1006,(R Z5157 u102 102),Z1006,Z1006⟩,⟨Z2343,(R (R Z6294 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4542,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u92 Z1439 92),(R (R Z5318 u86 86) u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u49 Z2548 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3493⟩,⟨⟨(R u15 Z531 15),(R Z4840 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u100 Z1847 100),(R Z5719 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2773,(R Z6945 u122 122),Z2773,Z2773⟩,Z3706⟩,⟨⟨(R u79 Z749 79),(R Z5003 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2131,Z5994,Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3971⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4286 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1082,Z5185,Z1082,Z1082⟩,⟨(R u48 Z2363 48),(R (R Z6386 u24 24) u88 88),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3297 127),(R Z7620 u89 89),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4638,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5382 u86 86) u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2621 113),(R Z6762 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3559⟩,⟨⟨(R u92 Z608 92),Z4904,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1917,Z5746,Z1917,Z1917⟩,⟨(R u63 Z2824 63),Z7005,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3765⟩,⟨⟨(R u15 Z766 15),Z5030,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2150 44),Z6066,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3128 63),(R Z7288 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z5066,Z887,Z887⟩,⟨Z2231,(R Z6158 u74 74),Z2231,Z2231⟩,⟨Z3211,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z221 65),Z4364,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z5255,Z1248,Z1248⟩,⟨(R u49 Z2515 49),(R (R Z6448 u89 89) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z7806,Z3359,Z3359⟩⟩,⟨⟨(R u104 Z392 104),Z4736,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5415 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2685 100),Z6840,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3632⟩,⟨⟨Z689,Z4934,Z689,Z689⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨(R u104 Z2902 104),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4156 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z967,(R Z5086 u86 86),Z967,Z967⟩,⟨Z2300,(R Z6222 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z262,(R Z4517 u102 102),Z262,Z262⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5291,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u113 Z2536 113),Z6624,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3452⟩,⟨⟨(R Z480 u26 26),Z4779,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u100 Z1753 100),Z5508,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2738 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3671⟩,⟨⟨(R u15 Z731 15),Z4959,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5860,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z2989 u26 26),(R Z7143 u74 74),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4234,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,(R Z5162 u102 102),Z1025,Z1025⟩,⟨Z2348,Z6326,Z2348,Z2348⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4550,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1464,(R Z5326 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2568 113),Z6728,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3506⟩,⟨⟨(R u79 Z545 79),(R Z4869 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5724 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2781,(R (R Z6951 u24 24) u88 88),Z2781,Z2781⟩,Z3735⟩,⟨⟨(R u79 Z753 79),Z5007,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨(R u127 Z3063 127),(R (R Z7221 u82 82) u89 89),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3982⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4305 u86 86),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5192,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2380,(R (R Z6392 u24 24) u88 88),Z2380,Z2380⟩,⟨Z3318,Z7733,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z344 79),Z4654,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5387 u86 86) u102 102),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2633 113),Z6791,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3578⟩,⟨⟨(R u15 Z630 15),Z4910,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1922 u102 102),(R Z5791 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z7012,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩,⟨⟨(R u79 Z786 79),Z5039,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2154,Z6096,Z2154,Z2154⟩,⟨(R u127 Z3152 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4064,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5045,Z811,Z811⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6110 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4312 u86 86),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1155,(R (R Z5199 u86 86) u102 102),Z1155,Z1155⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6412 u89 89),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3324,Z7757,Z3324,Z3324⟩⟩,⟨⟨Z364,Z4672,Z364,Z364⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R (R Z6800 u24 24) u88 88),Z2647,Z2647⟩,Z3594⟩,⟨⟨(R u79 Z648 79),Z4918,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1932,(R Z5800 u102 102),Z1932,Z1932⟩,⟨Z2855,Z7034,Z2855,Z2855⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z5072,Z924,Z924⟩,⟨(R Z2240 u108 108),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u94 Z3219 94),(R (R (R Z7497 u24 24) u88 88) u89 89),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z233 65),Z4444,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,Z5265,Z1355,Z1355⟩,⟨(R u113 Z2525 113),Z6564,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,Z7849,Z3392,Z3392⟩⟩,⟨⟨(R u1 Z408 1),Z4749,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5455 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2692 100),Z6871,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3641⟩,⟨⟨(R Z697 u30 30),(R Z4941 u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5831,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u49 Z2921 49),(R (R Z7098 u74 74) u89 89),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4180,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R Z5118 u102 102),Z980,Z980⟩,⟨Z2326,(R (R Z6240 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z272,Z4524,Z272,Z272⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5301,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2541,Z6694,Z2541,Z2541⟩,Z3462⟩,⟨⟨(R Z485 u26 26),(R Z4788 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1787 u36 36),Z5661,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,(R Z6915 u82 82),Z2750,Z2750⟩,Z3684⟩,⟨⟨(R u79 Z742 79),(R Z4982 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2110,(R Z5958 u74 74),Z2110,Z2110⟩,⟨(R u63 Z3025 63),(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4266 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,Z5175,Z1048,Z1048⟩,⟨Z2356,(R (R Z6364 u24 24) u88 88),Z2356,Z2356⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7602 u89 89),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4596 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1499 u89 89),(R (R Z5364 u86 86) u102 102),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u49 Z2595 49),(R Z6738 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3536⟩,⟨⟨(R u79 Z557 79),Z4877,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1871,Z5732,Z1871,Z1871⟩,⟨(R (R Z2803 u86 86) u102 102),Z6992,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3758⟩,⟨⟨(R u15 Z759 15),(R Z5022 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2143,(R Z6034 u82 82),Z2143,Z2143⟩,⟨(R Z3093 u28 28),(R Z7255 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4078,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5054,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2189,(R (R Z6118 u74 74) u89 89),Z2189,Z2189⟩,⟨Z3194,Z7393,Z3194,Z3194⟩⟩,⟨⟨(R u100 Z187 100),(R Z4334 u102 102),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1174,(R Z5203 u86 86),Z1174,Z1174⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6426 u89 89),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,Z7766,Z3328,Z3328⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4698,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5401 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),(R (R (R Z6805 u24 24) u88 88) u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3614⟩,⟨⟨(R u79 Z659 79),Z4922,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1942,(R Z5806 u102 102),Z1942,Z1942⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7050 u74 74) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4128 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R Z5077 u86 86),Z941,Z941⟩,⟨(R u48 (R u44 Z2248 44) 48),(R (R Z6184 u82 82) u89 89),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u63 Z3234 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z244,Z4470,Z244,Z244⟩,⟨(R Z1366 u28 28),(R Z5278 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2529 113),Z6578,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3403⟩,⟨⟨(R u1 Z426 1),Z4761,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1729,Z5481,Z1729,Z1729⟩,⟨(R u49 Z2706 49),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨(R u94 Z711 94),(R Z4946 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 Z2007 104),Z5846,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2961 u89 89) u122 122),(R (R Z7104 u74 74) u89 89),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4188,Z88,Z88⟩,⟨(R (R Z996 u24 24) u28 28),Z5145,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4532,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5311,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2545 49),(R Z6714 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨(R u15 Z518 15),(R Z4796 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1799 100),Z5700,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2767,Z6929,Z2767,Z2767⟩,Z3699⟩,⟨⟨(R u79 Z746 79),(R Z4993 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2116,(R (R Z5974 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u127 Z3049 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3930⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4280 u86 86) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1072 u86 86),Z5181,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 Z2360 48),(R (R Z6372 u24 24) u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3292 127),(R Z7609 u89 89),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4618 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5370 u86 86),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2606 49),(R Z6754 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3542⟩,⟨⟨(R u44 Z580 44),Z4889,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1894,Z5740,Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z6998,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u15 Z763 15),(R Z5027 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z2147 44),(R Z6050 u89 89),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3124,(R Z7270 u82 82),Z3124,Z3124⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4092,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,Z5058,Z877,Z877⟩,⟨(R Z2215 u47 47),(R Z6138 u74 74),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3201 u30 30),(R (R Z7407 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z201 1),Z4350,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R Z5213 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2511 49),(R Z6442 u89 89),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7792,Z3352,Z3352⟩⟩,⟨⟨(R u104 Z383 104),Z4732,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5407 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u100 Z2679 100),(R Z6814 u89 89),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3618⟩,⟨⟨Z676,Z4929,Z676,Z676⟩,⟨(R Z1946 u40 40),(R Z5814 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2891 104),(R (R Z7069 u74 74) u89 89),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4146,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R Z5082 u86 86),Z964,Z964⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z6200 u82 82),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z256,Z4502,Z256,Z256⟩,⟨(R Z1393 u89 89),(R Z5283 u102 102),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u113 Z2533 113),(R Z6598 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3418⟩,⟨⟨Z460,(R Z4775 u102 102),Z460,Z460⟩,⟨(R Z1736 u36 36),Z5492,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6899 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3665⟩,⟨⟨(R Z719 u74 74),(R Z4951 u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5854,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2986,(R Z7133 u74 74),Z2986,Z2986⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4206,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1016 92),(R Z5158 u102 102),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2344,(R Z6298 u89 89),Z2344,Z2344⟩,⟨Z3264,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4544,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u92 Z1440 92),(R Z5319 u86 86),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2549 49),Z6721,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3495⟩,⟨⟨(R u79 Z539 79),(R Z4850 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u100 Z1848 100),(R Z5720 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2774,(R (R (R Z6946 u24 24) u88 88) u89 89),Z2774,Z2774⟩,Z3719⟩,⟨⟨(R u79 Z750 79),Z5004,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2133,Z5996,Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3974⟩⟩,⟨⟨⟨Z173,(R Z4290 u86 86),Z173,Z173⟩,⟨Z1083,Z5186,Z1083,Z1083⟩,⟨(R u48 Z2364 48),(R (R Z6388 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3299 127),(R (R Z7622 u89 89) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4644,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5383 u86 86) u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2622 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3560⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4905 u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1918 u102 102),Z5750,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2826 63),Z7006,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5033,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u44 Z2151 44),Z6070,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3137 63),(R Z7290 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),Z5067,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2235,(R (R Z6166 u74 74) u122 122),Z2235,Z2235⟩,⟨(R u94 Z3212 94),(R Z7419 u89 89),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z225 65),Z4366,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,Z5256,Z1254,Z1254⟩,⟨(R u49 Z2518 49),Z6536,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,Z7812,Z3372,Z3372⟩⟩,⟨⟨(R u104 Z394 104),Z4738,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2687 100),Z6846,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3633⟩,⟨⟨(R Z692 u30 30),Z4935,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1989,Z5820,Z1989,Z1989⟩,⟨(R Z2907 u88 88),(R (R (R Z7091 u24 24) u74 74) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4158,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5087 u86 86),Z969,Z969⟩,⟨Z2303,(R Z6226 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3251 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z263,(R Z4518 u102 102),Z263,Z263⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5292,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2537 113),(R Z6626 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3455⟩,⟨⟨Z481,Z4781,Z481,Z481⟩,⟨(R u100 Z1754 100),Z5591,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2739 113),(R Z6907 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3672⟩,⟨⟨(R u15 Z732 15),Z4963,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,Z5861,Z2083,Z2083⟩,⟨(R Z2990 u26 26),(R Z7150 u74 74),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4242,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,(R Z5163 u102 102),Z1027,Z1027⟩,⟨(R u48 Z2349 48),(R Z6346 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3268 63),(R Z7595 u89 89),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4552,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1470 u30 30),(R Z5345 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2570 113),Z6729,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3510⟩,⟨⟨(R u79 Z550 79),(R Z4870 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5725,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2790,(R (R Z6955 u24 24) u88 88),Z2790,Z2790⟩,Z3738⟩,⟨⟨(R u79 Z754 79),Z5009,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 Z2137 44),Z6018,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3068,(R (R Z7223 u82 82) u89 89),Z3068,Z3068⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4306 u86 86),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1129,(R Z5193 u86 86),Z1129,Z1129⟩,⟨Z2381,(R (R Z6394 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z346 79),Z4656,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1553,(R (R Z5388 u86 86) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2634 113),(R (R (R Z6793 u24 24) u88 88) u89 89),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3579⟩,⟨⟨(R u15 Z631 15),(R Z4912 u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1923,(R Z5795 u102 102),Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z7014,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩,⟨⟨(R u79 Z789 79),Z5040,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2155,(R Z6098 u122 122),Z2155,Z2155⟩,⟨(R u127 Z3153 127),(R (R (R Z7307 u24 24) u88 88) u89 89),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4070,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5046,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z6114 u24 24) u74 74) u88 88),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨Z3175,(R (R Z7318 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u100 Z183 100),Z4322,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1167,(R Z5200 u86 86),Z1167,Z1167⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6414 u89 89),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3325,(R Z7758 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z374 u24 24),Z4676,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5396 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,(R (R Z6802 u24 24) u88 88),Z2665,Z2665⟩,Z3595⟩,⟨⟨(R u79 Z656 79),Z4919,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1933,(R Z5801 u102 102),Z1933,Z1933⟩,⟨Z2859,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2859,Z2859⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4122,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z925,(R Z5073 u86 86),Z925,Z925⟩,⟨Z2241,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2241,Z2241⟩,⟨(R u94 Z3223 94),(R (R (R Z7498 u24 24) u88 88) u89 89),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z237 65),Z4450,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1357,Z5266,Z1357,Z1357⟩,⟨(R u113 Z2526 113),(R Z6566 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z7852 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z411 1),Z4751,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5457,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2693 100),Z6879,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3642⟩,⟨⟨(R u94 Z705 94),(R (R Z4943 u86 86) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5838,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2932 49),(R (R Z7099 u74 74) u89 89),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4182,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z5139 u102 102),Z986,Z986⟩,⟨Z2327,(R Z6244 u89 89),Z2327,Z2327⟩,⟨(R u127 Z3256 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z273,Z4526,Z273,Z273⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5302,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u49 Z2542 49),(R Z6706 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3464⟩,⟨⟨Z512,(R (R Z4790 u86 86) u102 102),Z512,Z512⟩,⟨(R Z1788 u36 36),(R Z5678 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z6917,Z2753,Z2753⟩,Z3686⟩,⟨⟨(R u79 Z743 79),Z4984,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2112,(R Z5962 u82 82),Z2112,Z2112⟩,⟨(R u63 Z3036 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4270 u86 86),Z141,Z141⟩,⟨Z1065,Z5176,Z1065,Z1065⟩,⟨Z2357,(R (R Z6366 u24 24) u88 88),Z2357,Z2357⟩,⟨(R u63 Z3273 63),(R (R Z7604 u89 89) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4610 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5365 u86 86),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2596 49),(R Z6749 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3538⟩,⟨⟨Z562,Z4883,Z562,Z562⟩,⟨Z1873,Z5735,Z1873,Z1873⟩,⟨(R (R Z2804 u86 86) u102 102),Z6993,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3759⟩,⟨⟨(R u15 Z760 15),(R Z5023 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2144,Z6042,Z2144,Z2144⟩,⟨(R u92 Z3106 92),(R (R Z7256 u82 82) u122 122),(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5055,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2191 44),(R (R Z6120 u74 74) u89 89),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3198,(R (R (R Z7398 u24 24) u88 88) u89 89),Z3198,Z3198⟩⟩,⟨⟨Z188,Z4342,Z188,Z188⟩,⟨(R Z1176 u88 88),(R Z5205 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6428 u89 89),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3335,(R Z7767 u122 122),Z3335,Z3335⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4704,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1606,(R Z5402 u86 86),Z1606,Z1606⟩,⟨(R Z2672 u36 36),(R Z6809 u89 89),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3615⟩,⟨⟨(R u79 Z660 79),Z4925,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1943,(R Z5808 u102 102),Z1943,Z1943⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7054 u24 24) u74 74) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨Z35,Z4130,Z35,Z35⟩,⟨Z948,(R (R Z5079 u86 86) u102 102),Z948,Z948⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z6194 u82 82),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3237 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z247,Z4472,Z247,Z247⟩,⟨Z1367,(R Z5279 u102 102),Z1367,Z1367⟩,⟨(R u113 Z2530 113),Z6580,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩,⟨⟨Z429,Z4766,Z429,Z429⟩,⟨(R Z1733 u36 36),Z5488,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6891 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩,⟨⟨Z712,(R Z4947 u86 86),Z712,Z712⟩,⟨(R u104 Z2009 104),Z5850,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2968,(R (R (R Z7106 u74 74) u89 89) u122 122),Z2968,Z2968⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4189 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1004 92),Z5146,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2339,Z6280,Z2339,Z2339⟩,⟨(R u127 Z3260 127),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4534,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5312,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2546 49),Z6715,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3489⟩,⟨⟨(R u15 Z524 15),(R Z4797 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1817,(R Z5717 u102 102),Z1817,Z1817⟩,⟨Z2768,(R (R Z6932 u24 24) u88 88),Z2768,Z2768⟩,Z3703⟩,⟨⟨(R u79 Z747 79),Z4995,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2121,(R (R Z5976 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3931⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4282 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1074 u86 86),Z5182,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 Z2361 48),(R (R Z6378 u24 24) u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3294 127),(R (R Z7611 u89 89) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4620 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5371 u86 86),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2608 49),(R Z6760 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3543⟩,⟨⟨(R Z586 u28 28),Z4892,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1896,Z5741,Z1896,Z1896⟩,⟨(R u63 Z2815 63),Z6999,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨(R u15 Z764 15),(R Z5028 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2148 44),(R Z6052 u89 89),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3125 63),(R Z7280 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u26 26),(R Z5064 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2229,(R Z6146 u74 74),Z2229,Z2229⟩,⟨(R Z3202 u30 30),(R (R Z7408 u24 24) u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u1 Z211 1),Z4358,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1181,Z5215,Z1181,Z1181⟩,⟨(R u49 Z2512 49),(R Z6444 u89 89),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3355,Z7794,Z3355,Z3355⟩⟩,⟨⟨(R u104 Z386 104),Z4734,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R Z5409 u86 86),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u100 Z2681 100),(R Z6815 u89 89),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3619⟩,⟨⟨Z682,Z4930,Z682,Z682⟩,⟨(R Z1948 u40 40),(R Z5815 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2897 104),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z965,(R Z5083 u86 86),Z965,Z965⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z6202 u82 82),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u127 Z3248 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z258,Z4508,Z258,Z258⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5284 u102 102),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2534 113),(R Z6600 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩,⟨⟨Z470,Z4777,Z470,Z470⟩,⟨Z1737,Z5493,Z1737,Z1737⟩,⟨(R u113 Z2732 113),(R Z6901 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3668⟩,⟨⟨(R u15 Z726 15),Z4955,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2066 104),Z5855,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2987 u26 26),(R Z7134 u74 74),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5159 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2345,Z6314,Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4546,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u92 Z1445 92),(R Z5320 u86 86),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2550 49),Z6723,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3496⟩,⟨⟨(R u79 Z543 79),Z4852,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5722 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2776,(R (R Z6949 u24 24) u88 88),Z2776,Z2776⟩,Z3724⟩,⟨⟨(R u79 Z751 79),Z5005,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2134,Z5998,Z2134,Z2134⟩,⟨(R u127 Z3061 127),(R (R Z7218 u82 82) u89 89),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3976⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4294 u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1086,Z5190,Z1086,Z1086⟩,⟨Z2365,(R (R Z6389 u24 24) u88 88),Z2365,Z2365⟩,⟨(R Z3316 u112 112),(R Z7627 u89 89),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z341 79),Z4648,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1542 94),(R (R Z5384 u86 86) u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2624 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3561⟩,⟨⟨(R u15 Z621 15),Z4906,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1919 u102 102),Z5751,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),Z7007,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5034,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u44 Z2152 44),Z6078,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3140 63),(R (R Z7291 u82 82) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z889 u26 26),Z5068,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2236 u108 108),(R (R Z6168 u74 74) u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u94 Z3213 94),(R (R (R Z7491 u24 24) u88 88) u89 89),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z226 65),Z4422,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1259 u26 26),(R Z5259 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2521 49),Z6540,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3375,Z7813,Z3375,Z3375⟩⟩,⟨⟨(R u104 Z397 104),(R Z4742 u102 102),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2689 100),Z6853,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3635⟩,⟨⟨Z693,Z4936,Z693,Z693⟩,⟨Z1990,Z5821,Z1990,Z1990⟩,⟨Z2912,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2912,Z2912⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4168,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R Z5093 u102 102),Z970,Z970⟩,⟨(R Z2317 u47 47),(R (R Z6230 u82 82) u122 122),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3252 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z267,(R Z4519 u102 102),Z267,Z267⟩,⟨(R u92 Z1427 92),Z5295,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2538 113),Z6662,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R Z482 u26 26),Z4782,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1763 u102 102),(R Z5599 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),(R Z6909 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3675⟩,⟨⟨(R u15 Z735 15),Z4964,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2105,Z5862,Z2105,Z2105⟩,⟨(R Z2991 u26 26),(R Z7159 u74 74),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4250,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1031,(R Z5164 u102 102),Z1031,Z1031⟩,⟨(R u48 Z2350 48),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3269 63),(R Z7597 u89 89),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4590 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1471 u30 30),(R Z5350 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2573 113),(R (R Z6731 u74 74) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3517⟩,⟨⟨(R u79 Z551 79),(R Z4871 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1860 100),Z5726,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2800 u102 102),(R (R Z6956 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3739⟩,⟨⟨(R u79 Z755 79),Z5010,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 Z2138 44),Z6022,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3071,(R (R Z7224 u82 82) u89 89),Z3071,Z3071⟩,Z3998⟩⟩,⟨⟨⟨Z178,(R Z4307 u86 86),Z178,Z178⟩,⟨(R Z1150 u24 24),(R Z5195 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2384,(R (R Z6396 u24 24) u88 88),Z2384,Z2384⟩,⟨Z3320,(R Z7740 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z349,Z4662,Z349,Z349⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5389 u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3589⟩,⟨⟨(R u15 Z634 15),Z4914,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1929,(R Z5796 u102 102),Z1929,Z1929⟩,⟨(R u127 Z2847 127),Z7025,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3794⟩,⟨⟨(R u79 Z790 79),Z5041,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2156,(R Z6100 u122 122),Z2156,Z2156⟩,⟨(R u127 Z3154 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4058 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4072,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5049,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z6116 u24 24) u74 74) u88 88),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3177,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u100 Z185 100),Z4326,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1168,(R Z5201 u86 86),Z1168,Z1168⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6416 u89 89),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3326,Z7764,Z3326,Z3326⟩⟩,⟨⟨(R Z375 u40 40),Z4686,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5397 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),(R (R Z6803 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3596⟩,⟨⟨(R u79 Z657 79),Z4920,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1934,(R Z5802 u102 102),Z1934,Z1934⟩,⟨(R Z2880 u40 40),(R (R (R Z7040 u74 74) u82 82) u89 89),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4124,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z5075 u86 86),Z926,Z926⟩,⟨(R u48 (R u44 Z2243 44) 48),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R Z3224 u122 122),(R (R (R Z7499 u24 24) u88 88) u89 89),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z238 65),Z4464,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1361,Z5267,Z1361,Z1361⟩,⟨(R u113 Z2527 113),(R Z6568 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨(R u1 Z414 1),(R Z4752 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5462,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2695,Z6881,Z2695,Z2695⟩,Z3644⟩,⟨⟨Z706,(R Z4944 u86 86),Z706,Z706⟩,⟨(R u104 Z2004 104),Z5840,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),(R (R Z7101 u74 74) u89 89),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4184,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z5140,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2328,Z6256,Z2328,Z2328⟩,⟨(R u127 Z3257 127),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z275,Z4528,Z275,Z275⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5306,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2543 49),(R Z6710 u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨(R u15 Z513 15),(R Z4791 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1789 u36 36),Z5690,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,(R (R Z6918 u24 24) u88 88),Z2755,Z2755⟩,Z3688⟩,⟨⟨(R u79 Z744 79),Z4989,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2113,Z5968,Z2113,Z2113⟩,⟨(R u63 Z3037 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3915⟩⟩,⟨⟨⟨Z158,(R Z4272 u86 86),Z158,Z158⟩,⟨(R Z1070 u86 86),Z5177,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2358,(R (R Z6368 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7606 u89 89),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4612 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1529 94),(R Z5366 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2597 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3539⟩,⟨⟨Z565,Z4886,Z565,Z565⟩,⟨Z1874,Z5736,Z1874,Z1874⟩,⟨(R (R Z2805 u86 86) u102 102),Z6995,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3760⟩,⟨⟨(R u15 Z761 15),(R Z5024 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2145,(R (R Z6046 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u92 Z3115 92),(R Z7261 u82 82),(R u92 Z3115 92),(R u92 Z3115 92)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4086 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5056,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2197 44),(R Z6132 u74 74),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3199 u30 30),(R (R Z7401 u24 24) u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z194,Z4344,Z194,Z194⟩,⟨(R Z1177 u88 88),(R Z5206 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6434 u89 89),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3341,(R Z7768 u122 122),Z3341,Z3341⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4706,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5405 u86 86),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R Z2673 u36 36),(R Z6810 u89 89),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3616⟩,⟨⟨Z669,Z4926,Z669,Z669⟩,⟨Z1944,(R Z5809 u102 102),Z1944,Z1944⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7058 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4138,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,(R Z5080 u86 86),Z949,Z949⟩,⟨(R u44 Z2252 44),(R Z6196 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3238 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z249,Z4484,Z249,Z249⟩,⟨(R u92 Z1375 92),(R Z5280 u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2531 113),Z6588,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3413⟩,⟨⟨(R u65 Z447 65),(R Z4768 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1734 u36 36),Z5489,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6893 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩,⟨⟨(R u94 Z713 94),(R Z4949 u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z2029,Z5851,Z2029,Z2029⟩,⟨Z2971,(R Z7129 u74 74),Z2971,Z2971⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4190 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1005 92),Z5147,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2342,(R Z6292 u122 122),Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4536,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u92 Z1438 92),(R Z5315 u86 86),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u49 Z2547 49),Z6716,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3491⟩,⟨⟨(R u15 Z525 15),Z4806,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5718 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2769,(R Z6933 u89 89),Z2769,Z2769⟩,Z3704⟩,⟨⟨(R u79 Z748 79),Z5000,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2130,(R Z5978 u89 89),Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3955⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4284 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1075,Z5184,Z1075,Z1075⟩,⟨(R u48 Z2362 48),(R (R Z6380 u24 24) u88 88),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3295 127),(R Z7619 u89 89),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4624,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1536 94),(R Z5372 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2610 49),(R Z6761 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3553⟩,⟨⟨(R u92 Z599 92),Z4897,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1911,Z5745,Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z7001,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3764⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5029,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u44 Z2149 44),Z6064,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3127 63),(R Z7287 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z886 u26 26),Z5065,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2230,(R Z6154 u74 74),Z2230,Z2230⟩,⟨(R Z3203 u30 30),(R (R Z7409 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u1 Z213 1),Z4362,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,(R Z5249 u102 102),Z1247,Z1247⟩,⟨(R u49 Z2514 49),(R (R Z6446 u89 89) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z7805,Z3357,Z3357⟩⟩,⟨⟨Z390,(R Z4735 u86 86),Z390,Z390⟩,⟨Z1659,(R Z5411 u86 86),Z1659,Z1659⟩,⟨(R u100 Z2683 100),(R (R Z6817 u89 89) u122 122),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3620⟩,⟨⟨Z684,Z4931,Z684,Z684⟩,⟨(R Z1950 u40 40),(R Z5816 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2899 104),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4154 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z966,(R Z5085 u86 86),Z966,Z966⟩,⟨Z2295,(R Z6212 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z261,Z4510,Z261,Z261⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5285,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2535 113),Z6622,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3434⟩,⟨⟨Z472,Z4778,Z472,Z472⟩,⟨(R u100 Z1752 100),Z5497,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2733 113),(R Z6902 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3670⟩,⟨⟨(R u15 Z728 15),(R Z4957 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5856,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2988 u26 26),(R Z7135 u74 74),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4218 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R Z5160 u102 102),Z1023,Z1023⟩,⟨Z2347,Z6318,Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨Z1447,(R Z5325 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2551 49),Z6727,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3498⟩,⟨⟨(R u79 Z544 79),Z4857,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5723 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2778,(R (R Z6950 u24 24) u88 88),Z2778,Z2778⟩,Z3733⟩,⟨⟨(R u79 Z752 79),Z5006,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2135,Z6006,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R (R Z7219 u82 82) u89 89),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3978⟩⟩,⟨⟨⟨Z175,(R Z4302 u86 86),Z175,Z175⟩,⟨Z1095,Z5191,Z1095,Z1095⟩,⟨Z2368,(R (R Z6390 u24 24) u88 88),Z2368,Z2368⟩,⟨Z3317,(R (R Z7629 u89 89) u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z343 79),Z4652,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5385 u86 86) u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2632 113),(R Z6780 u89 89),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨(R u15 Z622 15),Z4909,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1920 u102 102),(R Z5789 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z7010,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩,⟨⟨(R u79 Z785 79),Z5036,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2153,Z6090,Z2153,Z2153⟩,⟨(R u127 Z3151 127),(R (R Z7292 u82 82) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5070,Z917,Z917⟩,⟨(R Z2237 u108 108),(R Z6172 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3217,(R (R (R Z7493 u24 24) u88 88) u89 89),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z227 65),Z4426,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1260 u26 26),Z5261,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2522 49),Z6548,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3378,Z7815,Z3378,Z3378⟩⟩,⟨⟨(R Z400 u88 88),Z4744,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2690 100),Z6860,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3637⟩,⟨⟨(R Z694 u30 30),(R Z4937 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5822,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u49 Z2917 49),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4170,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,Z5094,Z973,Z973⟩,⟨(R Z2318 u47 47),(R (R Z6232 u82 82) u122 122),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3253 127),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z270,(R Z4520 u102 102),Z270,Z270⟩,⟨(R u92 Z1429 92),Z5296,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2539 113),Z6666,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3458⟩,⟨⟨(R Z483 u26 26),Z4783,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1765,(R Z5618 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6913 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨(R u15 Z738 15),Z4965,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2107,Z5872,Z2107,Z2107⟩,⟨Z3018,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3018,Z3018⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4254 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1032,Z5172,Z1032,Z1032⟩,⟨(R u48 Z2351 48),(R (R (R Z6352 u24 24) u88 88) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7599 u89 89),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4592 u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1481 94),(R Z5352 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R (R Z6734 u24 24) u74 74) u88 88),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3524⟩,⟨⟨(R u79 Z555 79),(R Z4874 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5730,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2801 u86 86),(R (R Z6957 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3741⟩,⟨⟨(R u79 Z757 79),Z5011,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z2139 44),(R Z6026 u122 122),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u44 Z3083 44),(R Z7249 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩,Z4002⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4308 u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1153 u24 24),(R Z5196 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2393,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2393,Z2393⟩,⟨Z3321,Z7742,Z3321,Z3321⟩⟩,⟨⟨Z353,Z4664,Z353,Z353⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5390 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3591⟩,⟨⟨(R u79 Z645 79),Z4915,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1930,(R Z5797 u102 102),Z1930,Z1930⟩,⟨(R u127 Z2850 127),Z7031,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3797⟩,⟨⟨(R u79 Z792 79),Z5042,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2167,(R (R Z6102 u74 74) u82 82),Z2167,Z2167⟩,⟨(R u127 Z3162 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4060 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26842 ok26842)
