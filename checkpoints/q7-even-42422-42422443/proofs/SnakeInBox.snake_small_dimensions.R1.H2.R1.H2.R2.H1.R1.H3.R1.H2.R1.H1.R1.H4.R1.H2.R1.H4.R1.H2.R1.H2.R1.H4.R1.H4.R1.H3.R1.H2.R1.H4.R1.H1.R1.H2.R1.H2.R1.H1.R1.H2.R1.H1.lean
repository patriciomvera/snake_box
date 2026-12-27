import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s35106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 1098959680724336660) (lf 57349)) (node (lf 990879889489084556) (lf 1008905282241593360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564859) (lf 7379562420672666271798) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 12818350140) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3293529) (lf 97862441107506) (lf 110511187370119)) (node (lf 127005875364007) (lf 1117015863091724312) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 1117024664016584816) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911055) (lf 122609103339594) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 878301993096364056) (lf 108858631045188) (lf 1187857)) (node (lf 11289920815357093109778) (lf 819754091852234792) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 44535523123217) (lf 945860934504169484) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306077753) (lf 801715507442368520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 837768497676632116) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 123157785034796) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1004423674323501094) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 945832893065166860) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1204363) (lf 3473719) (lf 91266444918822) (lf 1204363)) (node (lf 1826977) (lf 810731499300388888) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 1008911882130030650) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 134153237332028) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3260777) (lf 101160975892536) (lf 9597722763)) (node (lf 57728185999369) (lf 123155771654172) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 1004400582565707784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 115461539561554) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 878307490923020316) (lf 9002920943954426413126) (lf 5570207763)) (node (lf 64325524299827) (lf 123157785034792) (lf 64325524299827) (lf 64325524299827)) (node (lf 14698602707) (lf 1004393986301149204) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 74772159954952) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 927848738104918074) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974297) (lf 1117004865827602476) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 105014769680426) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 8117477196528920117260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 828755795830571050) (lf 10000343173)) (node (lf 4362346521) (lf 123155503218712) (lf 4362346521) (lf 4362346521)) (node (lf 98530627489893313900199942) (lf 1080987068757049408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 14965997636) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217805837) (lf 3375481) (lf 990893080071340088) (lf 42334217805837)) (node (lf 4094009387) (lf 7527136358968959959068) (lf 4094009387) (lf 4094009387)) (node (lf 44535388921925) (lf 1004418174752014344) (lf 44535388921925) (lf 44535388921925)) (node (lf 1675403390463279156) (lf 1098999268176199772) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 29139004465171) (lf 15032934440) (lf 120953259130960) (lf 29139004465171)) (node (lf 101167217918100) (lf 1080977167783411752) (lf 101167217918100) (lf 101167217918100)) (node (lf 16376365204) (lf 122605479264276) (lf 16376365204) (lf 16376365204)) (node (lf 17248985309) (lf 666609716033650700) (lf 17248985309) (lf 17248985309))) (node (node (lf 10537361555) (lf 123158725419080) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 7527172397661583638574) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 891817741525762098) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 765693307493105684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 93465468338218) (lf 13356032135)) (node (lf 3020234757) (lf 1008908581313396760) (lf 3020234757) (lf 3020234757)) (node (lf 44535120453701) (lf 1008923977966075980) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175112397) (lf 990900776048754758) (lf 16175112397) (lf 16175112397))) (node (node (lf 1171471) (lf 89619861700624) (lf 111056580591676) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1080987066341130268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139655) (lf 860285394758287372) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 666607517010395144) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626117) (lf 113262784528428) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 837768490630152236) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 105014501015590) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105535) (lf 8117333081340843999244) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 136354475827320) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504365) (lf 9150449850652492824628) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 122607895019576) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 81369766526996) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 6789203551122010554406) (lf 155655)) (node (lf 270359) (lf 7527172381168909221904) (lf 270359) (lf 270359)) (node (lf 11806208975238779568160) (lf 7527172402059630149686) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 108858027065404) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3490139) (lf 1098976173398622258) (lf 110511187435657)) (node (lf 1035923583015338118) (lf 900805692213231644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646790) (lf 12818571332) (lf 1646790) (lf 1646790)) (node (lf 1974385) (lf 115461539381328) (lf 1974385) (lf 1974385))) (node (node (lf 10035389073414974177288) (lf 123156242300952) (lf 111057654333508) (lf 10035389073414974177288)) (node (lf 133602945179827) (lf 918833285130780712) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843418129) (lf 76972190007308) (lf 62127843418129) (lf 62127843418129)) (node (lf 113643749955258445950812216) (lf 828737103596027912) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 981883685752750132) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 918839882200645676) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191345281055680184474) (lf 1098969576328912934) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018081) (lf 891789696731480076) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3359035) (lf 91266444984358) (lf 1597587)) (node (lf 1826971) (lf 918817891967893528) (lf 1826971) (lf 1826971)) (node (lf 55530505183301) (lf 9150503897146556252218) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781959) (lf 108858027065412) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3375473) (lf 891813886658396216) (lf 11476787339)) (node (lf 58827026571307) (lf 6862999529118679597084) (lf 58827026571307) (lf 58827026571307)) (node (lf 129206509478091) (lf 122604673794056) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443662515) (lf 1098993765584724050) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 123156242333724) (lf 990900775847395398) (lf 5570453523)) (node (lf 4094107701) (lf 1080969471201902632) (lf 4094107701) (lf 4094107701)) (node (lf 14698569875) (lf 860288693830090772) (lf 14698569875) (lf 14698569875)) (node (lf 2056435) (lf 891787498916200456) (lf 2056435) (lf 2056435))) (node (node (lf 101715094446217) (lf 900827140743299136) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297241) (lf 1117010363385823276) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853149) (lf 105014769811498) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 76972793921548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 93463857561642) (lf 1006706695)) (node (lf 12953329821) (lf 6715425574329711493144) (lf 12953329821) (lf 12953329821)) (node (lf 127007486189767) (lf 1008918480139419720) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056427) (lf 12818645060) (lf 2056427) (lf 2056427))) (node (node (lf 112709673787531) (lf 3506553) (lf 115454224400444) (lf 112709673787531)) (node (lf 1351112876580225036) (lf 1008916278163341340) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 42336231399437) (lf 74773770788872) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007283) (lf 134148204068959) (lf 2007283) (lf 2007283))) (node (node (lf 10182836929063844724740) (lf 136347495456808) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134152768102548) (lf 1117012562409111592) (lf 134152768102548) (lf 134152768102548)) (node (lf 48934106488855) (lf 105013293416468) (lf 48934106488855) (lf 48934106488855)) (node (lf 1056887) (lf 747674507984289804) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 123158993854540) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 9150666020136072118318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827035) (lf 97862910869554) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 801722104512135188) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 828760193877082162) (lf 22541666230281)) (node (lf 1315106069726691332) (lf 9150449835259330035736) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 48933703852103) (lf 1117015866581385292) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 122608834904134) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 878307490117713936) (lf 120952453726268) (lf 5301739535)) (node (lf 16174817425) (lf 98959536521256) (lf 16174817425) (lf 16174817425)) (node (lf 131405532717255) (lf 1004403881369075724) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 6789149491433807593480) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641530511650192507012) (lf 119859854393388) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 927840484519739436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248486510664) (lf 122606687125542) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2056383) (lf 828739301277106188) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 6641530507245635469328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977629) (lf 7600977391653600460852) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 1004411580903374904) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 81369229721620) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 828753596807315494) (lf 1138821)) (node (lf 221199) (lf 9150503874056812068880) (lf 221199) (lf 221199)) (node (lf 11806492703664705568800) (lf 8043699250522946633782) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 14965932092) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3318163) (lf 101160438956088) (lf 900803497552822404)) (node (lf 2751782921) (lf 1116978477548240924) (lf 2751782921) (lf 2751782921)) (node (lf 13490503816) (lf 860268901815189512) (lf 13490503816) (lf 13490503816)) (node (lf 1657395039200723024) (lf 122610311200848) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9731956877) (lf 89620666974236) (lf 134148203872324) (lf 9731956877)) (node (lf 8929061901273753084066) (lf 900819985864507432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12396716465226540187664) (lf 1004423672578670604) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 136905775554745) (lf 74771354583048) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48932092846089) (lf 878304194132918326) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279119913) (lf 927851479636181036) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 122606955495466) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 76971720081420) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 990883183661285414) (lf 4630585349)) (node (lf 1564815) (lf 810731499300421656) (lf 1564815) (lf 1564815)) (node (lf 11953940559313576148996) (lf 1008916280579260480) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755017) (lf 122609103093828) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624500363) (lf 3506545) (lf 909828285704781880) (lf 13624500363)) (node (lf 10994736874783114616842) (lf 1008905283046899740) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410416439435) (lf 891817738707189768) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 12818645080) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 10939105320) (lf 111057654382666) (lf 14161191059)) (node (lf 4094074901) (lf 123158724673576) (lf 4094074901) (lf 4094074901)) (node (lf 14832787605) (lf 81370236289044) (lf 14832787605) (lf 14832787605)) (node (lf 16846315739) (lf 990866690986868744) (lf 16846315739) (lf 16846315739))) (node (node (lf 828750302635278484) (lf 981891934036115520) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136902151184537) (lf 1117024657037197356) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305037) (lf 1099000916034355242) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 1098955282677694476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 1098971775351881770) (lf 9597689991)) (node (lf 15100813465) (lf 1008905282778464280) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 1008923977697640520) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 134148203995204) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479126669) (lf 3416479) (lf 134148203774012) (lf 112710479126669)) (node (lf 11142328850567594852366) (lf 7896125283639350624284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140365) (lf 1099000913752653832) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712114357) (lf 6789032397843495747592) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876947) (lf 98960543219756) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 810743593928343596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 1098959680724262932) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007679) (lf 747674510937079820) (lf 1007679) (lf 1007679))) (node (node (lf 14698373275) (lf 123159664943190) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 7527091336166825705524) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709958095008) (lf 122607492595762) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473693) (lf 828743701202665492) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 97861904072754) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 9150485864056349065240) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1080987069696573518) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 122609103142986) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 120952453791804) (lf 11745239183)) (node (lf 131954281660560) (lf 109955994976296) (lf 131954281660560) (lf 131954281660560)) (node (lf 999912930287337614) (lf 105012756250636) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880247) (lf 747672310303211528) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 136352529055788) (lf 3691175955) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 837769590141796396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 105014501179430) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 828739303156154380) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230797) (lf 900799095143464976) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658630518499585720364) (lf 8855355988668131672116) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1876131) (lf 1004418177973239864) (lf 1876131) (lf 1876131)) (node (lf 3375401) (lf 891794095449096212) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 91264834306086) (lf 1138823)) (node (lf 1319067) (lf 1080987065535823888) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 1117015865104990262) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 122610311200828) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3309923) (lf 891813885987291192) (lf 1812045835)) (node (lf 57727112241161) (lf 864776894657429532) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033081278475) (lf 1004393985495842824) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105585) (lf 134155384815696) (lf 2105585) (lf 2105585))) (node (node (lf 10805715081) (lf 878301993364799516) (lf 134148203937860) (lf 10805715081)) (node (lf 1482805) (lf 1080963973643681832) (lf 1482805) (lf 1482805)) (node (lf 12470512453668972421186) (lf 1098983321835044876) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410315284664) (lf 990866690986704904) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84628054252196339615170568) (lf 123158390030390) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 1117002666804314156) (lf 66524816023577) (lf 66524816023577)) (node (lf 191321265094684) (lf 891817740988891178) (lf 191321265094684) (lf 191321265094684)) (node (lf 3219847) (lf 891789697402585100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 172037) (lf 3506497) (lf 801734196187250730) (lf 172037)) (node (lf 2214830105) (lf 900803493190008856) (lf 2214830105) (lf 2214830105)) (node (lf 56630687899719) (lf 9150503900445091135552) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500509225) (lf 115455096930372) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740152582149) (lf 3277173) (lf 1098979471933440056) (lf 24740152582149)) (node (lf 1053944579064422562) (lf 1008908581581832220) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634004080183119200394) (lf 105012487913480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1675405039932162148) (lf 134148203995224) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 14161240211) (lf 107215269134376) (lf 115455700910160) (lf 14161240211)) (node (lf 101716973740181) (lf 123158993141800) (lf 101716973740181) (lf 101716973740181)) (node (lf 14765670548) (lf 122605479165972) (lf 14765670548) (lf 14765670548)) (node (lf 16846119099) (lf 990866691792273416) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1116999922857476160) (lf 1269787) (lf 1269787)) (node (lf 1116994424628740248) (lf 7527082325669036064814) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 14832738461) (lf 122607492366386) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 747678906567671828) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 93465468239914) (lf 11208351879)) (node (lf 1368227) (lf 7527091320773662916632) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 9150666034429723279432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974507) (lf 122608834707526) (lf 1974507) (lf 1974507))) (node (node (lf 918813498284261508) (lf 3539327) (lf 108857557303356) (lf 918813498284261508)) (node (lf 16040452267) (lf 1008919576698273820) (lf 16040452267) (lf 16040452267)) (node (lf 13758980237) (lf 747674510333100044) (lf 13758980237) (lf 13758980237)) (node (lf 16443547829) (lf 630578719991365640) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 105564055535660) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669491) (lf 900815587817930796) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 860285396503117862) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 7453250294686092181516) (lf 2105595) (lf 2105595))) (node (node (lf 33537051025421) (lf 131956429054064) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004372998013082) (lf 1008908583192444980) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 122607492726834) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 891794094777925652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869320014209030) (lf 3178841) (lf 1098976173398392882) (lf 79791760605869320014209030)) (node (lf 10847144912193109426215) (lf 1008919576429838360) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 57730333745221) (lf 1080987070233444438) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194319) (lf 990902975072010314) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 107212584615960) (lf 134148204068924) (lf 11745222791)) (node (lf 32439284441139) (lf 131948911886376) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523156041) (lf 909832137485139980) (lf 44535523156041) (lf 44535523156041)) (node (lf 9150697582724241866934) (lf 765686707470549000) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282175639) (lf 864786796906020910) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813337) (lf 1116992771199516716) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357895706) (lf 105014501244966) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 76970377838604) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 900799095143497744) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 1008926175378751540) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 105015709335608) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 1098959680724140052) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 6789167522324991524902) (lf 90117)) (node (lf 990878240020267148) (lf 1008906381753237520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564855) (lf 7527136373262611120182) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 6375899196) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3342681) (lf 97863514849330) (lf 84122371432581)) (node (lf 127005875298439) (lf 85764860084252) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874249) (lf 105012756471820) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911023) (lf 1098989372571549770) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 837759151089598488) (lf 111056043720772) (lf 9346855575561)) (node (lf 11289920815357227327506) (lf 837768490630152232) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 62127843434513) (lf 945832893937762316) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528305946681) (lf 9002812823478508863496) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 900818886352986164) (lf 14429642887) (lf 14429642887)) (node (lf 31339772715033) (lf 1080966172666970156) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 105014501376038) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105569) (lf 76971720015884) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335435) (lf 3506487) (lf 1098969576328626214) (lf 1335435)) (node (lf 1269911) (lf 819738698689347608) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 9150449853951027707962) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 134148203995196) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3309929) (lf 990893079265837112) (lf 10403029131)) (node (lf 10920940896786378440712) (lf 1080949679992438812) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 99740291233316286277107722) (lf 860288693024784392) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577896691) (lf 115455701016658) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 918823944650850332) (lf 108857557385286) (lf 5570224147)) (node (lf 3557187605) (lf 900825483422728232) (lf 3557187605) (lf 3557187605)) (node (lf 16309215443) (lf 1004396185324437524) (lf 16309215443) (lf 16309215443)) (node (lf 8255332411) (lf 74772696825864) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715094462601) (lf 123157785894970) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297269) (lf 123159127375916) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810651) (lf 93464864423978) (lf 1810651) (lf 1810651)) (node (lf 3178761) (lf 909804097522712588) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 828755796904312874) (lf 10000375941)) (node (lf 4362346513) (lf 1080947480969183256) (lf 4362346513) (lf 4362346513)) (node (lf 98531217785703672605851654) (lf 1117015865776078912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 120959097602116) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 108856349327420) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 1008911880116764700) (lf 3020251149) (lf 3020251149)) (node (lf 51132727140427) (lf 122604674023432) (lf 51132727140427) (lf 51132727140427)) (node (lf 1675405039932047412) (lf 1098999263142862940) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 29139004497941) (lf 15033983016) (lf 134148204068944) (lf 29139004497941)) (node (lf 134152768102578) (lf 123159664312360) (lf 134152768102578) (lf 134152768102578)) (node (lf 1761367) (lf 1004418175557320724) (lf 1761367) (lf 1761367)) (node (lf 2105565) (lf 666609716570521612) (lf 2105565) (lf 2105565))) (node (node (lf 10537361547) (lf 123158725681224) (lf 10537361547) (lf 10537361547)) (node (lf 67624059232299) (lf 1008916279371300910) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 1004411580500721714) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 801722101559345172) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 828760191998033970) (lf 7305658333200028598407)) (node (lf 6778363945) (lf 7379562404179991855128) (lf 6778363945) (lf 6778363945)) (node (lf 48933166964805) (lf 1008926176989364300) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974477) (lf 1004423676470984774) (lf 1974477) (lf 1974477))) (node (node (lf 1140973579) (lf 810737552788455440) (lf 990902974870536252) (lf 1140973579)) (node (lf 12953444497) (lf 1117015863360159772) (lf 12953444497) (lf 12953444497)) (node (lf 61028197523471) (lf 801717705861644300) (lf 61028197523471) (lf 61028197523471)) (node (lf 8121147447) (lf 666607518621007880) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 117658683621420) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 864790088797028396) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106505241) (lf 122606687060006) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056439) (lf 765688909446594572) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 684626311150501904) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504349) (lf 7896107282434980642868) (lf 33539064504349) (lf 33539064504349)) (node (lf 843843) (lf 105015709040696) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 990873288056471572) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 828753594928267302) (lf 155659)) (node (lf 270351) (lf 1008916277358034960) (lf 270351) (lf 270351)) (node (lf 11806492703664705601592) (lf 1008916279908171830) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 122608834625596) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 3195229) (lf 1098976173398753330) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 918820090991149084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490503816) (lf 12818645087) (lf 13490503816) (lf 13490503816)) (node (lf 13577380161132323209296) (lf 122609640030288) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728588) (lf 123158389784600) (lf 5906235460) (lf 10035389081661512728588)) (node (lf 102816485367955) (lf 123157382332456) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843385361) (lf 122604942458892) (lf 62127843385361) (lf 62127843385361)) (node (lf 113643491687329514818043960) (lf 828737104132898824) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31337759285257) (lf 123157383241780) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 123158187737132) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675162) (lf 1099000915765919782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 909804095509397516) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 1098969576328691750) (lf 7158066364012550996100)) (node (lf 1237135) (lf 123155503185944) (lf 1237135) (lf 1237135)) (node (lf 11953940561512800755778) (lf 1008923976758116410) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577781927) (lf 122608834625604) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3441009) (lf 891813887195267128) (lf 13624270987)) (node (lf 58827831894059) (lf 7084360458003596869660) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455051) (lf 105012487815176) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880275) (lf 1099000918718709842) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 123158389817372) (lf 108858631192646) (lf 10134659219)) (node (lf 64325524332597) (lf 1116998268757737512) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605361344659) (lf 1004403881905946644) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056427) (lf 891787499989942280) (lf 2056427) (lf 2056427))) (node (node (lf 101715631349897) (lf 918839888039215168) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288703129) (lf 123159932780588) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 122606955855914) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 1098955282677628940) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 93464394432554) (lf 2617319431)) (node (lf 15100813469) (lf 7084360455804573614104) (lf 15100813469) (lf 15100813469)) (node (lf 113812943986823) (lf 8855355999663247949896) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925323) (lf 6980100164) (lf 1925323) (lf 1925323))) (node (node (lf 112710479093899) (lf 3539321) (lf 5906137148) (lf 112710479093899)) (node (lf 1433647) (lf 8855337961075482624028) (lf 1433647) (lf 1433647)) (node (lf 51132458688525) (lf 122604674154504) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662517) (lf 134155384815720) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836931262867980292) (lf 136352529055784) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 131956428636200) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 81370840555540) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056879) (lf 747674508521160716) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 123158994116684) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 6863008549512073887796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 122607492530226) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 9002812830075578630164) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 828760194950823986) (lf 40133852274697)) (node (lf 1315106070263562244) (lf 7527172385566955733016) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 57729796874311) (lf 9150666036628746534988) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584211051) (lf 1098987173548294214) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301985295) (lf 918823943845543952) (lf 6979977276) (lf 5301985295)) (node (lf 12886327440) (lf 100059182366760) (lf 12886327440) (lf 12886327440)) (node (lf 113813078204559) (lf 105012756185100) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 747672308961034248) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 15033720876) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 981883680853491756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854838808) (lf 1004411579695415334) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2023663) (lf 828739301813977100) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 7379400270195359711248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 7896125296833490157620) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 1004413779926663224) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 81369766592532) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 828753597881057318) (lf 1204357)) (node (lf 188431) (lf 1008919575892967440) (lf 188431) (lf 188431)) (node (lf 12953526433) (lf 1008919578443104310) (lf 12953526433) (lf 12953526433)) (node (lf 958565) (lf 115455096930364) (lf 958565) (lf 958565))) (node (node (lf 900803498022609030) (lf 3514795) (lf 101160975827000) (lf 900803498022609030)) (node (lf 7046766631) (lf 810733698323677212) (lf 7046766631) (lf 7046766631)) (node (lf 1646728) (lf 1004384089891045384) (lf 1646728) (lf 1646728)) (node (lf 13577380161132323209296) (lf 12818645072) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956873) (lf 89620667007004) (lf 115454627168324) (lf 9731956873)) (node (lf 8929043885775664726162) (lf 918834384642424872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 105012756545548) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 891787497708158984) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84626873552489231146975240) (lf 878307492667850806) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279119897) (lf 963880277192015916) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398229021) (lf 105014769516586) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 990868890010025996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 91266445082662) (lf 1409392645)) (node (lf 1826959) (lf 819738698689380376) (lf 1826959) (lf 1826959)) (node (lf 11953940561512599404548) (lf 9150485886046581620800) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642313) (lf 12818448452) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 101160975990840) (lf 7453250302387237781643)) (node (lf 10994736881380184383498) (lf 7084387479601361141788) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 129206509461643) (lf 1004411577682149384) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 6980100184) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 95668450738216) (lf 1098989367538090058) (lf 12013723795)) (node (lf 7852236853) (lf 1080973869248479272) (lf 7852236853) (lf 7852236853)) (node (lf 16443400341) (lf 122605479100436) (lf 16443400341) (lf 16443400341)) (node (lf 16846315707) (lf 74773770665992) (lf 16846315707) (lf 16846315707))) (node (node (lf 828746454143238280) (lf 123158188548160) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495992472) (lf 6715425586424339398702) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709890863261) (lf 860288695843356722) (lf 123709890863261) (lf 123709890863261)) (node (lf 3326221) (lf 1098955282677825548) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 909820588183814186) (lf 10134560903)) (node (lf 12953329809) (lf 9150395792063801491480) (lf 12953329809) (lf 12953329809)) (node (lf 118211393151111) (lf 1008926176720928840) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 134155384815684) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479093893) (lf 3359103) (lf 909835981346619452) (lf 112710479093893)) (node (lf 11142328850567594819598) (lf 1008918477186629660) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 860268902083624972) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712114405) (lf 630578718649188360) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 107214463729708) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 819750793317302316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1099000914557960212) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 765688906493804556) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 123159665205334) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855786745484361882) (lf 9150404814656219037748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 990896933328093234) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 828743702276407316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 97862440943666) (lf 79791760533807327459983364)) (node (lf 30239321546759) (lf 1008918476918194200) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933703852101) (lf 1117015866715603022) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449731119) (lf 1004418179181199434) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 734172511369134104) (lf 6980042812) (lf 13892722831)) (node (lf 131954281660560) (lf 112155286667304) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998050958) (lf 76972189843468) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781975) (lf 747672310840082440) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 878301994572759086) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 864791188308672556) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 122606687223846) (lf 67626072694859) (lf 67626072694859)) (node (lf 1958079) (lf 8117396131735627300876) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 918813493921382416) (lf 88521223348365) (lf 88521223348365)) (node (lf 11658617006051033448476) (lf 8043708256622689763380) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1925351) (lf 105015709204536) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 81369766690836) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 945847186716327974) (lf 1204359)) (node (lf 1319063) (lf 1117015862554853392) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 9150666024534118629430) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 12818645052) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3342691) (lf 909828284765208632) (lf 2885787659)) (node (lf 3825541129) (lf 900805692213264412) (lf 3825541129) (lf 3825541129)) (node (lf 58829979607051) (lf 860280996443275272) (lf 58829979607051) (lf 58829979607051)) (node (lf 1990771) (lf 122609640079442) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 837759151358033948) (lf 134148204068932) (lf 720655664502898824)) (node (lf 3825639475) (lf 1116992771199516712) (lf 3825639475) (lf 3825639475)) (node (lf 12470404365078690807826) (lf 1098955282677751820) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905708437688) (lf 74773770502152) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84628054252200188107210760) (lf 1116992774085738550) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279021593) (lf 927853678659469356) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567303803656044572) (lf 1004411579963850794) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3252619) (lf 891789699013197836) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 828755793951522858) (lf 4630683653)) (node (lf 2214830097) (lf 918817891967926296) (lf 2214830097) (lf 2214830097)) (node (lf 47833655336967) (lf 1008919579114192960) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807456308923179341512744) (lf 122609640030276) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740957921293) (lf 3309941) (lf 990893079266000952) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 8855274910680699322396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058123378647646346) (lf 122604673957896) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13724918087124272316468) (lf 134155384815704) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161436819) (lf 109964249595944) (lf 120952453791824) (lf 14161436819)) (node (lf 134702591025331) (lf 1080976068271767592) (lf 134702591025331) (lf 134702591025331)) (node (lf 134155184259220) (lf 1004411578487455764) (lf 134155184259220) (lf 134155184259220)) (node (lf 2056437) (lf 1098953083654569992) (lf 2056437) (lf 2056437))) (node (node (lf 3959660571) (lf 927851487487967304) (lf 3959660571) (lf 3959660571)) (node (lf 1116998273120780440) (lf 1008905284254859310) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810589) (lf 105015306387506) (lf 1810589) (lf 1810589)) (node (lf 3490065) (lf 747678907372978196) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 891806191687614506) (lf 13355835527)) (node (lf 1400995) (lf 1008906382290108440) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 8043708269816829296716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175161549) (lf 1004418178912763974) (lf 16175161549) (lf 16175161549))) (node (node (lf 918820095555379338) (lf 734172510832263184) (lf 108858631045180) (lf 918820095555379338)) (node (lf 11745419407) (lf 9150512887853136592924) (lf 11745419407) (lf 11745419407)) (node (lf 14832738445) (lf 1004393985764278284) (lf 14832738445) (lf 14832738445)) (node (lf 2007221) (lf 630578720528236552) (lf 2007221) (lf 2007221))) (node (node (lf 10537345173) (lf 109962102112300) (lf 10537345173) (lf 10537345173)) (node (lf 101717107859607) (lf 123156979630124) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1004400584578973734) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 765688907835981836) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569883) (lf 131956429316208) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026805) (lf 7379562419573154644020) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 1098983324385181746) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 909808493555843092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014209028) (lf 3211609) (lf 97861904138290) (lf 79791760605869320014209028)) (node (lf 10847144907794660253702) (lf 1008923974476415000) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 48933166948361) (lf 1117015867252473942) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194287) (lf 1004423676739420234) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 810737553325326360) (lf 909835981346619460) (lf 13892706439)) (node (lf 32439284424723) (lf 136347495268392) (lf 32439284424723) (lf 32439284424723)) (node (lf 62127843434573) (lf 909804096918732812) (lf 62127843434573) (lf 62127843434573)) (node (lf 2039929) (lf 765686708007419912) (lf 2039929) (lf 2039929))) (node (node (lf 14429659287) (lf 123156980588590) (lf 14429659287) (lf 14429659287)) (node (lf 66524279136309) (lf 864793387331960876) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 91265841168422) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034753) (lf 891789696731414540) (lf 8658034753) (lf 8658034753))) (node (node (lf 720662262378037388) (lf 123154966347792) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516151) (lf 1080987067951743028) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 122607895380024) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 990873288056700948) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 765703200144965670) (lf 155653)) (node (lf 990879889489035404) (lf 1008908580776525840) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564847) (lf 1008911881861595190) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 14965833788) (lf 1597603) (lf 1597603))) (node (node (lf 110510650499205) (lf 3359067) (lf 1098976173398556722) (lf 110510650499205)) (node (lf 819750800901554310) (lf 810733698323644444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 122606687084582) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040714415) (lf 1098989367538212938) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361882121) (lf 878307490654584856) (lf 111056580591684) (lf 44531361882121)) (node (lf 102816619602099) (lf 864790088797028392) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843418185) (lf 1004418175020449804) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926621024345) (lf 828737102253850632) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14429905047) (lf 900827139937992756) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 1116994970222805036) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 122606687420454) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105537) (lf 990868890009960460) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597579) (lf 3522871) (lf 909818389160558630) (lf 1597579)) (node (lf 1269903) (lf 864774695634141208) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 1008916280176607290) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 134155384815676) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3342697) (lf 101162049634360) (lf 11476770955)) (node (lf 1400875) (lf 1116978477548273692) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1004403881100640264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 122609640210514) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422773267) (lf 918841536836894748) (lf 990900775847329862) (lf 3422773267)) (node (lf 7852171315) (lf 918839882200645672) (lf 7852171315) (lf 7852171315)) (node (lf 14430134419) (lf 860285395295158292) (lf 14430134419) (lf 14430134419)) (node (lf 8255266875) (lf 74773770567688) (lf 8255266875) (lf 8255266875))) (node (node (lf 88520954912905) (lf 123158390063162) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719513) (lf 1080977167783411756) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 122606955724842) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 76971720179724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 81373256810629) (lf 3260741) (lf 93463052255274) (lf 81373256810629)) (node (lf 10805813401) (lf 1116976278525018136) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821732469624815622) (lf 7600977402648716738632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 120952655151172) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 111055641018428) (lf 81000834017453136196747268)) (node (lf 33538124898317) (lf 9150449837458353291292) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921869) (lf 1004423672310235144) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712114419) (lf 1099000919389798492) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182728842672787832836) (lf 131954482479144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1098979476296319124) (lf 1117010363385823272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106587207) (lf 122605479329812) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007261) (lf 6272640659568023879692) (lf 2007261) (lf 2007261))) (node (node (lf 12550643867) (lf 1080973874818842696) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 8855337970971087274030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1004413779524010034) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 801722102901522452) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3244369) (lf 828760192534904882) (lf 1122313)) (node (lf 1315079681447624708) (lf 7527136356769936703512) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 57729259987013) (lf 9150566957436944203852) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876173) (lf 108864469794886) (lf 1876173) (lf 1876173))) (node (node (lf 1140973575) (lf 819744752043212816) (lf 111057654333500) (lf 1140973575)) (node (lf 16174817455) (lf 9150666010240467468316) (lf 16174817455) (lf 16174817455)) (node (lf 100949364644900102929465358) (lf 1004400582834143244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 6272640657369000624136) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 117660831105068) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418967) (lf 900818886352863276) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882073) (lf 105014501081126) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056431) (lf 6789203536828359393292) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 7526956208386795044880) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 1008916279773954100) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 101161445654584) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 81370840268820) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162419) (lf 828753595465138214) (lf 9518817189505810874372)) (node (lf 778273) (lf 9150485859658302554128) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 8855337975369133785142) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 111057050353724) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3244381) (lf 101159633649720) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 123155771621404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490503816) (lf 860264503768612872) (lf 13490503816) (lf 13490503816)) (node (lf 1657395039200723048) (lf 12818514000) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035389081661512728584) (lf 1116982327987077144) (lf 120952453726276) (lf 10035389081661512728584)) (node (lf 133602945163411) (lf 1080962874132037672) (lf 133602945163411) (lf 133602945163411)) (node (lf 12396716465226540220488) (lf 990896930777956364) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 113643749955258445145505848) (lf 828737105206640648) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945329673) (lf 123158390014004) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524816023605) (lf 1116998268757737516) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 860285396771553322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 76971183210508) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3277117) (lf 909818389563260966) (lf 1089541)) (node (lf 1564823) (lf 1116976278524985368) (lf 1564823) (lf 1564823)) (node (lf 11953832472922519257092) (lf 1080987068354396218) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15503777959) (lf 111063492804676) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3457393) (lf 891813888269008952) (lf 11476885643)) (node (lf 10994520702001000833034) (lf 7379508363183486566428) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410282221707) (lf 74773166587912) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880243) (lf 120952655151192) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 111056580640842) (lf 10403094675)) (node (lf 3825639445) (lf 918844280247222312) (lf 3825639445) (lf 3825639445)) (node (lf 8929206034056095482002) (lf 81368088805396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056411) (lf 909801898499457032) (lf 2056411) (lf 2056411))) (node (node (lf 6789122479188201341064) (lf 918841539252813888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184565) (lf 131956428636204) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843421) (lf 1098983323848310826) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 990868890010189836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 990885382684377130) (lf 4764803079)) (node (lf 10805780625) (lf 7379508360984463310872) (lf 10805780625) (lf 10805780625)) (node (lf 127008023060679) (lf 9150503904843137646664) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925291) (lf 14966128708) (lf 1925291) (lf 1925291))) (node (node (lf 86321394720901) (lf 3187075) (lf 120952453627964) (lf 86321394720901)) (node (lf 11142112669538808283150) (lf 9150485866255372320796) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132727140421) (lf 1098983321566609416) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712114405) (lf 6124949611188743929864) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836931263069331460) (lf 95668450738220) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339772796967) (lf 136354475212840) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 122605479460884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056863) (lf 7453232280287582666764) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 123159128072270) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 7084369478396991160372) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 1004418177570586674) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 828743699323617300) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 9002839868166017318962) (lf 40134926016521)) (node (lf 1315106070263595012) (lf 1008916277894905880) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 44535120453641) (lf 1008923978100293710) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584211047) (lf 1098987168514957382) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956875) (lf 123156242235408) (lf 134148203872316) (lf 9731956875)) (node (lf 16107700398) (lf 102258474057768) (lf 16107700398) (lf 16107700398)) (node (lf 131405532717199) (lf 76972189777932) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130743) (lf 747672309497905160) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 15033983020) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 123157382332460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248486395928) (lf 909832139229970470) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2023647) (lf 7453313345080875483148) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 9150287701274697891856) (lf 86322065875085) (lf 86322065875085)) (node (lf 33538661785629) (lf 8043699249423435006004) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990885) (lf 105015709139000) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 81370840334356) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 9002839861568947552294) (lf 1335429)) (node (lf 778255) (lf 1008923973939544080) (lf 778255) (lf 778255)) (node (lf 17248559289) (lf 1008923976489680950) (lf 17248559289) (lf 17248559289)) (node (lf 827461) (lf 122609640030268) (lf 827461) (lf 827461))) (node (node (lf 900803498022609028) (lf 3162467) (lf 101162049568824) (lf 900803498022609028)) (node (lf 31338833174537) (lf 819740897712635932) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033081294923) (lf 860278797419986952) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200673872) (lf 14966128720) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 9731940489) (lf 810737553593761820) (lf 120952453791812) (lf 9731940489)) (node (lf 8929061900174174208146) (lf 927841584031383592) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63228026216531) (lf 76972794044428) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200477940) (lf 74772159889416) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84628054144109948558278664) (lf 900827140072210486) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35737953443865) (lf 123158724673580) (lf 35737953443865) (lf 35737953443865)) (node (lf 191321265094732) (lf 93464864260138) (lf 191321265094732) (lf 191321265094732)) (node (lf 3187075) (lf 76972793823244) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106501) (lf 3440961) (lf 91266445148198) (lf 106501)) (node (lf 8191210140627507527822) (lf 837753097467297816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 1008918479602548800) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 14965932100) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3178869) (lf 990893079265935416) (lf 1155085)) (node (lf 102816082649227) (lf 7379535384781250838556) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478226456770) (lf 909832137216704520) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224480056519836713138) (lf 14966128728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 102265520603176) (lf 990902974870650954) (lf 14161207443)) (node (lf 7852171285) (lf 1117002666804314152) (lf 7852171285) (lf 7852171285)) (node (lf 16443482261) (lf 105013293121556) (lf 16443482261) (lf 16443482261)) (node (lf 16846250203) (lf 945830694444744712) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635278472) (lf 123158390112320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1116998273120780468) (lf 7084360467899201519662) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101304989) (lf 1004403883919212594) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 6567788569145960087572) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 93463857627178) (lf 11208302727)) (node (lf 15100813457) (lf 7084369463003828371480) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489772093634) (lf 1080987069293920328) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 1004413780866187334) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3383707) (lf 108857020432444) (lf 702640716170477700)) (node (lf 11745452199) (lf 8855355975473992138780) (lf 11745452199) (lf 11745452199)) (node (lf 14832738507) (lf 1004384090159480844) (lf 14832738507) (lf 14832738507)) (node (lf 16712114357) (lf 7305541231908302716936) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147925139) (lf 100066497314860) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 837765192095219756) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 860280998456541222) (lf 135804116066455) (lf 135804116066455)) (node (lf 909407) (lf 765688907030675468) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 123159933378650) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078634) (lf 7084387492795500675124) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564941984) (lf 1004423675128807474) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 9002839851673342902292) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 990889780730888242) (lf 79791760605864921497911300)) (node (lf 30239724199943) (lf 8855355973274968883224) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 1008926177660452950) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194347) (lf 111057050468426) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 107212584583192) (lf 134148203937852) (lf 11745222795)) (node (lf 16107700368) (lf 113254932512808) (lf 16107700368) (lf 16107700368)) (node (lf 1071978770998018190) (lf 122604942295052) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781943) (lf 8117315064743311228936) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 837765199141748782) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558581) (lf 123157516566572) (lf 35737953558581) (lf 35737953558581)) (node (lf 104575551798932480008470554) (lf 945860936248999974) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445859000902036996286) (lf 828739304229896204) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682645) (lf 123154966315024) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 1008919578308886580) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 122607895248952) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 990873288056635412) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 91265371176998) (lf 1335431)) (node (lf 1319055) (lf 1008892088638734360) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 7379562422871689527354) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 6980100156) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033271307) (lf 3178857) (lf 101160439021624) (lf 5033271307)) (node (lf 7046897705) (lf 918820090991181852) (lf 7046897705) (lf 7046897705)) (node (lf 99740291233317385855918146) (lf 1004396184519131144) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679251) (lf 990907373118521426) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 878304192388087836) (lf 7748542346939895201862) (lf 1204243)) (node (lf 4094074931) (lf 900822184887795752) (lf 4094074931) (lf 4094074931)) (node (lf 12470512451469747699730) (lf 1099000914021089292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140754200477880) (lf 1098953083654209544) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84628054252200188107194376) (lf 1116999922186387510) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94300641436780481642561560) (lf 963882476215304236) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1567303803656044572) (lf 1004413778987139114) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3285391) (lf 909804095912099852) (lf 3285391) (lf 3285391)))) (node (node (node (lf 565253) (lf 3547567) (lf 828755794488393770) (lf 565253)) (node (lf 4362346525) (lf 927825091356885016) (lf 4362346525) (lf 4362346525)) (node (lf 47834057990151) (lf 1008923977160769600) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751456828358694338600) (lf 12818513988) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 42333143965709) (lf 3342709) (lf 101162049798200) (lf 42333143965709)) (node (lf 1053944578863022218) (lf 9150422815860589019164) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 945860934235734024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675405039932162100) (lf 120953259155548) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 7748434236364146507923) (lf 119859854393384) (lf 6980042832) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 1117004865827602472) (lf 134702322573461) (lf 134702322573461)) (node (lf 16376283284) (lf 1004413777510744084) (lf 16376283284) (lf 16376283284)) (node (lf 2056413) (lf 6789068428839538032652) (lf 2056413) (lf 2056413))) (node (node (lf 6107144219) (lf 963880282359513160) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120764056) (lf 1008906383766503470) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 14832738461) (lf 97862910771250) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 6789167512429386874900) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 93464394596394) (lf 11208417415)) (node (lf 1466531) (lf 8855256894083166552088) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 1008919579919499340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925325) (lf 108858027212870) (lf 1925325) (lf 1925325))) (node (node (lf 918820095354028164) (lf 878287698908119056) (lf 111056043720764) (lf 918820095354028164)) (node (lf 16040452263) (lf 1008926173768138780) (lf 16040452263) (lf 16040452263)) (node (lf 120960038027404) (lf 860280996711710732) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023543) (lf 630578721601978376) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 109955995164716) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 1080959575597105196) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 860288695038050342) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 7748398199865981878284) (lf 2105583) (lf 2105583))) (node (node (lf 51129505521685) (lf 136354475565176) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026797) (lf 7527136372163099492404) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 1099000916571226162) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 81369229656084) (lf 3522847) (lf 3522847)))) (node (node (node (lf 84122371432583) (lf 3227993) (lf 97862441009202) (lf 84122371432583)) (node (lf 10847144912192706764806) (lf 1008926173499703320) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57729259970569) (lf 1080987070501879898) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943823) (lf 111063493050442) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 878300893584719896) (lf 108857020432452) (lf 13892968591)) (node (lf 63225878470707) (lf 900815587817930792) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523155985) (lf 1004413776973873164) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926621122665) (lf 765686708812726280) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282159251) (lf 123158389964846) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558569) (lf 900822184887795756) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139091) (lf 122606687289382) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969217) (lf 909804095509331980) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 1116971880478507024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 1117015864970772532) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1098983324787834936) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 81370840498196) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 765703203097755686) (lf 90119)) (node (lf 270363) (lf 1008911879311458320) (lf 270363) (lf 270363)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 108864469516348) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3391835) (lf 97863514914866) (lf 110511187370117)) (node (lf 1035927981531652258) (lf 837755296490520604) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99135754527527676485877768) (lf 14965792828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855513644349823500462) (lf 1099000918181838922) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 900827138058944536) (lf 990902974870536260) (lf 10035172900632860393480)) (node (lf 100617462112403) (lf 900818886352863272) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535388905489) (lf 105012756414476) (lf 44535388905489) (lf 44535388905489)) (node (lf 66527500640313) (lf 828737102790721544) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7896026202252887867526) (lf 963869287243235380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136281) (lf 900825483422728236) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 1098983323579875366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018097) (lf 76972793757708) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3211577) (lf 91264834371622) (lf 1335443)) (node (lf 1564827) (lf 900803493189976088) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 8855355991966666555450) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 108864469516356) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3285391) (lf 1098979471933341752) (lf 13624254603)) (node (lf 32438747504683) (lf 6715425576528734748700) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 105012487749640) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662547) (lf 1098993770618060882) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 927848736091652124) (lf 108858631127110) (lf 5570256915)) (node (lf 64324987412501) (lf 123158187737128) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309248211) (lf 1004400583371014164) (lf 16309248211) (lf 16309248211)) (node (lf 8255135803) (lf 891787498379329544) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715631349909) (lf 1116994973108994106) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184567) (lf 123159664312364) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 1004423674591936554) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 990868890010124300) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3293509) (lf 909820588183748650) (lf 1105927)) (node (lf 10805813393) (lf 8855220865286147522584) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 8043699260418551283784) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958123) (lf 122610311200836) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720907) (lf 3473785) (lf 5369266236) (lf 86321394720907)) (node (lf 4094009357) (lf 7527172387765978988572) (lf 4094009357) (lf 4094009357)) (node (lf 51132458688581) (lf 105012488110088) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712114419) (lf 134153237332072) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931263069331474) (lf 136350381572136) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 134152566751380) (lf 123159932780584) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106587159) (lf 1004423673115541524) (lf 48934106587159) (lf 48934106587159)) (node (lf 140754267570396) (lf 6789149493632830849036) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 14698127515) (lf 1117002671837872200) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 1117015864568119342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 105015306485810) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 801722103438393364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133315338247) (lf 3342673) (lf 828760193340211250) (lf 40133315338247)) (node (lf 1315106070263595048) (lf 1008911879848329240) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 40136939708425) (lf 1080987069562355788) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957100675276) (lf 108858631249990) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 5906235452) (lf 3154255887)) (node (lf 16174669969) (lf 95660598984744) (lf 16174669969) (lf 16174669969)) (node (lf 100949364644900102929432590) (lf 860288693293219852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130803) (lf 6567788562548890320904) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925125) (lf 119857706909740) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 918833285130780716) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 91265841004582) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056415) (lf 801717703512834060) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 702640709391581200) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221977645) (lf 8855337974269622157364) (lf 35738221977645) (lf 35738221977645)) (node (lf 13060808272824844976194) (lf 122607895085112) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3309861) (lf 1098959680723976212) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 828753596270444582) (lf 1106053)) (node (lf 221207) (lf 1008918476381323280) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 9150485880549023481910) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 860261) (lf 122609103093820) (lf 860261) (lf 860261))) (node (node (lf 900799099506311300) (lf 3277149) (lf 909828284765143096) (lf 900799099506311300)) (node (lf 3825541159) (lf 1080949679992406044) (lf 3825541159) (lf 3825541159)) (node (lf 13490503816) (lf 1004379691844468744) (lf 13490503816) (lf 13490503816)) (node (lf 1657386792662138960) (lf 14965997648) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10035389081661512712200) (lf 1116999920173121560) (lf 6979977284) (lf 10035389081661512712200)) (node (lf 6863008549520194945170) (lf 864791188308672552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396576851988690042896) (lf 990868890211549196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 113643749955257345633878072) (lf 9002839845076273135624) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48932092846101) (lf 837769597188259894) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339638497305) (lf 918844280247222316) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956382669815962) (lf 860288695306485802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 945832893065232396) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 73733) (lf 3350935) (lf 91265371340838) (lf 73733)) (node (lf 1826967) (lf 783709901133545496) (lf 1826967) (lf 1826967)) (node (lf 97926681079912863791333380) (lf 1117015865373425722) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 111057050353732) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624369291) (lf 3482023) (lf 909828285167910968) (lf 13624369291)) (node (lf 10994736881380318609451) (lf 7527082315773431414812) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 129207314800843) (lf 122604673859592) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 122610311200856) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 1116982328255512604) (lf 990902974870585418) (lf 12013707411)) (node (lf 7852204085) (lf 927851479636181032) (lf 7852204085) (lf 7852204085)) (node (lf 16443482323) (lf 105013293056020) (lf 16443482323) (lf 16443482323)) (node (lf 2056379) (lf 74772696924168) (lf 2056379) (lf 2056379))) (node (node (lf 720660063086346376) (lf 927848738507571264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614280857) (lf 136354475212844) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101304989) (lf 1098971775352168490) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 76972793987084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 93465468174378) (lf 4765048839)) (node (lf 12953329817) (lf 7527082313574408159256) (lf 12953329817) (lf 12953329817)) (node (lf 118210990497927) (lf 1008919579651063880) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 134153237332036) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 3219847) (lf 6979878972) (lf 112709673787525)) (node (lf 11142328850567594852390) (lf 7600977378459460927516) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 1098953083654496264) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 6272523563778688778248) (lf 2040053) (lf 2040053))) (node (node (lf 86321931657363) (lf 98966985670700) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855654) (lf 1117024657037197352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 1098983322371915796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007735) (lf 747674509326467084) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 123159128334414) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 7379517383576880857140) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589668572) (lf 105015306551346) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 7305739396888977145876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926082057) (lf 3293523) (lf 909824986230259762) (lf 40134926082057)) (node (lf 1368103) (lf 8855337958876459368472) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1008926177123582030) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 123158389719056) (lf 115455700910140) (lf 9731956871)) (node (lf 16107552912) (lf 105557411594280) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998051014) (lf 122604942229516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880279) (lf 7453232278088559411208) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 136350381572140) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 1080962874132037676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1004413778718703654) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 828739302619283468) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230805) (lf 79167790317584) (lf 121506572230805) (lf 121506572230805)) (node (lf 95507501207548606221221916) (lf 1008918478797242420) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876163) (lf 945860937456959544) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 7453376399873705295892) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 91264028999718) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 1008926172962832400) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 1080987068085960758) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007269) (lf 14965997628) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 3195235) (lf 1098979471933276216) (lf 1138699)) (node (lf 57728185999399) (lf 837755296490553372) (lf 57728185999399) (lf 57728185999399)) (node (lf 58829979639883) (lf 747672311309844488) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974511) (lf 134153237332048) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 819744752848519196) (lf 6980042820) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 123157516566568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033618214931) (lf 122604942589964) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315284664) (lf 74772696760328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84628054252200188107210772) (lf 123157517459510) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023593) (lf 1080973869248479276) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567303803656044572) (lf 122606955561002) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3195139) (lf 1098955282677530636) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 990883184466690086) (lf 4630618117)) (node (lf 1318945) (lf 864774695634173976) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 8855355995265201438784) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 115461539381316) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740152582155) (lf 3195253) (lf 101162049732664) (lf 24740152582155)) (node (lf 837765199679471754) (lf 7527109337371195686940) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 909801897895477256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007157) (lf 134153237332056) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 107214866432040) (lf 115454627168336) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 927853678659469352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16376365266) (lf 81370236354580) (lf 16376365266) (lf 16376365266)) (node (lf 16846250171) (lf 74773770731528) (lf 16846250171) (lf 16846250171))) (node (node (lf 828750302635262088) (lf 1080971125838446656) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9150449853405433594008) (lf 7379508373079091216430) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1810637) (lf 105015306321970) (lf 1810637) (lf 1810637)) (node (lf 3440913) (lf 747678906030800916) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 93464394498090) (lf 13355786375)) (node (lf 15101075617) (lf 7379517368183718068248) (lf 15101075617) (lf 15101075617)) (node (lf 7896134315035445444742) (lf 1117015866312949832) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 108864469598278) (lf 15772246187) (lf 15772246187))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 945864778902454332) (lf 7526974222789667537028)) (node (lf 11745452175) (lf 9150503880653881835548) (lf 11745452175) (lf 11745452175)) (node (lf 121509793849485) (lf 860278797688422412) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007269) (lf 7453115184498247565320) (lf 2007269) (lf 2007269))) (node (node (lf 86321931657349) (lf 102265520603180) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957911) (lf 864786790262095916) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 1004396186532397094) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 7305676342096147333132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237069845) (lf 123159933640794) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004372998078618) (lf 7379535397975390371892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668512) (lf 105015306682418) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408159) (lf 81368424349716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869319544422404) (lf 3539287) (lf 97863514685490) (lf 79791760605869319544422404)) (node (lf 56628540203047) (lf 9150503878454858579992) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 9150566962934502342742) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 122609103208522) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 89620398571544) (lf 120953259130940) (lf 13892706443)) (node (lf 1466419) (lf 15032746024) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 1004411577950584844) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 747672311913824264) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893319) (lf 878304193596047406) (lf 10268893319) (lf 10268893319)) (node (lf 31339772813353) (lf 1080963973643681836) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 1004418176765280294) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 9002839847275296391180) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682637) (lf 810727101253910544) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 1008923976355463220) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1004423675531460664) (lf 1892547) (lf 1892547)) (node (lf 3506473) (lf 81370840432660) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 990883183661121574) (lf 1597575)) (node (lf 1564833) (lf 83565836828696) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 7527136375461634375738) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 14966128700) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3211625) (lf 945857082321043512) (lf 5033517067)) (node (lf 7046766601) (lf 981870486713892892) (lf 7046766601) (lf 7046766601)) (node (lf 99739700883462732043010058) (lf 860285394489851912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679219) (lf 1004423677276291154) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 864780749122306076) (lf 909835982286176326) (lf 3422724115)) (node (lf 33538661834773) (lf 918836583665713192) (lf 33538661834773) (lf 33538661834773)) (node (lf 12470512453668770955282) (lf 860278798225293332) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754200461496) (lf 891787497708224520) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 84122774184073) (lf 864793393975787578) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 123158993141804) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 105014769614890) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 909804096448970764) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 828755795293700138) (lf 9463472261)) (node (lf 2214797329) (lf 963853888912719896) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768226848834) (lf 1008926176184057920) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487591464) (lf 6376063044) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42334217707533) (lf 3252619) (lf 1098979471933505592) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 7379562406379015110684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 945830694914506760) (lf 1679437) (lf 1679437)) (node (lf 13724918087124272316468) (lf 122610311299164) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1220629) (lf 15033720872) (lf 134148203937872) (lf 1220629)) (node (lf 134702591025301) (lf 123159127375912) (lf 134702591025301) (lf 134702591025301)) (node (lf 134155184259220) (lf 105013293219860) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105589) (lf 666609714691473420) (lf 2105589) (lf 2105589))) (node (node (lf 6107389979) (lf 963880284506996808) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 1008911881324724270) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 122607492431922) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 765693304540315668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 990885382684540970) (lf 13355901063)) (node (lf 3557138473) (lf 9150404799263056248856) (lf 3557138473) (lf 3557138473)) (node (lf 1646665) (lf 8043744298613848326220) (lf 1646665) (lf 1646665)) (node (lf 1974501) (lf 122608834773062) (lf 1974501) (lf 1974501))) (node (node (lf 918820095555379332) (lf 89619861667856) (lf 945866977925742652) (lf 918820095555379332)) (node (lf 131403384971407) (lf 9150566931048665137180) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 765688908842614796) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 666607515668217864) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147957909) (lf 109964249595948) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 819754091852234796) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1004403883113906214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 765688908372852748) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 136354475212867) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 1008911881727377460) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 105015708975160) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 945837291111677972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110510650499207) (lf 3277145) (lf 9002920932959310135346) (lf 110510650499207)) (node (lf 100617059360903) (lf 1080987066072694808) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 1117015867520909402) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 111057654505546) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 819744752580083736) (lf 108857557303364) (lf 7600842263877932630150)) (node (lf 11289920813158069854226) (lf 123156979630120) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 62127843434569) (lf 105012756348940) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306077785) (lf 765686710423339016) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 819754099167117364) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558553) (lf 918836583665713196) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 990896932522786854) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105593) (lf 76971183144972) (lf 2105593) (lf 2105593))) (node (node (lf 990879889489084564) (lf 7527082309176361648144) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1581247) (lf 1008908583326662710) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 1099000916973879352) (lf 1925283) (lf 1925283)) (node (lf 3391789) (lf 1098959680724205588) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p35106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30e456b83df185146f63c091bca43f1e1420b521d94ae0df4531521b8c7a01dc90cc8a30f5322443d451538ede1db48a95217849a06d290ac36f02f20604048517387fe093c20b4803a2e6200a909c2470b7a483a1ecc40107b14846200872f07b1483e0e28200a41b195c05882bca417183431e42ad81360ab2904c6830cfe181a2ebc78d0bad2b1e5048ac701762e3a903d207222e11c487f520788fa119c895515b8ace3142883c5650ac6315a5f0c47d0c1a10c25e9c4d1099e13148834a53a2b6294c5f08bcd07322f4a5f0c37f070e2f82529d15b14a629241c08a4aa40b1d8c3ac871ca40705ec2ad47fd883e19143fe91fea403086411181aea3ff027c15948479122211a8fec219044606d28fdd19102911f0e44887c2a367106c26981e1233246cc8fcc8490f8b20bc3e251618c5a45828fbc3ff0f22095c20b51f58f2217528f9c67107fa039c16851f18ce21a428f7c0df0efe1dd28f6c4230b9a172c22e51e78f22479a8f5c2e1015603f425c51e9813e0ac2406c8cd1019479e2e382570bad479612681b781e6046a0d9c1b3043606da8f1c13b0a590d461fd83508f4b1e9442051e1806210ba8efc42300b603f422e428984b2018416e8288a3bb0d548b0430d805645a4186836ca3b7029c25b51d9838e070c25b51d78b9645ac01581c10469475641891d391aa200a8e8c21f0462046a8e7c24f239b05ec0da51c18dc647028e5d17310b1037e39587290c0d036e06d801101bd472612c8288a38f029c25c516184b24582279c5cd01fa13ca8e2c0a70975470e3258666a3830fec138867105a6084c1a951bf82f2093c1d281b48e6f100439b91bd8cea1dd28ddc5c70b5e174a8dbc6cf0e8d0816359813b0625080e1018219040946ce193811f0295300e1ca8383180546c6307826aa35f188c0278444a35b01d48d2c7e10f4b233c3d247958f2a42f23d0c83f08611e563ca8f0b005e1e828d1c4e1216542ee28985368e3f1cbc3ba471b8e3e1d6c38d47a18f42106c85047a1a1421e54785847d2176211c3d087e70f2a3c2c30b90bf0c120a7c8d751a1853e3c2a8cec87111aa1f1a85dc60908613f4614f82688ff3212c41f479b898242ca3cad1a521421e6c3ca9041014a02c48dd47958f3612fc85091b1234a025c01080110c2e42fc30485f10bda424c16091b50fbe1e543fc8fd11ee2029c08a90b101be131c32290bb056607e41df83c1069246827e8c79b2142133c859479ba14246c48d28617217e18248d4842b108e1e843f3879b1ee202948db90408f37182430b90bf234a42848d4842b108e1e843f388430f361ebc8d880191fa242c48ce9041234609a41639092a33b211c3d087e7107e1e543fc90a1012e00642f885e9233a0b0c3228293056246b48084fd1812e00840088df31bea02c405780ab20820b0c062919704da07547e88319233605a2215c41b085546b61658288a34b185c85f91ad2366469485051b38be217bc19a83251fa241a4020812f005546968d987e70f42211c01e841b0c12469421851bb9ee2132485851b3a36612fc01e91ad0c1209ac13691a320820b0c7b891b9807e045406c51b3807a106c8d68617217e18248d9803f00823dc47e883352332211c3d087e7232e09ac16191a3208146ce01e91ad0c2e42fc30485f10bde00ac21988470f421f9c8dc9041234609ac19a91b2a37300f48dbd1b5212546ce19291b31fa146d619982c104d946ce09790688867106c21951ada35a46c601e90a0a35b46b402a90110c2e42fc3048293235f09ac1999092a35b015c85590a10fce1e84423841d0c12119421851a38be217a414991a28f3b1e7445c86c0a3571bdc0c2836ca353469485e51a788ea42f2429c853119a20fa8d2c4752165468e80882d50511468618a9068a33f214c46687dea33b00dc161861504d1466e0d2819f04694666308803b0865465e309833504d9465637b81850ab5464e0a591918fca1f0645387c0a31f05bc370819b0e1a1f2c44988c8a31b0fec0b686e306a6462e386881b11aa23028c4c72d0b15025605280d4812702540078092a30f171c2eb5185a306069c0b45183825608d40d08168a303029416a82baa2ff05a4010812b022e0352095c12d025608d28bec5550df113ce34284f2a2f7173434284f6a2f3017c015515984ba0cf48ac517782f20e840d651758b9a13ca469c7570d26234c8b9c8d5115145c6466885290971e54425516f919a1fe244fc17b046921b63ce886c90af187c22147998f32227a409c79d102521363cc884c8ffb128442b87fc8fdb233c3f648578f42215a3f5c8cd0fd545b640887fb917e1fea3dcc8af0f7145ae0bf8183005545a60c0817d0055459e0bb81750055459639681c70b15458e073810ca2c30184145440f87ee103a8afc339025e0c4a8aed15d071a0dd41c48b1aa2bb45746038377165545761bd8391161d456e8ad915d07260dec52a515da2b6301c1bc8a68a2b70e341ba838b14bd456609786a90625455e10d8223040145560e181c70975454e0f781f50469454610e82250401453e232847d08f23ca28a6c47f219d41b6836914f229945168a28329063641c28a7c32f063641e2836c32920d945368a6906d86660c74836514da0c60c9484b514b89fe31728a4c50709f2284a8a3c50509f6313a8a2d067063a4242216c41b0859) (ReplayFast.packedGroup 6 0x92c2d785d0a3cb02248f252818b62173a93fc24502b607f2108c21124fb0b0c1e3527b886a122a93cc2550e9716ac2ea46958ed61572347c6950e961a3a93bc23d24eb1df420742d1854e0b42939c7bb107149c60448492a4df03a4272526d814e0372459c83b116549ae12a85d4a4d309548c352678f9620e2931d215011d1a4e3378692a48321643da52398ce60b4a8f5c10d23d61a4a91bc86d108948c626d80daa45709448c3522780d202ec087521580a2014c11a47d9801a1f628fac10b0d2247ae3de88b2a3d319e427a51e18032022a8e0c61124b946f61229262a36f032c01551b5888e15728d9c0e90219465e09d86b30629463e12e92268f4318443d0517f808645fa186c403061946362019214a30309649155163884a47aa5f0c38523812c6e2b2918e94bf0964918494b870e463246cc5c92481235e0188be091ab1cac8de47fd813e1ff2468d2371295233e12c8b1a919b48e452f48c58b8e47d245fc41b23c122e601d91b2915f19148f44857883a215a456c039232d229e30991b491371ba438a48938efe46da448c25b230110461fb841085a30ff416844a5883e1292444c24322c510fe20e843e888b1074222435387f60d4a169c3fd05a50b361fe82cc8943107c250434f87f60d3a167c3fd059d10361fb840c88170fdc205440987ee1022217c41b085d20f601d842c8a3b108428e4441883a1102221c41d0885146621085188a37108428d45758b8215d22bcc5c10af113962e284e48fab20f43ea483b907a20ea412c83d1049202e41e880a8f9b20f43e647bd907a1ef210bc893042d1f4e44987d290bb224c42e4851912622223ddc8930f7520be44988508f97224c3e547e9905e1fa23d9c82f0f651eae41787aa902b20bc40a400d91220032440c89111011ec644887b090df22444374899915e22b2403c8af100d200645788008feb22bc3fa4819918a2062439c8c510e5221e4688886902f234440b47ff91a21ffa3cbc8d50f2d221646a888490e32354438485991aa2162414c8d51051206e46a881a912f229c45c488f914e223a43fc8a710fd20b6453882c911b22fc4464865917e21923d7c8bf0f5d21ee467887a90c7233c4314827919e209a3eec8cd0fb90fe646683f890d32334434475791b21d5a44ac8d70ead179e44b85e68fbb22542f347db9136179a3ecc8990bcd085e3ed82168fab1f7410b479f8fb2085a3cbc7d5042d00363cf800c8f271e5c00643f98f2600321e4c3f907910f161fc83c4878f0fe41e345778b8215da2a6c5c30a99153e2e1854e89cf1714273514b8a0a452a24fc41f093d128e20f84a2893b107c24e451f8842147a92ac25b24a9493e2e4924ea47b100491e51898b9246222ebc5c70bad487e1ff921e8ba7171c2e9522584b24892901c5cb2405308e12d8c22a4431004910521381a2484a925c3ab22e5477631691dca3ff19148ff51d9884a47628edc42523b5478e35991e2a38b10948e25199883646628ddc24b2375471e21291c6a35f10748d751658b524592170c40505c113de2e684f6856f096c15b42bb84b60aea15cc25b0571161e2e48586897b109425e44b7884a12da25ac4250969457e12e915e89e3173427844ef8b9a13ba27ac5cd09e90dae201836a86df100c1b7437188060dc21eac40107a90f4e20083d285170964145428784b20a1a146c25905190af612d82bc861f0974187431384ba0c4a296c4270a590a1612c828488b7108c22d455f8b96157a2aec5cb0ab9156e2e5855a86d3100c1b4436d88060db218bc25d062d0c4612e8310862b097418a42bf84b60afa22ec42308b91166211845888ab108c22a44578846115a25cc425097112ee21284ba8aaf172c2ab45598b96156220bc3ff082d163e2e4858e8b1717242c545898b9216222c6c5c90b19455621291548ba3171c2e845cf8b8e173a2eac5c70ba9490e211924aa41b0ea49214c0784b64832302c605180d46562e59194840b097410251ab880646aa932c041245205a23e4c8c50f91498e0ad81ae851318b4144457f8afe08d23ebc7d7042d49860908ac48fe723143f94875912621d240fc8c5103d497e02c8234a4b3496435f525d8d7e496e2189259908e22ea92bc11f1589495616b80a90575494e3e188baa4a3196432f8606a49f073c8c4524d80aa0184247524b80c218b422e524984ba1cbc394831681f303e407a802a8863106c21852478bee007c8e4524388061bb40bc836ca43b490c90e8a2706fe2c4290ec3952439491639685a90e8d490e5318c0107062c8a920c1cf01da08d291fc24d035948f639783d48ceb19dc33a8606a477100c0bc8368918723144615239a47248ec5128381144548ee1cc8387161d48e61cd8385072e295291bd23711ea0e6449c523787360e5c482523580aa2e16020808a96370b5415c4ac5883600ec0a491f90861297e58d8a5e954b2e145628abd07ba2a92919c5cb0de611342ae52318b96458491286f30ab9252e4a589b9072a243a611c4250cae181a5c2cc23171a0f7c5c2522f80860252603c5f7003e0a2a1ebc40107ad174e12885d29637301c1ca837f1635301e5958383180d297e52f8a2d06fa29a2916c017003e022a915d223244948a600d808aa44f0c5c01582b5039a0f62912c0550515488e31586270ee9308e1f283eb1845488639783d69853)) (q (ReplayFast.packedGroup 6 0x4f56436884ea7a7183c95f91b0a7a3182c31e88a1279f225c35c53cda34a09a29e4c76108061dbc1ff93c8a79717140758216a7930eec1d993c78daa1c528c8c11f0646464275bc69f277135fe43787e69af300343f34d71a292313c27e8a0a9adb100c202862d00c20a326b2cd651ada3adc3808eb09adb1c1c3818ec69acb37cc6fc86ff1bf935862f980190519347e32591c497672ecc6b24cd794e6159438a8c68992b023400c80d697672ecc6bf93c7099a35c25d9cbb3063235846b88d650c2a00f413687e7108e35e46b293c91ae2325468f84cf0982335c6b6804303f249b29e4cd65097e4f1e6b88d6117660c6430a803d04da1f9c4238d79885e11cc6bc4d87832201da6c1d2d904d910fe30f843e9aeb15ec8e24d5980ae116a6aac09f0c8a128a64ac03917660c6420283ff1aea361c3098d59115a09ac9db8d5505860bac66b8115192a360a6accd751b0e35643098bb306324f163ce87e4a3f747ec13653b98dfe1afa64ac29f192935869dc8d609aeb1b6c5d94d598d3e35d46ac53c383120eea9e0c40108064efe09d86b3062d35d620084030d361a7418b813b1ae94ef613287af018545b60018005056645b418053b985824ee29ddc11505d54ebe2008405275d4ee66aa93b78802101495a53b58d520c423f1c09b01891ebe3d787e2a76711ec21853b18dfe2ff29d7c0a5056d46460a4919123614eb637d83b6a75711c430f804d08894ea601c8149232209aa9d3c4650c3e482a9d2c03d26b14e8635081290a394e560c781489abb4e841354bb39aba35649ca8bb2a74709b49d0c6bf273b225c3f24d5d97660c746b04bb3880610146ae8bb308022f2c5af82a7256a35529cdd39d076935766ae860f1b05357620183ff27420ecc6ae81a91a3e4e8c01c8189273605243e087e504da357420283ff05d6045466b82c71ac14e8e2008403023a047c1878d589abb32546c1802f1af2100c1ff93a1076606246ae86fb273610143078485053e46c43f387e10f521e6403d864105e7040434482f2a74335743b0876f0e321b3c6ae539fa73e0df41c18a4aa73f28841bf8b04a72f08b410f840307fe4e5a6aed39b08060ffc5fe83b51aba0e041c28b04a73b1d843b78714a7374e546ac840307fe0c6c1928d5d1b0e4e6636783b4a72f06bc1d953958802100c18893290d52347c19a8d86a727057c0d85391880610149c7c05505094d762b2935ca71b206c418538b98aa313c2818a0aa71300f42159387a55609a2961c6b125854e1601c8264a7071e3493553818d921b5c904537f8446163a962c0eb25894df60bd81aea6f703449bcc24704014dde23c920aa6eb00bc14d8613065e4dce03b91a504d54dc6025803100ee4dbe3d2842ca2f308d409a9178a6db074439c858aa6d71dfc9b4c6cf0e314d9e07680ef00554d960e181c126c7020c03e802aa6c31e0c3a55273a4e610429afc25711891e2637a83708dcb1e248c341738dca05cc1a9535d82de1b842a6535b85ee1adc1a353598c2a10c2183d16900560c1c1b65357870e05b43718352a6ab18d44a55353a2b62a04536856114f5456e883915b18f54d465d78b950ace29027a1c1e303ca3d0a349c6350d254d3e0c2855ea69b07040fd4135827204d411a534b82ca07ea9a4c137231d4d1e0e281faa68b286c27e8c72a68710040e28234a5c303ec33c92e0a68307141ec52f5857619f497a533f8d0a03f427a532382e64c8a99ec319265241b299dc0a526714c0e981842ea673193415d5337838a488299ac1730dca085c4118350a66705440ae802aa66300fc06a532f8a42156a996c04b04f94cae0e0815303f94ca6097830ea64f06142ae532582f6157296bc23f25ad4ac629087630b1549fe0e281fea36f16e4111817702ea49fc95891b6a6471b941a85321895a073c2c6531f803605a298ec4a726294c3e987819aa63708ec05d91f4a6331f5442f52ada55a064a98bc1cb04694c563ac875d26271634988c22522e94c3e3e4879ea61b010c06a530b844a1632984c7990bcd4c1e217930581861ecc42453038c7a4c063cc8840a5ff080c8a882010236010403f92d2a54f4a9c20852fd8082485401552fb888e13ba97cd21501154bde3e4883508214bd632b9174a5e318a422d4bfda5e22ff4979c7830b9d4bc62d68bfca5df1e342e752eda2c21242975c17903614ba612a92baa5cf3c5414f90eaa5cb03843cb52e384aa1742970c44b09e94b7e33182f4a5bb3ccc1498ef083d7103c0f592db8fa620e296cd2ab08614b5e33780e923e94b5635686f8a3af03348eb52d38382070c01552d1838e0802967c1c524214b360e0815303fd4b2e922853303fd4b263778774a58f1254962c67309c94b0e3568774a583092490752bf8c7a4af63cc87e0a5771e0c8c352b9a312081491052b78eca0f6295ac64d0571227e2e5889ea567055c0a7802aa563034c0b181fca53b1df494e52af8f0649e2956c7c90f6d4aae3f488488af31c9c24a8578a5531034953d26703354a968b4836ea5471ce42c752a18dca05cc2a7529f82f20db2937c66f24dd4a7693b88b30d214a6e0df8727078d4a6610e822b035d4a5e0bc836ea52b1124303529380aa4722948c78d24d14a3e0b7819aa51b071c2c6528b8cde1392944c06d02194a1e316845a8b6716cc125c24b0ba14a16112811aa507) (q (ReplayFast.packedGroup 6 0xa3425f8bb31b6646c43ef87e70fc2212c3d488470f32326c9f58475085d326e3b0860f176635b41fa94011c4d32365d981030ec2183c14684bf1b8e4fd418c91b127221f9c7198cb9108e11f421743f58906187c026863b00ea140c221412580ea486431d41039766326c0818125191a2ecc6b082c327c5049664d81031766358409287610c1e39f4a00412599e20b0c6c94103993639943b0860f176635b41fa8cb100ca0a7c13487df0fce1f8442587a9108e1e64a008c891c4e33c4a029403083a187c6cc93f1088a01d431e823f02de0fe4081812502521f5443b935c996339946588e650ec2183c14684bf176635b43f38847196a4fac5d94e2d8e0e18f265ad3ef085d32c63b0860f176636cc1364c9b97664e447328e2d176635843b0860f051a12fc6b6939f085e20fc8b88e7d1962326c26c8cb51972027c32284e1094139f642487e9176639943b0860f053e36cc8d84e2d976635843b0860f051a12fc6b68e271b264e4465584d91b660a7c7168e332362027c32284e1280e1f7a732cbb31caf00f49cb4c8da72232323b0cbb327222ecc6b68e65051a1dcc1188761043e331c9cc84db09b239242ea84f71cfa395c749848d09c2313a9ccca531a264e645d982c31ac236a29ccccc7005e2ecca05826904da0a6c18c93f71bae0c9418e93991d8d502e3f388471c925006017828d097e50042174cf999ba4f7c67c54098c3e18eaa03d17109415016655804d1c4d500e65584711c4d50065d98d6d1cad4ffe13592ab085d395e23384771cad4fee0908ea78802100c9e083170d523a9a9f9c7a508614fc604d809d1b264f7c71653e9806210c43d28074a7cf0a84018884910821eac3cc8077070e482a9f0c7ab00ed4f0e1c3839916e54e7e232847d196135862008403080a0ae46b082b6851b0a34529c60f0c2a3922146cbb3051a4e4452952bf903e1e7a653c40507fe0baa529cd6d1cca392466384670462100c20283ff050a0a1c00c85f305da47a425c8e93091a39f427084c118890a365d98a531b660a345d98ca70df635b4201840527220a1c30c92bf273e0a7c36a8ccca73f00f49cf52bf8da2393a653c6fb1ada100c2029391050e4fdc30c8ca71c4e32ac6dd829f08e24afc9ee4ca79ada00f4653939f84d63a843f08cb10f3211f4905428d976636cc9f0828d083600f4653826b0fce211c46b8db3194e4e4401e826b0fce211c6b68cb108ca10c2653c03d083610042018405053e0a14143939127ee4f9c00c85f3193e0afc34f8c9b194e1f7c42587dd0c8a4fa2653c401080a0afc64d88a7194d0a365d9939f17660a349cb826a851b2ecc6b68e270c3e1f843cc828d27e618ea146c7e10f322ecc6b68e270c3e100c2028689278618f42388cab00aa0a349f2c5e90be6199a9e1c7e70f522ecc6b68e2708060ffc38086331bc64e44655802f278636629f0cbb31ada4fc45d98a531b664f8401e843110921fa4135829f27221b6c66653e18db6393a9cfc29f27d54e6e6c982c11c014e5e01793ea9c0f1004201812f062d3706344863a9a93192c8e34bd7a73e2c02529cdb31ada2f5c5298e651c4e106c01e93911b8232c2529c403080a0ffc9f08d491d8e381c5298189050a4e441da8047198e37e4233937494a7100c1ff8a53076e37e2703c7610ede4e6c38b4d498ec21dbc6a487151c0d3a8601e940104d5381e20183ff0769366602680769a9300f420e87610ede1c5c5fe93911b8233343808ca297af36cc6b6940517ae00e46d98d6d083635247328d991b830a7c13587e7108e235a6cccd6d27c935266a4846508ce50226a4c6b71b8204fc6a4940927f60a749c893971945352608f93ff158a06347584bd79b6635b4a03940300ca2f5c23393ff1a9208b43b7855d091e3ac45f185450a663a825ebc0650d6e37046d98d6d1cca11f49db8d991ada381c20083c1091e2f5aa01cd6d2812500c9f25409a722331aa01c6b7280e37046b684010806101423293fb053a500c1428287272200642f982bf091e326c1e08bd6a80f35b4a02ce2727c339249f5861f08060ffc14f802f08e2013413587e70fc21ea43cc80770c7a062437d8a53076e378a6d9c31927ea36cc6dd831d1c014eb60c493ac9b670c646d98dc1063a0c6ca01803d1ada386c703846508624f849c88ca6a8074e449cc8ec7053e33329ccc40307fe500c9cc8df8a8070a7c6534dc1a7ea35b46e08dd728060a7c9c88c9ea807501401e940304d150169db8d8d058236daa01c46525b136ce18c93f50d6e0c941978db32737100c1ff939aa8031f843cc93a6a7ff00f4232829f27c210c29fec03d27f14fde2008403080a4fdc14253fb807a11949fcd2d904d54fde00d83170bea0a1a9fac40108061014188830f0bea006c1464e6b8802100c72793b51b75370620084031b824ed473553f1a7e2389c9f9c47127d54fc66b693ef88ca11f49f253ed8136030a9f5d39119554fa66b68403080a0a141439391008e00642f98cb1196a12e423284df10ad4f9e6b68403080a186430f828d00aa32c29f2d39119614f8e9c88c9aa7c300bc30f8471009a10141ff884910821eac3cc82f380ea0bcc31d53df8802101432b80b1057d4f76017832523614c26984863ca57b4af431d53d7a7ae31829edc64509414f6637d83b71b654f5e634856514e53ade30583271d6d) (ReplayFast.packedGroup 6 0x131c2698cfc9baf022417a4dd38e7207441ec4dcf80c24a1a6e3c7870e391c7e3c0871e9b6f10ac6d9d3010c7536b623c860d0e0e0a5c31e4d8d84324a126bac2550dc93586027827a9a9f0a4c13e4761813a132c3b04d3f8946179428f4d01858e3402697c5fb057934a628e80090889349619982c704d9347e37f85689a331cb42c34d138c9a199a686c2d52671340619881df232609b267fc64b097133e615d85f32391338632b84ba81331084093809907f1334e30f8471009a110a666c3550515331e310932c8f271fb43c94cbd8dee4d3a655c45508ba015c2494c9f807a09b2553c129063a0c04694826c9023040c20183ff05260a441d981a9198d0abe67082af063a33aa15fd23708650abe6758615007a344c13687df0fce203442385330a6a10cc6808d0d0d4204a42638301078233e213bc071055e00f430a8277102233846698ceb1a260c8c08f826d0fce1f0c15f814a90232044553831d064634ba553c615007a327c3f3884708622a9c75884751d192a9e23c84731d25204630a803d1a4a36dc1988c9f0fce211c666843084ef185401e821f044e0d1c4088cab04ee36dc65e8ddb193e1f9c3f287c3112e33fc55385bb03fd33fe68c8db71a4a0ffc67f81e307be374c2d68bde99ff349410f822707fe053467f8aab03fe16bc5ef4cff8312100c1ff8cfe9a3310045b04cff86fe4f6436142778c2a00f420d840119fe353c710811f193e1f7c3f387e90f86052c0f18ec104ee16b45ec427783aa2a9c1e082771b5933fe34f8615007a4f1464f4cab9022185401e8ce119d6344c68c826d0d3e4f12408cd1f1a4a0cd46ed42af80e20abc67847fb85263922157cdbb020634d4655834d1bc6047c19180391c0233fc64f85db0bba4ebc6c982c107824e14180827110221fec1574cff9b7634d408f832300721f9c3e181490312100c1ff83b307761b541a34cab820610141ff8cff05224eec6554cff823e0c8c01c8d3f1c9e38046b08cff04c9358608f87df0fce20343e182ff02961a840f18e370a5e390a69fc6130d3e09ac17f8d29901a1f7a0f5c23d03d5347e19283231a9d2ed609486a10a3d0afe0f187451a1909de0818401080a0ffc17e83df176a09dc13a87db07f2190c04b82be9a270b049db8cdc99ff0b049d78d92999b373c23c8dd6997b0b049d78d8c993f040c20283ff04d60a4c64f82ea997320ec4654ca388060ffc1d94c9589ae35d240ac301102a1f6a648c77b08212f2e34f83270c221b02553c40108060ffc5e58bcd07be2a9a3cec79d108901c617b810300e218543098cf11cd6393c18c833b067a4ebc6f18e011a6a364c1478039199a0b049c287e70f8605240c78e3c80e301c465343b78026008406c42f3803203620c5c03f192901c60c583b702060bcc14780711922334a038c10305e60a3c080818b007a0cb413587e70fca1ea444b8071194632e4081803d02020a3c196826b0fce1ea403888470f8632f42194ccd823a4fea65ec4bf065a00f408a93c10802100c65e8ccd02421aa40a5831703aa004c01080dc99734f0408a8cb11979328e081803d051e0cb413587e70f864f0468081210292063c68342f3831600f41db82f3278232e46898d0119a6339c67f8ca31a31344e648803d278210042018d131bde37b467f8dfd0d520c4418c826b0fce211c21884731be5344e9e08ca30a7933fe19a8cb5996a09aa648c101020604546488d3f009611dc9f44cb9993e344a651c40108061aa419d8310993f040c1488115198d062e1db93c105ee040c6788e371a6a00e464f8ca7194632d41358291031532d634e93c49947040417b8c9f0072040c7358e4f0676378c147826b0fce1ea4038818b822a32aa038c04b031601c264fc319066a39aa64dc1d501a90ede17983b71c910aae13b82ab0fb90ede201840126520ce418c8103080a0ffc01e8c9b117a1fa4135828f076e4eec6734c9b880610049948e0722b23b1c34d83190d810ede081828f0522328a179c1030802100c14982f3007a0edc8ac8e0726521a6c18c833923621f9c3f28847112e10c423a8e971bda2ece38086be876f0bcc64d8cd3007a106c08186210526100c1ff8bb31922012c23e88d7107e212442087eb0f561fa43cc827d00ee46c4905837b03120c6437d83b71a512ece01e81030c420a4c64f843110821e645d9863a993f11d469f4c9b85e600f408182932782327c8d887e70fca211c44b8c9b086211d47448cb18d3a1b0264dc03d02060a4c8d887e7108e326c218847519fd326e01e8103052646c43f3884719364ebc21884751b3d326e01e8103052646c43f388470f86326c753811d0836052c21988d70862075425f84751961326e3f388470f86106c08186210802100c090814b0866235c21881d5097e11d464d83171963004c01080d7022a32e264dc69b0d52326a64fc40108060c6419a833106221aa47104c9b88361f7c3f388690fba211c28f8645086615bc74184bf1a3d0bce17b840108060bcc18c93291cd60cd469a4c8d89b2347a179ccf102060a4c1798267275e4e6a179ccf105e632ac20283ff27752ece344840507fe045417842f38fc21e643f387a902061884149840507fe012c0178e3309060bca146c81f0f6d040e081828c8ec315c4251410382061d845d9829f27224fdc64f428d9766395c64687610c1e)))) (q (q (ReplayFast.packedGroup 6 0x171c56e449984e639340058d17006e388429a8ebf1d6a12648cc842d108a223c2cb4a7b8c2a327a139ca7b04e536ae009922894f739340058d17006e29ec6d584c9085a21243e28e210b9617242b88ea5084e478c2998dd91a9a047c0f093ce9cd3192c25e4dab9d0236ac7658ebe9b57002c68b8a7b1c9a00dc24c842d10921ecc24c800b1a2e4f646d5809b1c9a00dc16193ef018929ee53d8e4c8017002c75a4dfb8a2a1f72005c00b04e73afc3a28e208017388401981890b92173424c939f107e21a400582731cfa14cc0218ea50a8a37ec734939702d139f624c939f10921f142c88e4d0b9617246a685390076109c8f18dd9023e387c0f18e7ca7c31b3c5fe427389324e7c422888f10921f142c88e4d0b9617240ea859704e6353429c803b084e478c6ec811f279f0c8c0a542739c4217242998ea50ae23234740400b89324e7c41f886922e238842e482730a663a946468e810ae2146c28c800b0bca128a6fdce2100660624117875f04421db419e833f0daa37ec20b836d11994e7e7269199241700f421644999c9a12fc263920a84e717242c885390b963884353852d0042353421391e31bb2047c726803b2332106c11785c70eda17346368c5118ea12249218cab1b0a0dc42f98c15097a3a0424c83f904e62d0a8adc04f0c46110a710ce4d1c4212fc719915b1d013886726803d1c413b2e26a8e329c433b2c71085130a6e00cc2e385cb1d6a15942db8c609d973b2c710869d0c2210cc943d3cf1089388676586110866211444b85cb0b923a9421391e31bb24f8c7654cd780ae47b2665d3e10fb500ce726803314f7466475a40339d6a332c0198e810b96172453d8d4d0076335c21391e30a5e376475f811f098e20f442487c50646052266bc7450a7129ee66580331d02335c53d822f0b961db42e685350a663afc75284c70ae2151401e8e69085a490c41f8d8510d22ed46ec915906de06a49434ccb9d96332c75f8e4d0c224e7c2988ea51d6a1a748cc8e1f007a3884199879ca73f3b2c72686110b9617246a683350a7a109c8f18dd91d6a047c5629199a73e118c7344ccb9c9a332c2c880331d02335c2e384c72332057c5f793f71d95332e2c88ecb097e3934308803d0866211444b8ccb27ef0c946ec93f5a73614da665cccb1bb24e6c6588ea4a333393476585cb0b92353429f803b2332109c8f188491bb21f1408f832702914fbe0f28e1ea7d7132421953e38d3e0c943604ccb8d3e1b0245cc4332556327a019c5c70b9617242e693d91b5600cc7528ccb117235340988e4d0a5a3ad42fa85fb097a006405391ed1a2e39a423182c309122e52665c5cb0b92173425b84b5004217ec29648b99996345c2e585c9084a00cc75291e31bb2173432584d5097a393475f8021117214b43538eca9997172464640338b9200cc6468d168067335c0198ccb1a994f662e485cd278b02c432b84bca7331aa418a4ccb8ebe171c3b685c90b9a38cc32584bf1d2a12f47268097016200dc6d59399085a21243d987e90586030c0828ccb035237ec38e8615193e09a41c88baea73339349cc8e94806704840198e33097e135474a8e4d1d7e07840a287c1108a10b49ccc45f08c24e6473453bb803203529cfc5cb0b9a117c23d845700ae332a9c3c37b04f1335e9cf8e331d024e1c3a285c70b9a335c9dd849514f14eee2e385c914f9335e53d875f0b8e1db466b8eb4a73f16dc9c3539b8b96172473253998b9617242e6845508ae17cc00c84bca50f4a1c66553978042006c09791ed1bb217cc5da84bd0ae23a029c3d2850b8e2944520825f14554dc601e934fa70e10ca96bc4d308654a1e1489370a50b1d9c3af92538db61d1a90cc14924a61b02905ce331d013a4e43d884094f73a4c3318a7a9d27171c2e58c610b8e172c2e68e9318d9456e2608e949d2738cc7408e838b8e172c2e4849518e939262e385cb142a171c2e585cd18da13f46304e218a6a10c43088eca94f729ec74a85c70b9617346368c7909fe140c6289271142929ee2e385cb14f5376e2b08b4299ef1bec2e385cb22b51c162e585cd1a2e18347108d0b1d063a4c9058ddb0df61c1c3828ce9067e00f4218883f10921fac3d58e49191e37bc67b924319b6331c025834b00ee06241dc4def90921eac6f74e49867e08bc2e5876d0b9a01040d483b91c920dc402a92431d8d39261108229025e05a429a82009bdf39246cc4ddb9d063a4c9058d171c4218346f788a3108e10ac25f8e331bb614d4688520b9a2e172c2e6829d19d20a4c14f8cdb191e464e02a9243008206a4763c48901213a4e7418d0b1a2e3884306875f0eda347438a86ff1d260c64760803d24b93b062e585c90d361a746828ea7826214b274bc89711413a4e5fe833319dd3a0e6858d171c4218343af876d19aa00ec2188845112e3a0c68e87150dfe3a4c19a8bfc9d271bfc18c86c29d07335468b803b1c42183421888490f8a3a0c67783310296078c3a28d109d1315945fb4e838b96172408e8121023e341467286b30a5939f618f814a9ccb109c8f14e5786960bfa724c8410f3221243d5883f1096187c1fa8cd3009a18ec96b80749c8733dc9218cda9c6717242e68e278c9612d2710c5cb0b9a117c23e8465191e33dc6fec05708ad37be30685cb0b9a4e9c67b924319b6188431e845f08fa115c02b8c8e9bb7) (ReplayFast.packedGroup 6 0x192c25e80210032025c0088e33097e3b2c01a800b0c1e1ecc3f480c5018609a4643896502020a741498319260e075468b8169035233140f28ca89a2f345c6a353078b9617346af8ca52486464e244808e8f63172401985cd0c9612f404b8e33006a002c30785cb1a724c1c3d887e704d2259414e8293195e379c8c98d68a60f12fc01a80c32612198c98353098b8e17342818ba2a60f171c5d65287858e0ccc6435229825e05a28ccd3010861456e23e88be9fa31884025829904f525963078fd0887b1834467430388fa4f9a019c303006610f401a8964a17706a404549658a6a0b1c85d800b0c1e2594712800b0c1e21043cc85cb0b9a466412f915b274e382c9218d630c424ddc70b51998a62385434e8845112e1afc8adc6ff1c2d42ee1638e04887b00cc21e83029a8b193415e443d8a6214d421e48cf885e126623c84751d1d10f601a800b0c1e10f47438e53013a13244b288490f661fa4061826902020a74149829f1bfe362c24c8cd0887b00d4005860f087a233c4b288490fd2321c57ac333064a36e2467c00b0c1e10f47188e3b1a9a36fc20f81290d420c9464387df101a1f7418086430c8a0efc6cb88cf1ad20a4c6a249698c8a1f724b2d3eb0866133c738496188f2497221ec0350016183c097843d12c20ce46a28293053e35a46b78c990992027402081a927d605a442481d50f6603124b0c0350016183c117875f0eda0dbc8ac871712c2379c6f58d5f09920a4c9a749618ebe088414e8aeb15f60e0420b8aee887b00d4307812f2736097405a82330b9608a42e485cd24862bd40598d45053a0a7c85d8de71be237ac6f48ca508361324232809d00820154217802b107e25a44b0843d12c942ee19c876704520d54708c3d9265135162e38af695eb17342e592430ebe088432682d5119e4ce404b8019050a0d54182841705d6040485d829d1a8a2bd47078e1109c2382a85dc0350c1e379c6f58de9099211949834d45853a0ca457443038016173469e8eb5013a351469c860d006e1324232842f107e212c40691711a821384221915b094200240238d210bca190c3228d2305aa233c14283bf06960c0c69383551a6634ac163829d15e935166a28d389d7f1bfc9844d45801634ec2f38d3d099200dc30680330b9a172c9218d211d6a10cc42087990e8a0a4c6a9863d0dfe35122f3c5cb0b9a117c23e845700ae324a019c0330bce150275ac5cb0b9a188430f8d21248634ea740ce810e021bfc6fa4e819d761c1c6ff4e7d8b961734310861f1ade490c72a44e5a6321392694c5e50bbe34a221ec517087a0fe2726c60d08fa0a7c31e4d4d8b961734310861f0ec335a49218e2a8bcf3534019800b0ebe172c3b685cd0e2a1d847188e531c821bfc7408d691cfa15c42f38e3b08be11bc7108e2b0bea11522f3c6210dfe182c20f85711c763884726869b0bce1e64753c2930c793a067298e410dfe182c20f85cb0b9217349218e2b0c3e39f42b88e3b084e478c7108dbf1c9a1a6c3ee88b5064a1afa73ec5c70b9231fa632c5c718ad1d863b680330ebe1c546a6800b0c1a00dc96b883f1092212c3f4876118ca1c0437f8df51cfa0a4c8d8832527ea374273ec00b0b9617346be9243091239bc6be8e771d4a330c66984e11d1d319673e8c649cdf172c2e68d7d2486397a3b0c00b0ec2188430f8d4e8ec3002c75d8479006e183496b883f22e23a1c3b088490f56212c20d876d0ebe1c5463287071bfe14dc71085f51cde10d43ee8e811b16122467b8ea519a20a7c6cc4ea5808206a474ac05501213a0621a85c70b9246bc8ad8565092e29f462981a9091d39be2e585cd195639ba73ec60d0bc2188430f8d4f006e4a1c96b4d4f8b9617346c592431cdd319626980370c1a106c05a85c91a9e3a1c96b883f22e21d843ee8e4d09ba3192726c5c70b9a125c6394e218b96172475347618b9617242f2869b0ec23a9c7554d4f806e183496b8845112e353c29b4e1f825e0c526a7c60d0b961724098852d0d731a6c35c4d4d8066002c2e585c91d8a182c6a68e471a9e3a7c21391e31baa3abc34f84790dfe3766192925c9a9f00cc85d4d4d806e391a5dac5cb0b9a188430f8d812486398a019c00b0066351c69e84cb013a2ed469c860d006e4b5c42487b3018a345e0f28d32993f350c54f8d26990f183c01a826c976b00cc1638d32953f15c45da47d7878247fa139c6a9025e0cf418a4033801614cc01980b5044208a42e4820104e638ec7188e471c0a15c40f28a9e84e700d4307827308624b5c23c8eae84e700d4307883f109245c443487b30fd2327c134829d05260a7c56e84c9013a031406181010fae386470a857104e52b76707831d15b909ce35b8bb504e62b766b78deb1b8a0d548ac4273976a132404e849f018a128c06185e5020208ec074851f0246049c13987d783ca33146fb8d81093306a491a42738b7e321c19b88170fad00ce01a860f0b9617341638e051c32385c70a8e0f0ae24b5c41f87eb22e221a43b08bb50bbe17946dc851f0a32456400485450696382c9218d4f1ac5002e019800b1a2e0b1c70f40338016345c71082730066353429a93ef1d7d00ce1398e4d0c2a002c68b80370066050c53d87e71d6a211c8cc843084e712641398e4d0016345c2e385c915ba16e463184cf1d29126613985c90016088424c822903fa)) (q (ReplayFast.packedGroup 6 0xec5628431107e21a428e85650db64f82450cd4d08f2144c4508539027e049a450c6210c3e09e414e8e6f0bb235343eac03d08f24fe23d1c03d12c11bf66e192431ab51ae62e585cd1aee490c72d461d853a09aa30dc03f0121178e2e585cd1966490c64c43c39c16172c2e682b3a486358a13cc5cb0b9a37a49218d5e824f00340018033001618642ec86210c3e353c09181271ad6356c8f68057083e326401793dd0fce211c2188d4c824f002c2e585cd24860d3430f8dc3064a17246468e7d0bc2177c6cd809f1c160f0416082b322da45bc3ef88a68247172c2e68e42801b00cc00585cb0b9a09e4310861f1c86002c13c86210006187c6a7861d0c3617842f186190bbe03142e48c8d1cfa1ae4307833927361d9c11485bf07b24ca41aa8c851aee35ac6ab8d6323da027c1608333008e015c20f8c9904ce00bc3ef87e70fca00348b787a9112e048c09391ff056201dc03a83c301ce08fc3ea87570dfa1afa35cc00b0c42187c6a785e30c32183c35c8d6b23da015c6b1841f19320ccc017826b0fce211c46b8d4c84f3002c0628339025e000c01987670ebe09e468e80431142362c5f682930b923234743939b1d561084307818903523344017804b00ee1e8c3f5827b198e0b2c1a5915f26761a6c4b48db091430ce43b3822906aa1ae4708427984f203141aa833926521d9c11483d9018a00cc38286b986aa457c2fd889084f3031419c80030066002c3af876d17e606240d48715114a107c13c933b059631dc35c802f009601dc13d87eb0f451ae66618c111951107e149829f193109e62e48c8d0016183c9cd82791aee35bc6ab8d7d08421a743228ebe84f3172464681a90312002c307939b04f21bfc6d28e771d36330c20f86450d3a00bc0258cca84f306a49cd800b0b96172431e889d11421fac44b86b90696331c13c8afb168a2d244a48c9d19820aa46fd46b98d72457a452c60f19b6342c64782930dfe229263bcd631afa304619993b097e7031419c80c51822000c5f94c11818a00cc0058ec119b60a4c68586ff27a12fce09787670ebe010c5f6c16903f21d1a5dac0a505750d363268890800703140058003069a2b7429a8bb51bee0ca470c4bb58a6a391c01e860f086220fc3f58535176a1d9c1148e19063a3754139915907b20d2c1aa864d014a0aec5f98d8095bb00cc382434d8006002c30780c5006617243828c8d18220d3473e8e31007a10c441f88490fd61fa463b8add1c1e0a4c18e82691b8a0b048ac8d9d069619340528bed057531de1948e0e9823172464685910016183c2998e3b1a4200f4217883f0fd630446f883291c29304600585330ece08a470a831d1b9a09cc8ac83d906960d5432680a51aee0aec3108bf385262fb61658278914b00bc025921a869b15c40198705000603142e385c9069a314a409c5cb0b9a37f21a6c0430b9617342448493084632ac02b85f90fda0d340d4880f822a022a3f6c0430ece08a40978273005602941ec434d869a0c6c1948db8869b378418e8db480070314019800b0fda34ec67a86fb0a66172464685351c6238ec7238571101e000c71a85331c7615c411785cb0eda17242e684c309c22fb4715833d067e490c6df83711bce35a41a68c10800717246468e310ae2353430785cb0b9a12fc71a84e11c56490c6b482930c7a2274452917110d21fa41358003000a34fa407c5c90b9a1b545f947ed9a7631dc64f80c50016183c299822f0eda353471d8d691b820dbc6f391591b7e1a84094834d05fe203c40987ed0fca09f4000826a9b830cfc5fe8e411a7a06240d48caf005e012c9b94d3d8b8e172c68bce8914a131de06285331a7638ec2e685cb248634ec68b80c5006633d46f38e2b0b923234718800b0a6a391c2b88e410b961724383854518ed34ee64f800b0c1e4ff2690ce9f098e39ca68bcc9f0016183c06280330e0a4ff42e48c8d067e14cc2e38e311c7614d4723857117f1327e062803300160a74149829f0e0a010c64f8c991abe06a408a80930116015c2444c9f8086172c2e69243193e329408a80552325327e19f8c9e99ab06a408a9234993f17342e592430b8e12245f240c58066002c2e585cd19aa183c0628d171a7200f421888490fd2327c1358293053e3484649924300aa00fc691c1152325327e18c85c9191a34f469c860f018a00f4218883f10d2348c26d8d47193e12fc422888f10921fa43b382291a7609a4699865d053a0a4c983831d1a5634841ec8d2706aa0c4264fc6a70d52327a69dcd33063a0fb4693859d273615c46a14d238c1e031469c803d086221043cc88490fd220fc8b886170b92323469e85cb0b9a4c242f28dc11a46027c6a084c10942138469d92431a420a4c13482c11a6503160628d38a61317246468d3d083e183c75a883f10821f743cc86451b82348a68bcd53006633540058d411a2e34e26e0c60f1d6a19349838dc10ccd345e68b85c9191a34f420f860f1d6a00f4260842f107e21243ee87e90c861914691930704d60ccc6995307852622446904d918b92173405384bc9a2f172c2e4869d0d3e350c7328d26990f11bc2328e40919f499c20647058e0a33d23d8c47926ee4c0421745e7804205a2062c5e708ca34ea019c033018a0b0c16393d91b2103160198e33097e00d4005860f018a212446787b11c6903162e480330b9a) (q (ReplayFast.packedGroup 6 0x478c0c68ca10646052c0f18ca887eb09e41fa852f1d5e063466243f584f2048c21a848f04da321c306803b086221043cc88490f5620fc2e385cb07ea06346478cc087eb212c01d860d0246330c14f83f51d1d09e609f8221045e06bc0918435091e321c2e38a6c84db048c6438435045e171c1108e41168a04fc1368279195d09b65a285cb0b921e8c71d86a70a5a0474009844500aa048c21a860f00721bf45a481490f821f941368bed1a4633d25f6c021058634346cb4b49888a0154091843503123b1a3d1cb450f46183c09080391a0238123d1c44500aa33d43d18b4912912d167208123190e111421a8033018a33d42998e3b0a8a2fb45a2848e97db171c2e58c50968b1fb4720875f0b961db40d4871d1bce1c1c14e8b44937b0cb413547ed807e1fb246bc7dd0c863642407c323066236e23f6c055101d11162228d7c8ec3062404544459ad22d24091846f024e1d7c3b6860d007a235c01980c519b611146bb85330e2a1d846324445883a172c2a289bd137e10c441f884b10d234a422287dd008e1a743508d8b0fda356a46bc03d0c1a2d24091846f0b8e172c2188845112e2fb46c088d71aee323e2a28c5091af172c2e4842723c614bc46b4bed824611bc5a485c70b9631442c8803d024611bc306843110921f1409f8b490b8e172c2e485451aee109c8f18d5b0a82047c353852d0026006c5f68c77190b0c8c5624c77a20e050c36a8be497db047c0a28189031a024464c4b49824610d424449698042004c06a48d79ab63adc6c548bd83c22b223d1c03f19e91d866c586ff1af91ae63b3822900aa0d5466682850bea1ae418846fd8662381235cc2d507b117961988e168bc713ec59f43c3a7b21d9c11485c90b9a0f643258315004212f213cc1af091e063453641238246178c14f860f0b96172413c80c507861ae421391e30a661bf46a78e6f09460c943ea43c38bca353c21081230bc60f0c3f3884711ae128a1e1c1230bc600bc30788a106660f0a2f2c4a304f2048c2f1847d0005128e2e585cd0ec109e673781230bc6063414f813f044208bc0d785c71455048e2518e0b04f2048c2f285f50c1e22f213cc4a31ad6015413c85e50bea17cc01f8115011e022c307845f031235ac001889100721e8c1988d9b058247ea45ec0330f46229601c8d008f47172c2e4811d024214b435c44a38b9a172c9218d690f460314409845f0c1a00ec21888490f8a015c13c85e50bee17d42e484a323c614bc29686fd1b02004c08e83230292052c0c481e11149128e2e685cb248635a43d180c50c1a00ec35c81210946045445e44a38f46031435c81210b9a172c9218d691026117c306803b086235cc42487c5107e17942f984a3117b048c6808d628947031409091710076183420d81271b2235bc26088bd1aae191404f87dd094614542b88e4909b6360245ec0a5266207540a583311ac51e8e409845f04f20bfe09f800284f317942fc85f70be6049c2e585cd1a9e182c17f82792486015c4098e6f1ad2117c37f88bd027e1e8c37e803d1bb122f66a782ff0b961724062853d0076478c92e83270df91e8e20d8033018a048c020812f1b2200f40158d6f0862029441f89691aad0bfe2e585c90d3a1a7c35c91e30df909e66b58d4f0c1617942fa85f3024e1e8c13c8033018a048c7108d910d72395421087dd0c8a22446cd42799a9e182c01c833505fe09e4380829d1ab90bfe6b580551a9e1e8c406833505fe0a1401c860b05aa366c73793b9117a1fa44538e0a8f47182c45a8b49066a1e8a5a4c8b5113a35ac30585e50bea03145a48bed18ee2ecc13c4c778c16049c7528e6f08be1bfc31e4bed864a0cbc37e827906aa457a5a4c033024603146b5829d19aa09e22f2c5e50dfa2d2413c8cd717da335c71585e50dfa2d2413c829d0c1e335c01e826b0fce211c63b812327d64b5c72a8ecb1cc531de01e860f19ae17242e68433097e476c72a84c11cb1304609093948bcb335c6b58055045e1db417b85e506da0a2a2f2ccd71ad648942f292928f474ee473745e58f46183c1918489059635ac02a82d51b3617940918bf3807e252608a808e8bcb00e4161809b04da1f7c8b7880d0562179417f47a39ad600cc0628cd50245049e30c86210c3e049c2f18cd71ad6252406287a30dfa2fcc13c84891d491e8e30c86210c3e049c2f18cd70f462d2413c8bed8652382a5a4ccd716912526310861f024e178c3d186191ad60c8c19686fd129209e2093c29f024d0ace296853c824f188430f82b30dfa2fcc13c8bed090a1e8c191812697e70c6c3d142b397da019430f8621045e1d7c2e382210eda0acc13c81b50e3a06443838a8085672fb4032861f0c4208bc3af82210eda2fcc09f818d035e0acc6a787150dfe28b2159cbf30f461aa419886210c3e1e8c18c86190b9617341598d6b06aa0c4c00d8ccc97e72fb4242812697db187c3108e6e8dfb172c2e686fc8f47187c31087a31cdd228614f826a85ff0d2c1aa8dc3023e0bfa3d1c61f0c4222846a787a31a992d266b5894980aa33323d1c6ff0bb217843d148a18c3e18842ec85e10c32172c2e488a10d72109c8f185330d4e3ad46a6852d007611e408e801b08622b148f6883f031a35ac6598dc3101a25224b0c0390291252672b9224914b022c08a8122914317642f08d4d08f2228429a8eb50242) (ReplayFast.packedGroup 6 0x8f41f4840ca83b17d42fd8686a5af0e2c5fe4b618db64b5a54bca9715260f7c5b04a9787d20f6c54b541b86da0dac0c091c89bf70f546fd83d6a833073415d54178a46156aa0ac2232311504e2fe86868d1714143455411808605a2a07c0d1281b16e4101540b84b209741b554078ca22ed2a02c7650eba1d1c2db9400a8071dcc3b881ef02c24d9c11a54018c8e199a9e8c44727a132163408c84a7f704fc35b853ca7f3005c01280dca7ef156c2ab818308b14fbe21384230aad1ace12e84270d66181a47cc8f711f2181a4b8c96f12e2181a4b6c96b12da181a9f5c1f101b94fa61c08e72a7cf117402f8370a7c72ebc2b08ba6a7c318cc31c8af8a7bb45ac2ae470f8a46480a385c70f0e921c2a9e8c5230aad4f3e12885d6a797071c0fe53bb81520aea891d13d2216119489153b99892159c63453b3972a2e8c27c8b9ea76342dc854846521392c6e11c8b1aa74f119c578539f8b524a329cbc0bd15354e5618291aaa71b418423e9054a71706141b853778352124a9b9c75d0ed61c5299ac75d0ed60eb438b53279f521c047d5468b8c661a2a98cced91f5211f47c653178286065a984c05709e14c1e1928f00a5ff31542b38c80a33b46740cd52d78b761d1a963c30524414aa6182922104460dc292fc16d1ac5497617b8d628a9f1b842a7524b8b3e1632903c81f06a5400690390008c3f187c9e95227807a10ca90dc12b030d47ee27f8c3a919f09040a183e9119e06628f6c13704692ea62b18ba8a3d313fc5d151e3830a0dba8dbc03d04d535863118d60a317462c0b9519385f241c2763c21b230d252e2b3894a96533b1c5d747af806a4fb43d78268833b050c0c94199833a08240cc4b1996520e0458c516d8ef645b28c8c05d051546061d88092a2db09049545165a32e0dc28b1ca2702862a228adc06123913b0602e8ec0a29f012c72b4ebf8ef6090475f5149881a32e665c870ca0033cdc8a78f229f8f0aec795c01100320242793c00f27752bbe1c58aee9e3f0e4c5744ec78aca2e9a760c35b05153afe9ab938d08191a2e3bc868a9d6b10dc2a74ea1825e0c4a74dc12b02d13a262dd80da9d0f012c9f44e7d826a14b273bc15f069139ce371870c9cb70ce40fd4e57806201d43d288be8d171b8c345870d1cab230c4554e49814a0362721c03f01b1388612381fa9c23015c22c4db39b6610ba705c019057537ee05682ba8f43106c3d047b18c1a1ec2553c6a1154d37e62e193349bd308ec913430d8c020c325d9c60b17650abe03882ae8fab18343ea4dd9807246426e6c60d1d41371610d91b69b834e448c04db1880a458a659c1371965228630788a0937b00e44de4dad806e4faa38fc4010e3d204619f88109b4b18846d64d9d87fa4f2a6cdc0eb258d15e60df857892cb00bc4b24cc78532331a462c2531189365e07991e89b171e149254d858b9245926bec4451b0935de306915a9173185445c4d738c224eca6b7c57b097535ae12392fe8c3b183401e861c9ad31bdc9934d638dc60d426a6cd4d271535760e3858a9ab7017c22b4d578446086c0fe4d4d9a9a14042858c709a9b284c27f8a189a7f189422c4d3b80b608d2694d149141e140462e4d239a4628642828a0e9a47142c2838c669a4330ec2808c309a0b304c2808c0a99cb0cc418e8fc699b7091c077823488cf341466d846708e2339266dcd0519b63c842358f249a0b34842338d0519c9348666d8f1e9a0b119c24190fc99cb3394887446788ee119a680c62104f533d667a908b066a3f2267ac32506464002233c47d08ce449a672c48308da440266dccdb1e6611947934cdb88ea11847954ccd82060a4c1478df8855f0abc6784ccba4460a2c0bb925e996708a41138c9fa5860c5264ec5cd01e608d264cc241032d21ae12c84230c5a037a2cec4c70ae22a7c2ce888d10d5323e5e380e714350cde17c8336990b19f430344e781d2140c33784e68b0302bc2c084ba917300f445c4c77814a0af2632c77f0e291d4612688d926c6172498b46fd848e03440db46b98492105a2f2c6d50e3509e61c0837f150105060918c870282000a136d1db1ced0506136860d0246321c2228435007610c442487c50fd209e437e84890bca4e6c35486b9023a04843a8814123620a746f8835517db0cec18946b98c1a04fc2228ac5063208bc2e382210d71179609184350bca122437e827904da321c306803b0862211443f88490f8a2fb45628bed088a0154091832318c92fb608e8b4517d931960a28c651b9a15142b54c658a5e2d146ea801303c2023c08a8ce48bcb1bf4136860d0246321c2f28dd1023e32122f2c6fd04da048c643860d27363a6c09085e515891ae635c81b114d92fb6090811f1b991d460a681450632047408f8b451b9a1aa4189832d06aa37c22bbc5770ea21e5a5a4c3a503612d162e585c90f471a9c29646fd888a09e409184350b9617240c486fd0d4e14b400980551d8d1bf637e8e9b0242062413c826d088a00ec30687ed1a16340470b46fd831209e41368123190e111421a85c70dfa1e8c2a28e9f0fda34142448e8b099e31dc62485b915911e8e0918c87086a171c2e5848918a11bf609f83f58b2214e213cc26d0246321c306803b086221243f487c5027e09e41fa85910a72172c2e4842723c61bf46618dd10646228237ec5c90d4e172c296811d084e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc55a8aa523f618e45518899116722cca4c4edb96623c447968edb29870b1c57b54c1964e2a341f58af6a9432c8c57883eb151149d6a509274a97f4b6ca0054058db6501279ccf391695528645994a0a7b7027c9ed4f45858e0b047a254bda052524c593504b9f060b0c8254aa787822a9a94ec2c11d9d3ce6546929d164d3bd677a82931e714d269a48346a9770a447a854b984a6487a3ecc04f0fb152de76682c326a93b3676682931db931ae3138c6b05ba094c17654b594f6185401e92d89def3bdc1dd54b3872e0e145b954b194f64aac90554af86923bde1aa83469dd352bc774829d051e3bda774cee91e1952be14d829f0522404aa56c627239152ae34282eca93b189c16e91c89dd30a4c77454498c42501e14993d2a7ef0a4c680538d85225122159c5a30565264e2498992a6ab3bfc1498ee49dd74d5478d82931dd54d56148829f2041128642984a0a66b0f7461252dd86860dc41dd5147965a2ccc27d8b2e933b26746244b4f853e3cba58ccb19169d40a65938a8d07be2c82803c9c90a0a2762778cf2f052240ba6edcddb16992f0e778829b17853bc680782911e113bbe77e92dc97870a3c7784a6d89fe2cda51dd09d1e1211f485b49938db6264c51d4a5da02242f414c8f0a94771b6c3b58c650d2e191c3338b61285228ec3428d3f08ce0b8c16c85ed0bd21d7408b91870db604443b28a5d02be48040d983a1068e0f6455e4a5d8eca1d7436d874716c21dac13c935327ee35a429883bb069109e65988c3104f2312462a8635228e44f251dc1170d2e191c33385e918d61d748c386db0cd2501c1768d8b243e4cd4a2d8373073e323451d8a4716624d449dc8bc31816315c62a8a5d04e218d45e482c12041291e5368b3094773bbc7968a471476306c96e84731e493cb6515856716993bbe3458a471476306c79b4a6d94da2f0c6058c5718aa09c43bc93548d172c5c5a68b4b0d162ce2776c6d118c931ae16e82ed050e0e7c90f4c1b8c7218dc6354a3b97923c4403782c114752f2614f8291200d297696e8a5d05263bbc2608eec948f291c96e850514ba18e423a8bc9183609c47764a5d9e4a13047964a4780de3bf4282848308ee2974523827120513bf6148829f20653bee9c68efb1dfe11d477e538da71a120ca4e4f11a9563c6c78884751e2952aea55848308fa431aa55d0cf08ee43aaa24c04b235b00bc8d6826aa77b00ec8e04c1f81360b0c9de4c1d8c2a1eba5becb7d15852ad655a8abf170e0f9460e4adb95b651225becc2107ca2e2a55acab507d60f7c5be4ab595360f7455a4b83a76211d4235909896ff0f7c1f58b7e8aff1dcc3b89195030a15fa55dc3e5183d2a8e5c18aa307ba2aeaa54c015004603724ced14718a92416482899ca94f30c48fdd1fb1881529630787aea9471df420854678c2a4e22482d467073224121a7c6e3069d52863be869096c31d943ae8b60a93f305c1bf8a7ea93b11dc82c548f86a6201c1674e558ace30c251ace550d1922663bd8411081e0e6451a8a1c84f319a43b5889904f12ae6a478ab907ba2a82a4dc4db023552663be868ca92f1d743b594958da21c62a49c77d0d1a22cc93a4b8387d60f7c5c15491854e40eaa47c3eb07be2e02a46c0c9019e45a23d7c2c30f5d506691e941924413b6e7d78fa509063b6aa45c21b0456046aa17c7650eba494a13ccadb29160dcc13c942f154a49d46404899906e22646408c6918ae1df4a46548b881210443be948a946b0fac1ef8a34a91b1414348548b95ca0fac5d85489a912133426190c4a913438c26090cca90f1dcc3b88abd02560d1a56fc42309152b6e120823d14392b5e09d853c957b47b418b457995b62af456b857915bd09e613c8c18a90b320463984ff18ad26764ce890ea15f13248575483892a3e7213ec04f04f952060b28202a8ff16b43a348218d960d1a403c807104151f69ee9352a8f713f4638547986623fe2a3bc7650eba16b49295475a16e1bfc85c5473a16651c689f8701227951a67e6832320c5298ea348a62a85b0c14a1683d6a8df00fc046546d84321752031c45300c5452611e9148a79b4f3403b4d219a42281a8a4c3e922914f463b593d1190951ae0988536a8d30e4c5ed5467920a0e044805465a6a642ca4dcd0ab217a1194850499d93720dfc4ce479f94da13fc53c41db83b61e7a72dc1c51cb60f5aa31c6cb06120d0a8f6c7730ee204cc8f654618ace2702a2fc03d00723faaa09c4232825421618e9084a8bb41c419290eca8b71d943ae85a324a551666408a7f0aca31e2a11c62508b933d6a118cf4a8af1aa41895413884a504ca2ac0f309e1514e3bd8c40a2931dec8a454518a4a156aa27cf2f221611f489e544d9ad24d4aa25c62508a94b6e2f492daa7734ee453953dda7de4f72a24ca6704722b0aa23c399071a2932a13c6a9284d511699182f918415106a2089e0a8870e34607544193a615844e1543f988230ec27d8c34a5b717ac343440d847a0fa420692db03cd504e2fb9412a87b193c25c543b8146028411a543980b61162a1bc651057550d617c9322a86702b411a543183da0372a17c305244250b6111836ca857109c29b5429801e006406e54278d6614f2a12cc3b186a13e461845b58b6a4e0aa11c6b70e15508632882b893271d943ae84db0e8d241648283871325507e6558488881b) (ReplayFast.packedGroup 6 0x101407c823503864aca586c63316194e7e12c82e0a693301c17047a38a821e8c29c52dd80b6115a962c6710d22200c16948098ce64b1440482d2821749cc08552758cde49d296dc15b03fd256e4ad895f005549b6047805100ae13d292fc2bd05c1492e02b808e997332e420851fb8ca612d24a5c6391295478e1d586b8a2cb06146b49195181e459242ec6cf18c9202642e8808829b0504005414784a21b92002c14d000a051a6bccd7904c9406e211901aa31f0e541be8a5aa2f309340ac936503f542b684e8479216d2e0e9d88b83214a1184856515b8dde505a82ec77928a53bce396924a9bdf0e1c92f4d73806235ca450c02f114132ae396939e8e1f1bbc3874c6b8dee478a607c62d22b52c662388dee962b108c8bc44e58b8a139255cc6db06912346342867905d922cea5e8237981e0e141cb8c0083d31d7493481e91956525c11b94b902021dac08a869705da3bcc63586830d0a38444599297264a234458a8c1f231e532c55c8c0f0e061c1c36d9142962b408c58c94bd224647eca4284ff07022c52468c31911a2307c80c905d23db2e0c23990a4a0bb26742db86db02be150260fcddb1661234685990a11ee2133c60f48b38d0a1a0c70894970ed6417446688d123c619949a988b320462cc282ed4970d163cac34286831c221dac8f6905d28fa496e85e8293202141763418647002e0104893905d284e48228f6cf2d13722cc2607cc0f06fa30ca8c7d485072e529a89ac6350c723152893c6db0689417636c8348a0531d141a45023853a0a3c81a501b8c4a181a80cd0b70526403a79cd1151f5a132489a4cab8d2e1b6c32387650eba1d1c65585b70ccd32ae0f48349068604bc11b808500fe52e43b2876b0bd217b42f78c6b05da1224342918f23c632aa61bc5530a6d23463b588cd11a2502c1b583092411307e8088f71217a410401a8293183d309e26984cd1edd2e26009801b012107a634b81e896ff00fc592c4d724d92c7e58f8a8a95ab30dc61383df15a92c7e58f83df16492a765c48b7f1539396e1498fa8957b2ae487e846f221d2ae623c8463224d291e88587fd89a63e92345c015003a0242334d0f308ea432a0f4c1e90cca501213cc0571a7d07a60f4864706e608dca0086090bda1b6413c82e304a6362c1cf92db1e56045408993390eba49a426f82371e56537c3b58eed063219a4a2d84bb28aa015c048802d00820d1c55e83bf0d163cb43fe8a47299611e489890eb1f521324a6c4a47a9c611cc86794d126a11ff662a87fd21de4d423fed023205610c442288970d864d4431a85788d17291c3fe868b15722d86817829322792ae6a718faf222e133ca6c427996c209e23b8c1a3046909e6a5594010db217bc2f682370ee61d943b892db01e209e412680830352068c1d0807d269208d213cc75d280207a411b85e91c221dac77683bb1ad249a43b58eed26a609e4459d14b22450ace231847908e6449a0f4d42f0b6e08dc044875d24d201fc0f482e304a60eb41cf9413022a044c55c942f091213a4223874529be117c3b294010bda17c41598e5b157a521c1a3818728050acea0085ed0c121d1432388b328320ce48f682b291670c64a108abd068e14c44598c2d203643bc594cb29148130b65a68b430aca28aa5becfa5225a132488548b396fa53a461688b3175e30bc571c3e515c530b6a6b911696fb2bdc82594cf29a65342551d02f1f4a417489e860f05261eba459c635175a2b841f28c2c8aff111c6b441e9a85e31ac11b808906e61dac77683bb05da1d143238b6101e21a14341876b25523bb42c8875d24d208dc044845f06321dcc3b8866915b6045408c8ef3091232ac8ca81850afe4b7411a86b3037216dc3048f3903d222cc875902929ae443a459d43f11662a8c5be85799f0e0b0c82741e995b607a444c9019218e0a4c3ea41e98bc650fca6690232056102437f883924b632043e981e90af13ce679c889929d343cc149901ca99b533455154e1980e13728a5d14b29c2319aa73c5051695538e31b863919011ff63fe868b21cb538c80c47fd8d1640ac23a8f87209e439426782c30ff95396230847521b5538e14990eaa9c3452c27c8c70a4cf499c20454df80aa52b2a6ec595111a210a7cec4c71f39536e057858503a5536687788b8a9af43bc6c154d5858641227dcd4c903be3ee280dd0232056184480d53ff8c2a00f49ff4b1b8c6a2c6a877c2c705823d141498f62a03700f42188845112e32c487782932035534e16082c71eb213047ad54d185820b1c7aa54cf95162c7c1f28af29b0700f46c154cd8c6a2a92811d0f90526408a815d0170526433a7f6d11b052640aa7dccfb905263fb2a65d0270526443aa64cf4b05263e5292dc6110076496c3615037814e136406e4f2d9e5a2cc2428c397150108de34b82368af3528c45988390c6a21442bc4ef59dea0a7c1489036a98f189c14348b39166528aa62cc050706299aa5ecb23166a0e045885499860a48f2814d4bd16953ce62f190291e71178e5a585e31671524e3078471009a46b2589ca29164a0dfc5894ef385b20bb276dcf3705263bca5bed43f29262eb24c9d0b31e16120c85e42378eba49a43b58eed16c208dc1718253132606dc55cd2db2809226655c8b7c846f124c4c987650cd2363463582ed05b20f6434280f1023608dc1268edb1dd6)) (q (ReplayFast.packedGroup 6 0x52d2623c609007a3aa42f58c951c2604541998c47197d317e01e8cfb1c1a04541998cb7188f4b64450487f90fe3a2467d487f8c1200f475485eb10fe340c676857b0666338466f82c11b0521fe64a91c51b0a036a3aac609007a3aa42f5842f1b1220fc424810110961fac8b887e9087e21fc62f8c5b0eaa036c4538cdf0162311a62fcc5b01b633ec2e285c1093e025c04f8c4698b717042d4928318c5311e6768cdf06660aec16a93ff0526336243fc5eb0b8a170426d84d519f6127c0038097013e337c15d82d505964fdc66c47618c1236bc01e8ea9099e10bc41f8849109645c43f4843f250e1d34706875589aa17142e085c31c2638242bd8c4718b6111c62f474d8b8a1704736420d8a3608346d786090b8233243a68ebd099a537445f474d8c1236bc0188ea91d46170c2988d4b0862211443f8e231d65083628d8daf041915ae2238488888320fc215421585960bba106cdbd0c1200f47548e851b1248bc905883f109621243f480650b8a170c1068d4b042a011c02b84411ccd08560208eb32416211443f85c30ec215aa106c755041a08543a688ad0d1a22c43dd8107058e3872742c4cd099e13047424dbd8202182472884cf099a13046de8e851d5310c491b85189d0b17ac68a8ebd1cfe32547514e518b8a143c421c843085536f601b81151a2936be6d7847508e63aca6d7ce4b1aa311fc71f4d1b8c8a365228cc69d0b82170c28c483d9b7a47746b3459b8352024228dcdaf107a166c6a885c10b86394401d84cf099a130468d8ec31d0a192c64a8ea90242146c436884526b1213e43f884e9d73028405391749c4706342b5443f8b8a170c21f483d9ca236bc2cd8d510b8a170c75c883d108a210443f88630ad2143476486350faa0cc47115239853a26f2736c09d093d36be6d78e508b37166c7284ccf826200aa5bfc6eb24052c9644685948b3717142e1861516fe333ca10859b1cda0134220884b107e2c9445f4d898b8a48e22cdc59b164b13045928e848b372dfc667859b1b1201842118259284217142e0920b107e21048b8886910c6143c0828d1b008650bc0158097014e127c742542f8b82170c08e81310a363aa2592c4cf099a346c761804316492dfe6d7942f099e2dfc68d542f808217142e1920b107e2114420884b10fe218c2878101285e06242b58eb8a85f022c2e285c3008e015c2208e6ca473482c421850e96ff13342608ec31d0a07e45bf522f8b8a48e26d7c4731d712c960fc8b248b3750841488615285e04040828d1b0b3636bc9c4459ba84236bc2cd93fe9b5f12fc266945301b5166e30a80310b8210bc422888f1c460fb41608daf0b3648bca29c1f91d8550be30a942105223a1aa10c4811d71505e38384850c814cb603e921686071884025883f06061fac996480981d620226b8cd711891504e36286cd1909501620186ed0ee933860588ce0a79301849e445d184a21742a01c015004603629cbc0bf272d4f263168458a7471bcc2ae52e18c264e8a944c6af0d561dd2939c6ef0eea1abc2af5239a416210c2864a6b94d628240348b2c9087219442151e58d4a1a8c3ba5023848614049444eb182a6058c07c4df581d648e26f9cdf51be608d2746c6e90dce181a71ec64d18ed37b63c583ad0d711a4633785030d21222e121888a9b430ea494b45cf8b5a173a6b6c6eb0e2935963bf86cf11363194373925091ab111c8da822b09e9222e939810c8a9f05bc2b2854e8dfb1d2420845b58f0a0eb4a4a414f8cc6091c07986fd1b2e16d402b8027084619e48ba85cd0cb245547108041111602443b78403080206a40a781591b8e0c3c100874520da35945fe488b808202448cd93650bfe455237ec1150b6b009c079867922ea365c2e6824702361bf42da85cd0cf214ac6468781280916d63b786290c9645548e2823528063612295c78111aa1dd439691c4804f365c224844725c2108c33c80f322ea17343c085b5048e198c32c865f05d214ac44581150112009c30380df20461dd42018b15077623349eb8d079bda339c2678de2962b1b146324a5388060eec666488b8cf2091c1738d97181e198c07991750cb24554224845f0b9a137c2da81d50d12040408d80c7019a32342b78d850b5235b458a888b127d14ae3c08679048e197c32c86631b2e112422392e1084603cc8ba85cd004e181c06f8eb114a6046c06380cd191a00ac2958d8494a7091c08081150112408c3ba93df14a638f47468da11a0e133c3d75023a2aa1dbc35586f1046a36140c3802109753ac66cb84230892197c01380df0cb2181c3c08679048e198c079917522aa111c97085cd2046361425d91c50042479475882350eea1bc40c34eb182060a4c75850239b2e108c224865f004e037c32c86070f0219e41738c0f0cc603cc8ba85cd0d561dd46b691c523ca4f248118df2804f1e0433c824705ce365c607866301e645d432c91550892111c97085cd0b6a008c25d85a90e5a35b411a8775127e009c08a8200804f180c0138ee906be061c37c83af1316097c4b5488b9dde3bd42cc851110c6222a6b6cd971b0a109c2d485b5038e08b46b69379022a149c8de925127923ba449f54059b0a02d413b85332489500e2a9805f08b501ee375855c80f301ec0008078919f0e2c467416182c2034c10153b1970e0e5c5cc52b38c521dd20abc157029e) (q (ReplayFast.packedGroup 6 0x9c00385c50b82170c29185cf13ae31d463789d5107a22042288c530f421d34421855b01e61bbc50b86070a0e197463147a18b9e170429185c318ea1714637883d1102009c3b5875d0e2a1e82421c5cf0b82148c2e18c750b8a31bc41e845113aa275c013800722ea1d342ad86ef06411d362e089d713aa170c63a85c518de11444408c530b7e08b40bd855523de29f43a68c7e907b15642ab822b0ed613d23d0c5c118fe314c2e18c750ed6480c53e874d8ace3aca39ac247036d148e29185cf8f06173a360c0271d6611cc7254523884e001c2e285c10b8631d463789d50d82314c39a84510e9a03cc50b85070a16318c63e85230ec3196c303474d8e9a17042e18c750e6a1714637845113aa109c00391750642148e2e085c30a4631d23a6c5c10b8631d44ea85c518de109c003874c8e6b17043608c5313aa171463785c318ea109c003873509ea1d362918c848e6b17044ea85c518de170c63a8007045603cc9d1855d142e1dac377850709de181c2548c628d8317044ea85c518de170c63a8427000e22049e884ef09ea08ac05586c10e63192c25d46c1a74646d43b586ef09de12a430346ab89de13c43b5822b0abd190e27784f10eca4c2a2c4c5870b121d94988460983a24a8a2ccc7830b31177e73f84c11c9516662cf946d1de5165e39887350c0d14ae33c91748a2303cc27a44a58b8a170c6308c6d18a214142838c791b2e285224fc5bf0c52322c3ba44418ed613a42af443fa00e2702106c2d5181d009e01384bf0a36182c2e285c1087e136c26c85410086083471f8e751d5a11d42158e51107e21140809171111e127c2cb80971935083630585c508fe21fc2cc8e2f1c8a21e443e917110ca2234252850f041a3654080852a887f009c25f851b0c16177c220843f08fe14422efc027097e146c30584d50bbe38fc23a8c470855177e01384d5097e146c30585c108fe21fc2cc8b251c8910fe25f860b0b8213742d085ab088211fc43f843f18a6220471444419c7e342473a8475088114ae0ea80948a23213c2cc449d8c92192c2c343218c96181a013c5df0642009a220c0370e9a214c21743218a36182c0038441099e13342608321093a182c01e87611ce9143643d88b6893b182c2df84250c9632348e386670cf21e042888015005a010c75482770a56127464a92890c0e18a43d0449d8b463a72190c5bf19f6320c687864b0cce1e0439e8ced0a1a1274190856b8d2e1dd2190c69b0d561ab46818ce306421464360886f117514363c08c830b7e19dc3ba86290de6143427a80ab0b4612ea286c5c50b8612d42cf8c6c893b1094611860719be008c12e8d6f19c6340c01e82c1154d1106003851b0b8a170c2b586090a1e143408086890cce5004321864b093a036c22080bb158e2b3c97d8ad0893b17049418cab18c5110630585c50b8233ec24e91710881182630588428a2340dc05391c7029e0362013c5df0c12009c679851b1736146c9438e02804f3224003851b0b7e20f442686670f02144442a8679004e500c4308425191a029c6c291b925124a5424648619956220427748558b8a17048e38cab18dd144634485c501b60404288886110ce45c43f482e7267636542528e2f206e00fc0218cad197e34da252c5c50b82027c32284a4909b17142e086430c9619347178d95013e129442a884d087e38a444180db112304542494883995622062e285c10b8631d42238c6e907b4a0c97480da8c13177c28d8609195a20f445083331c0520f671f87e71102166428d46098a36177c71f86ff0c12379438d829d166918263048d370dfe182c7528d670c420a4c31e88a311021662304c60b00720cd42cc8879110621ec42587e9116e10fc91c826b1d6e38a46f282931079177e23a8d508ad31e1c6b6420d8b82165a003c51b041a15a462d8daf1c96001c6798b9d1c05001e70184bf0666001c65681150b8a170406d91b903f2025c05380a51a6e38bc6ca80390c8a229c8cf84a4800f392c6d785eb0c1217142e0829f11421f7c3f0917110d21e646648e2f000e142431d85df0c4212946b3809f11223652003ce4b11421f7c8b8829f0bd618242e285c1271a46b46b380071122346c2524c5b8ad2083428d8daf0bd6182470183331a3e33cc26d856b18b60b0406d8d95020204544488cad271a359a68fce031c9636bc5ced28717371f9c44085991c7d15ae2e285c3173a2e3c2b58b9a99b3111c6cb4cc98bd6325428c8e388b33170c68f4569841a392c1068e3f041a146c6648daf0b861bfc2b4887d10f6223445b820d1c8a130c71784d119e6029c28d86090b82166425f81d501ba1b0c02183351a6d33267228daf0b82170c71f86ff0ad22c96592887c996f029c02180d898bf13643aac0a701b1083628d820d0eaa36bc3048c5f099a00f475687618b861bfc3b084308f4300f4730843f10961e8262fcdaf0c1217142e0842b107e1fac8b88c5f0e9a127c0038097013e182443f85eb1a12368c15d889105964fdc6bd4c5f8c1236bc43f8c5f196e17047568d092416362426c88450202223c2cb81d501b532fe19a88a0996f170473c94dd2415317e3048daf10fe00dc2178c47908a223c2e085951d5921fe2e186ff08561d8674985688eab083428d8daf0ec21d5426084bf10fe182401e8ea918be311c6818ced0af60ccc6708cdf0582) (ReplayFast.packedGroup 6 0x3d3c2608f4c8b1b433c863846b2185162690d82348a47148c7b58f6f09823db2291c523213a131484d4523899e42ba276ce6909b912c630a860f214912be86c90e709c24382252c25b273d10868ca9160867b35a46078c6a85571bb41b6427ba5a607ea13ac79304f509961498dd880e3100c25884a504ca01c49f88035067a34d413a8dbb1cd60cd42768b5e84eb040c2018323055609d45af433d80e200d49f884a504ca12c4081840108064ca46dd82ab04ea2d7c192831b1c9e378c4088aea84eb0bec17c827104ea25446bc42ab880610145a882f916a501c62588cf100e24ebc6dd8d9307823802132c2651b76380425784b084cb0c6425881030802100c20283ff277e01c471b80350842148c69a83391c0e0cf46f18e010d3617ec727828f0572184c1328d930fbe1f9444b85890b1a0aac5ab458d87021aea2c4c31908060ffc5b983df152a1aec0ac93c31465148e201831909da2bac3fd810289db040c3fd840308024efc71b8421020601c401a93f10242101413287df07f209d457344b18962040c2008405094a2d541388aec8963100c2008b71094b380416084a4895f0f04252d3b71b251116310863a888310042018339061d10ce7238433088212bc7484441894a33142588615007a11142209388895f17242e684bf0982476c73d44a58c2a00f421984450b921734005844104d21f9c42384a5085e12fc8ed8e91098239ea252c45f08ca204c7314433888a344401a84411c8e344401a84450c2a09a43f388471b5a39ec21984bf1c651116257844526760b2c2918e7b094a33142768e470c2a0b546c08e91098222fc41f87eb1fa2002a291d3d9088912962918e6319ae17cc2528e7b1b224f6468882c31b4d1296229814d00160a4c74884ed1c8e129400183311c31148e2228453029a013c00584ed1c8e00f49ec8e7b1d221304270843d0ff2215a276c4991c8d12c623e800a8933126400544af9a220b1c70c4445888a369a250c4c10942482a253c29f001512962e585cd09824ffc22f846108ee398c6fe8cc4893f184c65a44538ece1d7c3a3444585823862220c00b053a0a7c1498df7198a05342228ec50882114c19a92e10dfe3aba229cd470066335468844418d3e1a746ea939b1d3d10fe36986c70c0d073e20286830ee9072e3539202800f127c9798006804f073c3d040078b8617140138c6d088217046378521094a113c4e789cd0926001c0e781cb0056010421f40078b8617140138c6d0882170463784a722b6148422989cf139a12942268597000e0c842c744a78b8a009c2e18c6d08821704637852108a6273c4e684a5089a165c11185a30b1511062e28027088112962e28027091211066d78c4e887f168c29c402d82f609140d7402788a611043c0852308821d6c25293ef0962009c01684ed094e001c21f8607095e1d0498a45238882148c25844a58b8613b422989d113a612c42538441094a4c5425786070c861e0463c44a588a6170c27689d113a612c425384410eba1d64003852f094a12bc30386a508921222291c5a1263912c62208783096114662d585d08963170422084b10b82170c0168c7489db1e0c22044b19b5e314a253c6c9000d1296277874d22e91106220849f8e8a001a220c49f0b9e001c2e085bf0882275425284a708a213a42588320894f173c22085c10a32122462944a58b9e170422089d513ae127c0038453094a1aac27786a71909129600386c90b9e110422985c113aa275c64284410b9e170424f844718a611444ea89d7000e45d40798a170a0e142c6318c7d0c2e1d82220c49f088214842c44441893e173c2538441044a13b4958852288831cb424f80070b7e14842c58223044e11048f28617093e13d4223851b095e10942e786071b5e270224fc5cf000e17042df85c318ea274c4e8858d0d921cb436b8c85262612bc30384a509ea1124314849f18a21dd423a8c88894b170c2e789d313a2001c36b86c90b8231d42c6872d190a4c4c25384eb09121292321c5c10b8631d43408643094e3184282850918a2285422485108c8717042e18c750c861124352cdaf18a1177e1d386b88b1b173c2e185c10b4631d22c2c39f23ed160e35286a71ab915ee0e8873907ad149e1d891728a4703cc118822b0b7e1dd4293842308a2111c00385230c2e165a293c55f0b0613ba291c9c91382141c476451b8d02114427a4321884a185c19044b1a3ca1a9c351822d0ab5114e30b8006805b1d743ad88d4804f17d42fc84510a35001e2e785230d82114c0168523000e16fc2e18427004e122c29089d10a52149c64284ef09ea12c42c2857b043a08c497e8540804f109c229802d0a46009c00385c3088e11244e885970a4e321430384af22ea08942c685a10bbe31823d0c1cb00551b062d1853688a717142e18c6d0a46009c29085370b42317472585df099e352468a402d8b8a00b43608c4e805b148c016852108a5146e64284ef09ea12bc11593a30c0d146628c8e3f08c2397228cc46908e638a2229c5c308a500b62e1802d08a71b04628402d8a4620f4016876b0eca13a49bf855a805b148c3d0822b22ea12c40bf883d08a6108c013851b1d4614644368845004e146c3608e4b13821844218802d00551e8641e84510846148c003855b0ec61bbc3a69175095e181c36089c08e9b0894275858e8a47)))) (q (q (ReplayFast.packedGroup 6 0x1c0488b44398d3a184c01c88ad02421f7c3f488690a3a147c21c843b0fb6126c1fc4905882e2412687c745127926a630a9370927b256c22f854b003e005c0488d0f12b634546888425084e346c8829113222e15c414e89a91279346e68d84231a3f11848914d1b8846109488f90ff2256131c30a803d053a4d3a68ac54b084e06a429c4d11884626e2687c95b0846445489484612275342621287ad8f5a2df488284c51f21340e19983311ffd181679c8605220a132c7c849bf8b7614da4adc0250052007c00b8cc912b526ee08682ba8c0b131c2698f9e8a97108c8008adf0a9618144dd89bf127632661489034937f0a7c49d49bb95be3b6c49d454b95be24ec4dd854b12bf0a7479b454b88463ca456f8427197a26fc79a854b12be3c2c1cf83a10746035c48389c714bb09043bd92a693772b7c2118427197a26fc4af8d0313760e7c1d083a301ae241c4e3824102de1dec3708411106a1f244618c9927f61c224ddcadf1a0624ec2118425216242ac52e9247198a468c4dd4d03853624ea4afcadf130a24ec12f895e936b1d8c3ac8718935f1dfca4a497385ea0bbc203810c84fb188c13e492187f60ff44b948e9804a17f415d92ce81af035c4da485588461094a2a45c58b4626a206bd2e9021a0bc400f80170052009406b86630b89035e25f88e90b6226bc06b89b48b63108c2128cb6821b043417189b525d204322d5c59f1351043608689210b620b9468185aa90a721544294d038bde17f42dc86668b570b9468185ab1255340e2f785fd0ccd33ce3bc80e90a0619bc31a91ea8d4b0d7414545b1821a24842d885ad05ca1a940ea8025002e035430085ef0bfa17dc4b689db1286331467983b119c6273c07485030cde4c6a67dc29f297533ce9168cf300d2242a679c0bb135a0b5476646a583aa0b94012801701aa16b43c285b1198a18042f785fd0bee105c10c824f245a25b44e789db1216250c05d850319e601a43528ed1135a26341c182bd258e2662679c423084e05b40b78cf1933232f44e945b18bde17f447782e50b62199a676c219082d24860868921084e33b40ad853899db48b466a935f0846119c4e14ce393c21de44ed4cdf89ba199a66ad22d15bd26de124921e92430434012801701aa24824d8c029002e109c29c85370daa05a2490c42509ba24824d6d29d1da526a621284271a3124e627e89ce924317bc2fe82e50ccd04364da88e9198a26bc08689ad01af13f406b485f82ca14fa086c6630219166629b85390db605a206bc9ad11d2009400b84252506166449080d7136202f4a4145878846109c0bd8558821b043449c42518dd64fba086c10d0b0e26c2086c25111d2108c086806d091e26a23dec783245504364db8cc5135e140c07489b50f063354945885f0f7a043411d91bb124133563c18029003e009400b849525021712128c9b711d233144d7850301d201949168587136226d4941825126c224844d6823b092a0434920928a999f1b3ca154587884a109c39685870b3e26d2664c423091133163428423084a03f427b4cbf8446086c0ff4cb78cf213ba65ac0fd22f532b6122815903fd326e7ed8fe30ae23f7a64ad399232e04dc8c44c8b848a4d0a644c2452795320e85c832921d931f630b866698df0ccc4294c638e861cf43ba4c5b97ca159c5284c4f98460dba623c3050779308e31486f71ab12e761d2923a973702bc25e4b738c521bac6ac4b718cf209e2587c38b06f22c3a523c6470c921dd23fec7fd148e13447c84b5f87262c125abc32f065243d25aac64b0ff61b241904b53a9122d468748b25a18e134c7bf4ae78e761cf42a04ad18dda4daa3fdc7fb09aa1502567c4f308412a9e0fc824a827721bc09d9194952b0cb42ed4a7d8dd6514253bc76b0eba1c72259c0f709651aae3c586aa82af09140ab81b081eb101407a80af0469293e37586f70771285e15d82b70caa0f5a4fcc6290dd611724f1c4cf006e10ba4eac0372609274626c8d48938313f459f49ab81e603b425c4951a16e133c7ba494b8c1a18846d947ad92961eb23fec4cd0ff9252e26084c91f491eb689684cf1f3d12ce25991748bb718549fe42b1806e026c06187ad0f6645bc42482b10bb610ba46ac56502de46742a748bb8cf2508a45bc6eb0e39229e079852a911b1bac2ad4883a486122a440d4d51efd21fe1c28bcc90fb10fc6b6487b82f2464243cc87910f627bc03789e290f701b40358a1e90f32bc44fc8069147121be37b938a90db111c288486783223662432c04b10c91086210924290cb0a546c34861a72e27e232bc0b10cae0aea42ac32506660cd47e1485390a60c8c198907890a73f9c18e8fca909f1bb46d0484d82da4afc6f748438f16149a41ec5cb25912046961831683d703040f547fb8a8235bc29e47f985b647223d0c55508b91e4e3098d248417091c0ff410f8082333a084c1090416043a3b3ca7f14e613ec53c4761843e08b40d743098de20dbc1b8830907791d3614a82990e19174615b82b9004217423a0c287050a17cc70545df8f16177a369c1c7195616a40ff82010d83136465b46bb856e02a4a1946ab874e1bb438e46a5871e01a411f8143255a37a2321c271129517462f985fb062a506a2d7c5af26bd17164d689ab005516fe2df92d714ed16fe1c68399149d06660cc824125ed168630782668b2f) (ReplayFast.packedGroup 6 0x1b842e18425084e33244e18633226244e42b988d2878f1ef41e389db0a16151a1e3c6630aea272a12bc1950b1e1ef44e185c5032a1ef44eb840f0312108c2128427078e0fdc4c686db02be07a429f82570b6e273c4e58437092a44748908fef21f6145428b803b085248621fbc38d0dc20944495857722910f1e2078195049a17141288601005217bc2fe85f70846043406b87851b1648ac4b683f7131a24ac4eb897d07da0c544d281bd0e4e0a9c1e3882b1186138c24d854b035226e2271c3911285126e128857719e9103e0ca842702b616ec29c43f78c0200a42fe9419243e0e9418942578846109424d4195832a242c0ca840f04ae23f20cac5c5032a16ac4eb82578db6109c2d68536832b16ac36d816f110a1b842e1825108461094272851f10b606541fb877b073245b40cd88d50f8e1f2440d88dd0f0616b4a3b87470e421cbc44a82570f2e038427184f713420f7c4934257837a221a0cac85b0db605bc128842701ae095c3e387b5032a066c09f83730a7e47dc2db892b11de272c29380bd020d095e06b878507fe043442d86db02de170c2a185c50052007c01284271036095c46ec92b0cde23bc0de85270f2d147e272888511ba147c06b82e904a64aec495894313b6338c58d451f82de094452e42578b8e16b412b91f70a7e1d1c1cf872f1242074c28f8589037e4b9246ec373073222b6a5c80d6910f06e40df891d24424b1c17b8def123116ae2078885002e00a40b4898d0a8600a42d585ad0f452216207885f2506263242fc5bb084e1b6c42f440f881e242c9418885063200a400b842702d214e2442c40f0b5a242a207c31904a200a400b809f110a16ec2db816927f2103c0a183ed1fc1103e1288d09081d2216128809f063200a400b84270a7205a4941825f1285216e11c823f11b910ee21d904a90ab0b0c7b8481d8122119a40bc38f07362ff2406c2510a951f6e17480d68aef18e44a145758b6224e22a4c423084e1b843718cf08a4f03a407385488a3f101c0868977073e264449b827126ad1396128835180ca152a128c423084e13942ac821b06a24fbc3ad85d502d6161c1288cbd0c0200a42f785fd0bee005c48589e113320e1c29b85390d6e04fc8ac86db02d2263499b89a505f2358c40e8817066e0f844b644e586a2109c29b86cf09ca1ef4664944089cb13944e9928306a200a400b84270b3113961a884e51362147c2b285631992271a28fc90f0ac2332448344e58a3e4a0c272451f86a2333a272c90b0aca27821a8c5bb06a216dc9fc449b81e613da1a8c5ad084e1d1429e84e50a4e27842b2890b02be263428f8351063a126a293c4270e8a14f4272851f0b5a0d4417b87430b76168c24d892b13ae15d40af85270fb515d649584270a7a00a400b81690aee0d0c4e783ad0aea035a3edc0d707d226323dfc47f220119be1fb83fd021a25f22cdc66f0ce215264e78cc512f9147e2d6859a89cb108c27293ef084e156410d875b230e139428f8547884612244e1451f84a2147c2b389e08a3f161c485440f8b7616dc492435186a216b42dd892a86a316b420783510ac218042f785fd0bee166c24d85470a3e0fb44b645478c0217bc2fe85f7018225b224dc5490a8e132424d459b8b6e272a1a8c35109cb16b44e9440f8b5a103c272451f804a17f4213851f0a8a3e3ca5a83eb0582043415d8f5c8a3f00942fe84231f1252d416083eb13763d5a24dc423084e126a272c5a313ad126e86485452185103e1a88591084610940de84e513c2274c4e78cc512fa0ff42bb884301ae08f428f85b113b61df4207849b01c213c22bbc90b0ac615dc4e1458f81122b7a2a3c423084e3dec2a28f80893717042118427107220c410b849b0a8e435a2bbc85519a913962db81bd03aa0d442c88029002e109c4f089d313961b3c29e8575021a035c4be8843121605a411c83ad2972139427e88ee8aeb12542a4851f8c0217bc2fe85f70a3d15262118425084e434c2a290de89cb12541fe8d9b0ce603ac42d84e5110e151c2ba435184a20d442d689e086a31efc9f786dd0846109c65e82510b0e1d6c2ac821b0a9205ac2bb8351103620c4411822b084a1dac27b82230ec6163c48589d7139e1f6c4958239037a166c6ce897c8fb7180401484250b7207ec9a589cb0a6a0c4c4c6849520fe0ccc83747bfa7de1d6c21184271d8e15622cdcc91021915de2118427197a16b44cc454986e6241228fc3eb12d914763768718893722142e185450a9215da21dc09f08730b1c1608f5e8833136c06e43f984521dd215fc03d0c2a131c15f8a9e86d718548db43018dda26ba133c6ed06d504a6891846108ea44aa04fc09f0846256c68f8423225611d4891409f927a126c1339119013e0c8c29a8fea813f099c88c849b127a256c29a8427222604a422f854b003e005ca2f8feb013e1efc0a481890121027e213911302521a842129105084643fc01285fd0832203443483010a3a0efc21d83f9013e0af482b4267884e444c24d8425220a108c87f895b0832184c19284391fd6147c850859b04ce0a7488b459b884e444c35087e5112e2ecc88b451f88be152c00f80170b35126e687911909360ccc865449b8832256c21190ff084a4414213911320fa343c88c84391fd6117c4a9842722261a742a5801f002e0ce4850849b25c200d44a48f908937)) (q (ReplayFast.packedGroup 6 0x6ee080801d002a147c6c5808b0abe161411d84a504ba09640dd83e50bf2266c4a3890d0f2f09c403487cb07823b9a2fcc51f0b0a2554080801d002a362c0458797078217e449887cb894a096412d827100d23b922fccd8b0c0617c42ff85f911f11e5e30185f10bfe17e447c84a501ce0ff412e884d000e372228fc51f12d51d5e10a84a48a3f147c12e825b247a129415389a28e97152c49a451f92d6097412d923d1346147c1f28549127d147e3a5825d04b648f4252851f125a19c43ab83dd0a2a247c6c5855f29720e7c479892f06e6244448b827102da1b8ca4747578a92244228fc25d04b648f412c82e9123e16ac802851f12211d2e011801501aa1c84494472784b63d4c33180bf12451c8625282cb04b60f947a980bb018223ac384c66305dd19be25282cb05d5188e12292da8c03129416582ec8a93096412d85488bfb086c20b45f784924b422f7c25d04b22e722ccc25904b60b04772458f84b2096c1608bc88a4f097412d85268aeb0964775455f84ba0eb42c745158a2a157c4ab83ed1235157e1f083e3122514564a7898107ca245227ec6cf0e3512962528575127d12962ba85150abe097412c825b094a19ec17082e5044a08ac27e8599139a25ac4d982430bde1ee441b83d313460f74204837306fa0da44cb45ef84b23bf48d945c5817e170e72d8f4e8b33145425282e70aea23b227ec515094a0b9c2ba88ed0a2a157c2ba89cd09fa272433184a48b1f1b541a144a58a2a12942e1858f0b8a16642f7825d003a096412d80151dde022c0d483ab07620e942fb863521d6420c8308ff706460b044a745f78c0609742f885ff0bf2266c4b88bfd134e0f848c945ef803a096400a8bc30116175e127921e8b8b15d447685750a2a157c28189cc8b870bd4252c57512d615d428a80f1094a07a412f898a8b630f744d1458f93b215d628a85750b1e03c4252875d24f116ae2d5891307be255a2d5c3dd07d6246a2cdc0e9095d163e2cd85150f2215d42c782f48b374a042ba459984ba096c1e983d5044a1d94252458f84b2096c33d878d05c208743a54577803a0054915808a8aeb145412c825b0aea15da2c3ccfb1d9915de2f885ff0ccd15d633d82e1043a175a2afc0fd0d0a129228ac023002a157c28a80d50aea52a228ac515129a152c4994575a55e25ea2a5c2590a9615ce7a482931f0d157e941897a8a97096412d82c30a93401428fc293209d14564a6851f12f20f7428a89748a8f1cb43a345279dfe0f04780451fa3ce25ea28bc15f0689145612e825b247913de0f4886c89cb19fc17044af8ef6222a21dc4f70e361bb41d94437873e1ae2218c7630eb633b41eb44278d9e16ec0b283a3112649241a34425802e363406692d28847005c08a9178832f1b8c0b687c9103e230c0cb8def0e1204fc9ad43018ec63192128c3d707a619545da416b85aa0bb20a3cdcf18464a5a086c6210c1e3a9a06bc6e90c5d027e31187d880533dfc87481e11fb9005e1288017013d00963088430802f005c34480250bfa00a415e897304a2035c2a5402984a2152c00b8689004a17f401482bb05de035e08a843a805317bc00b86890bfa199c1288423084a3314086840705ea484c957892b139e0fac257401f876226da00bccc90a3e0c04272801f086e005c06b85170846365c1739291133225f4138897d028e00a41288423084e273c6fa88050f92207c0b989d316fe1bac2af890b02d609040cd40d781ae007c128801705d2145228fc51f11e200a46ba89da8a3f332400b801f0202145e047880c860325146648301128513de3c38714886f005c27b8251003e332421b44f780521bb41d4884f0a2e371c27b4517821a491a27bc407101a13dc6eb89c489ef00a41d48423028e09444dc44378122152a180c251003e005c9488514828f051c21b83730052250c1c4837d131a0c044cc414789ee117c014801f002e108c0a3881c886f043427b845f086e0dcc00f8017248e145c0488ee911e9145e06b8843005113de27b8251003e005c6648515811e152a27bc43706e613dc28a858f11ea24041be88ac8a2b13dc21b8907127626541be837701ae362c4c244f789ee00a437683730a2a24ec1c489af130914562c780290dda10dc1b988f5071226bc47e44f786e622b2271c78b0937094c20b4437901a062400f801719920242214c8270fc1103e3b2874687ef1e2c3c382f0878f1cbc2db889286a31b8c1c0870883d71d8c3a341bd837a164c1f581ea84af3de42638f7c832b0904a514029832a00a44f04195832a00a62d687bd0052005c21392830b3106560ca82510846109c2a489d3197a161c4cc890b070e095c1e38ce313b6166c1fb892b06a21f2c464870d0c6a250a1a8c587121608e42118427197a26640b6825106a10fde4cc85c513ae170433785490c0200a442f898d06264cdc4d2872705f21d5c4128dee878f0f1c12087da878f109445389cf070e05b42e289d70b8219bc1e382e712fa03ac3cb81bd037e24ac47489a4878f09441e342578b0e242c2118427197a26641c3816d0b8a275c12888ef047e095c1e3c7c706a30d440cd425791de149c2e0866f10361e5c46e8d63037e0bdc99b89a4832b17141288425032a1ef412b89d711de0f1c1fb86630b62272c4e7849522590fde0ca87bd13b6166c671825711de0f1c33785c513ae) (q (ReplayFast.packedGroup 6 0x514027827d1ac2215c8d781d703ba03ac1ef45958006114c0a0829305fe04fc30788ed097e164429c859527360dac23c88f680070bfc0018c870b2a11f423c888f9216330a2cacc870b9617347208e2b090a37f465740038006114a2b8c8ed097e043445188472416049c2c8813f120614e419188e48787002c09388ed097e0434451884724163814001833112050bfe6be800b0526114c48082ff0b22088411481ff018a002c22f89190c1e23b425f85cb0b9210ac2ed8845101e0cc44478e650d5238541e18e0f0ae2165248cce0503c60cc454242ff88a6117c17f442d86460daa132c2651b7d052e01d814b23f210b248bc545235d2456732853691eb0b8417748f38b92172c4798e6511ea350a489c6631a990dae91392ab06d524466a68e8e921f18cc31b8a90921b047c6ee490b9026397a483c36b0c2a4aac9134905831a063c652441f84de107a14ac2951aed240e01c940691f3184492c922691db171c47688f917de24062c8928491f723ec75d48f98b8e23b447c8b9e8b7f16fc61c8a6507262f7247fc75f0eda4da2179c115007e0bcc04748fd8032023a229c59108a523ee1928dd091f3097c59c48f78646374247ac3351d5523ce4798d53064a349a479c33506463772478c5fb0bda199a477c1e31c2923b671988ed0986131c71a48ed9c62133473848eb8096013409148e9801e0bca473c69d0d3e38ec472d39b1b7d167e2cf926a8cc3040c1498e1a8bfb3d1480282c31e9110c61cf8431285a0db43ac85fc8ad71a642b5465b8cb619842cc48e38cba19943d0477180220064056808b03561dc2470c03f25f1237e17488cc91bb303c6b448db8b6e4f5a46ac0f701f6181a39ccdd3062d05260a4817f0ab118260e887391ba60f5c32b82050c11234e437845c915b14842ac48958c7a4eb403b488780be34ea442c1d1257121f63c2925290db1de496245a984921e140e38d850b524b2a42fc0fb0055216e1d092ea909f071c2d48cac909b16dc3a34827818e03342d848258b4a071c311481d8a424cbc2d19414902b303c27993c88293155c6b486ef0625000600080090291202e40588ca8c83028ca18463f8ed61d7438b45d98c82176431f41578c4a4aca00bc01702ad203600b887c821f005c087443f802e10fa013c017004d09ee00b827a8fb7005c75847d9802e475a3e5c01725a51e8600b8e8c8f2f005c9524793802e504a3abc0171ac91d4600b948c8e97005c6424727802e1d42390c0171ad51b4e00b93808d5f005c9b14675802e4d92337c01726cd0c1e00b83068c0f005c9994603802e4822300c0171b8917fe00b92fc8bf3005c92845f1802e19d22f7c01723dd037e00b80de8b83005c8b445b1802e459a2d5c01722d500ae00b802a8b33005c303458f9652097c2c2cd1717f915f6357857d0a5915de08f869f102915d65e493548abf162c27644379e8e0a4c7ba43f9844e0fe2181c5ed086d0a5614a83028a9734a46b840e981d2408a186c6030619152631487a08a4f00d43c9451f82ee4cb228ac6e7162912ce33e84b2888304bc22040f9802e0b2c25280f8886f17d4a1343fda29626721efc3fb1bf10c36378830c85f30a7ca4941bb86fe3afa011c77b27d10076252801d0a2a0be4153854903750076011825d04b648f494182f90b62007401192831365007600e802307fa03441ef43fd85f206ec12d825921dd0be6011928312d50766079917483770764011401d8cde14543ab87810046129400e80150376237c47083e111c6478c21b808b11ca09c42c785988377008c0dd81d9a50624fa0ddc0230eae1e0412486d3136e1454252825904b6152c0dd82710a3e1294138825d04b225bc4b385c1037e07648f1894f05f20cc40ad8fb483b3129407383fd003a005404581d911ed06ee25280e706e60ff412e82590a4e25bc4b389550b8206fc43785ef12c606ec47b452787c2149c8f185ef12fd149e1f084a5054e007412c825b002a022c2af843711fe01a477282930a4d157e25280e706e60ff412e8259077226245fe88fb10de17040df823f00d2261c2b2816f261d152e0118515003a0054421855f0bbe022c2a5895507c225fa2a5c4a504ba0964138854b129e23dc17c80691dcd152e25282a707c21f2c47d451f9e8a198ca0145158046097412d923d2506268a0ecc23f109a0f043e541bb8aca05bc11f8069261d008e28f8023255e07640dd89132952152c488402383b2129416582ef0376236c12e825b247a246c2528023002a244c06a82a70e4d076612e825b247a14540dd851f0be217fc2ba92af0aee076448f457784ba096c91e85aa8aeb097412d923d037615d42d5891e8aeb06ec46d825d04b648f448d851f094a09642c28d8b0aee245c4798797122106ee28f81bb0aea4a443004575a55e0f7e2f885ff03b30ba433341bb8376097412d923d094a008c00a88e111ce03540ec41bb8046005408081bb07be03542ba893103b212922bac5750aef147c3c1857687bf06ec080825d04b648f4011801501aa255c12e825b247a1d2a0ecc2a70e4106ee0dd81d907be0f944ac41d984ba096c91e81bb0b56267a0ddc25d04b648f428a851f23ee0dcc11d84a501ce040412e825b247a0ff400e8259002a16142af8d8b011606ec4c78935134e240c371827100d205b41a98c9710461eec10b81d9020d) (ReplayFast.packedGroup 6 0x172c2e3811d1c8200cc9a9845f000610cc29a8d39007214bc71d8121001a002c0a681270c1e0a4c481826b2752345c3ef8565067621a49d08dbe8067000c2198535006634e208ece411bce171c2e5811d0016053414b8c2c823b1b54006875f0eda34f438e8bfc809f1f94005814d052646c2019ce4100160504093814d001a1bec4814005800a32bc0028cc3023a000c219803319a21c0c0d68531046500ce01e8005023a330c027800d000610cc2978cc126b221243e28c11006508a600685da835b0014668804f19821a7415f404f88be001408e8373045e1d7c2e385cb04421db40da888e800b0474002829b001a013c0c881ad0bb6394c08e937511d6002a027c11d0536003402785db1c810016002804f023a0a6c00685db1c82001600184330a5e047414d802f001a06b400285db001a38ec1148d390f4e1f04608422990ca219c251411d823a08a47208e8f009e330c0068615091610d47378291271a4ffc082826d1a1508a6661804f0452002a136c5c90b9a12fc260826c845300342e385cd024e23ac14f88a10c1e46b43f081010f3218ec3448910809f117c027800a823b047411442bf995e00f422b4229801a000c21982290c260fd4657803d26b2211444b82330a6232c466042338d6e0fd4657803d26b2211444b8c930a7a144c5e5842c845332bc1fa8cd1001a176c005841f029904760d68229023a08cc15f82ff001a0f0c19f8e53094e176a1e1c1ad04660bfc1e1818d0db6354a1e1c6db001a394c6a9853d0c2a2b149cd890c85ff00340018433045e171c2e5822117fa345c0c481af0a6a49ec17f42bf835a0034017800b024e1bfc14f93d284cb1d7c3b693c6846706b43af876d0e2a0f0c0c682be845306b43af876d04521c5436a800d08dd08a6006822f0b8e172c1109353035e057c5f241ad890a002a08ec233045e1d7c2e385cb044208a43b6811d027e06b4350845f04c91a86110822f023a08cc11486a1120a37ca350cde7001a000c219861524c237c4297939b1bfe16546da411d823a34aa15fc00d0016053415f88a0823b08bc11081b5000610cc652800d0b96173429a811d1bce117c2ed82911106357a2cac61110ad0476119822f0ebe171c2e5822104521db438c811c88af003465791c119a110b62e585c91942399466042ff9ca6334417f8d4e87eb050400542ff805e0bfc9ac414188be050217fc7a508a50afe8d28452806714d4649400d87ea10b471283311d760bfc6ee8d53057e0c6400184330066347402181f9245206a47298cd108f60032216c3330859114e017804b052201da216c2ff1b720cd4699812f057e0c640018433001600cc0938cef03f250440d48e171c0a32a437f8d732602393215fc2bf07ea37fc1998de08837008415e43f580061d1421942ff863a0bfa1e1c003086614d406242ff85ee203c17b82fe86d7003c98f42ff85fe001469942bf857e0dcc00184330a6a165215fc32f06523892002c0030a6a10ca001c22f0b8e1db400180051026114c0a6826f06de0afc1b58379072630621b5c453000608bc0a68813000a062400582330b8e172c11082291be60a4c61642bf88a60534005800311da12fc15f8de70c1e0a4c1b542bf80061db41178453029a09bc1b782bf102600140c4800b0b8e172c14b84570e0e4d4c22f83c2857f16442a08005018a0afc0c7814d00160a5c47684bf0c1e0cb41b58e40857f0314005800311da12fc2c88de70c1a14e42a0939b029a36d4149842c84cb1c7408ed3531be5001600180050016228c0a68293023a37646da813f0b92172c73283f4823b0014001876d045e228c0a6826f06de002c307812711da12fc06280330a6645646748de71be236d420d9227057e1a8441f88d71bd50016001876d045e228c0a6826f06de002c149812711da12fc00280c5102645641328707023a2ff418d8dbf007a1ec208ec6db11450016451814d00160a4c30789bd065a4ea43f3811d0f862d1400248a38016183c47684bf0b22228c14e88ef027e0cb46ec853f06d62392477c8a30b22172c2e480c511de0cbc18d89151bb923be00588a3053a1db4001875f0e2e183c47684bf0b8e0dac729870117fa057c54048a38016183c00188ed097e379c6ff9227108a225c4518db5064a1a7c74086be914716449fa488f8e3a4d4c6614857864e495a409c00311fd16562ca8d2b065234ca2cac32d06623782002c961000a048447745718a8a245c9ea93a088af000c119822f044208a46f9915904cb23b425f8e411ba2185418d836a8007000c13782650246002a132c2650b9617340019243091110ae020816885ff2bd4712831d1bb9099648080030ebe171c2e5876d085604fc752826500161c5417f846f0ae2003422b829f183d15c609f800304ca003447d446f8b8e2f9222bccd1064a3282215c901000609bc47685910ebe171c3b6800b029a1c5429d842b0a2623cc5838bfd0cc644d2215cc8700150f7e89a8c5685ff11bc2388cc284cb09bc0a641dd86720d541dc41d78be64a4a0a2ce2b08d238d2001c0030015050623f846f090a32ec4098e58809f3a3c241846b111d000e001813f08a6050417f83730b22172c2e485cd0b2a15c429c87a32736047400d8457009e390467b8264809f00e4307829311da12fc21585db107e212419188f710961fac3e28dc319ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261602b89798f0225e4027498189823e823ecc0c70fb125fe019897d82662192287d3390c9a4eec28740dd885a03724bdc6650cba1a0a0c3c019030d25e60ab845b12ef1bbc2fc47a5895645d2275c7a509d600ca4bac63d050925ce341804e92e31bb41d189ae92df1dfc17f496d8cf60b2c25284050f0e1e84027496b84420a2a4b3c23b13e9258e02782210d060a2a4b0c35d009d0526102814892b71924399859892b320f4379859892af113431749558cf60b2c25284050cbe052a4a9c40502ae477a4a7cf970e023e524a6cf710dfe3dd24a4c15708b11a0e37a86f10b3119fe16584a50d0619fc4a3c43f26e5194e329804e928b1de462a49438e221c4c027458d8b1a3dd249ec64d0b31061e0108186927708d48af493998020dec6194937880a16c438c47a580be1e92492c925126e43e438190f2926f1c0438390f4926b09140fd458d9ede11d47b544658b1a5394875846521a924ce81e904308ea40fa493c4d903b2249a496c92d1e3624cc78a492d925a436c23690ea925b24b4499c46b09063c4a498c7a10e2d24be06080bf13d524b623890d492574c9c7b74929a2ea249e9e48466924b425c84a86ff2125248e3a38763124318bc06f491f8df2125a48ec763135d246e0528251056d246605180d48007188437f80028d4b18ac3524917a0921314823491584de040c11a83631223128c2cc490d81464faa47bd48911ee431a485c28b0f9617040194905844a240e10e81fe920307dc0f8803291ff3bdc1de48fb830e00ca19ad097066a3f3247bd48911ed21a643490ec91ef43a426390dc82971e840a548f3807e51bc99884998b621262477c73f07e923b63068db291d706ac0d1842c91cf3b048e482332851049602586210249036621680d891cb371c38d86170f4123863e5803291b704bc01548d7822e044401948b580a24c22451c247038a07f209ec225045604f2185c401061610b4015489798b62ff2447c0270b15221e99287c4910704cc0c3480f901e2ff23afc6e30ebd21a619a8fdc90cf0cd487a4865846a0c4a431c4ff15b1215e5f28bf509fe2fea422c72d009d204e65383c290231cb40e9480f97ca15845fb48098f8600ca3e2d3e317291f0e0e687c1839200aa3d3c9f50a022cfa3d2c55525e11dd605784ba8ee32af4891476d84da50a23afc271070a462a39bc66f02351c7e201817900651c6612680f100651c16288926c8d7f2d2c59884ff13ea144459f4431860a10c235dc44d09111a8630a9226895b17cc2f484ad0cce1cb428640f981f20b8231ec05d00b200ca31dc22523b2455433e84f48bff046401945ef879600ca0bec78902fa14b22e6c4fb1745172e0f680328b93010425345c78e5e1d1a2cdc79124d1165605680328b1318d41cd870a833b08f41c5819c8adb09249a344b7897212dc329858a82771bdc0c29165027600ac33781cd006515ae3b5862903b211621c0d15d16022ff41c08b04800300044434545800223820abc00102ad143e00087708a1b00042b544a780023a6a07ac00101e9128e0008a468933000464544978002318a00bc001002d11be000858888af000435d4443800220420e7c001039d10f600092728867000464f442d800250ea20fc00125110fd600091e48787000493142ff8002501215fc00123350a5e0008cca84db000466d426580021c7a11ac001258508ce0009342826b000409a422f800217fa114c001242908860009222829b00046e0414b800217ba0a2c0010e6d04ae0009184824f00048c14123800204aa062c00122fd013e00087748067000411a400d80024a2473e400b808242ea004c4f325e9001600082590e761cfc32e92230b31000e30586bf1d2e18f2000c0090002000c21981f9000a0454918400180020312004cadd0003000c2198ecb04520514019803b0016013c21e884110c621243f487c5107e212c093814d04420014006829314f6048c6be84e108860024000814b03121fb438280bb0a1d08a6005814d052600cc027800d117208a438282c71c1d08a60058123086a051400280030866171c2e684db0451013e019800b029a051400285c70b9a12fc26784c1009e33f41498123086a08a608a84890a95088624c8032829b051401980050b9617340a6845f08c211cc6fe8e5e829b08a401941459d1e05340a285451d1605340a2803308c6003400184330a5e14c49cd8e991b96350434f85950aca4ef20a6c00b024600cc23c8033001a0a4c2ed4145828a053400184331d9639c20d6c2711011053600184330b8e172c741814d11b600cc23181ad000a08bc2e385cb044231ec6288089142a4e4c00280650b8e172c1b983ab0b3630f20d6c00d0b8e172c5fb414d9d06003400184330b9609942db8bea828b171c2e585cd18d905069a28c68823b31e427f8c6c806700cc720404f80063b2c2194033806617342e5800508be37f40a240338066394c473800d009e0624005860b0dfe1afc286856c809f00cc3af85c70b961db42e6804f18da29e42b2871518e5013e71a80331ca6239c002800d000610cc3af85c70b9204747158cd70c32226c005860b0dfe277c35f8c7f116a1f7424b804e823b000c21984e1009f3b2c7184033809e00cc0018433045e088429a81b0809f00cc0c48003086614bc71d8005001a06a469c8121007225843e0804e8067) (ReplayFast.packedGroup 6 0x7408c811301ae196432f82770296100c38f8683132a09942868cb30e7639da0a5c0d701120454173814b276e01c44d38ceb058233720a5c2770cb2052c06b811302321a6434b82e706822684a0c83cb12fe0afc55c434185ce4e3c13b86590296035c041807d0cea0454174801d0d120d0458d84ad025222cc29189c6895b007406b80830cb201f433a8089029609dc1a08b1b0446044c08c86990d2e0ba42b5898504ca125c39d93830362048c99e84430a2e2ff444c892486830224089811502321a6434b82e9003a00cc908889f057e05d4948843908860d04407906d22ba51a439d89df156909de32f865901ae044c08c82e7003a06a4157827708061a0c573850c855f020c9db87c084ef035c0d4808905ce09dc06b811508720b9c9c785fd003a0464089807d0106022432c81a903460abc0a582e9076a4a44256812913761ab49d18c1f0b2e2d1a356c65f0d321a5c00e80df0bf2013c3568820895b00740d480890d2e2b9c4c242af8cae2c6c019827780e2269c13b414b81ae022408a86990d2e0b9c00e86590cbe1e8463282650e764ad417f804f00e2269c157827681af19d408981190d321a5c174801d029612b420189571e562e2406b83bd0cb2197c4cd8683092e17d4286826527061cec39681d3062a12ec01991ab20da229c6ad8b0b145a2e0c5f240d792ae2e2479584ad080619d408981190d321a5c00e86ed05fe128c4cd82650e761cb40e98717097600cc45381851ab60d6c06b4957823219d408984ad0806045434c869705ce0ba400e89e10cb2197c4cd868315b2143424b82650e761cb49c192b512ad278600e875690ab100c2e0802b006604dc1b844ad85ce12b47959339271e0ba40a583b3022a294c46f8854938f17f453489c913c112b608a867502962a4408c80850226271c25386990d2e0074256898d0bf12a46174814b0766294e00e88e58cb223920a5c6750226046434b801d0cb2197c0a584030d060994286873b0e5a294c7958b8903a600cc117834906ae0d1a529c14b0806196432f801d0d061434396873b0d2e125c9c182e704ca4ad434c899b12e219d4089811502320ba456c89579c4e100c4ab8c0f1ad2294c21cc4392095294e9eb8899122e3dfc7be84c31f09245e161891692af255c00685368297197c32c81150d3200740a58b15138d269e4d38102938f4edc17488df0776339c6ef82c51b1d052e173938f0cbe196408a869905d2052c7959339138e237c1dd885593c2237c17483bb14d20b9c94888551e5a11e42fe9019152210da4e3c01d1629052e174814b0cbe196434c801d162a12b617483bb11be2b64173807f050a117c30c8113022a046434c8689252212b424486bb0a46055c9eb872f202242f495a89e10a46271a256c3bb19fe389c52986f309592c5636889868297197c32c86990d2e00740a580df0bf20eec02786ad0d460d0a2cbcb150b2d2d1e14985789637009c3ba4675822a046400e867500fa020c0ad827a8ceb197c32c8675022a046434c869705ce0ba400e8b1b077a2d1c02085bb04021c849079157196645543e58e95256a265c02b85fd11be2e0c29189ba968f04545a2c5bb04052c6e0b28e210406089c3a29029092e0d1c1ac83ba8b2f0b1c2cb94c8962b0a4c1638fa905260b1c7ca8af589823e8a33ac113022a046434c869705d2007433a86590cbe1e8457a936b07660bfc580c73b0e292bd600e8adf8cbe19643d08eec8ceb007403e80830cea09ec10081a9033e454c38e4add868e4d1c18b4ad98892365a562c4511b2d2af65158b2706fe2c5a54fceef1dea134426694c894f7134426184cd1f15269e4d38a7b08ea2a4626789ba94f70b0c6cf48fb845223ea53cccfb1dad164e2c98c488f7f2d1c2c98a8c8ee31244a2642b38ea2522a094c771056604a487f846b222d0ace15984690f7d26ee59689bb178110f621e93a30b3129a682182c31ee9297640b8a2d07120e445344a2d945a2ff2529c0af030e37cc0198a531859215642a90408ddf11cc8d3465b8b564f749d186ef0cb5291e37989569477403414990a4945b0e6c1cb8a4a9443309c85a84cf1ee527ae34c8697044e0fe40ab85f90dde11724f0d03d05863daa4efcb83126626141618ce693b719eca6f49d9880200ca1c0d15d0701275e02f817b08b9274e51d89d3090611dc85249d39e0e11d478649cf824604d429e49cd86de311c1b849cb857602b444f8f2a87ab0f540e949c7807a271a092cecf024a3d524e4c03d0c42271e14988ec824b00c414c81248f83096c03e81a30066115c05687c0916722cc04488cc938b11ac76a49c388ee26f630a8291229d186e11480330346186a4ddc271181110762d8802b024606c2039c03126de01ca04fc41d013d26e632a804e90a3214453341ad892a06b24bfc401079625fa4d9c0ad005526c615b818708ad269e1618da8934b21bc9e48d6893474d4ca2693c910dd21fe5108a25071a28b21c0c38117fa0e5c43f49a1857217cc32a804f0572115c2fd817b0df1267e7748ccd04420a1a1e8c3d107f115f62be853c933b0fd411a83469337196432f80df12e526665338e55188515462a88538932f1a0c1b649958d064a7a4c8c22b043a06c24c7c0ad05791c363bc870c931b0fd420f853c8c83010c320498b82aa00aa4c4d09d0e0244424c3c7a10e29)) (q (ReplayFast.packedGroup 6 0x74173814f02b2108c8bb8b9516b62ebc5ba8ba30c7209c4011880b1be9182615782d305ce02242488c0f153d0abe4f082d30ce601743e282af006e182447042af8e1e05ec126801d05ce07a40af86db10b64df40d8938f022601f415785f9068e2b9c29e86f3158a18bc9df89eb07b119ce93882d28c130b4c02e86090f8a05ec0ad85bb237a0454101464387120e5c5fe46098c860b4a0d6c14f006e0b9c02e8b6d07b62e049098609276606b2321c0890a9f007441344358ac62e9a169d29100ba0ba45c5929105a6153c01b82e905ce01743398917086a29045d78b5b172a2264550877b0c860fa45ba939516d910d6339805d05d226ec21a491785a619cc02e82e91376153c0a78baf172a18e456f90b68ce7153c52942d3a5220ba402e8b8b13c2153c02e82e913760b9c5d78b5b148210d43bd824119b210445d188310ce603ac8e982d304de09c46358b7491c32db41f48aa08a9f0ba402e89172522278417483bb0a9e1bdc1de803711c207a4132889891c3278447082e90776153c37b8403077a01743c081e90cc6053c02793b30e5a47ec5d78b9f17562e8c5ca8639092a44c2470c9e10a9e0ba41dd818508060ef400e878103d248cc4cd474d848e044c03f808511c1153e94889e106e610d64c282e700ba2ebc5ad8a41174e274c3bd82410dc2104441a883110e6230c8e9854f0e9a10d46fa8d9717452aae3c0899a953f3b6c14f8c9893a72ebc5208ba70ef609040b792a6922f4a445c546618e76013a234c24701a2046a21dc6cf1ad9030e1d182ff0e7610ea04ecf1721e6120c8734037953e245c04e80890cc211a402e82e905ce00dc4ef81792762274c2324037822a11a402e8036813b0454234805d05d219844dd80379ed242441738101212a423423a84cf006e18344f188490f66030c9f6809d2076195c847491788d21c72330c4690cc21c7638e829d05363c6a38ed095053e3c12330c4690f0e0b9c28b92930dd21c7228bc917053a0a3c8104469955611a428b837305d20b9c02e8ad904de303c6cb892d0cc12b662348eea955711a41738aaa8277100c09d466197322e1c5ac8b910ef637d48ea840a88d319846cb851700ba0b9c9488ad908d235a43e290e715bf198c9d94469a71e2e54872846929d12b66244866180ae0b9c60781190a2e017400e82e9252219841de83b50112020c20194e902761f12330c66125220b9c607805d21ca53a45ca84732055198622f831905ce303c02e94b52055145e948851705ce01745558eeb181e24b45ca45178a2e0ea4173938f01124a4402e866129d2439456c8b9508d311fc23490da95b302243c38b7116e62ade580804e839307243574aab8922303c77545179556100c37687870a2e1c52555c2e9003a2b7c1d9446f8446220c2378346955347343e24a9f80ba2a469488af694a7333433ac01d0ce928b638f80af0d5d277ea598b8d06fa2de24e9cc0f189d271e8d090bc938b1a0c31749bb93762e341ca8a4493770e5c1cd8a36900f09c41a988071be926ae37b8264934f09bc1438221820608824d0c0ed01de181a4cfc86f181e32f20a2c5f30bf61be40a24827a37a209ca4541ad973e2d6c57b8b75174606b45d548dd91ba21ba4c2c05d25222ca24abd10d17a63e4a3a8cea5295d0176331805c822f09bc081811711ae1d444ba446d858e255c7cd8fa908da3b724abc29f138a3b6248bd00b0526425246fc01d0402080c02087ca89873c6414f90f6884b0b0c77c4283858e0b047b0414ba1260b1c7b84125804202bc47d40d787ca2aaa02ec05d0806035c34c869705ce0ba400e86590cbe266c34182650a1a125c95a872d2706229c0928c8d02962cc462488f7156a031c06685c111ae10941418eef09863bd2459c3dd07d62ada3e0c0c7019a2152261c4cd09860b04829412581ae0b9c34b865900ba007432f868304ca4ad44538403092e4e0c286872d05d236340928b31095a303c6cb8e2718922d4c9bc8ab4824b035c17386970cb2017400e865f0d06099495a88a70806125c9c1850d0e5a1a644cd86890202123456c8c0f1c4e12b42fe8b3916a6534416382c10c2a04947b144ad9dd609dea5b8bc9058a33ea02ec8b301ae0b9c256827704de0a14081805d0f821db2459c0d705ce12b499d88a7029622cc9488b309167035c17384ad2676229c13b895724221f063209200895b09dc12686590296035c17382e923a2363408d897524aa26ac45385fd2422255c4dd8b1d16462bf415383dd122e3d4a13bc2770cb2052c06b869905ce0ba400e88b32676045c453921d0f8219d42568ee9133e0a144ba873b0e7a006c32093832492449c8368be4895b48745888b2315fa289c59a82410ef6104441a881f1bde0bdca0c84ad163922ce13b814b01ae1a6417382e9003a47446c6867511be274c4c2899f0ec622ca4c2cb23165a148c32b92110d5a0f7458e497f8c820d1a4abc14b01ae0ba47758eef156a053c9419335284922ce06b82e70d2e099495a88a702960ba48e88d8d2916125c9c18b3111660a148b0801904da365c67f8ab516a63122459c8a70bfa2a7c4dd48a79e220b0477d47c19bbe0b046c7475787ba0fac55446ad9ed20b0c81d46758cbe196434c87a11262145e39d850c895b0f74a484341a09a0b0c7c2427785d200743ab83ba8297124c06bc6990d2e) (q (ReplayFast.packedGroup 6 0x4f242f989cd24bd09e64688278968307146a24b1b8efe4924221814d009e0b8437583cb11f52bd63cf814310c519a6334847322992b7e924874695ab0a4c7a44ab7a0e20c8c7ee4a73866651e24c2c03f0fda03e235dc50928f5182630489850d762c6a4f5c2c120c127768a08293206123fe37581e90efe2ada44dc5f3244a13920ccc199287e41743be8c8088df0a4c87b40c3818612221d1c03705d90b1619c830281870b1400e80c3006e0e8c1d9846f0e26185c5a08b5905d911be16283a307661bb463243a3858a1b5416283a301864dcc8b08113006e007417682e10c9a2d6402b8113023245849b9803705da0b843268665060200dc34a877f0e8e1bac5a989f90b0211bc64e47fb899e2bd2184c30913d5030e02b800b132e0b1417a82eb0f0e1a5c06183b30daa1fec6b6889b09e61172184c8ff29950b16162830905ea49a43ad92e315c20ef20ccc9dd287e06643b34a478e7e1cec4b949b38d0a508a47fd4c90526131488442c586120bd408a8113058a23fc17682f5077a0eec16584a512f607a457092a929c20b8247fc2c506120bb417a80850232044c08a83bd0776015c1ad89b306aa23fa4d9c2cb094a048c01580f509ba14c452348ffa95e208400248f799c213ca3a6c8d128450b1618482ed0596129417a80850232044c1de83bb00ae07a416282e11a2617a436c874d068e21bc091941f15be00aa3a6c357026626cc01942c587760c2417682f5022604641de81e911e20b2c2528085022a015c352835b05aa29cc24b8b0100661d34a4c81230a6e009c015852d015e111c47f82c5113223da162cb9f11022b547d482c520c123fe17a81150c12178c5cf8c6918ce18d444c85788d77134c7ce42c981820b22254c44909521662184c3bd0db600dc02b800b1b560eec47f830906be06142be850c861300dc29e85411b560c2454786bb14f52e462dd8540964b13c4288867d0b012b3e3be8c5493bb27749eb4a47959e303a4eed4590ece13ec4ee8c7291c300ac099c13311c1154e2a98488944b291c06f4a238dda1c521baca2306ea2892513cb070726289a51fcb25147e2ea45224a3f8ac2159c51f4b8d95e22e6431a8b96967b3f4c191906a961f0e3c5874b3b96c628c41ca8ae89623515c35489d9826e04cc4ec8310961b2ff45868b070c6a2f9a586c639161918ce5888c1b167618cc59e4a378c9e12ea1c4c38f071228da52ac38f07120ddc52a4b8195f63c7c50f47178efe1c5a5bfcbfd16160e6c52848458f0a2112329d41d07e9193e3278652928f193c34089468f3f1e7c53f4b5fa9be1442536ca6d16752cae89984c91f552c6e7c684cb22052bbe5778a1e93c7443c58d913093ab27544f14a5d9bfa356434081d890ff297443f8b2b07324b5a595cb5f16552de64b783b296e70bfc4b54b598a2a180c1734b538ed607644fc4ad7825e2b5a09dc13b04ba21ba5a0c4030dda128a355c7130d551a563bf8b010e2910f634a843c964b2e4c51c8565173113e628284f916812c7e3bf874692e7100c4b941dfa1d23e9c0ef8ff4963713247d44b139f5a077c7fd4ae593d63d3c264902c95c307a424b4a7388061a9458094ae8dbb1b7453946738caa19cc15e4a0f941e31742818c66951f168c29648639592218c570485b90b62c4a173c77f05cd243e4878ae50c722a3a58ac74b09e90fbe3f2882d07dd2c465968c4d0c6a312a580c6170e7e128c333423b847633ca56acc2915aa18d458f4adf816213ca56ccad906620c747e44ad9a0ee0c8c7f246ab8e22128c21f40c38f0e1aac06140058cca001254bc4fb24e909ee00e827a8eaf1d5c54b4ac58c5245f23abc3e70ead255632c895492fb08b44be43518ef60d42181c5fb06052a463548bec94fb1e142e3459f8f06167a2a4c50324dd05fe0bf8a7c80bf017c2a44a7b8cbe196400e8598844309bc1104a65806e0baa484c90928f91fee32587fa8d271de43494a598542505a529c6f722c91c8600e8720860f502c18349eba04e40942628f4a8f3742843cd90b093bb1594636495192a242924e9d1ab05021aca4ddc33106663f524cbc01123c1255e05480ad057d241e483910a91fb004447e485b9806216a428c85112ad261e4cb825906d1134659284d1099a3de24c2c609225e3e9c264910c8c1329ec30449818be6256600c91c890a321441ca839b1885255e5938b4d073228aa3cbd40b0f2d24e61c58a70922f24e41ba94429017288440584d11ed524264ee94611211238609b803290b729941be8a58907b47b484e84632151209e00e866e9017288485147fd99ca3f8419190728f4743cc78b82f921b11c663fe8fad2276133c88a46dd8ac63182339c3cd068d169612385a5040118be29c81350f4515f62be85408c13255c5e989808bf31bac9b544358cbe1e042fc80df1079108e4ac804e87b721ec126863d0e324722174c7c5110e1d8c4ac42e78f4219844c342d3818e033401542af83061f620d6cb7504e22d6a02ecb95086a290201bc05d15224a4401b414f83da363201bc2e900ba2e2c01b805d055e2384157860905a6093401b82e700ba053c0d6840302f22db41ed8b81259e0714909823304da4ecc076811319f23bba157c1e900ba0ba401b89e1055e18242118b9511322a845d78265047a0e5c3bd86390dba32e2211c609055e2784169824d00ba) (ReplayFast.packedGroup 6 0x307c4c98ab5212506d600e80690366057c0a8815b07b606d411b848f0c8641b417a810f0d2e196432f878110ca266c3418281252d123e00e80690366057c1ed873f0e76185c364848f07020bd432c85f112e5123e1ed82f50d9201a40d9873b0e7e08dc0da83db097a056c53d866302ae036c2478c1f029512f60af815102b61c3c25e864320da0bd434b831513560c4a321cbfd150a2c141f58924897b1c3c29992030de610c653d82f487b7175c034438996ae2c6a10fc24f0f1e105a0dac21f045a06d214bc27f021d08de11b819900d20a5c53b92051dd219d417a851f0efe2dca14bc237033201a48fe824f237e1e2c90282971dd10dde99f8d4c846f0e240878ee905ba00740cc8069046e05e4140921715560bd211bc43107123ba41bb80690366458411b89df0f8a2e0c2ab815f16ca14cc102906c846f0f6c1bb8389021e3ba48b082d5025208dc25e43db80d247f40d981990712043c774815b003a010c321803707b624dc06493e48c870e2496f80da8723190c619839117b50e261bb8069049e473c0d984311552057c1c2c25f101d0dde774819900d247f41bb83db0c5a12421bbc377021e3ba416e819905ea1a641c2437780d246fc1c4406986ee01a42188af686ef0ddc2f2806909264d42513c0bd1541254e921895309c9279e341836e88ab31ac22a8d5b0c520dba4e3d3390871262e689940105c1260606080bf13cd257e17794b9021d1ae62498b3080d301a423b849308622cc22c9c685067911dea2784771e6e11d47914477890611dc88b443192be271a1c2c01d07090cf607e82e080d3262c034801d03320cf461693531dd21a5c34c8385892218b44cd916087070b543a0810f08620ae44c082b6867b1ae40cc898b00d200745138557070a0cf44c5874122c2123c796853308ce12f41c18c56870b01a44c58a27033200741c2833d867a0a0433d8aaa870b1ae44c58a2722c2123c79684671462164c1c24a318e8212f235cc98b00d200dc51885570d2e1a642498f2d0a42323440a84ef0ee21ae446689b50cc6152a35cc0370d720b9479382849463262c513cee9144d28765988a2b0ac62d0a1c1c7030e0e0e0a3a0c2d50e810e1652b838514e1274e02781570df1273608782f501e20b8238eca6f0c6a29c21c7cd69071d1b0e12482f4897b29a414f84bc837704cc18b4069931628c41bb806910a206ec2c98a81070a296c2188a61136e1c741f28a1c8b2706440c786c2837706ec540838514b610c4530871d07ca059450e438385363cea0ddc39b070630642188c2f136e2b8c38e4069946201a453f898b150218d4774871d05820b1c821834d1ee901a6525837706920ddc518898b1dd209bc0b2849326a6273462b92ff1592155c29086350a62314c78690c100d2164ca5c865d0cca266408789d307d606ec6054a4b8db60dda524d1910ab91b0e14e8ee28d7b1b0c2ee86bc9463262c513c4931e59262e2f2837682cf059c4c5494d929a3dda4dad0b7053e3c2242cc3332121163e2c78c2c902f086c90f82f4818b04440624787952e31ca273c4e710b222a4348437789260dda1bacb0f06e91d46052839585b250da1beca55072a292c1be8a48872b0e541c18bcc8a5f0b04849451d8e9607621d1c65d01b50e3e8b0919100f50e269768ee886ef0e3c3a8838f15ee0e3c5b683a3071e271c1c486cf06ee1e2c28e43a3871e17e402e438f87462c2c29784fd07463cb41c78b568a5f13f41d18f2d071e2c6a1d1c4fd04be225c1d189c6871f13f41c78f2d16621e1c4c9438f89fa0e3c12f83a3912e257a1c7c4fd071e271c9a9852f0aae3ba21c7c3a3071e1d469a887511e16271c4da438f87460e3c513895f0f0f2c2c3c38a2a871f0e3c1d18a2713250e3e1d18a31071e205c5388391149928c61d18a27138e2cc2513ca271e59155e8ca91610aae1564315919083330ffc0cc495f8536257a1d1c6cf0745289e12f889680d301a450549cda5fe01bc31b8f0c936b21e457d8af1006e4f8485e478787262d323a8cb81102e29141c88a30871f289c59a43798f161e1a1bbc379071e0ddc5194379943e0de4575457b81e24eea1d1c9cd136a15ec3a889cd074626d45be49cd936a29749a88b57139929765bf8b5516ad1e1e3c382f48ea300dc4da8a5d15de2c6c9a894b90ea126d64da8b1e96fb2c6c5aac25f1e592d4e3c786b8967726dc17a4b1ba1260ccc85f4aef912e2c3485e47518ea23cb252ed4b910fd2736518881715d1202e099831487132cec1c48aee8ea31c741f389988dbb1b7462445979016288484e457b912e264c4e38b06897b3c141638ed0874721e47828f0f06662db2182c50914010bb67dc902a85d71d2c277427982d64aa2061c0c303331014087c3a305d5030e06180930d163cac01b811305da165c1dd81990dee06146b4855b00ae09e408784f30a362d520ccc597077a0eec0618093006e0bb408981151e561a2c1b986db0b9e07a44e6875105c24cfc9a980651a8a193418292a90af612f41a3897b027e06640948b7d18911b5660384f28b2f165c376885c8b2f030c79583b30daa024c0f48b890226046401b82ed16360d1c3458ea505c201040158057267e35d408a8d45078e33fc0948c49172a0ff4598859721c927360f48c2314ba373c954934884f309e46118093006e0bb40898f2b1c22)))) (q (q (ReplayFast.packedGroup 6 0xcf65c2833c880f22cc54e43f1858e534416084c71eb10fbe326941925690f6e05e8af2867b0f6c19e43cda1de2d1a19ec7bd047623c41a3833d276e0bd424984890f0a0e7c4cb850f08260b6416b86731a8a0f344e983cb0aaa00ca19ec8f104760d1c3de82f5073e0c649f2833d09f623dc5758881080e117c2498a311b56489418b8ba9077e0fc441683ef0fca4e1239cd34d15b90cf61ff93e511e20bbc2098a5101fa04cc39c833c91ef0edc06d92cf062d0f361e6804e902f23dc2c947bd869208ea1a0c78328fd08ee1a082f50bae4ddc11d434184760d0493284928aff190c0c3873087f32a1457483e5160508ee1fc857f17fa205c3de83050682036c9f285410b4629fc1da83ff049e124c177806503464894585864309e62d84a65823b16561bfc4f14817902e27a253fc3f902f227a41d282f493d306c412782f48aff0fe43de88f1172e214c29e854114c62b5c2d1857f0a590fe617a91e705ea0fe45fe834105de0c1406d8b6d11020b645608ce117f62c2c5f7863513c526ee4408b6c87f30bd43c288f110a60cd41dc835906ae2e5c1ff82ef08261a1407e83f88623193495a93bb0396506209bc313062204dc90848819376220206bc75717aa035c5b1490b81762d9a456c0bf13d10b7e16f93ba8c871dd4321873086830d045c880431c9207e420781f327ca0bd41db83ff136e036453f82ee86832d140ad82f5136e0ee4124819905de2d14478801d0b7645448ab81eb115a08041b881c3050209fc0b1890a85070a0c1a049bb858e0b047ad433d9c4e1cc4342833d00320a2a19ac32d13760cd25e1c087178302040154a5b8eb6296a42cc859065e320a5c2c4890926015c5c24bb3a8e62eaca3a485990b2320a5d5c7030e0e450a4adc95b07b10cb61968329065e3f9a4c4c989221d2cd6099830e90cf340c4334a358c6a28d2090cff3226e048459a4ba99f763fdc5d49448966b3e9459a913c97533fcc7fc86ff1fed08c6118877322e9156e224868109dd08b6563822d2782156a433c8671fc12e768ba84f10d02116a5cbc4fb10d103ee2798c0f01f52e4e07b874b22e92bae01c80351e812aee6918aba80532bac0144b8191aa13d25bfcbb7160e09c45e7408d808206a40464b7d81ee13d25abc401061d1e9601580f70f492d5631492d4966b183c4524ae38a6e2b8c2964b0f820a1eba25ec1f30979200e8f8880323e52c1618786b107b12bae0f181e51e812b8ea358540920713d431d8902956f2adc198831d1f89132686684c921c52aee55d8c550a12282a563ca2508452b061ff88450b4607aa507ca47077505f62fa8e6502f903ee27884ef01f652b227dc4fb141d2a06112821d03f529e60558cfe88ef11dc5408a7908f212147904a799502443c23d8f3294330d5c1ac83f9879e0fe40194a13a2b2081429c46bb863a421a27dc6bb142613ec50c485f94f2013a07bc0f710bd1af69ce86bc9577348c6244aaf90d2387c5304aa989ea03dc39849a1a916093408d89a1035d103e3ae840e95174d4c54f41eb8eb607aa537ca6f1dd5156e52d855a94c32984a2e4a81890211cc23f8f2483eb07d40f7803294f3088434343099dde0c2426784c114f128d63bc8a350e1929fe76080f894e71bfca244289a2c20a244b944c5a21213147ca43cf80660f3c4054a718b820dc2309c6150c26183c88d4a258eca2892537c31d06663c0c14f908a8997132c26990c48d1f18d43474a69a2be0c4c0ba81ae915b080c9078e1e827304e4a6d423b93fe2c245f88be904762aba1f7d4b529920bb48158fed07de149a1eac55d115a1d8c1ea4a67875a0ebc0614a638a7a08144294a618666421252eca5d06660c748444a5da1ea0c948394a5b8ec61dac3b784228eeb192c3ba49d993b20c4a52bd33f22c2164a52ac3a1073e030a528c59322c232d2525c1570b310c161828bee90d329cc4344a49a6e621944294305860a2fea518d0c710d252d2513ccff0c1120468b084888cab07cc06c441b850e0884397841a888717a42f985f51c3e265220dc26f02060a1c14289750442006400d8810879b19541e6841b088522ce4598abb158127c63798b3893bf289c4fd49c183062bca11bc23715e11656634856118c100ee01d80311dbd02a605485949373034c06585b0935710b4986499b825e10ca430c861158d264e6d8810e930342e47bb84cf214d218649788609273195c26e418393022a2c05d89f280c7060c03148839106511c49c8bfc80c703ec0314937a75e26e463b488394c630ca379c50713e919d63d38b3083fb08743ed81fc8c8702ac01945f191de1cec0ab8a7a871b17c4321838d14cd190e1c9838b188517be44185ee8be32ff45ef839914a10e361c68a80897b054c0f68001005510f621e8b38891f1b2436b859884cf099c1ba43919ad229221bec39116462c1c1c68b3486eb0df41ba8bd688ab2d34593838d161510f64e089f4885318dc5d8439d862a214a135c39d085209aa1edd1e705e908de4f880bb151106d69e4845480d301a497481b4839704cc18941b580d247dc2d692ef05e901a627e823700d22bda0d9c17b084610f43b581cb203501a603481b302be056c1ed823723fa00740da851f242e181c0bc848f0c864cf408782b52421123e03481b302be0f6c0da921702f20e040bd815b046e47f48ac84932442) (ReplayFast.packedGroup 6 0xafc0a3870f0852047c126817b0362057c4f48a5f003a147c30382c5011200dc0cc810f113e255c07a8a5105c2072431f8612828f0b1421480830112047c28f801d049a00dc0ba840302f21c7c0a3841d03620724057815f0886081430b8273132a0da490681d70bf632d400286330c25081612681790362007438f81c90886147c0418403083a02b404481470e3604a41be8ab50d5a2e520bac11f049a487c08f81750db639da0bac4290112047c28f801d049a00dc0ba8205057f185c29a8607033e093401b8199021e255c07a889b19bd081600e811f0a3e00dc1268429011205d430382c50332043c15f8529039224f438d861282eb06c411181750cda14f42be820507ae1c6c1c0466d82ea088ca2b86cf24420e020e6c1cd2329110e0448083003a093420b82e30eb6110c8c6463387fa45121c0c3810c662cf4a3485e7063d18ce58680d72129184e42b8b0d01ae43aa0e5c1cb283a1452294cb9d0162295a292c037156110a608f806887bf0f7c598431f8cda2e349f08428823f047c8f3801d0a4a2684044811f07620e941d583ff0106068c0d4824d02260b8c019938f03922acc22b86c90dae1d1400e8037020214e409a813909ba18245c983fd0c6621947fb9083063e43aa292c9a1023e0eac04483b1006e0e940d48a63161a00742a0853d07fe068c126811305c600cc9c781c90272115c26285b716ce2c245dc8bd104e217f208fc11f058b093495d411f803a26840d181a9058a0ea41d0811f0742100c4d081a30352044c39387450806093429c81cd0c5d047e201801d011200dc29e8613039a22cc4298b0d101e3ff48798faf210e047c45242c58a4a268436d801d0106068c0d4824d068e14f41628ad7062e14a49e0866f0392227a292c9a1076a00740d181a910ba1b3c3b5876f0dd6149429e4a9996f60f8c54c49a1803a26823cecdcf05c2164ca2546118c221e72558c1b707f929a636d834715621502181c1af02f20c0c534465591e21952559c227044a04cc54845e78bce035a543c86307da2e52525c5b10c0e06c20ebd23b03ae261a1c2cc1f070a1f124eec199006527160cc80dc93671efc59c440da94e103443149a5a60e3cea4c6cc1709ff13fc6094953a9ce2cc20decac9186206f462948dd823603c408748d9960a29a2357c6a5131519b657d93e115e117365cf85cd175914b60798b248a534f0445945258a52020c03e824d0226043c09a80330d5e14b405685f5051603e20e6c08901060934292866f0d5e227c33681cd232e294c27989a4916709747328529849a14a446c86ae90cb45044ee8fa7294a417a0e4c1cd039108f611e8a96835b06b457b41499ad205220fbc0db03ee0362389c65f0cb227145164655a7ca1be4580451596ae2192218c0db00861952116c22d003a10c430b87130e221cec28a84890de306642a8c4a3149510c611685510762145463286e9086115462a88ca3045a124c6d580c316064dcc3c5853d131a35b4560852c8aa308b41d680c3092508b645987450c2e1cec39f822d0926007417a819905de1bc40d48081074a12242a885fb07ea06cc4d945518c06013c2a889d28de308b417781991166185c39d873f003a23741dc81cf0912254c2fd83f50de21aa435382890d0a2bca4a9c1cf0c2e180c19085991252013c27986f712a5237636d88b3845a124c56181a915661502116c697045a066434c85f1091108b634b822d0cbe19643c0801d160622cc1da8ae712e522ce249801d0f02196432f822d161e122458188b303322b1c1d28a8691670664331865f0cb2007406189971b560ee417291e723724ce434188dd092e22ca587c1990926197c02a86a50a1a21ac24448bb8332108a116c49314aa2044581865f0cb21e0400e834711761a5c11648bb9606124c52a848900ae1e0445d8199150d0f361e685fc91bb214c46e858508722db207fc0a101fd2ac629e85a3058a2b5c29641cf8dea073a543c98d15ce274a4f1c3ed07c22a1a225c00f0036112a262c4c513c5217e251885e88874a4c221938e887f10fc3d081ce863f078c18f8ab08f631c1c3d84b03a6ee2e12579d19527cd2bb65d9885917f9255e4ab860695d73b7c14f8fe488df11bc80f41218242439a3fdd18f298913163fd84c4936b26d414d829d1e6504f6170813d01f1100649e89e920da100411a40ab81562c52555cfe51f7e3b7c79f860f161d0c8e55581e106452b768d8860f25790c8e1918f6695570c8c83a4a2d88062aaa3b6c76d11d1272e5d59470927b4cf419a4845806e199a2d2c1c70b4919461ff884485bf194416f48db84ba236a494c25b12790ba61749350924f4eec4e54197870e065a3e0c2470f81245622f892891e70074479488788be249a3eec88726a119b61268a2c822f096408b450fa76e143a185c25d061515de12e8914864f0c9c2bb44eb8ede13aa335c66b0cda1f723e5c8590f952b0e5598b850a812ace2db823a953b29f495a4a7fa08a0b0c7bc4a3185864142381c7070e060b1c7d949e9866a3a84836444b88962df2491c785124523de1f18aec91670ffc2078a7d0f0a10ca3e5d3ff218d1ef63e582008bcf0fb43ab83e11565077e00885e682c7058c0a9802a805300a40ef467383fe07040e3852c8aab193492a433d867a0fb41f48b8a867b2a841f38ac2847708ec19e8d8b05e9)) (q (ReplayFast.packedGroup 6 0xb8c00e935f16162bfc57b8155044a03b407780f30cde044446d813122a2285c1e989e311022c842f182a70abe3d4c81c873b064a28c20aac0c5002a10ec001935f1662007412983ff00c6129c39080c7097a045424840c5875a000c031935f018a127c79684f7002a0e7c1d68155018a018c001935f093e3cb420a801d0cde0cfc19c889126be2bdc0318f2d05c6094c01b811b271e00743a383ef144a220433285e2893f000c9af82e3067210ec5988af711220fbc21c40c5873e0eb4001935f15ee10ec0318c2d1662005400e81550cde0b8c12983ff0926045447d86d7015a10e2001c0c502ca166c00141ef828e117206ecb4b0ef22d32001c0c503de005400e815500061894111866f04a60ffca4d80dc800703140018339151a127c9108b20893f0f9457b41ef8006031419f8339075a0c6421d81150a62176c0f794c31f2d07be03181ef185a444c7c88035093d07be2a181ef222641f47c893a11afe149a0f7cb4d0dfe530c7ca4003818a0cfc1d6831908761c9c0f785310aae176c80b90c921a2433c34e800283df10ec062831903dd1c9e0318c2d03df176c86540c5802a094c1ff80630eae03141d3872703f2044425340c587fe07bc0fc80c483df094c03182e3003a1d5c8f3801507fe07bc25381df02261b5c2498a1c83df005412983ff00c6054c0f7866f11f618923abc0630a6246541dc878b0dd614d438a472780c6479c61687270b76077a393c2e323ce1b5e4e38af68c4b094c00e87368877005423b81dd88be018c0488057025100568f3801100860b8c31289c703ba005420a80631e5a10ec50e4625802a0df68f38af6828f0ffc314862527ca125c0a341dd8082124a00ac04100860b8c00881dd181e1ccc00a804105c607746078063153e479c249805c802b0054008800f00c60df437586f70dad0df6020849300820b8c0ee8c0f002a0044007806306fa1b5c54f919526a214c49af437d882a0df444685330e290df60218041291507760218041291601040218253036e1c9c020804305c60054008800f00c60df436b839f1ad21aec0ee8733a67212b20eec04305c60044007825300c600dc0ee8cf9239210e44d1936127c91aee0318037063e28fc54f90f32002077435d8b6486fb1c9c020804305c600440078063074e01ec1428a9f1dd60df48f3805c8e4f010424546d782ce0ee236ac3a70185099e133887e8cff31ac18b4571a14241948069099213e20f42b8466d80e2339c60e8d8e89ff018c18c833520da48a42dc937a86ff00dca538063006e1e7c1bf949f09fe302a32ac09300d118f627784f50456190a134c03504d118ce01793cc8c27312c50485031889181e1cf857c8bcf004c00d808e8b630eac049457d95be0d1a046c0570119153e1ae8286884b26b416384248a5318f435240c580c6031228fcc51181650d46124163803a058a28cd157241e115a201c403172907860f08f43162507867f08f8303c243c2282c01d11c6319225ccbef0a0a2fea22dc063006e2bd2102cb3513b20714399820507b1110e05292f485f33fc47fb82f91dc110a6068840d848e1032201c403173d10366c681fa880714145d643f988e23e62044c357011200ca1ebc6eb18c90f563ab85e71532035a0fac82703e90f1e47893e5123d0e064c782e086fb4ce413b411f823e2c1a19ec15708b50c0e4a98b38858b243c5448acd0c6a2b2a15fc6d514ad08f65448b2f16662c8ca50823d165909368a08f3105f24492102cbb5123617ec4ec41d78e761cfc4e941cd84b2018401541cb87f2278c47b8a82839300744ad417785c62a720bac0af09710546421831e828f19442764137910200a44348a92824f0b744b04089815a0f2c697880a81071aa409b407d8266072a031c089010601f4031815b049a045413d40898a9e018e0448115003a018c126812702ba05e40448403085a181c06e91bf092614640af810f04fe11dc5988eeb067a2f92093c063049a05e40d7406381120454031806880e70c741998f0280c7124c0448111003a093401b817502be06840ae8151033227142168127255e181c0bb83b105c6105423b8073028e1c3c8af81cd00c607245868bcf160e2edc42b82712065072608f8a871ddd051e1268037028e106c0e4414797fa2c345e78be3160e2edc40781468393047c54f87c507da2b22039c17708ee0ec40ba801d034209340448199085a181c023815d138a4abc25f811102be049c0a88189020201cc1c2870f22be07240e6d1610e820f520e4ceeb166101ce78b8073219505de0ba801d034209340448199085a181c023811102ba057c09381b9138a4abc25f8373021e0ed423b81c90cfe05da0e4c3c7156905de04480b5027e057c598801d031200dc08081771dd645845c08857294e2b3c2064177a18e01cc78a40f581ea2a6c1f48b8682eb09349be81af02ee11dc044801d02ea1d8401b81c907560ec48f382e3050a2cc454f880f0caa298a0e4c24d26fa29a412681af08ee022400e8175006e0c0c1da8d75240207245988eeb27ca21ea0e4d221156905d606480cf0b61051e4a2875e823f2bc41f68a8881eb0f9c1f68abe806300c49f94089823e0074044822b01da03bc3038113247d0226214801d023e09340a3817b0362057c04484030399022608f824d243e047c126814702f606c4214851f003a) (q (ReplayFast.packedGroup 6 0x44c08183ef0d5201c2081c0630232009c06183ff05c64ce4054811300fe02141928357063a040a192c06301860b8c1f7431d8aa614f2188cb110ff90c3603180c3022a0464089807b07010ac6014814e83df08d40f74103803a26c431d87c30bde285a038c3ef06760c4202fd2930e760882013c10300be0d1408a845f004e3dbc85b9067213a00d403890b305620c3485c402780be0d1408a845f004e2544187cf7520d6429484a82b5858e0c74a58425d806a0b0c9f640278206017c0138345022a117c12e8f65086e3dac01e8f71061a3ddc15893ff063a3da2158c74514410976081805f068a045422f8071099e165c01a906521421d14186898080e3040c02f83450202117c01a8293294a01c48329467058e418a038c1030526017c1a281150232044c03f808508be01c485093ff063a0c940cc82b1217d01c6081829300be0d140318119006e117c15a8071207a096c326830d214e185c68983ef04ba1cec39f869d05b2108a186c32514e50ad6081829300be0d1408a8119022601fc042845f27fe0c740cc906d05630c64031874511be129ca34410380c6017c0138345022a00dc080845f02063d1c809900f2012404480680d7099e096c32682b1202a185c689900b07de4abc12e873b0e7e0b1c16c842316510ac634f83250dfe23e206bd0030586026c809860f01ae133c806425d94ee0b9a06bc9d514760c3202fc0d70912097401381150232044c03f8085033204cc015805f0f8602cc15a86b480bf09740898119026600ac08a8037061e193405482b909e60b6402f849709ba4f94478838281af0d9c244825d004e0d1408a8119022601fc042810106c20ac4099802b015e00dc06b83d9061f487c18743838cfe1172187c133006e27343a68c6b03d20c3a1b3c25d004e0d1408a8119022601fc0428037097e341c291836106ce17b490f89cd0da207a44054367806e470a1b0c25d27be02c4470430da14a529481e42b1999a19b206bc7590eca105c4e64027a722046403f8037004e05ac16a838319f202a43a0841725260d841b387590be637ec2e840278dae20441a2807f010a117c08c86b50502045417182cb293a4e4408982590202009c46f859705621b44203865d0cca13745238599061a518c05784ff01ad0ac635682b0804f09643a2849712f60d9c1b18033068641b401387750a462fba36bc11925750ac67b4903b05624232368c7c3242112a62548b14868b0d1435dc37329710d16031834525d221421a2c37300c60464089807f006e00740cc877f15a222dc1ba89af03d21b9c35d8345139a04cc2f783168d770dcc3bf8ad116e624741ba434580c6066408c811300fe021401b81e90da223fc4e6863b0056048c1a246b5a43e043a34ed36118591a46585866180c646ec3c8878d05e918ee0c380a88a9f1ba437a83b88a931d8c3ad82210a9d0d663ad83590a29125624a854923961a4a312c21f05dd0e5e3bd8397197110c69028a7716e50366115843101b200fc94c45ff8252384423b45e39552389a2a6c4cf020a270a10bc05517e5026604c88b10d21026643a8217013215322d2c6ed0e2d023e04780630121161e47589968abf018c061831910a6129c2abd26900f5154608985fe8a87108c19e427b848e021403f827a8a73240c8e345318ce614e2293c3bd258e0eea292c243020d146601b865480d701ac4f941638402070c0b142af803a0abc8ab44f78ed61dcc580840e896f104c019449f8872077a0d8c041036110ee161904287a73bac2c384ad1dea07940a743118622022604483ee87030ffc0318015094d0dae03183bd14460eca114c225038a0e020f7ca1913b1077e10181e1029d05fe01b822c82ab1adc38d415380c60bd20a7c5cf154104c60328068825b018c01b94a70f3e5214431885720ba233a076c64b18f90316462807b018a018c00a8169025a0ffc12984a701e604c40ef91891cd1031626e801504a60ffc03180c5094e4d7c03d40c58226018c07880ed029e094c1ff935f0a4a03143048b9e81db007400a8155044a03b4079815282ab005400e814f02aa094c08d415584a60ffc031811317123cac04884a7045e015c31d41538cde04c425b414f80c60054390816902620b8c914815503be0ffc12984a701e60dac089803703de123203dc015003a094c03d80190b761ef203dc153029e1054171801d002a094c1ff803702fe01ec4e3822916da0f4c9608537086610ec1d3831f210e0c74879443b80c61b3c1dc43d382a600740fa85350b8225f452e4229805601fc39b407b82fe007400a8153005601ec20a82e300060ffc114866100c61c441dc8b2926a60d7403f87328453053c4df417f803a00540a9802b029e0b8c1ff876b0eca50dc9a0817f0d921ad429b9329030207d20bfc07b02fe1d943b5801d029e10541ff8063137e1b3c30b93530aa212220bfc2e3003a00540a9802b138e01ec1718003002a05fc54f8c0f298e49341d386ba82ff01fc0ee8b94829f01ec20a801d002a094c1ff81310a6619bc29885a5081e003203dc165029e0454129807b0eae237a03dc14f05c6094c1ff822900a6015c0e2807b02fd053e00a801d02a6094c0a780c70e6d053e00a801d02a619bc12983ff0b56053c019417f80c6294c1dc415582fe267c1dc40c5910214640ef9338800703140018015006e) (ReplayFast.packedGroup 6 0x17c0798063004e3cac97a80d7026b04d4a6882c1058e11d47b141358af211d453f40d781ae303c1e680271661035e02f80f3004e13d40a394df079a2cc202fc02700c6035c08a80c31e560b8c09a8b9516624ce402f80550799064e33280df08450246323868680bf018c06b80270122010406182e31e5600dc08a8135172a4ce45988415079a097c02f938f295e215a09ac037004e045403180d701860b8c795811d2672051c02b8134828f1194a6882c108ea118482d4135828e116208ed1e91759035e08e85f9023a009c06b81b51ad1035e0138037290a04741fe84bf00c61e7c0808065022a04640cc8f2b026a0b8c9c780d7131a0e1c5c1858d00ae116425885f3124e24cc3d7825d14761ecc42486a081af2e54598839b086e4ce406b843b0c6a30341388bc4826b00dca4283fd097e018c3cf94a7119a41741208411106a1f2440f813502da37bc0cd82f725fe3cb42b38635061d04d64c68c0a825b00dc42b94a7290a018c3cf8863025a159c605816d0339047608e8027026a0dfc01b80630f3e529c1cc9485071625c442b41358d7604760328037004e018c3cf811d026a529c0c982410ac64a3c3e48835032a019401b802700c61e7c08e8135294e064c1208563251e1f2441a87c710e205bc63886fd1d69064e0318135018604540138063006e1e7c09a94a7048204740b783fd00ca0fe4431824707d2215c15b88350f92207c1e38193027e1c6c2dc88a31aae1b1c99583150556147a1f4c063006e1e7c12083e902390fe60138063006e04d4a5380650f3e090408e816f033a215c1f4c3f9251e1f2441a82b7832a315208ec11d18a104d608a8037004e04d442b82e31bfa018c15b8f2b07d20fe62f2935287d342f47b890ab08d62e54161933920810ade01b8027026a215c1718063075a0e7c7959353271e271c18f81ad206904d601b802707fa0fa40688135027e503209ac063004e0fa4795803707fa0b8c0688dfd07f204d42b68fd31f9e3cf415b846b1f7a0b0c5ca413580c6009c06884e3026a4d4c58d43f986320c341f48037004e503c1fe43e98632094c1ff802700c600dc22d82e3022a044c79585c907d20fe450e825f00b90fe608982e30f160c6412983ff00c600dc27186d500fa1ff21f4d3531ffa271c18f419d84820fa4933819c878f441c94743c38332495416a8d0d0e82043c056835b096d00e601780391dc10e0e62b877b186108c67eb84751fc906c63078615221d023634084ef0c5207642ad823109e606c4046810f082a2b9c02741b18d0245d4115821d044a07642ad8231078606c404943678f06125c2ea4361807e045462f43458d2e00743168a2d22c10c960c8829b0c650c7617283a5271d0b7e42393a4856b00fc3aa407580960a7c307802f09061fbc3f587a9108e227403a88bf0a121112150ced907f23ea20c5c62115b9014ea37818b00a2014c480427ba78a029426e426d940214045fa424ba35615dc63542279b9e164c96e879c83bb07e4918413b85ea043c33d82e0826b010409d94b9026904ee013808f00ae1c143ae849b11a104d629a91570082009c74a8247241e09cc1b48201038e089c79584ed1cd2182442d824b026a009c5c24135a2ae010404780931d2a015c13681dd038a09cc29985590ae21b3c9a990931ee20ad48344125890a17842ee82a11c59040e63b898f03f502ce122801d126a4d345e192008147091400e81ff0406480405181c1007e2f02057c2d7021d021627782df09e101fe0e28245195a135c9a3407b8332107a038c063006e1d9ca1f8399287e31a43c38c808067124c013c063006e044c08c802701860ffc171803300f612246078071026a273c2a0853d01662a3a038c48900c6009c06183ff082a00cc03d8ae702ae0b8c607801d0232044c03f80850c2e1aac3648745020624a41dc813b11a500ce031802701861b6c0f48ac105c601fc52a8285075a00cc20a811507fe04640898085006e02bc038800306720fbc1e640af801a14dc2db83c680e3007429e83470aa620249df4033804e01c403d833f00c6030c52a8085003a01fc08c83ff0226048c0158115006e166c13d8033173e13dc43e8609158247ec2bf84470c7900ce26e8125015e122461b803284f700dc0318115004e030c05980710912166c171807f00f6295414283ad000610541ff81190e7a16dc2d181e915c22e7c4e98ac5088e190c2e684c505262b92059c5b711e101ee03180270186045408c81130702166c03d407180c6009c0618415006e02cc03888f10e522132038c0b300e2018c013801d01860ffc08c811300fe0214368827b14aa06ec1a3427b816601c40318115004e030c20a83ff0232044c03f80850276157c03180270186166c5b6413b803a04cc18a81ef0f864ada09ac02700c6030c20a82e3023201fc0428d6d02760ee2059c6db006e01fc013806301860ffc1718115082a017c13d814f003a046408980850e761d149af8029016600ac09a888f063a040c27685cc8207185c00e8113006e040c25480ec863b1a8c36288550771040e00e8115006e1374478851c816700dc0318115004e030c13d814f0e8a00a49af8617016602bc26e866709661732059c03700c6045401380c307fe1cec089807105c6105400e80b301da12ac329832102ae1222038c063004e030c17183ff0232))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4064811306d20eb409740c9806e4f94129811b14f20adca1c830908ce051a056c003006600ac044841505c60ffc003835906d2135408980ef0266119c93480ad0a92527424b40078056022420a8253075a0e7c091816924d603241018af711020a0c02f811b01c200cc02f8425000e00dc06e80631e5a218c3cf9485166208e44c6848307f605b40cb81db0af105a620a839f075a00ac019816924f204b20b4c4d501120b8c12983ff023636344ba813308ce05a49b080ce82d34abc598413381de15ac69f8496824700cc001839f075a00ac20a8123025f49a4096c05f01d5048e04482e304a60ffc6c68975022f479c06740c9873e0eb40158089082a0b8c12983ff24d60324075805f1b1a25d406740eb80560224031888126a203aa067c037015a12b408e8eee8193009c3908d8d12ea0f4a015c1ad01a20444129802b0702105426d926b022a0224171803707fe04bc06480cf0066218c42b8b9516620fb477540cf89b649ac08a8111006e303c2a48117091a217c11188570e760784429402b835a04440c1839f082a06b426d811104a60ffc0158339067604ca015c415035a136c9358115011200dc01580c902d100ae1cf8415035a136c935811501120b8c01b802b068e1cec4d380c9006604b45ca402b835a136c088825307fe0cfc091840f00550326453811c8057032400e80cf00560e7c06884db01121054171825307fe199420d923d1582074c0008922835b105401b812f24d206b2097c115022204bc23b92e90d7106b601983fc8307105426d926b025e04540448af7114e05a60198b30826704cc2be412f822a3bbc4e88115082a0b8c129803707fe303c2a4885f0eca1cec973812f11e24f94473828706ce097c1cf8915091a2f92097c03707fe0b8c20a854910be1cec3b28c0f022a094c26d80d1110e1234097839f083504be129810106fe0e0412682f903c62ab2075c37305c600dc09783ad073e05a40c191e716b62e8c0d68baf01d621b20c1caf9174a2d745d88b7702da1b8c403416980c6060c522412f82d204bc1be4169806e479c5d6412fa3ce018c0b4836b07720dcc1718b6d16b62e8c5d7867101d61de43478a35258a22ac370826f11862e9c2c4886f0d6e04ba1b5c37305c60e9c8f38b5b174606b45ba80eb1bea4b140b6836a86ff2984097c12f10d105a603191e7148104be00e841505c6094c031803707fe04bc00a866f02d20da418a807c86d720143a492068307018c01b81010306290c51e8a2f14661a4c45491d310362f821b4c2530aae0e021acc0c509350d269a886eb00b9035e06b8880862b031c0f685c111ad0c3e044850e85d7110449d42bb8ede14a20f0c76903c10ae63b58358856f01643fc42b39c92022601b80888557010c06a81f30332172a144c319149109ee18c8a6284f310145ac4277808612f2133c2590511097e18c8aae8483091c3ec422f803a196a0f0c6b1079d06d60cc89aa833b1e042f841958c2e291a0c1ca1f00c627ba0bec05511bd05de05482ba82d7060c0a783db13dd02ae25d80ab096904b6775812b858215d2090c3e51849046653883b8815b3bac13b8b94813b3dfc7c38f491ef23b4c03a8fd081134ba40908089015a1c6c01393b7025a018ca5c8f2b171204646a29213013a04ac43f833515dd02b6044806302d5027601393b700c6030c7958b8902320d240958d44811304b433280890c9a15ec096812100c6096c0f480690a0a027439e874312e605f41dd409d825a04840f5819d015a4dec249864d00c60484096850500d207ac0ce8177015a149c15c83bb011207a405881d9013a3cb49a981951dd60a049e48390833b0484096850500d20224031819c813b04840f58069025a14140448063013a06540ced3391a8a0b8c13c83ba832b0484096850500d2018c05681770a4e226204ec12100d2022418c81010c9a43cc87a8f170c160f0c80e809d271902260ca82e3011201a40cdc06307650656326857b025a0484087825329362a72044d3b70c9a49540ca94b904a60b8c0444195825a096c332897b0566043c9db80630c9a096c16c82d513ce0dc41de877f12de1cbc6a28021086505f617182532676046a096c17d00c604b40b5c0c30c9a009c03182e31f8d04b6a5c812102fa1c6c013806500c6066c0ca8223038a0f2c0e8810f02d60da41a18267102e04b4576419b804e018c7958d44832b04840be871b1a264edc013806304b604640b58f2b171208bc1a4887f0f2a3cb444b899926a20f9c28b417d80d2193492a817d0236094c1238d8d08ee124c9db8121021e05ac16c8195180e07641fe8eef0479065603185270efe1a541b586eb032905f60908063267638f4171806903360ef40be8526833701a471e933b05c64edc090877f0d2a0dac375817d032b488419c8a6882fb0f2c4bf412b84b610ac1a183cb045d048609080270c2e018c326825b1a2649549db86cf255e1d1439d873f025624a40ab8b1500be05f416c82e3039e030c21188cd28c905f615d932104f504ae9db88ef0d520b641f741218c2e018c326825b0d9e01a409082d905c6283a090c64d24aa01a430b86cf0e7e1cec3a28d13255e4edc031825b26760fbc15d92b50cae1aa41e5833b002200849909213091e0014095831302ae35a41758771092205f409081e110c5051e8f38c4881af) (ReplayFast.packedGroup 6 0x28da120c19904810cb60cc864e86370664570430983322c0217cc1990c5d0ba60cc843485cf066435542b383320b9a14cc19913390a560cc82e88527066420e42878332186a13ec19912f1099e0cc894884af06644b5424d8332250a11fc19911dd08de0cc876c846b066446b400d83320032002c199000900060cc8000846306642a241578332055a106c1990a1907de0cc84a283c3066424b41db8332115a0e5c199086507260cc842c835b06641fa416d8332227a0b4c1990469013e0cc804e82a3010474a8027246904ce0cc8962824321ac133411b80ae2fca082cb3113ea142c5a540dd80c60bba04cc281021d025e23c8a94810b0ff401b854a80eb2d9c5b78b6b15d227dc24a8b6880a70664054841c802f05e400b4047a67e195c042403b84ca24da016c03b005a3b7c7eb804706c206b2023cfd700763cfc2678fdc807706647f2860f00763cfc01a804700ea117c04b8fd7036e10bca3393ff1f9a20fc161833506361fac7df86170e763f0c354873f12520014029409780ea3f9414e81b71f9901d6023802d1dbe00ec79f80351fca183c04b82931f6e015404780111a1a3f5c03a8fbf085e0b0c42487b304ba0404049866302a20bd204bc09700763cfc7f28101011252947df4097808e00ec79f8075281a08da029c6191f6e055c0b48fd906f609f2023c0971f9a011c7f2802d1dbe025c7e6829d0076014c1018f3f004e2702029c0531f9a025e0db803b1e7e3f9403a8b2d028e2e3c149810f05863edc16a8fbe80eb08c47ee405380a6011e0238fdc80a7117c7eb8fe5053a4ffc3a2832c808f3f9414e8231165900ee0cc802d1dbe3f9401f8361022a3f6c7ee803b09b603748dc82b3012e3efc322804d1f9a011c0298fd70462048426f84a0809b066408d404788be3f6c7df864504563f7414e80471fae3f8401e84a10f62137c30c862113ae1fb47db40479fba3f6c7ec84f109c22cda01dc02d1dbe0d847ed8115007e3f943078fd7046200f4217883f0fd645c401d80471f7e4f6c270924b1fb1011e0168edf022a3f9471e80a5069a4cec2aa8fb7059623cc14980471a0100ee1188fe5005a3b7c3078fd7007a10bc420879910921fa441f91710fd60d8401f81b71f9a0a7430e8319065a0c6c30b8fc30d5200ec1a6933b12523edc1658619270e043201dcfdb003a3efc6aa93db0ade326c27091971cca3f64227844d0f860722016c06500d200ec79f8fdd1fae3f940168fb700ea3f44165933b1f7e0194575847d036e026457884c1054e3f6c58e8dd3191900b6032803b1e7e2bac7f28fd708fa18341a68131036e0414596802d09b2395c40a804d1fb104165788fbf1fba13342608fe31fb6274464687451ba62c7415385db15fa214c8ee933e80773f9414f860f016a01947eb847d1fba04142a684cf1cae3edc555804d041a3f62016cedf053e00b47db82951f9a06dc04c402d9dbe00b479f81051fb900b676f920b10921fa4450829f020221043cc883f22e2185401d834d1f7e05b42ec88ed281218647ec8061005a13647ed93db09be124c22c402d83320d347df8319003a036c1db802d09be4f6c7ed8c8d026613a46e986990866214c19087450b0500b603086fb06321164921822d005a3f341c985bf16a629d20b6cfbf02021a240998fdb27b6140c7ee41338632317c26c8c8d002623c40768dd30739026676f8d7710921fa44b2803b23620c6442087990f5620fc8b887eb08fa18346968d31009618840998cc71fa204344de84530ef20d2c371816d0596039c44a81470132139c0e58f3f09b24cec7ed93db1f7d072e08282c31005026611f8779107e212c9d58cd31632159404c41b7806608b20d6cfdb09823f720cbc027045903d607a8b6517b60fac5564177833205da0c1c639072d03ae14183f101d6095a03ec07d228d05a6306930282a7369423c9198826b303c5af400b80aa3a94013800a80df29ac036806f13c904ce23e8299129504be15f810e825b090c371839682470eac0a9412180c6184c9e7854a823746e408a85868117009c045411785ea018c06140ef818606ac8c340eb89961322012c6110049037648688d703ed033e20981b7000d032615f82ee815b0d6c4ba407d89f229b2015c1351101001e044802b01924abc0678d8d242202b4a06807d0066001c0e580dd110210942bc84831661037603e8af6819f01f4015808900be220457b407d819202b4019802b011210541718253006e0ffc0678113000e4abc096805f074e220403e8ab716d9033e06480cf01ba24b495780ad00561034019800725ce2bac22d8be4819f0324957802b006602241718c0f019d037606e80c90cba4abc129802b023603bc6c680ad0066022400e82e307fe001c0678975293a0d54236819510a62db206ec0c9255e00cc5ca80890056363490880c9255e02b4206803302422b22064c03727ca02b4019802b0112094c064811b1b1a103415b9439242203742cd80cf1662072c49640dd806e4f94129802b0192046c15b80330112045c1d68033006e4f94129802b0192046ca1c82e3297e04042cd86bf01d5032603180331e5633fc089803705c652fc0158089082a094c1ff80c903de03749358609173e0ff444040dd806e02b4019802b0112094c3a2885325760ff44dd40c980660eb4974812c815b00cc01584150006)) (q (ReplayFast.packedGroup 6 0x14bc457401782623c2c3ca825d1ee200fc1e390b1216646a4905883f22e2034482093db09c242ac02b90bd07fa026c00e89c920221fb431692430842303c8b0817b060e005c1d140d184ba3dc4052c0a51c7a04c4785809b01a200fc7248795078e46a4905883f22e20ff44208799003a42f485983750aaa404424c89c9021a1a2437d837d07fd09768d4920b10921fa43d990bd0c1a04c478580b504ba41041ba925b029609a204dd0bd216604c47858101022a3dc4307808920820b0c04d90a12352133c4ea43ff812a16cc6a643fda162137c27993db26764102037cc6f068e2ff2035ca6b00de01ac51443cb848a056c9be4231822a08c20b0c16110fd0cd618c83cb06690fee3798b30875b1cec39f81ad07590fd65bc83bc87e318b451643e7945a25541dd43db8e8a08ea0fec22503f90f3639d873f009d0e663a284dc86eb022468682d50732265a183c6b3130d047608e8b9485a713643608641046907c63fd8abc82c316941ba409981320dcc36787170b7607aa04cc373136e0f6c04c887f0b7a26dc0b0800d052e0c1c0659480813316ec169801d07b60dcc4db810f05ea00343c0867b009e26dc516809905020f348ab400d801a07aa066c1f1019a031c2e0823485a70f6c1b980910b7626dc0f58163052f003c00c82970f2d058e12392cd003a0b4c0b1820287b70dcc4db88cc86fb024456141cf8cf61e040e78a2c86df08e41c9931686d3173c56942f18cb2197c34b82af8f42078207fc24f02f22d2203dc53700f62b8a02cc05901fd09b601f924a83ab13d4115855c82fb1654624413d803a1e9208cc5b70b5a152a088c26d17c90346052933081570da4034409981320dba048c0ab0e761cfc006804f0e8a024400e86d30406091c02781e9021e031420b40ab8e76003410682ef0e761cfc006804f003a1b4a048c73b0e7e0034027820d0c2e500400e80d101560464048822d0221046635483e705dd02ae39d873f001a013c10686172802034400e87450d4e14cc378837d07ce32fc1788249274619ca048c73b0e7e0034027820d0c2e500406980cb01a21364055801d0e8a1b3c94181d502321b2c1ed83e70121046639d873f001a013c10686172802034c06580d10156007436782f505de092420b82dd023104464db86d305e1024602780911a9a055c484813c81571cec39f800d009e083400e86d301b9003630b80ab055e344c006817d02210abe1578745001a454410180ab0d461dac00e897b000a456499b83f1180e23d21f8c745001a1372157c745001a0fc4351876b003a1cec1238201055e19741d6851117361372157c00d011205f40558111a50603b43a284390c0a2e7a006c0ab0d4600743a286cf001a07cc0f6804307ea044411a80d1062a0abc9f286f887eb00341f88533191a05f405586a30ed6007439d8745250607541fa897b075a4564277813d091235321fac00d00860fc42998c8d02fa02ac351801d0c2e1d1494181d51a260edc9678b9304e613ec09ed137227644b4885859d210100361f88c8d0ed61cfc09e824703b200340038416801b04f43b580630c2e02ac0068d130e761cfc36783f507f327341e7810e87eb0fa409ec0ab001a185c3a289050e7e0bd44748249082e1abc177400d8e8a24141f880ab0d461dac00e86170e7e19744bd800501a2034c52d800d07ea49fc0dd8c77027a0bba1fac0d104924b7a006c6c300190fc6351876b003a1d146558d850642192c31485330406136429c417d8d46007430b873b0e8a1b3c941817d0cba0eb452d848926a60fc4122853087e3056c9a9417d82fa1b6c1f886170156344c3b586cf07ea1bdc5279161136e27321fad2830b1d0fc63a280a380c6056c1018cbf014623a45f991bc82fb1b6c05580ed0c2e1b3c0558d130ed61d141f882f5139a018c12383bd00d20fa40be43f18d9e02ac39f86a30c2e4f9468987452506092420b83f10dee0e9459493d701d601343b843f18df20ee40ad937d009a080a055c6a30ed6007430b873b0e7e1d143679283006e198c32c8a7b033a1a0c52d82210db60fd405583f1196e1224509880f0a964d4c0ad8ab687eb32ac2d48885180e264a1f8c663003a1dac0ce873f0e761a8c53d82210c2e196430c80ab033a32dc33180370d121d1494184890252152c89d913d03622d84885912d098e36da1f4c11500d10f9e16584a50c050f961d9828113990f6e36586d90e950f4e489854a879f049c1dd43cd8ec600dc1db80db03c2099471e80f905c2010c48243cb83de214a1e3c64b18be136442243ad8c2e1cfc32e81570b310e764ef8b9e873702fc0a7424181e6090439a43998c4a043a1cbc0891399042e121810a816724d40e180b2872300fc0f888128307090c0c1438b8fba077a1c3c14300590a3e147901886ff0dfc21b428f851e0a74819437f851e0a747a842ed897e045493c940f01ae053c45c82ec8333182407685470e61064e0cc8192862b066418a40ad833202b21bec199122106ee0cc81ba86cf06641b3437b8332161a054c199015103660cc80d886d706642a14369833215421acc19908610abe0cc82ae867b066419e41ef833207ba102c199040907d60cc81f483af06640eb41278332049a13bc19904ed0a260cc8288869b06644cd419d833206721a5c199120106ce0cc81b2867706644e943398332) (q (ReplayFast.packedGroup 6 0x41402380ef00ae023c02085b7005a15cc23782031179011e0778197008e13540cb86630246017ca2a8092820b15cc3348517028e173c061808500c6043c4308825102d011e0238465020a145c08b8b94820b011c232810515e2045e08b81a90a81045e04981170185041623284bf008e1f2c0828093020200dc20786be808f11940238160820b018c0828675043e4cfc53241618a2e2cc2023c465008e0584598846f2056134c62441619f0e2b54598411781120b8c06b4047808e045c101833f03520c340494047a67e1c24023933f003a00dc031851101ae04343b58793061a0e2a08bc11708ca024c0d4891300524394544411780c60582077d1e701de1e3408b4161800e030a099c4f1128e13d202fc05f1a9903ee1d486d4813723544c8408b865e1c0430f407d8116023a03ad21f043a175c8fb8785003a01d4177868509fa2b0c30b873b047e01f40ca88bb03ae4cfa03ec64d0c9603ec2724075936e05d400280750bd2185c33284fb01b60a3c42c816b12563ea47c68f4f1b9a00f4a248f9908be384498c40758bae05d432a8005243e05d400e821d05de262c32e85d70f0a01d436987850bae487c10e82ef1316197403a801d0436279c10c82e1047e0eb42458dab132e3514910915915720c4a03ac01d12622b0a002c17504b21e1417782dd000a015403a865d0cca04cc0b080de80eb001417782d527ca489403a809b136e036c8fb85d709f6024c0a8888107b60ac203ac785024e0e9c1d2873b02cd001603e80050cba01d4034407d82c20bba002c0050cce185c03a807d22c24f2404d823a80fb0bbc4db80db05aa47dc27d89b5110212349d3407585de0b5411693c900ea119c03e8af11102036c9418b30800b096433280df0f0a0bbc16e884d035a00120bac00729710586313862b03c2194414082e327ca058440888fd042e13b20b3cac301250586313862b05c607849af862d02c212446a64161a7ca12fc3c286270c560f34110872f05c607849af85f504be059c2da8d8b15860584796890682cf189c31583cd0f0a088439785f504be07849af8b0b05c626d40db816185aa189c31581e126be35341e693c908ce3194973935f172a315c89a89ea80eb0bbc9e484130f0a0b5403a86490c9619740fb812702c101d616e82d508263b0415b89dd0f0a007403a866501be16640278133047e05a40f58019003648f42d385bd03a501d616a84131d820adc4ee93c90cce05d430b807506ba0586352922511d2119c0a384c5053e109418f86e5172901d647882dd05aa0adc9e484130f0a07841b3865114fa058412f8075244a0a2c233801911d206640a34075874e0e941cf809317fa2c3497389eb00e905866a68abb09ea197433292df0f0a0482091c06306ee0372089c093004e045c1718f2b022a044c00392f501ad04360868123004e2e52091c10d045a2e52086c45f0126022422f8a67003a030c08a8f2b0246001c086802b063e05e426a8161116a059a0bcc4032279058604481150056295406182e3271e105418c82ed15ed048e23b812314ce024c0448115021a024c08a868b1e5604a424f805702cd02a60fb92550152351416c83d113b9034605e839a81571a5c51640718e8a1c6c2d680ab0c9600cc3a181f70cba17ec2f58063002e52e4044874502c21bdc9a9806301322b6c00e851d010a01c489f89cb06562a94a4c8bfc815700cc031801729721d1406885e90cca4ba4055831b071902ae0448063006e058437b9353071205e4055834282f3220c25c8aec81571bdc080836506c601a405581151ab2160429687ad010a2a8a0b0c06311990346031801729720074068868311990346a5c8063002e1d1418d816080e301c487340178b6e034409887450e3616ec0bc801710c248c44a68a0d18b231342848f6e802f05e42dd87450e36005c0988063297216b42d1838326a206f49dc41798e8a1c6c0688141806608ea068c14101a2196432f801d0e7a083452d86830e8a2394331874302f20d0c5aa848882f31a5c01b85cf080228045f780bf16d9052e1b488ad029d05062dd80372462034400e869711ca173c33180371ede1d144a681410896196432f873d0e8604cc1bf8b4c81a3196432f801d0e7a083452d88e50cc600dc0988743002e173c3e2817d01a216ec497808524623dba098c017215a1bbc23f90a4821b117c031808900564d42068c01d0cf222ec4b993530b46175c0878817014b0b5452b409b8dda0c242d2401782623c2c00b8055021a026c00e82f505de0b6c0528f71007e085c3f68811049e05e40e48292814b428406891a902623c2c90588490f6620fc8b7810d01360bbc165801706ea410401e82c3055a1f8ca5883e32125005e85080d12352005c85e90b32022272492d94670a06052c85080d12352482c41f917102623c2c3ca803f078e029485893db208104363ca81311e1604347b8803f078e1a2485080d1235242f490589c9107e40448b883fd042a1224316924313b6204434c824a842b04c410b8f0a821b1a2485080d1217a46a40988f0b139240441ba9041058604343318b8e821b428406891a9217a1a244e490110d2e007440883f10911005e850801701a3026c85981311e1612fc3cd84cf056a3dc200bc09b02623c2c3ca825d1ee200fc1e390b101a2410400b8689042a46a4905883f22de) (ReplayFast.packedGroup 6 0x1fdc3f887f50f76206c4638109069e1c2c05a82f70d6e208439c409f819e0eac33083a1180a30840318a0706e6056c122826f013e0bec0b080e9027602dc081409f8cc20eac593809f04de01bc22f864d00c60af447e8a9e820701bc84040b7837617ec081409f8cc20eac1d08c05164e09c45df826f06e6018c50380cf04c2098c610815b0b2604ec04f80b7187503a641187bb023502de17e8723016e03a408dc109016a2a02074c7b510520f1416083c8816f083c1038d63051a46ca04fc6610756308404f81bf109e30fa04fc66107562c9c1d08c051842018c137813b044a033c31c806f0dc6281c1b9815b048a03a404f870d1ce61c2c62087770d6e16f434b81fb05320d1c1db8316813f2324461882f0f76121c08480b7058e027c392817081d3089465640cf87420ebc1d5866100c6033c62140e581ca0b82067c117019e01b450d40cf86e6033c08b8a1b183230bc280824307ba31cc20482bf10622f1c64791d304e20a9c16640cf822e0dcc0748a1a80df0e841d783ab06e606f408d806f0346033a074cc2f04860f7420488390f7603a44448c73057e2f1a0b8c7b7105649f4084416185f605c46b140cf82b60914032806308be064c0678063048a056c22f81930bce1c3c0d640cf86321984122806302c2033c2b081d3187a30ac41c8831095e0f743dd882901c204244ee82c3038e4a6c63a40cf8cc231ec6218c19185e090c1ee8409106a207c067406f88be056c330824500c600749be81af1bb618040be816100da02fc08487b70f72207c41b81d318f6310c60c82432646102417b86db00dd074e2b08c3d0486324208dc45f075e056c330824500c6007408d937d035e18040be850702c3286c2b08a1482370ebc1d081bd08be056c12280630326074c22f866100c619d447e847f08e6075c22f812902c2046c2f994c9057a0b0c82c41d7a2c204a20e9c3a1075604ba0dec45f02b6198412280630f8a1c3c1e585e7032606b618b80c483332bdc31c8bae832749fc1c8934680771e0401d405f8efe017a09ec6790279025e14e8096815b088c05641598c9a0f0a03fc15900fd036603180d8831b04541bd4179800616c20bac0032301059e32e819281b3087406c416188be17fa0a9c31913d104de47e85e7007e4cc44098b4101f104d64f88b308257048440b4123921627fa08fc11f0295034606889fd018227b208fc0d1018227da08bc5cf1699044e39685a310f9039616c82bd0e56013a033c06701ca222a086c6eb1039041634b8921041903ee01482031102053a079c8e9009a1a9477740dd840604da00ac2030029035617a878501220352067c15b048a16ec080817304de033c04882f501ba1e1406ac1eb081e32fc48280a905c1033e99182f7018a2f640b9826f02b616ec080801d019e09c45dd82e501aa2db412183dd081220e4418882901e607f4644813b17f20a9494d40f384de040405a80f301c238f409d40f38f760a4408340cfa506033a06ad44517bd033e59094351615031636d8165068d0236306815280bf1b3421f4035807a00d47c6405180c6000c06140478cf619dc33c895928790056014836880132aec65b854a800f07941b44003a3ce011c031800900a2001c07982e300064d4457b805f002a023202fc003008e2bdc03193510012014400380f305c6017c1cf808d81aa2a7a02fc06326a200dc18f805107722db456c8355153d011e031800900a2001c07982e300060e9c06a8d7515ee018c54f834910b900260238d75019e011c53380fb0012018c5c4800701e6007420a800304a62db4186828900be1c4402e832d0a36203202fca6701f60c343fe8b110511011e00380f300c6033c7958b89000600dc18f91e726a2011c1cf80c516da43cc1988ffc808f018c01b810d077100260678007082a000c01b81d928aa023445a867d1ab2023c0208047063e0024262839f23ce018c9a88b9f16da13743a28866808f00744064009800e076403181e90771000e031800305c6001c32b80f30886002479580ce8007018c001803723ce044a001c2e3000e03cc02380d5022e04ac00381050006045c03188a700be1d949a08b1d03d20f84583411785c6001c079804701aa094c01b8eeb0006045c3b58765114e047c214934111e20c240dd81e910a62c1a08fc0630006017e0f4805e822f0b8c00380f3008e0354775810583b2033c64688a70b3e2cc206acc0f298e13d2023c00701e60b8c0318037073e0e9c02380cf114e005406a8b0d020a0b1402f83ed070e1c72082c01d006e10a406380cd0416071c39884f703b100561cf801d04a6005418a838081ab041456c835501aa040478d90cf1dd6408430a8e86820b00dc031837317fa2edc526898317ce2c1c33887790d1a22ac45488c323a6098c0828f1b1dd600b4827818d06aa0aa41538a350b1241dc36f8326820b0b0477f8291059d011e01b83a7073e001c07982e300c63cac5c48115018a011c58680d78af20b041638f62808f0454023857901ab0b041988fc0808f045409a802b008e16bc06b404780c600dc162805f07da011a062c39f003a094c00a8381018a17040fa405f960e047c8b1802c80a304540494047a1ca145c0cb8047007e04541bd8bf3009a03bc136809301aa014426d81a90356048c143822f038e0be2023c517032e19a48158573099e)))) (q (q (ReplayFast.packedGroup 6 0x4e9e783ab02fe0b941d283b1049e018c00982f301b623a406c937d050a0814429880f153e1a42009d3cf075600440bf82e5074a0ec41278063002601bc4b48f27123202549be813d050a2364429880f16160444778401380c600744dc91bd07221502008c17f05ca1e3c1d583a50762003c0088013050a01140d4803f0056028491580a384f62db2050c3b1074a0eac0bf801100260b940078285008a06a401f802b0f1e007434b8617033a03bc32c8745052a077a015c2e50f1e00744e3802b0d2e185c1e680ef0cb2296c1c2402b8d2e0c3c28a802b0bfa214c5bf408788ee2a7c57840458cc60114031808701b501160ae8044813f076c0a28176810f16ec8de815b197d0206172878f074a093c18e80ad237a106a03fc4bf144d01be0c69330804301a4043806906f202041ac801d14ee03e41708021043a292a029c2cb094a014c170406d853a045a033c5cf1759011e36d8340802f005c3a3403b8296047c091402d897e036c304400d8b2212fc016803b136e1e14124800d008e01b40338043258208040e183391a8a03aa033c02d007609242c881ff038224144db87850122103c19a860700cd01b6016928315ed00ee016810f0076091c0318037097e16440b184f7259a01b4037827f072d01be1d98427077501b601d83e90b2200ec0168163001a0a5c1239481241e019c048893c807700b4087859105ea1e0433d806d00760034101948122ae013c132834d0e52019c03783b30122054a037c07f06e1019e0169283161500ee25f83b7021e0bd433d800d0076261403383b7021e0bd433d800d04ca1e0401d806f0396261465f8905027601fc1d9806880ff19ec16584a506da0a041f3406f821e0bd433d8781001a013c3948265018a059455c8317120a0d5409d406d8b2200b425f80a280cf010c03440478492071c2fb804303fd00b601680670b9e16443df806f13ea02f4396893f097e530406d82f50f021d1c44986db021e11540e783b51ed100b603385cf0f7e044c585802d07da2bda016c59100ce173c3df806d097e01bc4fa80bd008e28ac0898b0b0f0a1cb406d8747022614cc07f802d110a4ed4191406d897e1e14396893f249e34642c58225013e1b240768cff064219e40ab84f4808f044c585818900da4db459083e302262c2c396818900da162c03f8117072606e40a1896703ce1f3c40c872d0b16088c9b68b211a32044c585893f013e1adc64a86c9066e2c5c076849d064206540238788813f1cb43c2874680ff1cb4449406d82262c2c396806c80df1cb40318a2b00de044c57b8b0b02860fb403f806d912628ac2908b4302de045c0368c2d10ee1f341b7407f95ee03040318a2b04721cb49b6858b164206e40f387d110020b2415382e315fd01be0318a2b047200dc5a58b2715ee530493b80c1152e20d441c8833167e21cc40f87d30ffe0b24152806f037207440f38b21027e050c1538b0b15fe1b6c0f4859304de01fc08b806d0a7501fe396877f021a0bfc5a181f102e62c5a037c037169649dc41a887300c628ac396918900da224c08b406d8a2614849ae8b4280cf173c5464059801a2172021c15b02ca016402183bd00b7278417a404380b207e40b2801d03da056c021937b02c6031c11b85c1076501660f981f9259a0594553801d03da056c02182310122016c05087db01ee19bc13b80590922019c7778b0b14c201940a48a1c80cf19d40888d4d153e29bc3c7806705721c52033c7710771019689f833321cd016e04881f303da056c1188165154e007402189dd00b60ee40c285c106b60d7c0c083570f82032c053806500ce29bc6168a5c80cf16141828a9f0a5610f2032ceef14c22c2a02dc78b0bbe07cc0f689dd0122056c02d8d6d030d016e3c581f303da2774048801d008609dc2d581f9003a4dcc180813300f62744946402387420ebc1d5866100c601bc0118af703322e2c4fd8baf025a2dd2011c3ab0cc2018c0118a070046056c1228065268e02d4031845f032607141d783ab0cc2007462180671a42141c2858c35188201fc4dc80d3196e13cc295805b06160942033cb2700da18e41b981090f6e1fcc151826f1ddd008e03283ab004602bc967402380c619841b983af074201bc03281c502b609140338023022e01b422f8193268e007411989b918d2141c79740238486056c1229347016a07143308c9110721eec0118b1700da060c08386e101c205b460a40238486324441c87bb106a230c40f877b06a2008c35b834705ee358c10985250906042a033ca1b13ea280c3bd863900462304465881b10761044104925d2441019603783a106e6198403180cf013e1dec0328067106a230c4fa8a030c72008a033c40b07ba2812032c09f019e01bc22f83a107560dcc33080630486324441891d300ca019c5ff8b171a0a060c15f8753177a039c16840678dc6060c09787a680cb090c64888351186207c439877b0cc2019c05b86e30046060c3188b211282058405c806508e24a841e58b4281731b8c1218c9110721eec41a881f095e2224084821301c602e413a8352816f090c6488831105220e43dd8bff162e0f740368183095e04243a78210813f0e841d5866100c602dc04f80630cc2281c330806d164d02de22f812f1a41027e067806f07420eac1b9815b0cc209140318b27140e301431c809f0546) (q (ReplayFast.packedGroup 6 0x360db800900450006331800d0012000400d8eef092600ac01c8011021e152420980ad0aba00fa008c009001a006c01c802b0d323bbc24980110d2e000400182e5267e010c0278221079e049c12b80f3071e006403f86dc80870024006801b007200ac24980010ec600fc6b483b31dda0eea01fc9e126a500e65a7913c8057002400d800d068a3bba00dc0010006006a006c0090022000400181b701262784796913b1e5e0034331806a805300a45424011800600040048011036e024c01588791e5e01749a885350ad100ae0048011000600040db809303ba22040ac80239dde11dc59840118002002434c86890006007432c865f0e7a1d144348697041a00ac4b988bb07760ee417282990a920cec008801b832e024a008c0391dde30b4777913d2002062c8174001836e198c0008003001200741798011075e0e8434c801b0ec6053432c865f14b6008c094803f183e1f140be85c5141500fe5b08b308047015c19e401b8d2e1a641d08003000206a42f383cd03c215f2008c0110012043c00082f3003a006c3b186590cbe008a00dc6970d3200040d581a3035202a41e681e101b9003e8638b511e224b9ca334009836e003c3318008801f000c022800980062aec04286790f02197c32c803f003a0acc02188bb0012003c00c801b24da2df400081cd1515010e3b180df0e7a1ca4396873b15c611440ea400980062aec32f86590f02021433c801d06d60834004933f0bc6043c56081130022153c24740038066000c031805b00b2010c39e804707e9010e02c805b03c200dc04480330006016c4e680590086018c06181010eb61d8c352835d07f2003c00c806103361bac20c83191b1a0f640948ab5172a1e8c06b8425053e287202cc0330006018c061805b006e02244e6807307760d7403293c901020d6c1aa8058810309541b340658066000c03180730776019418c80430186040404092e9289a22643d1408181125262039c05b00e62c7c02d830100e71cec1264065806e0224019800300b6043c00e8063077a0f941738063006e00cc044800300b627341d9835d18ca0ef2021c0330006043c0788063018611a412380330006043c07880370112016c4e693e51d82024403180c311ba010c1a5854080b700cc001810f01e2007403180c3006e016c123846909ee07a446e80cd0765016e02d80330006043c16e80630186019477588d1006e3bbca53886307d60472032c033000623443ae810f01e2018c061808900ca016c4538af680b700cc3b2875d0ed6000c08780f100c6030c01b805b06120d02032c037006608f4598805b84aa526c9354059821e4cfc044859300c20b2c2528227048213cc32588d114ae065491e889900b20b4c11a81390a7d016699f8f110b2618b4113805909a22e5406b8c49059612940b38b31226a1dfc62b40598506130c5784045836e00746a682ef05ea13cc07e933f0d0a105426a864b095619941d6812103d629f4072403f826a00dc181401f84861df48fa4013807e2cec01f82f505de0e9c00980a50009004e01f82f5003e05d46f680131dde4a0c36783d7143a11dc0328b06807f0074178805880271b3c3bf805b136e0e9c4f080128057197c32c82ae80274a0c6a68abb0b7a171c06440018f0200ac1d080130022043c34b829914f6000499f82bf0e5e055a000c7810cc600ac00980630022000434b829914f60ebc06d86590cbe00fc0ac8121044218ac39e85d307a622041c5403f80c6036c01f85d307a600a47778a8c807f018c06d873d02ae00fc777816b054252847bf403f80c60462015c6590cbe198c3c08011003a043c011802b0e5a04ac99f402b8cb2197c331878100020044031801d021e008c396873d0e5e174c1ea83d321d24b9c4d94023839e25b41da4001800200ac01f80130cc2091400880630122043c34b933f010a0114656802303c207ec0798b30808b1a5c008810f0cb2197c00e80450e2604143d083b4808b0b6c15d871f18ca0ed201fc013240100ae0099201048a0074015860113b900ae00992988003004c008810f0d321a5c32f8659024208a401582450002099c39e86228057091494c91bd0a5613d427581e1197d004e23b81a700c6056c0d081b500220074331865f0cb22184087827902be043c16580f5076a02ac140809c8023020400981a908ee00449e783a50f1e1a5c175815b049e018c0d081b5075605fc17283b10056198c1f78147110212b41fd402b96da00ac52e8a6f134a29842408af08023004c9e783a50f1e1a5c17581a1035200440bf82e50762093c031801d0102185c0418087033a196414a402b94ba29bc08b8af10dfe12140398f1c802705fc17283ab074a093c009804507de4f3c01f801302fe018c00e802b25321a5c30b823f0122198c0ce8b15010a036c440402b807e004c031809100de00aa041c74501220fbc331841b0baa271444084ad026901160318a911622179c94c403f807e1e3c915403f87620e941d5817f16da004c127803f0f8a01141158310808b0ec40bf803f0f8a0e941d58b6d00260b943c7824f013e020c3fe403f80c605fc008824f02f64df400e88fd24964f749d1897680274f3c1d583a50146004c9e783ab02fe0b943c783b1049e1a5c01581af25324df40568335101e2a7c585402b82fe0eac1d283b100c60c7447e85e70055) (ReplayFast.packedGroup 5 0x2e645068663189a02fc7b78fa9053a3dbc7cc8fa901163eaa009c1290013000400c869700361e040ce800900d2491402b845d0c52078403d400980361a5c0ce87810cbe004c3318037003a000422480df000a005c00f80090131007e75c8e428037004c331803701b61a5c22f801d0002197c3c088e5033a006c2248a7b01be1a6c0b48017068641b45fe803b124a253ca5a803d004a1c0c7d8401b8d2e06743c08019000201a402b845d0c52055c0f0872d00f50066009801d089a1a5c1744013800200dc034924b00822dc402b801d15ce09f2008c07125c5003e3318033000201d496f400da21e000484e800f00220004006905500324814009401980021dac1ca86970ea218fc18480b10731004e8878001213a0a7400690550aaa1934044825b00260fdc99d93390cae013c01a801922ea1e844fc861721fa04a404591108027003482a864d04b6004c02f9110802700040aa400d801a431a008c001213a01b4887400d800242741608329001a44448878989053a1af42d0400f8e0e442a006c2c1001a3e340078001213a0ca4887829d0b421f94416874507e60794886400f801a0efc1e0907b04e60a943a280fa801b0b04000909d065202d40068f21005e000484e910f053a16843f087990fce1ea43ef81b12216124c23b87070322049452c895d064a01e4135866b0092007a006c001213a0ca4887829d058216843ef916f022a0d8488187d723fe41ec1df82731fd202440a7923103c64432005d33b127100260ad80b2800b000403440038122036a000c5cf036e000c00082f5082a00340ac8009000a024c10b800b00aa05e41d2888101461cec12b4005801a000400182ef05ba0b6c17a8413082a05640048005001e220400883ab0e8a2db40f78a60801f0034000800305de0b6c26d923127ca3b041a54005801a000400182ef05b60bd420981590012003c00988a7000a0e7c1ad835503920aac55b8be4800b0004006815900060bd400282ee8027006c008c00d0002000c17782f502b2002443c8f33063e0e9c002400f801a0004001815900122204007801b10f23ccc008831f0026053a00dc00d02b2000400182ef05ea0e94002ca570009004676c81e51e6100360db80010006003400882ef05ea104c004809302f205d40d483a5014621a458690eb05820b1c8308fa905b204da008c617001a0004004800305ea10540088b6121ca006c0268d130b8643bc048839c8037000439d800300120bd430b800d003a06dc04985e702f205d41d281a928ae197455b81b3101d0046001800100120bd420982ef001a06dc04985e702f20e940d4874528ae035455b806f0051))) (q (ReplayFast.packedGroup 4 0xf7c009401b804e2e5400cc131002f018ca5c885080273dd4044843a801b00044af400b800a002c7d5800d06663dfa006cfa5001a00047d48f6f053a1f52005c00b097e03b43a2860880170024177800b00ce005c006801300c6009c51c8fa90c6e26a2005c0090c2e220468987450015005e76c8fa5002e002400c804b181e3d3a00cc00d08f6007430a8035002600c403b40179db2007400c40098012005c7a08fa5001a006c7cc8463152a0a747d440178042006c00c82cb00363e6400f801680430b2c00d8f99002e007476c801f80820154244808e803b0a6c00440179f4a3d3c2e1800d08c6005a00dc00100d200047b78fa5001a015c7d4829d012e1c1c7a08041011e045c03e802714ee0de41ac81a5033e008416b8052803300340948f99006a004c76c8d990f5621249d240179ac20b7c3f740139f4a062400680011ede063c0c88f411db200d40a88f4f011a3ea2004c0011edd001600b8663000a004c04280090d2e13d400e80010136000428c401380021a649158518800b007400088e5000a004c0048037003a000433187810cb2024439d80db0d2e065411f8a7b04420a3c00b88610a3200347b78fa51f323ea42eb89170e0e373200bc009091100160048489000a005c33182f2802f000438d8bb30026002401b8489006a) (q (ReplayFast.packedGroup 3 0x175c00e4003800e000c0028001001a1c6c00580110011002e0018001000a1c6c00989b700162ecc008c1410035002e0118369174202ec00b4007800200644db80050025000e001874501221b3c00280210036004436d80050042006c0488745000e002c3678001002a05f429991951426451400f400780161c6487380072275008600280010042004a008c0190002165c002800b004a008c07689ca800700440014025802200b2011c01101a100860088074803f004401d401d8022195200dc0111575006600880da802f0044508401385ea00460008069004e0144008871b0d9e004600880270032045400b80370036) (ReplayFast.packedGroup 0 0x5cf0006003c00280130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35106 : (runProg 6 (evenMask 217) (s35106,get4 s35106 0) p35106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h48 h82 h84 h86 h88 h94 h98 h104 h106 h108 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7171 u116 116),(R u1 Z3 1)⟩,⟨(R Z721 u94 94),(R Z4822 u48 48),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5598,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6494 u94 94) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z176,Z3730,(R (R Z7613 u104 104) u108 108),Z176⟩,⟨Z961,(R Z5052 u48 48),Z961,Z961⟩,⟨Z1836,(R Z5869 u48 48),Z1836,Z1836⟩,⟨(R u127 Z2849 127),(R Z6620 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z4072,(R (R Z7738 u98 98) u116 116),Z353⟩,⟨(R Z1260 u17 17),(R Z5222 u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2037,Z6078,Z2037,Z2037⟩,⟨Z3086,(R Z6815 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),Z4374,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1401,(R (R Z5359 u48 48) u86 86),Z1401,Z1401⟩,⟨Z2330,Z6280,Z2330,Z2330⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6986 u94 94),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R (R Z7350 u94 94) u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z746 79),(R Z4923 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5659 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6530 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,(R (R Z7647 u98 98) u108 108),(R u65 Z221 65)⟩,⟨Z990,(R (R Z5084 u48 48) u86 86),Z990,Z990⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨(R u49 Z2932 49),(R Z6662 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4148,Z7775,(R u1 Z415 1)⟩,⟨Z1295,(R (R Z5254 u48 48) u84 84),Z1295,Z1295⟩,⟨(R u106 Z2110 106),Z6108,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3124,(R (R Z6841 u98 98) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z594,Z4484,Z594,Z594⟩,⟨Z1423,(R Z5388 u86 86),Z1423,Z1423⟩,⟨(R u106 Z2379 106),(R Z6330 u108 108),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7429 u108 108),(R u65 Z63 65)⟩,⟨(R u15 Z764 15),(R (R Z4948 u48 48) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1787,(R Z5747 u48 48),Z1787,Z1787⟩,⟨Z2673,(R (R Z6552 u98 98) u108 108),Z2673,Z2673⟩⟩,⟨⟨Z267,Z3858,(R Z7682 u116 116),Z267⟩,⟨(R u18 Z1081 18),Z5139,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1925,Z6008,Z1925,Z1925⟩,⟨(R (R Z2990 u42 42) u62 62),Z6698,(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨Z465,(R (R Z4239 u48 48) u84 84),(R (R Z7827 u104 104) u116 116),Z465⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5289 u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6144 u104 104),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u126 Z3215 126),(R Z6894 u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4574 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,Z5464,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6414,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R Z7079 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R (R Z7471 u104 104) u116 116),(R u65 Z130 65)⟩,⟨(R u18 Z876 18),(R Z4998 u48 48),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1819,(R Z5803 u48 48),Z1819,Z1819⟩,⟨(R u118 Z2791 118),Z6587,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z300,(R Z3986 u86 86),(R (R Z7707 u94 94) u108 108),Z300⟩,⟨Z1181,(R Z5187 u48 48),Z1181,Z1181⟩,⟨Z1978,Z6050,Z1978,Z1978⟩,⟨(R u63 Z3024 63),(R Z6741 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z502,(R Z4284 u86 86),Z502,Z502⟩,⟨Z1381,(R Z5328 u86 86),Z1381,Z1381⟩,⟨Z2250,(R Z6250 u94 94),Z2250,Z2250⟩,⟨(R u127 Z3252 127),Z6942,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R Z4716 u48 48),Z689,Z689⟩,⟨Z1505,Z5540,Z1505,Z1505⟩,⟨(R u49 Z2515 49),(R Z6452 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,(R (R Z7123 u94 94) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7320,(R u1 Z9 1)⟩,⟨(R u15 Z727 15),Z4859,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1627 u24 24),Z5608,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2541,(R Z6499 u94 94),Z2541,Z2541⟩⟩,⟨⟨Z185,Z3739,(R Z7626 u108 108),Z185⟩,⟨(R Z966 u84 84),(R Z5063 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R Z5915 u98 98),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z2859,(R Z6630 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z376 u24 24),(R Z4106 u48 48),(R (R Z7745 u98 98) u116 116),(R Z376 u24 24)⟩,⟨Z1265,(R Z5226 u84 84),Z1265,Z1265⟩,⟨Z2046,(R Z6083 u108 108),Z2046,Z2046⟩,⟨Z3094,(R Z6822 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z565,Z4402,Z565,Z565⟩,⟨Z1405,(R Z5364 u86 86),Z1405,Z1405⟩,⟨Z2343,Z6291,Z2343,Z2343⟩,⟨(R u127 Z3296 127),(R Z6992 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7359 u98 98) u116 116),(R u65 Z32 65)⟩,⟨(R u79 Z750 79),(R Z4928 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1724,Z5678,Z1724,Z1724⟩,⟨(R u113 Z2634 113),(R Z6535 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7653 u104 104),(R u65 Z232 65)⟩,⟨Z1027,Z5103,Z1027,Z1027⟩,⟨Z1900,(R Z5988 u94 94),Z1900,Z1900⟩,⟨(R u113 Z2947 113),Z6671,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4174 u48 48),(R Z7787 u108 108),(R u1 Z426 1)⟩,⟨(R u18 Z1299 18),(R Z5265 u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u106 Z2116 106),Z6122,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6851 u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z605,Z4516,Z605,Z605⟩,⟨Z1430,(R Z5406 u86 86),Z1430,Z1430⟩,⟨(R u126 Z2384 126),(R Z6338 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R (R Z7019 u104 104) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R (R Z7437 u94 94) u104 104),(R u1 Z89 1)⟩,⟨(R u79 Z787 79),Z4966,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1797,(R Z5757 u48 48),Z1797,Z1797⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6558 u98 98) u116 116),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z277,Z3863,(R (R Z7691 u94 94) u98 98),Z277⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5153 u48 48),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1931,(R Z6019 u116 116),Z1931,Z1931⟩,⟨(R u126 (R u106 Z2997 106) 126),(R Z6707 u116 116),(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4247 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5305 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2198,(R Z6158 u116 116),Z2198,Z2198⟩,⟨(R u63 Z3233 63),(R Z6921 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4606 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1473,Z5506,Z1473,Z1473⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6423 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7104 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3697,(R Z7573 u108 108),Z158⟩,⟨(R u18 (R Z887 u17 17) 18),Z5010,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1823,(R Z5812 u48 48),Z1823,Z1823⟩,⟨Z2806,(R Z6592 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z4008,(R (R Z7714 u94 94) u104 104),(R u15 Z309 15)⟩,⟨(R u88 Z1228 88),(R (R Z5194 u84 84) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2015,Z6056,Z2015,Z2015⟩,⟨(R u127 Z3049 127),Z6767,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z506,(R Z4296 u86 86),Z506,Z506⟩,⟨Z1388,(R Z5332 u86 86),Z1388,Z1388⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6256 u98 98),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u127 Z3256 127),(R Z6971 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,Z4754,Z694,Z694⟩,⟨Z1512,Z5551,Z1512,Z1512⟩,⟨(R u113 Z2525 113),Z6460,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,(R (R Z7130 u98 98) u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R Z7338 u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z732 15),Z4874,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),Z5620,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z6508 u94 94) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3756,(R (R Z7636 u94 94) u104 104),(R Z191 u84 84)⟩,⟨(R u18 Z973 18),(R Z5071 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5958,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6640 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4122 u84 84),(R (R Z7753 u98 98) u104 104),(R u88 Z382 88)⟩,⟨Z1283,(R Z5237 u84 84),Z1283,Z1283⟩,⟨(R Z2055 u48 48),Z6088,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3101,(R (R Z6829 u94 94) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z585,Z4424,Z585,Z585⟩,⟨Z1409,(R Z5374 u86 86),Z1409,Z1409⟩,⟨Z2348,(R Z6308 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3300 127),(R (R Z6996 u98 98) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7379 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z754 79),(R Z4938 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1736 u42 42),(R Z5713 u48 48),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2655,(R Z6540 u98 98),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R Z7662 u108 108),(R u65 Z239 65)⟩,⟨(R Z1046 u17 17),(R Z5111 u48 48),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1912,Z5994,Z1912,Z1912⟩,⟨(R u113 Z2956 113),(R (R Z6678 u108 108) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4190 u84 84) u86 86),(R (R Z7800 u104 104) u116 116),(R u65 Z441 65)⟩,⟨(R u18 Z1305 18),(R (R Z5273 u48 48) u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u106 Z2169 106),(R Z6127 u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3162 127),(R Z6865 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4536,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1439,(R Z5415 u86 86),Z1439,Z1439⟩,⟨(R u126 Z2388 126),Z6348,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3378,(R Z7030 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R Z7443 u94 94),(R u65 Z115 65)⟩,⟨(R u79 Z791 79),(R Z4975 u48 48),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1808,(R Z5775 u48 48),Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z6567 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z288,Z3875,(R (R Z7696 u94 94) u98 98),Z288⟩,⟨(R Z1153 u24 24),Z5159,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1939,Z6028,Z1939,Z1939⟩,⟨(R u126 Z3004 126),Z6719,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4259 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1364,(R Z5313 u86 86),Z1364,Z1364⟩,⟨Z2229,Z6167,Z2229,Z2229⟩,⟨(R u63 Z3240 63),(R Z6929 u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4678 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,Z5512,Z1493,Z1493⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6432 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3455,(R Z7113 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z162,Z3716,(R (R Z7581 u94 94) u104 104),Z162⟩,⟨Z922,Z5019,Z922,Z922⟩,⟨Z1828,(R Z5832 u48 48),Z1828,Z1828⟩,⟨(R u63 Z2815 63),(R Z6604 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4040,(R (R Z7723 u94 94) u108 108),(R u79 Z334 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5198 u84 84) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2025 u104 104),(R Z6062 u98 98),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3057 127),(R Z6772 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4308 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1393,(R Z5340 u86 86),Z1393,Z1393⟩,⟨Z2300,(R Z6266 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3260 127),(R Z6977 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z706,(R Z4774 u84 84),Z706,Z706⟩,⟨(R Z1522 u62 62),Z5556,(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u113 Z2529 113),Z6472,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3508,(R Z7138 u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7346 u94 94) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z742 79),(R Z4898 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z5648 u48 48),Z1659,Z1659⟩,⟨Z2594,(R Z6520 u94 94),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z199 1),Z3773,(R Z7643 u98 98),(R u1 Z199 1)⟩,⟨Z980,(R Z5077 u86 86),Z980,Z980⟩,⟨Z1886,Z5968,Z1886,Z1886⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6652 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u88 Z396 88),Z4140,(R (R Z7762 u98 98) u108 108),(R u88 Z396 88)⟩,⟨Z1288,(R Z5244 u84 84),Z1288,Z1288⟩,⟨(R Z2104 u42 42),Z6098,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3120 u108 108),(R Z6835 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z589,(R Z4456 u48 48),Z589,Z589⟩,⟨Z1413,(R Z5380 u86 86),Z1413,Z1413⟩,⟨(R (R (R Z2371 u42 42) u48 48) u62 62),Z6314,(R (R (R Z2371 u42 42) u48 48) u62 62),(R (R (R Z2371 u42 42) u48 48) u62 62)⟩,⟨Z3320,(R Z7002 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3618,(R Z7412 u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z759 15),(R Z4942 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1773,Z5723,Z1773,Z1773⟩,⟨Z2667,(R Z6547 u98 98),Z2667,Z2667⟩⟩,⟨⟨Z259,Z3847,(R Z7672 u104 104),Z259⟩,⟨(R Z1071 u86 86),(R Z5134 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1920,(R Z6002 u104 104),Z1920,Z1920⟩,⟨(R (R Z2986 u42 42) u62 62),(R Z6687 u108 108),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4212 u84 84),(R (R Z7820 u104 104) u116 116),(R u65 Z450 65)⟩,⟨Z1317,(R (R Z5281 u48 48) u84 84),Z1317,Z1317⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6132 u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3166 127),(R Z6878 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4548,Z618,Z618⟩,⟨(R Z1444 u84 84),Z5422,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u106 Z2392 106),(R Z6408 u94 94),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3395,(R Z7058 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R (R Z7450 u98 98) u116 116),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4982,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1814,Z5786,Z1814,Z1814⟩,⟨(R u126 (R u118 Z2781 118) 126),(R Z6576 u104 104),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R Z296 u86 86),Z3886,(R (R Z7700 u94 94) u108 108),(R Z296 u86 86)⟩,⟨(R u88 Z1159 88),(R Z5168 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1960 118),Z6039,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u126 Z3009 126),(R Z6724 u104 104),(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨Z497,(R Z4270 u86 86),Z497,Z497⟩,⟨Z1371,(R Z5317 u86 86),Z1371,Z1371⟩,⟨(R Z2237 u108 108),Z6242,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),Z6938,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z679,(R Z4710 u48 48),Z679,Z679⟩,⟨(R Z1497 u94 94),(R Z5528 u48 48),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),(R Z6440 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3463,(R Z7119 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z166,Z3725,(R Z7587 u94 94),Z166⟩,⟨(R Z939 u17 17),(R Z5032 u48 48),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1832,(R Z5857 u48 48),Z1832,Z1832⟩,⟨(R u127 Z2840 127),Z6615,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4060 u86 86),(R (R Z7731 u94 94) u116 116),(R u79 Z343 79)⟩,⟨Z1236,(R (R Z5205 u84 84) u86 86),Z1236,Z1236⟩,⟨Z2031,Z6070,Z2031,Z2031⟩,⟨Z3068,(R Z6782 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z544 79),Z4326,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1397,(R Z5350 u86 86),Z1397,Z1397⟩,⟨Z2319,(R Z6274 u108 108),Z2319,Z2319⟩,⟨(R u63 Z3269 63),(R (R Z6982 u94 94) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R Z4789 u86 86),Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5577 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6482 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R Z7157 u104 104),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z7295,(R u1 Z4 1)⟩,⟨(R Z722 u94 94),(R Z4834 u48 48),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5599,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R (R Z6495 u94 94) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z178,Z3732,(R (R Z7615 u104 104) u116 116),Z178⟩,⟨Z963,(R (R Z5057 u84 84) u86 86),Z963,Z963⟩,⟨Z1837,Z5879,Z1837,Z1837⟩,⟨(R u127 Z2850 127),Z6626,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z4074,(R (R Z7741 u98 98) u104 104),Z354⟩,⟨(R Z1261 u17 17),(R Z5223 u84 84),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2040,Z6079,Z2040,Z2040⟩,⟨Z3087,Z6817,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),Z4383,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1402,(R Z5360 u86 86),Z1402,Z1402⟩,⟨Z2338,(R Z6282 u116 116),Z2338,Z2338⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z6987 u94 94) u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7352 u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z747 79),(R Z4924 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5661,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6531 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R Z7648 u98 98),(R u65 Z225 65)⟩,⟨(R Z995 u24 24),(R Z5085 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1896,Z5982,Z1896,Z1896⟩,⟨(R u113 Z2940 113),(R Z6663 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4154,(R (R Z7777 u104 104) u108 108),(R u1 Z421 1)⟩,⟨(R u18 Z1296 18),(R Z5258 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2112 106),Z6112,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3137 63),(R (R Z6843 u98 98) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z599,(R Z4498 u48 48),Z599,Z599⟩,⟨Z1424,(R (R Z5393 u48 48) u86 86),Z1424,Z1424⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6331 u108 108),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3351,(R Z7013 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R Z7431 u116 116),(R u65 Z66 65)⟩,⟨(R u15 Z766 15),(R Z4949 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1788,(R Z5748 u48 48),Z1788,Z1788⟩,⟨Z2700,(R Z6554 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z270,Z3860,(R (R Z7688 u94 94) u98 98),Z270⟩,⟨(R u18 Z1082 18),(R Z5144 u48 48),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1926,(R Z6012 u108 108),Z1926,Z1926⟩,⟨(R (R Z2991 u42 42) u62 62),Z6699,(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨Z471,(R (R Z4240 u48 48) u84 84),(R (R Z7831 u104 104) u116 116),Z471⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5299 u48 48) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u126 (R u118 Z3217 118) 126),(R Z6896 u108 108),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4576 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1456,(R Z5469 u48 48),Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6416,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z7096 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3690,(R Z7567 u94 94),Z139⟩,⟨(R u18 Z877 18),Z5002,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1820,(R Z5807 u48 48),Z1820,Z1820⟩,⟨(R u126 (R u118 Z2793 118) 126),Z6588,(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨(R u15 Z302 15),Z3994,(R Z7708 u94 94),(R u15 Z302 15)⟩,⟨(R u88 Z1216 88),(R Z5188 u48 48),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1996,Z6051,Z1996,Z1996⟩,⟨(R u63 Z3025 63),(R Z6745 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4290 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1382,(R Z5329 u86 86),Z1382,Z1382⟩,⟨Z2251,(R Z6252 u94 94),Z2251,Z2251⟩,⟨(R u127 Z3253 127),(R Z6943 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R Z4735 u86 86),Z690,Z690⟩,⟨Z1506,Z5545,Z1506,Z1506⟩,⟨(R u49 Z2516 49),(R Z6454 u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3491,(R Z7124 u94 94),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R Z7332 u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z728 15),(R Z4864 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1628 u24 24),(R Z5613 u48 48),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),(R Z6500 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3743,(R Z7631 u116 116),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),(R Z5064 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5943 u116 116),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2880 u54 54),(R Z6632 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4108 u48 48),(R (R (R Z7749 u98 98) u104 104) u108 108),(R Z377 u24 24)⟩,⟨Z1267,(R (R Z5231 u48 48) u84 84),Z1267,Z1267⟩,⟨Z2049,(R Z6084 u108 108),Z2049,Z2049⟩,⟨Z3095,(R Z6824 u108 108),Z3095,Z3095⟩⟩,⟨⟨Z579,(R Z4406 u48 48),Z579,Z579⟩,⟨Z1406,(R (R Z5369 u48 48) u86 86),Z1406,Z1406⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨(R u127 Z3297 127),(R Z6993 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7361 u98 98),(R u65 Z34 65)⟩,⟨(R u79 Z751 79),(R (R Z4933 u48 48) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1733 u42 42),(R Z5694 u48 48),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2635 113),(R Z6536 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R Z7655 u108 108),(R u65 Z233 65)⟩,⟨Z1038,Z5104,Z1038,Z1038⟩,⟨Z1901,(R Z5990 u98 98),Z1901,Z1901⟩,⟨(R u113 Z2952 113),Z6672,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4176 u48 48),(R (R Z7788 u108 108) u116 116),(R u65 Z434 65)⟩,⟨Z1301,(R Z5266 u84 84),Z1301,Z1301⟩,⟨Z2128,Z6124,Z2128,Z2128⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6853 u116 116),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z608,Z4518,Z608,Z608⟩,⟨Z1432,(R (R Z5408 u48 48) u86 86),Z1432,Z1432⟩,⟨(R u106 Z2385 106),(R Z6340 u116 116),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3359,(R Z7021 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R (R Z7439 u94 94) u108 108),(R u1 Z91 1)⟩,⟨(R u79 Z788 79),Z4968,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1798,Z5758,Z1798,Z1798⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6559 u98 98) u116 116),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z282,Z3864,(R (R (R Z7692 u94 94) u98 98) u108 108),Z282⟩,⟨Z1129,Z5154,Z1129,Z1129⟩,⟨Z1933,(R Z6020 u116 116),Z1933,Z1933⟩,⟨(R u126 Z2998 126),(R Z6708 u116 116),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4248 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1341,(R (R Z5307 u48 48) u84 84),Z1341,Z1341⟩,⟨Z2204,(R Z6159 u116 116),Z2204,Z2204⟩,⟨(R u63 Z3234 63),(R Z6922 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4608 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1490,Z5509,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6424 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,Z7106,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z159,Z3701,(R Z7575 u116 116),Z159⟩,⟨(R u18 (R Z888 u17 17) 18),Z5012,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1824,Z5814,Z1824,Z1824⟩,⟨(R u63 Z2808 63),Z6598,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4014,(R (R (R Z7715 u94 94) u104 104) u116 116),(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5195 u84 84) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2016,(R Z6058 u94 94),Z2016,Z2016⟩,⟨(R u127 Z3050 127),(R Z6768 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,(R (R Z4298 u48 48) u86 86),Z512,Z512⟩,⟨Z1389,(R Z5335 u86 86),Z1389,Z1389⟩,⟨(R (R Z2264 u42 42) u48 48),Z6260,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u127 Z3257 127),(R Z6972 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,Z4758,Z695,Z695⟩,⟨Z1514,Z5553,Z1514,Z1514⟩,⟨(R u113 Z2526 113),Z6464,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R (R Z7132 u98 98) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z7340 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z735 15),(R Z4879 u48 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u88 Z1649 88),(R Z5628 u48 48),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6511 u94 94),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3763,(R (R Z7638 u94 94) u108 108),(R Z192 u84 84)⟩,⟨(R u18 Z974 18),(R Z5074 u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),Z5960,(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R Z2884 u24 24),(R (R Z6642 u104 104) u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4126 u86 86),(R (R Z7754 u98 98) u108 108),(R u88 Z385 88)⟩,⟨Z1285,(R Z5238 u84 84),Z1285,Z1285⟩,⟨Z2083,(R Z6090 u116 116),Z2083,Z2083⟩,⟨Z3110,(R Z6830 u94 94),Z3110,Z3110⟩⟩,⟨⟨Z586,Z4428,Z586,Z586⟩,⟨Z1410,(R Z5376 u86 86),Z1410,Z1410⟩,⟨Z2357,(R Z6310 u98 98),Z2357,Z2357⟩,⟨Z3317,(R Z6997 u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R (R Z7380 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),(R Z4939 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1737 u42 42),Z5715,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2664,(R (R Z6542 u98 98) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z244,Z3832,(R (R Z7668 u104 104) u108 108),Z244⟩,⟨(R Z1048 u17 17),Z5127,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1913,Z5996,Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R (R Z6679 u108 108) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4194 u84 84),(R Z7802 u104 104),(R u65 Z446 65)⟩,⟨(R u18 Z1306 18),(R Z5274 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 Z2172 106),(R Z6128 u94 94),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3163 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4538 u48 48),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1441 u84 84),Z5418,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2389,Z6402,Z2389,Z2389⟩,⟨Z3380,(R Z7035 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R Z7445 u98 98),(R u65 Z116 65)⟩,⟨(R u79 Z792 79),Z4977,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1809,(R Z5779 u48 48),Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z6568 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z291,Z3880,(R Z7697 u94 94),Z291⟩,⟨(R Z1154 u24 24),(R Z5161 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1942,Z6030,Z1942,Z1942⟩,⟨(R u106 Z3005 106),(R Z6720 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4260 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1366,(R Z5314 u86 86),Z1366,Z1366⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨(R u63 Z3241 63),(R Z6935 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R Z4680 u48 48),Z669,Z669⟩,⟨(R Z1494 u94 94),Z5519,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2503 u108 108),Z6434,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3456,(R Z7115 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z163,Z3719,(R (R Z7583 u94 94) u108 108),Z163⟩,⟨Z925,(R Z5025 u48 48),Z925,Z925⟩,⟨Z1829,(R Z5833 u48 48),Z1829,Z1829⟩,⟨(R u63 Z2826 63),Z6608,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4050,(R (R (R Z7724 u94 94) u108 108) u116 116),(R u79 Z335 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5199 u84 84) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2027 u104 104),(R Z6063 u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6774 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4320,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R Z5341 u86 86),Z1394,Z1394⟩,⟨Z2312,(R Z6268 u104 104),Z2312,Z2312⟩,⟨(R u127 Z3261 127),Z6978,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R Z4775 u84 84),Z708,Z708⟩,⟨(R Z1525 u62 62),Z5561,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u113 Z2530 113),(R Z6474 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3510,(R (R Z7153 u104 104) u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7347 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z743 79),(R Z4899 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5650,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R Z7644 u98 98),(R u1 Z200 1)⟩,⟨(R u18 Z984 18),(R Z5078 u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1891,Z5970,Z1891,Z1891⟩,⟨Z2912,(R Z6656 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),Z4142,(R (R Z7767 u98 98) u116 116),(R Z401 u104 104)⟩,⟨(R u18 Z1290 18),(R Z5245 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2105 u42 42),Z6099,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6836 u94 94) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z590,Z4462,Z590,Z590⟩,⟨Z1414,(R Z5382 u86 86),Z1414,Z1414⟩,⟨(R (R Z2372 u48 48) u62 62),Z6316,(R (R Z2372 u48 48) u62 62),(R (R Z2372 u48 48) u62 62)⟩,⟨Z3322,(R Z7006 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7423 u94 94),(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R Z4943 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1774,(R Z5728 u48 48),Z1774,Z1774⟩,⟨Z2670,(R Z6548 u98 98),Z2670,Z2670⟩⟩,⟨⟨Z261,Z3848,(R Z7678 u108 108),Z261⟩,⟨(R Z1072 u86 86),Z5135,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1922,(R Z6004 u104 104),Z1922,Z1922⟩,⟨(R Z2987 u62 62),(R Z6688 u108 108),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4216 u84 84),(R (R Z7823 u104 104) u108 108),(R u65 Z452 65)⟩,⟨Z1318,(R Z5282 u84 84),Z1318,Z1318⟩,⟨(R (R u106 Z2185 106) u108 108),Z6136,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u126 (R u118 Z3208 118) 126),(R Z6882 u116 116),(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4560,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1445 u84 84),(R Z5427 u48 48),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z6410 u98 98),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3397,(R Z7061 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7458 u116 116),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4987 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1815,Z5791,Z1815,Z1815⟩,⟨(R u118 Z2782 118),Z6580,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z297 u86 86),Z3978,(R (R Z7702 u94 94) u116 116),(R Z297 u86 86)⟩,⟨(R u88 Z1161 88),Z5170,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1970 118),Z6040,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u126 (R u106 Z3010 106) 126),(R Z6726 u108 108),(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4274 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1375,(R (R Z5323 u48 48) u86 86),Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z6244,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),(R Z6939 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z681,(R Z4712 u48 48),Z681,Z681⟩,⟨Z1501,Z5532,Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z6446,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R Z7120 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z167,Z3726,(R (R Z7590 u98 98) u104 104),Z167⟩,⟨(R Z940 u17 17),(R Z5043 u48 48),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1833,(R Z5858 u48 48),Z1833,Z1833⟩,⟨(R u127 Z2841 127),Z6616,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4066,(R Z7733 u98 98),(R u79 Z344 79)⟩,⟨Z1247,(R (R Z5206 u84 84) u86 86),Z1247,Z1247⟩,⟨Z2033,Z6071,Z2033,Z2033⟩,⟨Z3071,(R Z6783 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z545 79),(R Z4354 u48 48),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1398,(R Z5352 u86 86),Z1398,Z1398⟩,⟨Z2326,(R Z6275 u108 108),Z2326,Z2326⟩,⟨(R u63 Z3271 63),(R Z6983 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4795 u48 48) u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5581 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6484 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3521,(R Z7163 u108 108),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R Z7296 u94 94),(R u1 Z5 1)⟩,⟨(R Z723 u94 94),(R Z4845 u48 48),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5604 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),(R (R Z6496 u94 94) u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z180,Z3733,(R Z7617 u104 104),Z180⟩,⟨(R Z964 u84 84),(R Z5059 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1838,Z5890,Z1838,Z1838⟩,⟨(R u127 Z2852 127),Z6627,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z366,Z4080,(R (R Z7743 u98 98) u108 108),Z366⟩,⟨Z1262,(R Z5224 u84 84),Z1262,Z1262⟩,⟨Z2042,Z6080,Z2042,Z2042⟩,⟨Z3088,(R Z6818 u94 94),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z557 79),Z4384,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,(R Z5361 u86 86),Z1403,Z1403⟩,⟨Z2339,(R Z6284 u116 116),Z2339,Z2339⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z6988 u94 94),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R Z7354 u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z748 79),(R Z4926 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5668 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6532 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R (R Z7649 u98 98) u116 116),(R u65 Z226 65)⟩,⟨Z1023,(R Z5086 u86 86),Z1023,Z1023⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u113 Z2943 113),(R Z6664 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4156,(R Z7778 u104 104),(R u1 Z423 1)⟩,⟨(R u18 Z1297 18),(R Z5259 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2113 106),Z6118,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3139 63),(R (R Z6845 u98 98) u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z602,(R Z4500 u48 48),Z602,Z602⟩,⟨Z1426,(R Z5394 u86 86),Z1426,Z1426⟩,⟨(R u106 Z2381 106),(R Z6332 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3352,(R (R Z7017 u104 104) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3637,(R (R Z7434 u94 94) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u79 Z785 79),(R Z4950 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1789,Z5753,Z1789,Z1789⟩,⟨(R u49 Z2719 49),(R Z6555 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z272,Z3861,(R (R Z7689 u94 94) u98 98),Z272⟩,⟨Z1084,Z5146,Z1084,Z1084⟩,⟨Z1928,Z6016,Z1928,Z1928⟩,⟨(R u126 Z2992 126),Z6700,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4244 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1338 u82 82),(R Z5301 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2191,(R Z6152 u108 108),Z2191,Z2191⟩,⟨(R u126 (R u118 Z3220 118) 126),Z6917,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4580,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,Z5470,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6420,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R Z7100 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z7568 u98 98),Z141⟩,⟨(R u18 (R Z885 u17 17) 18),Z5003,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1821,Z5809,Z1821,Z1821⟩,⟨(R u126 (R u118 Z2796 118) 126),(R Z6590 u116 116),(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨(R u15 Z305 15),Z3998,(R (R Z7709 u94 94) u116 116),(R u15 Z305 15)⟩,⟨(R u88 Z1217 88),Z5190,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2001,Z6052,Z2001,Z2001⟩,⟨(R u63 Z3037 63),Z6764,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4292 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1383,(R Z5330 u86 86),Z1383,Z1383⟩,⟨Z2252,(R Z6254 u98 98),Z2252,Z2252⟩,⟨(R u127 Z3254 127),Z6959,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,Z4742,Z691,Z691⟩,⟨Z1508,(R Z5547 u48 48),Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R Z6455 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3493,(R (R Z7125 u94 94) u116 116),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3553,(R Z7333 u98 98),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z730 15),Z4866,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,Z5614,Z1629,Z1629⟩,⟨(R u49 Z2544 49),(R Z6503 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z189,Z3745,(R (R Z7633 u94 94) u98 98),Z189⟩,⟨Z969,(R (R Z5069 u48 48) u84 84),Z969,Z969⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5954,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6634 u104 104) u108 108),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R Z378 u24 24),Z4114,(R (R Z7750 u98 98) u104 104),(R Z378 u24 24)⟩,⟨Z1277,(R Z5232 u84 84),Z1277,Z1277⟩,⟨(R Z2051 u48 48),Z6086,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z3096,(R Z6826 u116 116),Z3096,Z3096⟩⟩,⟨⟨Z580,(R Z4408 u48 48),Z580,Z580⟩,⟨Z1407,(R Z5371 u86 86),Z1407,Z1407⟩,⟨Z2345,Z6298,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R (R Z6994 u98 98) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R Z7370 u104 104),Z35⟩,⟨(R u79 Z752 79),(R Z4935 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1734 u42 42),(R Z5702 u48 48),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2636 113),(R Z6538 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R Z7657 u116 116),(R u65 Z237 65)⟩,⟨(R Z1044 u17 17),Z5105,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1906,(R Z5991 u98 98),Z1906,Z1906⟩,⟨(R u113 Z2953 113),(R Z6675 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4178,(R (R Z7798 u104 104) u108 108),(R u65 Z437 65)⟩,⟨(R u18 Z1302 18),(R Z5268 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2135,(R Z6125 u94 94),Z2135,Z2135⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6860 u116 116),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z612,Z4520,Z612,Z612⟩,⟨Z1433,(R (R Z5412 u48 48) u86 86),Z1433,Z1433⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6346,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3372,(R Z7027 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7440 u94 94),(R u1 Z92 1)⟩,⟨(R u79 Z789 79),Z4969,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1799,Z5759,Z1799,Z1799⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6560 u98 98) u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z284,Z3866,(R (R Z7693 u94 94) u98 98),Z284⟩,⟨(R Z1150 u24 24),Z5155,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1935,Z6026,Z1935,Z1935⟩,⟨(R u126 Z3002 126),Z6715,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4254 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1343,(R (R Z5308 u48 48) u84 84),Z1343,Z1343⟩,⟨Z2212,(R Z6160 u116 116),Z2212,Z2212⟩,⟨(R u63 Z3235 63),Z6924,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4634 u48 48),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1491,Z5510,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6428,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3439,(R Z7107 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z160,Z3703,Z7577,Z160⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z5017 u48 48),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1825,(R Z5824 u48 48),Z1825,Z1825⟩,⟨(R u63 Z2811 63),Z6599,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4034 u48 48),(R (R Z7717 u94 94) u104 104),(R u79 Z328 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5196 u84 84) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2019,(R Z6059 u94 94),Z2019,Z2019⟩,⟨(R u127 Z3051 127),(R Z6769 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4300 u48 48) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,(R (R Z5336 u48 48) u86 86),Z1390,Z1390⟩,⟨(R (R Z2268 u42 42) u48 48),Z6262,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u127 Z3258 127),Z6974,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,Z4766,Z702,Z702⟩,⟨Z1517,Z5554,Z1517,Z1517⟩,⟨(R u113 Z2527 113),(R Z6466 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,(R (R Z7134 u98 98) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,Z7342,(R u65 Z22 65)⟩,⟨(R u15 Z739 15),(R Z4890 u48 48),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u88 Z1650 88),(R Z5639 u48 48),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6512 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3765,(R (R Z7640 u94 94) u116 116),(R Z193 u84 84)⟩,⟨Z978,(R Z5075 u86 86),Z978,Z978⟩,⟨Z1873,Z5966,Z1873,Z1873⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z6644 u104 104) u116 116),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z391 88),Z4134,(R (R Z7759 u98 98) u108 108),(R u88 Z391 88)⟩,⟨Z1286,(R Z5239 u84 84),Z1286,Z1286⟩,⟨Z2095,(R Z6091 u116 116),Z2095,Z2095⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6832 u94 94) u104 104),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z587,Z4432,Z587,Z587⟩,⟨Z1411,(R (R Z5378 u48 48) u86 86),Z1411,Z1411⟩,⟨(R (R (R Z2369 u42 42) u48 48) u62 62),(R Z6311 u98 98),(R (R (R Z2369 u42 42) u48 48) u62 62),(R (R (R Z2369 u42 42) u48 48) u62 62)⟩,⟨Z3318,(R (R Z6998 u98 98) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3616,(R (R Z7389 u108 108) u116 116),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z757 79),(R Z4940 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z5721 u48 48),Z1765,Z1765⟩,⟨Z2665,(R (R Z6544 u98 98) u104 104),Z2665,Z2665⟩⟩,⟨⟨Z247,Z3842,(R Z7669 u104 104),Z247⟩,⟨Z1063,Z5128,Z1063,Z1063⟩,⟨Z1918,Z5998,Z1918,Z1918⟩,⟨Z2961,(R (R Z6680 u108 108) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R Z4206 u84 84),(R Z7808 u108 108),(R u65 Z447 65)⟩,⟨(R u18 Z1308 18),(R Z5275 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2181 106),(R Z6130 u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3164 127),(R Z6869 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4540 u48 48),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1442 u84 84),Z5420,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u126 Z2390 126),Z6404,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3392,Z7055,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R (R Z7446 u98 98) u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z793 79),Z4980,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1812,(R Z5783 u48 48),Z1812,Z1812⟩,⟨(R u113 Z2744 113),Z6572,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3881,(R (R Z7698 u94 94) u104 104),(R Z294 u86 86)⟩,⟨(R u88 Z1156 88),Z5162,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u118 Z1958 118),Z6032,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u106 Z3007 106),Z6722,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4262 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1369,(R Z5315 u86 86),Z1369,Z1369⟩,⟨Z2235,Z6234,Z2235,Z2235⟩,⟨(R u63 Z3244 63),(R Z6936 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R Z4694 u48 48),Z671,Z671⟩,⟨(R Z1495 u94 94),Z5521,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2504 u104 104),Z6436,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3460,Z7117,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3722,(R Z7584 u94 94),Z164⟩,⟨Z934,Z5026,Z934,Z934⟩,⟨Z1830,(R Z5853 u48 48),Z1830,Z1830⟩,⟨(R u127 Z2834 127),(R Z6611 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4056 u84 84),(R (R Z7726 u94 94) u108 108),(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5200 u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),(R Z6064 u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3062 127),Z6775,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4322,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1395,(R (R Z5348 u48 48) u86 86),Z1395,Z1395⟩,⟨Z2317,Z6270,Z2317,Z2317⟩,⟨(R u127 Z3263 127),(R Z6979 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z710,(R (R Z4780 u48 48) u84 84),Z710,Z710⟩,⟨Z1553,(R Z5562 u48 48),Z1553,Z1553⟩,⟨(R u113 Z2531 113),(R Z6476 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3512,(R Z7154 u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R (R Z7348 u94 94) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z744 79),(R Z4917 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5653,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R (R Z7645 u98 98) u104 104),(R u1 Z201 1)⟩,⟨(R u18 Z985 18),(R Z5079 u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1892,Z5972,Z1892,Z1892⟩,⟨(R u49 Z2920 49),Z6659,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4144,Z7770,Z406⟩,⟨(R u18 Z1293 18),(R Z5248 u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2107 u42 42),Z6100,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6838 u94 94),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z591,Z4464,Z591,Z591⟩,⟨Z1420,(R Z5384 u86 86),Z1420,Z1420⟩,⟨(R (R Z2373 u42 42) u62 62),Z6320,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩,⟨Z3324,(R Z7009 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3620,(R Z7424 u98 98),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z761 15),(R Z4944 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1783,(R Z5739 u48 48),Z1783,Z1783⟩,⟨Z2671,(R (R Z6550 u98 98) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z262,Z3849,(R (R Z7679 u108 108) u116 116),Z262⟩,⟨(R Z1074 u86 86),Z5136,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,Z6006,Z1923,Z1923⟩,⟨(R (R Z2988 u42 42) u62 62),(R Z6691 u116 116),(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨Z455,(R Z4236 u84 84),(R (R (R Z7824 u104 104) u108 108) u116 116),Z455⟩,⟨Z1324,(R Z5283 u84 84),Z1324,Z1324⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6140,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u126 (R u118 Z3211 118) 126),Z6889,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4566,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1446 u84 84),(R Z5439 u48 48),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u126 Z2394 126),(R Z6411 u98 98),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3399,Z7070,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R (R Z7469 u104 104) u108 108),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4988,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R Z5792 u48 48),Z1817,Z1817⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z6583 u108 108),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R Z298 u86 86),Z3980,(R (R Z7705 u94 94) u104 104),(R Z298 u86 86)⟩,⟨(R u88 Z1162 88),(R Z5183 u48 48),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z6042,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z3018,(R Z6728 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z500 106),(R Z4275 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1376,(R Z5324 u86 86),Z1376,Z1376⟩,⟨(R Z2240 u108 108),Z6246,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),Z6940,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z684,(R Z4714 u48 48),Z684,Z684⟩,⟨Z1502,Z5533,Z1502,Z1502⟩,⟨(R u49 Z2511 49),Z6448,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,(R (R Z7121 u94 94) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z172,Z3727,(R (R Z7592 u98 98) u108 108),Z172⟩,⟨(R Z941 u17 17),(R Z5047 u48 48),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1834,(R Z5863 u48 48),Z1834,Z1834⟩,⟨(R u127 Z2846 127),(R Z6618 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4068,(R (R Z7734 u98 98) u104 104),(R u79 Z346 79)⟩,⟨Z1248,(R Z5212 u84 84),Z1248,Z1248⟩,⟨Z2034,Z6072,Z2034,Z2034⟩,⟨Z3082,(R Z6786 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z550 79),(R Z4356 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1399,(R Z5353 u86 86),Z1399,Z1399⟩,⟨Z2327,(R Z6276 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3273 63),(R Z6984 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R Z4797 u86 86),Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5582 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6490,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R (R Z7164 u108 108) u116 116),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7304 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z726 15),(R Z4855 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R Z6498 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z182,Z3735,(R (R Z7624 u108 108) u116 116),Z182⟩,⟨(R Z965 u84 84),(R Z5061 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1843,(R Z5910 u94 94),Z1843,Z1843⟩,⟨Z2855,Z6628,Z2855,Z2855⟩⟩,⟨⟨(R Z374 u24 24),Z4084,(R Z7744 u98 98),(R Z374 u24 24)⟩,⟨Z1264,(R Z5225 u84 84),Z1264,Z1264⟩,⟨Z2043,(R Z6082 u108 108),Z2043,Z2043⟩,⟨Z3091,(R Z6819 u98 98),Z3091,Z3091⟩⟩,⟨⟨Z562,Z4398,Z562,Z562⟩,⟨Z1404,(R Z5363 u86 86),Z1404,Z1404⟩,⟨Z2342,Z6290,Z2342,Z2342⟩,⟨(R u127 Z3295 127),(R (R Z6989 u94 94) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R (R Z7355 u98 98) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z749 79),(R Z4927 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5677,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6534 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7651 u98 98),(R u65 Z227 65)⟩,⟨Z1025,Z5102,Z1025,Z1025⟩,⟨Z1899,(R Z5986 u94 94),Z1899,Z1899⟩,⟨(R u113 Z2946 113),Z6670,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4160,(R (R Z7779 u104 104) u116 116),(R u1 Z424 1)⟩,⟨Z1298,(R (R Z5264 u48 48) u84 84),Z1298,Z1298⟩,⟨(R u106 Z2115 106),Z6120,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3140 63),(R Z6849 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z603,Z4506,Z603,Z603⟩,⟨Z1427,(R (R Z5404 u48 48) u86 86),Z1427,Z1427⟩,⟨(R u126 Z2382 126),Z6336,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3355,(R Z7018 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7436 u94 94),Z88⟩,⟨(R u79 Z786 79),Z4963,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1796,Z5756,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6556 u98 98),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z275,Z3862,(R (R (R Z7690 u94 94) u98 98) u104 104),Z275⟩,⟨(R u18 Z1093 18),Z5148,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1929,(R Z6018 u116 116),Z1929,Z1929⟩,⟨(R u106 Z2994 106),(R Z6706 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4246 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5303 u48 48) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2193,Z6156,Z2193,Z2193⟩,⟨(R u126 (R Z3226 u94 94) 126),Z6920,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4584,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,(R Z5504 u48 48),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6422 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z7102 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z148,Z3696,(R Z7571 u104 104),Z148⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z5008 u48 48),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1822,(R Z5811 u48 48),Z1822,Z1822⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6591 u116 116),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R (R (R Z7713 u94 94) u104 104) u108 108),(R u15 Z308 15)⟩,⟨(R u88 Z1218 88),(R (R Z5193 u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2002,Z6054,Z2002,Z2002⟩,⟨(R u127 Z3045 127),Z6766,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4294 u86 86),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1387,(R Z5331 u86 86),Z1387,Z1387⟩,⟨Z2262,(R Z6255 u98 98),Z2262,Z2262⟩,⟨(R u127 Z3255 127),(R Z6960 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R Z4751 u84 84),Z692,Z692⟩,⟨Z1511,Z5548,Z1511,Z1511⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6456 u98 98),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3495,(R Z7127 u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R Z7336 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z731 15),(R Z4872 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),Z5615,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6504 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3746,(R Z7635 u94 94),(R Z190 u84 84)⟩,⟨(R u18 Z972 18),(R Z5070 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5956,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z6636 u104 104) u108 108),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R Z379 u24 24),Z4116,(R (R (R Z7751 u98 98) u104 104) u116 116),(R Z379 u24 24)⟩,⟨Z1282,(R Z5236 u84 84),Z1282,Z1282⟩,⟨(R Z2052 u48 48),Z6087,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3097,Z6828,Z3097,Z3097⟩⟩,⟨⟨Z581,Z4422,Z581,Z581⟩,⟨Z1408,(R Z5373 u86 86),Z1408,Z1408⟩,⟨Z2347,Z6302,Z2347,Z2347⟩,⟨(R u127 Z3299 127),(R Z6995 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3613,(R (R Z7378 u104 104) u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z753 79),(R Z4937 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1735,(R Z5703 u48 48),Z1735,Z1735⟩,⟨(R Z2645 u116 116),(R Z6539 u98 98),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R Z7660 u104 104),(R u65 Z238 65)⟩,⟨(R Z1045 u17 17),Z5106,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1911,(R Z5992 u98 98),Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R Z6676 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4182,(R Z7799 u104 104),(R u65 Z440 65)⟩,⟨(R u18 Z1303 18),(R Z5269 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u106 Z2168 106),(R Z6126 u94 94),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6864 u104 104) u108 108),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4524,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1436,(R (R Z5413 u48 48) u86 86),Z1436,Z1436⟩,⟨(R u106 Z2387 106),Z6347,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3375,(R (R Z7028 u108 108) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R (R Z7441 u94 94) u116 116),(R u1 Z104 1)⟩,⟨(R u79 Z790 79),Z4970,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1800,(R Z5764 u48 48),Z1800,Z1800⟩,⟨(R u113 Z2738 113),(R Z6566 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z286,Z3868,(R (R (R Z7694 u94 94) u98 98) u116 116),Z286⟩,⟨(R Z1151 u24 24),Z5157,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1937,Z6027,Z1937,Z1937⟩,⟨(R u126 (R u106 Z3003 106) 126),Z6716,(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨Z486,(R Z4258 u86 86),Z486,Z486⟩,⟨Z1363,(R Z5310 u84 84),Z1363,Z1363⟩,⟨Z2214,Z6166,Z2214,Z2214⟩,⟨(R u63 Z3237 63),(R Z6925 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4636 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,Z5511,Z1492,Z1492⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6430 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3454,Z7109,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z161,Z3704,(R Z7580 u94 94),Z161⟩,⟨Z917,Z5018,Z917,Z917⟩,⟨Z1826,(R Z5828 u48 48),Z1826,Z1826⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4036 u48 48),(R (R Z7720 u94 94) u116 116),(R u79 Z331 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5197 u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2024 u104 104),(R Z6060 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3056 127),Z6771,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4306 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,(R Z5337 u86 86),Z1392,Z1392⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R Z6975 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z704,(R (R Z4768 u84 84) u86 86),Z704,Z704⟩,⟨Z1521,(R Z5555 u48 48),Z1521,Z1521⟩,⟨(R u113 Z2528 113),Z6470,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3505,Z7137,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R Z7343 u94 94) u98 98),(R u65 Z23 65)⟩,⟨(R u15 Z741 15),(R Z4894 u48 48),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1655 u94 94),(R Z5647 u48 48),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6516 u94 94) u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z194,Z3767,(R Z7642 u94 94),Z194⟩,⟨Z979,(R Z5076 u86 86),Z979,Z979⟩,⟨Z1885,Z5967,Z1885,Z1885⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6650 u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u88 Z393 88),Z4138,(R (R (R Z7760 u98 98) u108 108) u116 116),(R u88 Z393 88)⟩,⟨Z1287,(R (R Z5243 u48 48) u84 84),Z1287,Z1287⟩,⟨Z2096,(R Z6092 u116 116),Z2096,Z2096⟩,⟨(R Z3119 u116 116),(R (R Z6834 u94 94) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z588,(R Z4454 u48 48),Z588,Z588⟩,⟨Z1412,(R Z5379 u86 86),Z1412,Z1412⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z6312 u98 98),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3319,(R Z7000 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7392 u116 116),(R u1 Z42 1)⟩,⟨Z758,(R Z4941 u86 86),Z758,Z758⟩,⟨Z1770,Z5722,Z1770,Z1770⟩,⟨Z2666,(R Z6546 u98 98),Z2666,Z2666⟩⟩,⟨⟨Z250,Z3843,(R (R Z7670 u104 104) u116 116),Z250⟩,⟨(R Z1070 u86 86),Z5129,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1919,Z5999,Z1919,Z1919⟩,⟨Z2965,(R Z6686 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4208 u84 84),(R (R Z7818 u104 104) u108 108),(R u65 Z449 65)⟩,⟨Z1311,(R Z5277 u84 84),Z1311,Z1311⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6131 u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z6875 u108 108) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4544,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1443,Z5421,Z1443,Z1443⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6406 u94 94),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,⟨Z3394,(R Z7057 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R (R Z7448 u98 98) u108 108),(R u65 Z118 65)⟩,⟨(R u79 Z794 79),Z4981,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1813,(R Z5784 u48 48),Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R Z6574 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z295,Z3883,(R Z7699 u94 94),Z295⟩,⟨(R u88 Z1158 88),Z5163,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1959,Z6038,Z1959,Z1959⟩,⟨(R u126 (R u106 Z3008 106) 126),Z6723,(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨Z496,(R Z4266 u86 86),Z496,Z496⟩,⟨Z1370,(R Z5316 u86 86),Z1370,Z1370⟩,⟨(R Z2236 u108 108),Z6236,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),Z6937,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z678,(R Z4696 u48 48),Z678,Z678⟩,⟨(R Z1496 u94 94),Z5522,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6438 u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3462,(R (R Z7118 u94 94) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z165,Z3724,(R (R Z7585 u94 94) u116 116),Z165⟩,⟨Z935,Z5027,Z935,Z935⟩,⟨Z1831,Z5855,Z1831,Z1831⟩,⟨(R u127 Z2837 127),(R Z6612 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4058 u86 86),(R (R Z7727 u94 94) u116 116),(R u79 Z341 79)⟩,⟨Z1235,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1235,Z1235⟩,⟨Z2029,Z6068,Z2029,Z2029⟩,⟨(R u127 Z3063 127),(R Z6776 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4324,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1396,(R Z5349 u86 86),Z1396,Z1396⟩,⟨Z2318,Z6272,Z2318,Z2318⟩,⟨Z3264,Z6981,Z3264,Z3264⟩⟩,⟨⟨Z712,(R Z4785 u86 86),Z712,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5573 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6480,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3514,(R (R Z7155 u104 104) u116 116),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7349 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z745 79),(R (R Z4921 u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5654,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R Z7646 u98 98),(R u1 Z213 1)⟩,⟨(R u18 Z986 18),(R Z5083 u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1893,Z5978,Z1893,Z1893⟩,⟨(R u49 Z2921 49),Z6660,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4146,(R Z7771 u108 108),(R u1 Z414 1)⟩,⟨Z1294,(R Z5249 u84 84),Z1294,Z1294⟩,⟨(R Z2108 u42 42),Z6106,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6839 u98 98),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z593,Z4470,Z593,Z593⟩,⟨Z1421,(R (R Z5386 u48 48) u86 86),Z1421,Z1421⟩,⟨(R u126 Z2377 126),(R Z6322 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,(R Z7011 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7427 u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z763 15),(R Z4946 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1786,(R Z5743 u48 48),Z1786,Z1786⟩,⟨Z2672,(R (R Z6551 u98 98) u108 108),Z2672,Z2672⟩⟩,⟨⟨Z263,Z3854,(R Z7681 u108 108),Z263⟩,⟨Z1075,Z5138,Z1075,Z1075⟩,⟨Z1924,Z6007,Z1924,Z1924⟩,⟨(R Z2989 u42 42),(R Z6692 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z459,(R (R Z4238 u48 48) u84 84),(R (R Z7826 u104 104) u108 108),Z459⟩,⟨Z1330,(R (R Z5288 u48 48) u84 84),Z1330,Z1330⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6142 u104 104),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u126 (R u118 Z3214 118) 126),(R Z6890 u94 94),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4568,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,(R Z5460 u48 48),Z1447,Z1447⟩,⟨Z2401,(R Z6412 u98 98),Z2401,Z2401⟩,⟨Z3412,(R Z7071 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R Z7470 u104 104),(R u65 Z129 65)⟩,⟨(R u18 Z875 18),Z4989,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1818,Z5802,Z1818,Z1818⟩,⟨(R u126 (R u118 Z2790 118) 126),(R Z6584 u108 108),(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨(R Z299 u86 86),(R Z3982 u84 84),(R Z7706 u94 94),(R Z299 u86 86)⟩,⟨Z1171,Z5185,Z1171,Z1171⟩,⟨Z1977,Z6043,Z1977,Z1977⟩,⟨(R u63 Z3023 63),(R Z6737 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4276 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1377,(R Z5327 u86 86),Z1377,Z1377⟩,⟨Z2241,Z6248,Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R Z6941 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R Z4715 u48 48),Z688,Z688⟩,⟨Z1503,(R Z5538 u48 48),Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R Z6450 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,(R Z7122 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z174,Z3729,Z7611,Z174⟩,⟨Z960,(R Z5051 u48 48),Z960,Z960⟩,⟨Z1835,(R Z5864 u48 48),Z1835,Z1835⟩,⟨(R u127 Z2847 127),(R Z6619 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z4070,(R (R Z7736 u98 98) u108 108),Z349⟩,⟨(R Z1259 u17 17),(R (R Z5218 u48 48) u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2036,(R Z6074 u104 104),Z2036,Z2036⟩,⟨Z3085,(R Z6790 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),Z4370,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1400,(R Z5354 u86 86),Z1400,Z1400⟩,⟨Z2328,Z6278,Z2328,Z2328⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z6985 u94 94) u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4817,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5594 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),Z6492,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3528,(R Z7166 u108 108),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35106 ok35106)
