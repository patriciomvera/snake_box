import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 891820484533469252) (lf 57349)) (node (lf 6510092321) (lf 927851479636181016) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 666607518017028104) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582645) (lf 747672307484622856) (lf 16980582645) (lf 16980582645))) (node (node (lf 9740205138888510980100) (lf 927831143905607708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1974417) (lf 7896134290838605381660) (lf 1974417) (lf 1974417)) (node (lf 6510272537) (lf 1098955282677751820) (lf 6510272537) (lf 6510272537)) (node (lf 68727329235005) (lf 6789149493632830849036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187981) (lf 1080983768276009050) (lf 1187981) (lf 1187981)) (node (lf 103916399648939) (lf 9150666024534118629430) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 765703202493775910) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 9002776801278559600660) (lf 3260681) (lf 3260681))) (node (node (lf 12550643867) (lf 1080943082922934288) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 1044942878508122180) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 1044950569250865188) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1117005965339246616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101141137) (lf 1004411577682149384) (lf 15101141137) (lf 15101141137)) (node (lf 16712130743) (lf 765686709618032648) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476787339) (lf 1135002774548742190) (lf 11476787339) (lf 11476787339)) (node (lf 16443187379) (lf 9150404811357684154414) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357961242) (lf 882810540257738772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 9002776796880513089548) (lf 974959) (lf 974959))) (node (node (lf 14161436819) (lf 79169937670160) (lf 14161436819) (lf 14161436819)) (node (lf 4094124061) (lf 1135009369000869946) (lf 4094124061) (lf 4094124061)) (node (lf 7852564517) (lf 891817740988891178) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 9002920916466635718676) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 9298239956233342550032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4899528713) (lf 1117005965339246668) (lf 4899528713) (lf 4899528713)) (node (lf 7584210991) (lf 1044943972181205062) (lf 7584210991) (lf 7584210991)) (node (lf 3408207) (lf 891803991859052582) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483200005) (lf 1008895936393117712) (lf 2483200005) (lf 2483200005)) (node (lf 3959808043) (lf 783712102170083356) (lf 3959808043) (lf 3959808043)) (node (lf 16309215443) (lf 666609717040283660) (lf 16309215443) (lf 16309215443)) (node (lf 136905775554793) (lf 7453367386077380771848) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86321394720901) (lf 13086851136) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772698647) (lf 1008901980485681198) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718491165) (lf 1044957719029415956) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 8560136003903971360780) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 783705504295010320) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 131948912148544) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1098983324385181746) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 891806189405683748) (lf 3359023) (lf 3359023))) (node (node (lf 846764701413179532) (lf 95662612267032) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1044945627757707400) (lf 1135043453861691468) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974511) (lf 1044950575089516626) (lf 1974511) (lf 1974511)) (node (lf 3359067) (lf 1044928579018391594) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 13086851096) (lf 9597689991) (lf 9597689991)) (node (lf 4093943821) (lf 1134992876326354972) (lf 4093943821) (lf 4093943821)) (node (lf 5839151175) (lf 891817738975625228) (lf 5839151175) (lf 5839151175)) (node (lf 8255332443) (lf 7231790286609372577804) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222795) (lf 117658683621452) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 981884780365217846) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 122608834625572) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 765693303332306964) (lf 17249018097) (lf 17249018097))) (node (node (lf 31337759285257) (lf 927820693310537744) (lf 31337759285257) (lf 31337759285257)) (node (lf 1728707) (lf 1135030259721961536) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 909830485197799484) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 882808885621522468) (lf 3359035) (lf 3359035))) (node (node (lf 1826971) (lf 1135007169977434136) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 9150666042126304673878) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16309182643) (lf 6789032397843495747592) (lf 16309182643) (lf 16309182643)) (node (lf 3195235) (lf 8560172056890246201400) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548869) (lf 3309941) (lf 1044942872669552708) (lf 548869)) (node (lf 123156108116112) (lf 1080973869248479256) (lf 123156108116112) (lf 123156108116112)) (node (lf 16040714443) (lf 1004393985495842824) (lf 16040714443) (lf 16040714443)) (node (lf 16980549861) (lf 846751500763168776) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731907719) (lf 1008913529384468508) (lf 9731907719) (lf 9731907719)) (node (lf 63225878470707) (lf 9150548916650155622428) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967241) (lf 122605478903828) (lf 8120967241) (lf 8120967241)) (node (lf 141304224719037) (lf 7453232280287582666764) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3422724115) (lf 1117015865977405536) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 927843783054721082) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 1004410480183771174) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 8560117993903508357140) (lf 3408145) (lf 3408145))) (node (node (lf 12550627467) (lf 8265069165716397735952) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 8855419050058031251528) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 1098986069003329604) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 6789167522324991524902) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 89619861889040) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 1117010363385823256) (lf 15503646887) (lf 15503646887)) (node (lf 123159128375440) (lf 945860934235734024) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577781943) (lf 6936804508817045258248) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624500363) (lf 927841589735833654) (lf 13624500363) (lf 13624500363)) (node (lf 12685090965) (lf 927837185984954414) (lf 12685090965) (lf 12685090965)) (node (lf 1126021967331868826) (lf 891794096455729172) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105591) (lf 6936804511016068513804) (lf 2105591) (lf 2105591))) (node (node (lf 10182728842672787832836) (lf 1008885487810838544) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389140541) (lf 109956263641152) (lf 8389140541) (lf 8389140541)) (node (lf 16443547845) (lf 1098983323848310826) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 828753594659684388) (lf 3522847) (lf 3522847))) (node (node (lf 86322065875085) (lf 85766202163224) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 1080981565829988428) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194343) (lf 945866985240674378) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 7231952432688632627242) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10000343173) (lf 1134986279256350736) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715851) (lf 837755296893321244) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 860278797688422412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 7748524298456525225992) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85771571798154) (lf 123156241842240) (lf 85771571798154) (lf 85771571798154)) (node (lf 93696104730989123407757334) (lf 9150512897748741242926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441746460) (lf 122606686879780) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8658067569) (lf 882782498953134092) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691175955) (lf 9150368766067990708240) (lf 3691175955) (lf 3691175955)) (node (lf 11806208975238779568160) (lf 981897974504865856) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 891817741928415288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 1044928579017981988) (lf 3506479) (lf 3506479))) (node (node (lf 221199) (lf 1008901980485435416) (lf 221199) (lf 221199)) (node (lf 58829979639883) (lf 9150548944137946316878) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679251) (lf 127556167467100) (lf 7852679251) (lf 7852679251)) (node (lf 3178845) (lf 8560172053591711318066) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11208351879) (lf 123156241842200) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876378849292) (lf 8043681221830785957916) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 103367511432038389123694614) (lf 909804096918732812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599019) (lf 765688905285795852) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187857) (lf 136350381572172) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 1135007169977516086) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 115461539381284) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 891794094777729044) (lf 3162371) (lf 3162371))) (node (node (lf 2214797321) (lf 1134986279256588304) (lf 2214797321) (lf 2214797321)) (node (lf 97926681079912863791333380) (lf 927851479636213832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241481) (lf 1044940129527726140) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 103360267517988) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 1116994970222805016) (lf 1564815) (lf 1564815)) (node (lf 42336231399437) (lf 9298167939321234718810) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 7453115184498247565320) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342691) (lf 7305793462074738245692) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 1099005860212703324) (lf 77978150488493595035746308)) (node (lf 417827) (lf 117653516156952) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 801715506838388744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 74772964999176) (lf 2023543) (lf 2023543))) (node (node (lf 900799099506311300) (lf 1134996726765027356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920815357025861650) (lf 9150566931048665137180) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1549304248956272712) (lf 1004396185324437524) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140754468946108) (lf 6567806579146423091212) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10134659219) (lf 1135039058432458864) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 900822185156345914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 860261) (lf 122606687322150) (lf 860261) (lf 860261)) (node (lf 3195157) (lf 7453331363877431509012) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 8265105194513416765456) (lf 1286173) (lf 1286173)) (node (lf 8486430125394151096454) (lf 9298167929425630068808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876621) (lf 1004413780866187334) (lf 876621) (lf 876621)) (node (lf 3162443) (lf 7231952430489609371686) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 783715955024183312) (lf 1089541) (lf 1089541)) (node (lf 1908903) (lf 1135026961187029016) (lf 1908903) (lf 1908903)) (node (lf 131956429357200) (lf 122604674056200) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121147497) (lf 828737104401334280) (lf 8121147497) (lf 8121147497))) (node (node (lf 42333143932939) (lf 102265520750650) (lf 42333143932939) (lf 42333143932939)) (node (lf 103366442500244) (lf 1135002771931004974) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725987057755) (lf 945860935041040404) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 7748461250260765179916) (lf 2056439) (lf 2056439))) (node (node (lf 1243008891927830532) (lf 6420169578360718196752) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16980091067) (lf 1008916274136809536) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 882803389875388466) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 945847186716147748) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638229) (lf 981870486713761816) (lf 103914654638229) (lf 103914654638229)) (node (lf 110514274869385) (lf 1080983764853276748) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 122609103241290) (lf 16040911055) (lf 16040911055)) (node (lf 3293523) (lf 9002839863767970807850) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221666949) (lf 95668450738200) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 9150422815860589019164) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16443285653) (lf 765688908842614796) (lf 16443285653) (lf 16443285653)) (node (lf 9445854497302812360888) (lf 909801897694150664) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140973575) (lf 138549404860480) (lf 1140973575) (lf 1140973575)) (node (lf 100617327796375) (lf 9150593962542034059310) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 105015306240036) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 8560181039900245147660) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 8264961079325340647440) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 981902372551442496) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642313) (lf 945860937456959544) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 846777889042399268) (lf 3309875) (lf 3309875))) (node (node (lf 1319067) (lf 100059853537304) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 9150593980134220103758) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577896691) (lf 134155384815708) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 7748479288848530505784) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 136352529055768) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 9298059818845317169180) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 1004418175020449804) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 882782497342259212) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971784712) (lf 1008919577168183374) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1515703) (lf 9150485880549023481910) (lf 1515703) (lf 1515703)) (node (lf 1892581) (lf 6376095780) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 1098959680723779604) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 8265042144118633463824) (lf 1269787) (lf 1269787)) (node (lf 13490495621) (lf 1080973869248512072) (lf 13490495621) (lf 13490495621)) (node (lf 16712016073) (lf 1004411581708681284) (lf 16712016073) (lf 16712016073)) (node (lf 3473729) (lf 909834881834975268) (lf 3473729) (lf 3473729))) (node (node (lf 2214830097) (lf 113254932676632) (lf 2214830097) (lf 2214830097)) (node (lf 6241755205) (lf 9298240000213807661152) (lf 6241755205) (lf 6241755205)) (node (lf 1675407239156768868) (lf 666607514057605128) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3309929) (lf 7748524327043827548220) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 1315106069256880132) (lf 136347495530520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16175079631) (lf 882810539452432392) (lf 16175079631) (lf 16175079631)) (node (lf 7986667575) (lf 6789167505832317108232) (lf 7986667575) (lf 7986667575))) (node (node (lf 9597722763) (lf 95668450983982) (lf 9597722763) (lf 9597722763)) (node (lf 16308986035) (lf 9298167905236374257692) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 860288693830090772) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 7305676342096147333132) (lf 1056879) (lf 1056879))) (node (node (lf 12013723795) (lf 783705503086870544) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 981886979388571706) (lf 1548349) (lf 1548349)) (node (lf 958565) (lf 801734198536060970) (lf 958565) (lf 958565)) (node (lf 3424537) (lf 882786896999645204) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569877) (lf 8265123208911926280208) (lf 51131384569877) (lf 51131384569877)) (node (lf 4899528773) (lf 963883575726948428) (lf 4899528773) (lf 4899528773)) (node (lf 925773) (lf 108864469696582) (lf 925773) (lf 925773)) (node (lf 3293515) (lf 7305757421183091310630) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 89619861962768) (lf 4630585349) (lf 4630585349)) (node (lf 1908921) (lf 1117024657037197336) (lf 1908921) (lf 1908921)) (node (lf 12470404365078690807826) (lf 1098983321566609416) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121131065) (lf 7453331357280361742344) (lf 8121131065) (lf 8121131065))) (node (node (lf 5167521805) (lf 1135009371618508858) (lf 5167521805) (lf 5167521805)) (node (lf 134153036562580) (lf 9150485876150976970798) (lf 134153036562580) (lf 134153036562580)) (node (lf 68725718605853) (lf 81370236551188) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 7231970430594467725324) (lf 2023663) (lf 2023663))) (node (node (lf 10537312389) (lf 7600761199080276983824) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 113254932774976) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 105015306584114) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 801734195516096548) (lf 3260711) (lf 3260711))) (node (node (lf 720662262378037388) (lf 1134992876326060056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638012101) (lf 1117015860944044108) (lf 15638012101) (lf 15638012101)) (node (lf 1974385) (lf 1099000918181838922) (lf 1974385) (lf 1974385)) (node (lf 3211609) (lf 8560172049193664806954) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1543577607) (lf 109962102112280) (lf 1543577607) (lf 1543577607)) (node (lf 2885984269) (lf 927827290380304412) (lf 2885984269) (lf 2885984269)) (node (lf 134154513055892) (lf 860290892316508172) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153058410180968632) (lf 6124985642184786214924) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3154239495) (lf 1117002666804314147) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651925158) (lf 9150422830154240180278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 107764957872164) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 1044912086343974924) (lf 8657838145) (lf 8657838145))) (node (node (lf 963870385950048390) (lf 8264979093723850162192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 1117012562409111616) (lf 680003) (lf 680003)) (node (lf 13282196222757368004680) (lf 1098983324787834936) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522871) (lf 945857082320945188) (lf 3522871) (lf 3522871))) (node (node (lf 1826977) (lf 981884780365135896) (lf 1826977) (lf 1826977)) (node (lf 129207314768011) (lf 9150566962934502342742) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880275) (lf 630578717038575624) (lf 16577880275) (lf 16577880275)) (node (lf 3490145) (lf 7305793459875714990136) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13745036271621) (lf 89620667170844) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218744414351) (lf 1008892084881031196) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 1044940126306500620) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 76971988254732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88520417976457) (lf 1117010368419266646) (lf 88520417976457) (lf 88520417976457)) (node (lf 1531963) (lf 1080963973643862070) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 127558314950692) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 6789167512429386874900) (lf 3326211) (lf 3326211))) (node (node (lf 6107127827) (lf 927820693310636048) (lf 6107127827) (lf 6107127827)) (node (lf 47834058006599) (lf 8043708267617806041160) (lf 47834058006599) (lf 47834058006599)) (node (lf 876587) (lf 945863680263340100) (lf 876587) (lf 876587)) (node (lf 3178821) (lf 1044943972181000228) (lf 3178821) (lf 3178821))) (node (node (lf 4362346521) (lf 131948912050200) (lf 4362346521) (lf 4362346521)) (node (lf 12249052438445024641036) (lf 860264503768612872) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980549875) (lf 7231790284410349322248) (lf 16980549875) (lf 16980549875)) (node (lf 3375473) (lf 945859282015502396) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 8560181070686570725444) (lf 90117)) (node (lf 10805813393) (lf 963880277192015896) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339913230) (lf 1004384089891045384) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712114405) (lf 765686706262540296) (lf 16712114405) (lf 16712114405))) (node (node (lf 9740205143286557491204) (lf 963877533110681628) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16107552912) (lf 8043744272225569259548) (lf 16107552912) (lf 16107552912)) (node (lf 8120885321) (lf 1099000914021089292) (lf 8120885321) (lf 8120885321)) (node (lf 8389369917) (lf 6936723446222775697420) (lf 8389369917) (lf 8389369917))) (node (node (lf 1187977) (lf 1135026963804553306) (lf 1187977) (lf 1187977)) (node (lf 103916399648923) (lf 9298276005921082507318) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 1004403883113906214) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 6936804515414115024916) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 1116971880478769168) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 8855401035659521736776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 1044942872669577284) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 127550328897572) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 981902372551442456) (lf 12282355879) (lf 12282355879)) (node (lf 16174882961) (lf 909832137216704520) (lf 16174882961) (lf 16174882961)) (node (lf 16577880279) (lf 8560054936911655288840) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624270987) (lf 100066497396790) (lf 13624270987) (lf 13624270987)) (node (lf 12685041813) (lf 837765193303277614) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357895706) (lf 882786897200971796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 7231925394598193938444) (lf 909407) (lf 909407))) (node (node (lf 1220629) (lf 927820693310210064) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 9150593969139103825978) (lf 8389107771) (lf 8389107771)) (node (lf 6778560549) (lf 909832139498405930) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1098959680724238356) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 9298275985030361579536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 1135020364117164108) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960527) (lf 1044957722384859206) (lf 7449960527) (lf 7449960527)) (node (lf 3457359) (lf 6789203553321033809962) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 1080953530431176720) (lf 4630683653) (lf 4630683653)) (node (lf 3154468875) (lf 819740898383806492) (lf 3154468875) (lf 3154468875)) (node (lf 14430134419) (lf 1004384090159480844) (lf 14430134419) (lf 14430134419)) (node (lf 136905775554745) (lf 882780299929878536) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 702640716170477700) (lf 113260637044800) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 30239992635415) (lf 1080959575597350958) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441861196) (lf 1098983322371915796) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445859000902036996286) (lf 9002857861673805905932) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1677910035) (lf 7379481334988652527632) (lf 1677910035) (lf 1677910035)) (node (lf 1564859) (lf 136347495530560) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 1099000916571226162) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 909820588183601188) (lf 3408175) (lf 3408175))) (node (node (lf 270363) (lf 927837185984806936) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 8043744299713359953998) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 1044950569250971730) (lf 1974505) (lf 1974505)) (node (lf 3391835) (lf 6936804531906789441586) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 113260637044760) (lf 10134560903) (lf 10134560903)) (node (lf 499749) (lf 900805692481929244) (lf 499749) (lf 499749)) (node (lf 5839151127) (lf 891789698409218060) (lf 5839151127) (lf 5839151127)) (node (lf 8255266907) (lf 8559955859918876213260) (lf 8255266907) (lf 8255266907))) (node (node (lf 11745222791) (lf 119857706909772) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 1008906378532094006) (lf 35737953558553) (lf 35737953558553)) (node (lf 17248821409) (lf 111063492804644) (lf 17248821409) (lf 17248821409)) (node (lf 17249018081) (lf 828743699055018004) (lf 17249018081) (lf 17249018081))) (node (node (lf 1677893641) (lf 981863889644290064) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 1117024657037197376) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 105015977672764) (lf 15638257865) (lf 15638257865)) (node (lf 3391803) (lf 891816085010481188) (lf 3391803) (lf 3391803))) (node (node (lf 1237135) (lf 102258876825624) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 9298276023513268551766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 6936606350433440595976) (lf 2007157) (lf 2007157)) (node (lf 3228003) (lf 8560181064089500958776) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 155655) (lf 3342709) (lf 1044943972181180486) (lf 155655)) (node (lf 1335331) (lf 1117002666804314136) (lf 1335331) (lf 1335331)) (node (lf 13893197967) (lf 860280996443275272) (lf 13893197967) (lf 13893197967)) (node (lf 16980549861) (lf 882780298319003656) (lf 16980549861) (lf 16980549861))) (node (node (lf 13490004103) (lf 1080953531236483100) (lf 13490004103) (lf 13490004103)) (node (lf 63225610002451) (lf 9298122869240100470812) (lf 63225610002451) (lf 63225610002451)) (node (lf 6510157849) (lf 747678908379611156) (lf 6510157849) (lf 6510157849)) (node (lf 140754468946164) (lf 747674510131773452) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5570207763) (lf 1135030262339436640) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 1008908577555349562) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1004411579695415334) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 9002839851673342902292) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 9150512881256066826256) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 9298140907827865796680) (lf 127008023109831) (lf 127008023109831)) (node (lf 1126030764498567338) (lf 1099000917779185732) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260743) (lf 6936741474914936373286) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 89619861536784) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1135024762163740696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955221397648) (lf 945830694914506760) (lf 131955221397648) (lf 131955221397648)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 7453250302387237781643) (lf 1008906383028650038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443220153) (lf 981880382318706734) (lf 16443220153) (lf 16443220153)) (node (lf 1126021967331803290) (lf 1004411578487455764) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105583) (lf 7231952416195958210572) (lf 2105583) (lf 2105583))) (node (node (lf 1243008891927830546) (lf 1080943082922508304) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 68723839311901) (lf 927851479636181056) (lf 68723839311901) (lf 68723839311901)) (node (lf 134155989721284) (lf 1098971775352168490) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178789) (lf 846767993437601828) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186389) (lf 900805692213133336) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047028745) (lf 1117010363385823308) (lf 7047028745) (lf 7047028745)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287)) (node (lf 3195219) (lf 7305739408983605051434) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13221568645) (lf 1134996725959720976) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022219) (lf 7379535384781250838556) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443400389) (lf 747674510333100044) (lf 16443400389) (lf 16443400389)) (node (lf 136905641238713) (lf 891787499184635912) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85771370446980) (lf 131952334995520) (lf 85771370446980) (lf 85771370446980)) (node (lf 93696104730988573316399126) (lf 9298086850338686091310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 105014769303588) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 8560172032700990390284) (lf 8658067553) (lf 8658067553))) (node (node (lf 3691175943) (lf 9297942718657935556624) (lf 3691175943) (lf 3691175943)) (node (lf 11806492703664705601592) (lf 1008919572671742016) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 891813887665029176) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 1098971775351734308) (lf 3522863) (lf 3522863))) (node (node (lf 188431) (lf 1116988373152940056) (lf 188431) (lf 188431)) (node (lf 99740291233317385855918146) (lf 9298122896727891165262) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679219) (lf 127550328922204) (lf 7852679219) (lf 7852679219)) (node (lf 3244381) (lf 7231970454783723536440) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355835527) (lf 123158389325848) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 8265042150715703230492) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 1004413776973873164) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 801717702841630732) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 136352529055820) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1405189058262908952) (lf 900819986133090358) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942183) (lf 115455096930340) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 909808493555646484) (lf 3187075) (lf 3187075))) (node (node (lf 3825475609) (lf 900799095412162576) (lf 3825475609) (lf 3825475609)) (node (lf 11953940559313576148996) (lf 963880277192048712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803273) (lf 1098983325056270396) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 1044938474622779428) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627507527822) (lf 1135009369000722456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241755211) (lf 9298239996915272777818) (lf 6241755211) (lf 6241755211)) (node (lf 1675407239156768882) (lf 630578720796672008) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3178857) (lf 7453367414664683094076) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 119852807847960) (lf 1368227) (lf 1368227)) (node (lf 15101190345) (lf 860288693024784392) (lf 15101190345) (lf 15101190345)) (node (lf 8121147479) (lf 1044909887320260616) (lf 8121147479) (lf 8121147479))) (node (node (lf 1138699) (lf 1135014318951071772) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 9298140883638609985564) (lf 12550856883) (lf 12550856883)) (node (lf 1549291054145536024) (lf 860285395295158292) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 139105000128700) (lf 6789167508031340363788) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10403094675) (lf 1135043456478969976) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 9150485882748046737466) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 1044926379995160614) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 8560136008302017871892) (lf 3277077) (lf 3277077))) (node (node (lf 33537051025429) (lf 8855401004873196158992) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466154191170060422) (lf 9150666034429723279432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 925797) (lf 945864786217418822) (lf 925797) (lf 925797)) (node (lf 3195211) (lf 7305739406784581795878) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 819744752043212816) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 1080987063388209176) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 1044940126038065160) (lf 1728595) (lf 1728595)) (node (lf 8121147449) (lf 9002839845076273135624) (lf 8121147449) (lf 8121147449))) (node (node (lf 1140957189) (lf 1008908582051905594) (lf 1140957189) (lf 1140957189)) (node (lf 134153036562610) (lf 900815588086579246) (lf 134153036562610) (lf 134153036562610)) (node (lf 53332555816989) (lf 945837291984273428) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 828739303424589836) (lf 2056431) (lf 2056431))) (node (node (lf 10537312403) (lf 702640711002193936) (lf 10537312403) (lf 10537312403)) (node (lf 139100906021021) (lf 1080973869248479296) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 1004410480989077554) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 91265639432228) (lf 3326245) (lf 3326245))) (node (node (lf 103914654638221) (lf 1008892084880637976) (lf 103914654638221) (lf 103914654638221)) (node (lf 15638012103) (lf 1117012562409111628) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 1044946177043005514) (lf 16040911023) (lf 16040911023)) (node (lf 3342675) (lf 7231970447087142141994) (lf 3342675) (lf 3342675)))) (node (node (node (lf 882786900221427845) (lf 100066497314840) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944578863022218) (lf 9297996768450533867548) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16376283332) (lf 860285394758287372) (lf 16376283332) (lf 16376283332)) (node (lf 1153058410315284664) (lf 1044909887320719368) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154255887) (lf 109962102145096) (lf 3154255887) (lf 3154255887)) (node (lf 135801968418967) (lf 9298167915131978907694) (lf 135801968418967) (lf 135801968418967)) (node (lf 778319) (lf 97862910623780) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 909804096717406220) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 9150404794865009737744) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 1008923970718318656) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820872) (lf 1044940129259290680) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326259) (lf 882806686598234148) (lf 3326259) (lf 3326259))) (node (node (lf 1319063) (lf 900819985864507416) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 9298167932724164952142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 1099005865245966440) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 846777891189915704) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7305658333200028598407) (lf 138549404860440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 927827290380402716) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951430) (lf 105012756447244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 891789696731217932) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971768328) (lf 1080977171206242382) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16711622839) (lf 927841584031563830) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 14966030372) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 6936723450620822208532) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 8855337954478412857360) (lf 3959660571) (lf 3959660571)) (node (lf 15369543813) (lf 1117002666804346952) (lf 15369543813) (lf 15369543813)) (node (lf 9150666052579048063176) (lf 909834883244310596) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 107758314094628) (lf 3506497) (lf 3506497))) (node (node (lf 4362346525) (lf 117653516058648) (lf 4362346525) (lf 4362346525)) (node (lf 51132458639373) (lf 9298276029010826690656) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028083) (lf 6272559592575707807752) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342697) (lf 891816086486958140) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 138546787221528) (lf 1368103) (lf 1368103)) (node (lf 15101190289) (lf 882780300131205128) (lf 15101190289) (lf 15101190289)) (node (lf 16712130803) (lf 6936741458422261956616) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403029131) (lf 963865988708352046) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 9298239962830412316700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 828743701672427540) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 7453250294686092181516) (lf 1056863) (lf 1056863))) (node (node (lf 14161207443) (lf 819734300642705424) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 1008908577555447866) (lf 4362575931) (lf 4362575931)) (node (lf 827461) (lf 828755796300333098) (lf 827461) (lf 827461)) (node (lf 3391773) (lf 8560172037099036901396) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569869) (lf 9298140877041540218896) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259987013) (lf 981897974504865868) (lf 57729259987013) (lf 57729259987013)) (node (lf 1024077) (lf 108858027245638) (lf 1024077) (lf 1024077)) (node (lf 3342667) (lf 846767995585265702) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 927831143100301328) (lf 1409392645) (lf 1409392645)) (node (lf 1908873) (lf 1135039055815114776) (lf 1908873) (lf 1908873)) (node (lf 12470512451469747699730) (lf 1098953083654496264) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8658034793) (lf 846751502910849032) (lf 8658034793) (lf 8658034793))) (node (node (lf 1946263557) (lf 5100797987) (lf 1946263557) (lf 1946263557)) (node (lf 1499191) (lf 9298059828740921819182) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 122605479362580) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023647) (lf 7305757406889440149516) (lf 2023647) (lf 2023647))) (node (node (lf 10537312389) (lf 8264843985735028801552) (lf 10537312389) (lf 10537312389)) (node (lf 532543) (lf 117653516156992) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 122607492628530) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 828755793682972708) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413228692) (lf 819750793317302296) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13490495625) (lf 1135030259721961548) (lf 13490495625) (lf 13490495625)) (node (lf 8657969257) (lf 115461539463250) (lf 8657969257) (lf 8657969257)) (node (lf 3277145) (lf 9002893906963499352106) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617319431) (lf 109964249595928) (lf 2617319431) (lf 2617319431)) (node (lf 352293) (lf 981870486714056732) (lf 352293) (lf 352293)) (node (lf 134154513055892) (lf 882810539720867852) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 6272559594774731063308) (lf 2056315) (lf 2056315))) (node (node (lf 5301723143) (lf 1117002669690388552) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925142) (lf 900819985864589366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 107758515421220) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 1098955282677727244) (lf 17249050873) (lf 17249050873))) (node (node (lf 13745439023113) (lf 9297996761853464100880) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 1135026961187029056) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044872) (lf 1099000916973879352) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3211577) (lf 101161244229668) (lf 3211577) (lf 3211577))) (node (node (lf 1269911) (lf 1008906378532012056) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 8855446079352376918102) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880243) (lf 6124949611188743929864) (lf 16577880243) (lf 16577880243)) (node (lf 3514795) (lf 7453367412465659838520) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133315338245) (lf 85767007526940) (lf 40133315338245) (lf 40133315338245)) (node (lf 8781505959233624260750) (lf 1080949679992700956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1044912086343999500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1044912086343516172) (lf 2072701) (lf 2072701))) (node (node (lf 9731940489) (lf 1135024766928781398) (lf 9731940489) (lf 9731940489)) (node (lf 33539064487979) (lf 1116992771199696950) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 134153237332004) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 6936741465019331723284) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 963849490866470928) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768226848834) (lf 8265069196502723313736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960523) (lf 1004418178778546244) (lf 7449960523) (lf 7449960523)) (node (lf 3195205) (lf 1098987168514752548) (lf 3195205) (lf 3195205))) (node (node (lf 6509830169) (lf 136347495432216) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 630578720997998600) (lf 1695823) (lf 1695823)) (node (lf 2007283) (lf 7305577260705321746440) (lf 2007283) (lf 2007283)) (node (lf 3457393) (lf 1044938474623041596) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 909834883042984004) (lf 155653)) (node (lf 15100813469) (lf 981894675969933336) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644899552838074382) (lf 105012487553032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114405) (lf 801715503818375176) (lf 16712114405) (lf 16712114405))) (node (node (lf 9740205143287027277830) (lf 981891931620196380) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 5839069209) (lf 105013292859412) (lf 5839069209) (lf 5839069209)) (node (lf 114852675792889672658288700) (lf 7231871351402665394188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319057) (lf 1135026965952036954) (lf 1319057) (lf 1319057)) (node (lf 103916399583387) (lf 900822184887844922) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 882796790993641510) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 7231952420594004721684) (lf 3326217) (lf 3326217))) (node (node (lf 12550627475) (lf 1134986279256686608) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 9150548940839411433544) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 1044957722250641476) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 1099005860212703268) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1008923970718318616) (lf 15503581351) (lf 15503581351)) (node (lf 16175079569) (lf 909801897895477256) (lf 16175079569) (lf 16175079569)) (node (lf 16577880247) (lf 7231925392399170682888) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 107214598045750) (lf 11476885643) (lf 11476885643)) (node (lf 16443220147) (lf 900815587818078254) (lf 16443220147) (lf 16443220147)) (node (lf 1126021967331868874) (lf 1004410478975811604) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138689183988937637950) (lf 801717705660317708) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944596496403) (lf 963849490866044944) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723570860061) (lf 9298167921729048674362) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 122606955757610) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 9003056024455457079316) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663780156267462668) (lf 819740897712504856) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047028805) (lf 981902372551442508) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 1098987173548294214) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 7231925411090868355114) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630814725) (lf 1116982327450206224) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649227) (lf 819740899189112860) (lf 102816082649227) (lf 102816082649227)) (node (lf 16309248211) (lf 105012755988492) (lf 16309248211) (lf 16309248211)) (node (lf 136905775456441) (lf 8560172030501967134728) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 702640716170477700) (lf 117658683621440) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 65424633159703) (lf 1116988373153185838) (lf 65424633159703) (lf 65424633159703)) (node (lf 12839366271999406604316) (lf 1099000914557960212) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105473) (lf 7305793435686459179020) (lf 2105473) (lf 2105473))) (node (node (lf 3691192343) (lf 783705505100316688) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 138546787221568) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 882810542673657912) (lf 16577781927) (lf 16577781927)) (node (lf 3440943) (lf 945849385739436068) (lf 3440943) (lf 3440943))) (node (node (lf 270351) (lf 963865983540641816) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 8265105228598277226574) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105585) (lf 1098993770618060882) (lf 2105585) (lf 2105585)) (node (lf 3490139) (lf 846774592655032370) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208302727) (lf 117658683621400) (lf 11208302727) (lf 11208302727)) (node (lf 303117) (lf 7600959364060951412764) (lf 303117) (lf 303117)) (node (lf 7986667591) (lf 1004411577950584844) (lf 7986667591) (lf 7986667591)) (node (lf 8255135803) (lf 9002677717688710758412) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 123156241842252) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 1080963973643763766) (lf 66524816023607) (lf 66524816023607)) (node (lf 140752589668512) (lf 111057050353700) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952545) (lf 846758097832935444) (lf 17248952545) (lf 17248952545))) (node (node (lf 3825410069) (lf 1008885487811166224) (lf 3825410069) (lf 3825410069)) (node (lf 11953940561512800755778) (lf 1135039055815114816) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136904835899593) (lf 103360469106748) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473723) (lf 909830483788398628) (lf 3473723) (lf 3473723))) (node (node (lf 1564823) (lf 900822184887795736) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 8855446081551400173658) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867123) (lf 7231754255613330292744) (lf 68727597867123) (lf 68727597867123)) (node (lf 3260771) (lf 909828285973217336) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 9003056051943247773766) (lf 155659)) (node (lf 303139) (lf 1135017065582231576) (lf 303139) (lf 303139)) (node (lf 16040714439) (lf 765686709819359240) (lf 16040714439) (lf 16040714439)) (node (lf 2072821) (lf 891787497707962376) (lf 2072821) (lf 2072821))) (node (node (lf 13490004101) (lf 1116982328255512604) (lf 13490004101) (lf 13490004101)) (node (lf 11289920815357227327522) (lf 8265123215508996046876) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120967193) (lf 1004393986301149204) (lf 8120967193) (lf 8120967193)) (node (lf 1153060609606975676) (lf 8560036924712169029644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3422740499) (lf 1135030264486920288) (lf 3422740499) (lf 3422740499)) (node (lf 138001260044443) (lf 1116994970222854202) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 1004413778718703654) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 7231970434992514236436) (lf 3490065) (lf 3490065))) (node (node (lf 14698373275) (lf 9298086833846011674640) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093634) (lf 8855446071655795523656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389533803) (lf 909835989198389318) (lf 8389533803) (lf 8389533803)) (node (lf 3293511) (lf 7231889380094826070054) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 107212047581200) (lf 1597587) (lf 1597587)) (node (lf 1515687) (lf 1008926169741606936) (lf 1515687) (lf 1515687)) (node (lf 131956429406352) (lf 105012488011784) (lf 131956429406352) (lf 131956429406352)) (node (lf 9150697582724241866934) (lf 7305739390291907379208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1155085) (lf 1116999922186387510) (lf 1155085) (lf 1155085)) (node (lf 16443187349) (lf 1008901980485582894) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956382669815962) (lf 909808494965243924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 7305739392490930634764) (lf 2105567) (lf 2105567))) (node (node (lf 1243006692703223812) (lf 1116971880478343184) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8389107741) (lf 963880277192015936) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 860288695843356722) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 891803990382395428) (lf 3195173) (lf 3195173))) (node (node (lf 103914386186381) (lf 85767007469592) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490512069) (lf 1135024762163740748) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 1004418179181199434) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 828755796099006506) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10000375941) (lf 1134986279256612880) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 837755297698627612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14161584277) (lf 1004393985764278284) (lf 14161584277) (lf 14161584277)) (node (lf 141303956185273) (lf 8560181037701221892104) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771571798148) (lf 136350381572160) (lf 85771571798148) (lf 85771571798148)) (node (lf 101717107957927) (lf 8265105211006091182126) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 93464864047140) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 9002893890470824935436) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838921751) (lf 819734301314039824) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 1117005965339246656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642343) (lf 1004411580903374904) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 846774590507466788) (lf 3162419) (lf 3162419))) (node (node (lf 778255) (lf 1135002771930857496) (lf 778255) (lf 778255)) (node (lf 99739700883462732043010058) (lf 8265123242996786741326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255332403) (lf 127558314950748) (lf 8255332403) (lf 8255332403)) (node (lf 3277149) (lf 7305757431078695960632) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11208417415) (lf 131954482479128) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 8855337961075482624028) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 945860934504169484) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 828739301008506892) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224988445433233416) (lf 138549404860492) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11511308769138242404376) (lf 8265042165009354391606) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 942187) (lf 122609640030244) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 81370034765844) (lf 3195139) (lf 3195139))) (node (node (lf 3825410057) (lf 7600959357463881646096) (lf 3825410057) (lf 3825410057)) (node (lf 11953940561512599404548) (lf 981894675969966152) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712081641) (lf 891820491177246788) (lf 16712081641) (lf 16712081641)) (node (lf 3408193) (lf 1098981670956531748) (lf 3408193) (lf 3408193))) (node (node (lf 1318945) (lf 109955995140120) (lf 1318945) (lf 1318945)) (node (lf 51132458688525) (lf 9298276025712291807322) (lf 51132458688525) (lf 51132458688525)) (node (lf 1675405039932162148) (lf 8559919828922833928200) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3211625) (lf 882808887232200764) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 123151745384472) (lf 1400995) (lf 1400995)) (node (lf 16174932169) (lf 828737104602660872) (lf 16174932169) (lf 16174932169)) (node (lf 8121147447) (lf 1098953083654012936) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033271307) (lf 837765199141748782) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 8855446047466539712540) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956272664) (lf 801722103908155412) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 140754468896956) (lf 6936741460621285212172) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 12013707411) (lf 1135043458626453624) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 9298059835337991585850) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 1099000915765919782) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 7305793440084505690132) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 9150548910053085855760) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 9298239987019668127816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533773) (lf 945864779774967878) (lf 8389533773) (lf 8389533773)) (node (lf 3244363) (lf 828753597075750950) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 837759150552727568) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 1117015860944044056) (lf 15637733513) (lf 15637733513)) (node (lf 50033618214931) (lf 1044909887320743944) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131113) (lf 7231970428395444469768) (lf 8121131113) (lf 8121131113))) (node (node (lf 1946296333) (lf 1008913531397734458) (lf 1946296333) (lf 1946296333)) (node (lf 134152768077972) (lf 7600959373956556062766) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605901) (lf 1004418175557320724) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056415) (lf 8560117989505461846028) (lf 2056415) (lf 2056415))) (node (node (lf 10537312403) (lf 7379400270195359711248) (lf 10537312403) (lf 10537312403)) (node (lf 16980091037) (lf 1117002666804314176) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 891817741525762098) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 1044926379994693668) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 1080949679992307736) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490512009) (lf 1135026961187029068) (lf 13490512009) (lf 13490512009)) (node (lf 16040714415) (lf 1044946171204460618) (lf 16040714415) (lf 16040714415)) (node (lf 3539287) (lf 8560136020396645777450) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1105927) (lf 107214597963800) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 900805692213428252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14094467220) (lf 801717705861644300) (lf 14094467220) (lf 14094467220)) (node (lf 1121531563521933496) (lf 9003056017858387312648) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301739535) (lf 1008916278633300040) (lf 5301739535) (lf 5301739535)) (node (lf 135801968320663) (lf 837769590544482358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 105015708942372) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 8560199054298754662412) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 9297978747454954586128) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 1117010363385823296) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 1044936275599810616) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359031) (lf 891813885987192868) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 100060658843672) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 8265123247394833252438) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 1099005867393450088) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 8560136028093227171896) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 138551552344088) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 963856087936237596) (lf 11745452175) (lf 11745452175)) (node (lf 999917328870719638) (lf 76972190040076) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 909804095509135372) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 1008923975214694486) (lf 9731956877) (lf 9731956877)) (node (lf 16711622839) (lf 981884780365316150) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 127556167467044) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 7231871355800711905300) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 9150485859658302554128) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 1135017065582264392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 1004413780731969604) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 1044942872669356068) (lf 3522881) (lf 3522881))) (node (node (lf 6509830173) (lf 119852807749656) (lf 6509830173) (lf 6509830173)) (node (lf 5167947789) (lf 9298276037806919712880) (lf 5167947789) (lf 5167947789)) (node (lf 16712114419) (lf 6789068426640514777096) (lf 16712114419) (lf 16712114419)) (node (lf 3244397) (lf 8560181066288524214332) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 10846928735012479320070) (lf 963883575726948376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16174932113) (lf 891817738707189768) (lf 16174932113) (lf 16174932113)) (node (lf 16712130791) (lf 7231889363602151653384) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476770955) (lf 981880387217866798) (lf 11476770955) (lf 11476770955)) (node (lf 12685090995) (lf 9298275991627431346204) (lf 12685090995) (lf 12685090995)) (node (lf 51133398212635) (lf 860290892853379092) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 765688908641288204) (lf 1007735) (lf 1007735))) (node (node (lf 12013756563) (lf 79169132363792) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 1080966172667117626) (lf 35738222026781) (lf 35738222026781)) (node (lf 827429) (lf 882810541734133802) (lf 827429) (lf 827429)) (node (lf 3473693) (lf 9002893894868871446548) (lf 3473693) (lf 3473693))) (node (node (lf 85835946946058649289785356) (lf 9150593946049359642640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 40136939708425) (lf 1008919572671742028) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594113032268) (lf 122608834805830) (lf 13429788193594113032268) (lf 13429788193594113032268)) (node (lf 3375437) (lf 7305793449980110340134) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483134469) (lf 963859940119330832) (lf 2483134469) (lf 2483134469)) (node (lf 127555698213000) (lf 1135043453861691416) (lf 127555698213000) (lf 127555698213000)) (node (lf 12470512453668770955282) (lf 1099000913752653832) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121032761) (lf 8560136001704948105224) (lf 8121032761) (lf 8121032761))) (node (node (lf 5167620109) (lf 10939367488) (lf 5167620109) (lf 5167620109)) (node (lf 31339772796967) (lf 927837185985052718) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 1044940126843371540) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023615) (lf 7453331359479384997900) (lf 2023615) (lf 2023615))) (node (node (lf 1286293) (lf 9150287701274697891856) (lf 1286293) (lf 1286293)) (node (lf 516155) (lf 119852807848000) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1044940128856637490) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 846770192460890148) (lf 3326247) (lf 3326247))) (node (node (lf 846764701413228684) (lf 95661806960664) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 128106595131529) (lf 1117024657037197388) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723048) (lf 115455097012306) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293529) (lf 8560181056392919564330) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4764803079) (lf 5100560408) (lf 4764803079) (lf 4764803079)) (node (lf 499755) (lf 1008892084880932892) (lf 499755) (lf 499755)) (node (lf 16376168596) (lf 882782499154460684) (lf 16376168596) (lf 16376168596)) (node (lf 8389615707) (lf 6789068428839538032652) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 1117002671837872200) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651826838) (lf 100060658925622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 108864469516324) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 9003056020057410568204) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759301641) (lf 900799095143661584) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630403) (lf 1080987063388209216) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028488) (lf 882810542942093372) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277113) (lf 1044936275599491108) (lf 3277113) (lf 3277113))) (node (node (lf 1269903) (lf 1080963973643681816) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 9150593984532266614870) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315731) (lf 6272523563778688778248) (lf 16846315731) (lf 16846315731)) (node (lf 3539297) (lf 7748515317645549535288) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40133852274697) (lf 89620667269148) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433745) (lf 1116978477548535836) (lf 1433745) (lf 1433745)) (node (lf 6510272585) (lf 1044957718492545036) (lf 6510272585) (lf 6510272585)) (node (lf 8389566557) (lf 1098955282677268492) (lf 8389566557) (lf 8389566557))) (node (node (lf 9731940489) (lf 1008926174237950042) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558541550665754) (lf 9150512902146787754038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 134148203995172) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 7231889370199221420052) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 981863889644388368) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 9150512912042392404040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255266891) (lf 107758515617860) (lf 8255266891) (lf 8255266891)) (node (lf 3227973) (lf 111056849027108) (lf 3227973) (lf 3227973))) (node (node (lf 4362346513) (lf 138546787123224) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339946054) (lf 1004379691844468744) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104933028069) (lf 666607517815701512) (lf 139104933028069) (lf 139104933028069)) (node (lf 3482023) (lf 9003056046445689634876) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 8560199085085080240196) (lf 286725)) (node (lf 15100813457) (lf 1008916274136809496) (lf 15100813457) (lf 15100813457)) (node (lf 13893198023) (lf 74773166325768) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 828737101985251336) (lf 2040053) (lf 2040053))) (node (node (lf 9740205143287027277828) (lf 1008895937198424092) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 32439284424723) (lf 8855401011470265925660) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120885273) (lf 81370236092436) (lf 8120885273) (lf 8120885273)) (node (lf 139105067245757) (lf 7305658327697637818380) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1204243) (lf 1117015863829921888) (lf 1204243) (lf 1204243)) (node (lf 138001394393259) (lf 102259682181178) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 882796792805621798) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 828743701471100948) (lf 3375377) (lf 3375377))) (node (node (lf 14698111123) (lf 7896134284241535614992) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 8265123239698251857992) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 1098986074036666436) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 6567806593440074252326) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 12282290311) (lf 1080981565829988376) (lf 12282290311) (lf 12282290311)) (node (lf 131956429406408) (lf 1004413776705437704) (lf 131956429406408) (lf 131956429406408)) (node (lf 16577781975) (lf 7305712368694143107080) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624369291) (lf 100066497495094) (lf 13624369291) (lf 13624369291)) (node (lf 16443138197) (lf 95662612414510) (lf 16443138197) (lf 16443138197)) (node (lf 999919527894007962) (lf 891817739512496148) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105595) (lf 8560090967907697573900) (lf 2105595) (lf 2105595))) (node (node (lf 10182728842672787832836) (lf 981863889643962384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575901) (lf 9298276008120105762874) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 1044940128319766570) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 765703198936973348) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736230924) (lf 837755296490422296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4899512329) (lf 1008923970718318668) (lf 4899512329) (lf 4899512329)) (node (lf 16175194347) (lf 1099000917913403462) (lf 16175194347) (lf 16175194347)) (node (lf 3539279) (lf 6936804527508742930474) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9463472261) (lf 1116999919636250640) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 9150404801462079504412) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569875) (lf 76972189581324) (lf 14698569875) (lf 14698569875)) (node (lf 141303956283625) (lf 9002893888271801679880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 79174300680324) (lf 119857706909760) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730989123407855638) (lf 8265069182209072152622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 105014500835364) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067577) (lf 7453367388276404027404) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 8264925050528321617936) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 963883575726948416) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 882806688410271800) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 93464662720548) (lf 3457327) (lf 3457327))) (node (node (lf 778273) (lf 981880382318559256) (lf 778273) (lf 778273)) (node (lf 58829174317131) (lf 8855401038958056620110) (lf 58829174317131) (lf 58829174317131)) (node (lf 1990771) (lf 1099000918718709842) (lf 1990771) (lf 1990771)) (node (lf 3539291) (lf 7305793456577180106802) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355786375) (lf 117660831105048) (lf 13355786375) (lf 13355786375)) (node (lf 499725) (lf 7896107269240841109532) (lf 499725) (lf 499725)) (node (lf 5839052823) (lf 909832137485139980) (lf 5839052823) (lf 5839052823)) (node (lf 16980599027) (lf 747674506507878412) (lf 16980599027) (lf 16980599027))) (node (node (lf 7600842263877932630150) (lf 131952334995532) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 1116992771199598646) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 122609103093796) (lf 843877) (lf 843877)) (node (lf 1157563659344281824) (lf 882786895388770324) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 31338296188937) (lf 1116971880478670864) (lf 31338296188937) (lf 31338296188937)) (node (lf 11953832472922519257092) (lf 1135043453861691456) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016101) (lf 122608163717180) (lf 16712016101) (lf 16712016101)) (node (lf 3506491) (lf 945859281344233508) (lf 3506491) (lf 3506491))) (node (node (lf 1826967) (lf 102259682131992) (lf 1826967) (lf 1826967)) (node (lf 5167996997) (lf 9150593986731289870426) (lf 5167996997) (lf 5167996997)) (node (lf 13724936103172250681444) (lf 7305541231908302716936) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3309923) (lf 9003056044246666379320) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 286739) (lf 3449251) (lf 1044946171204436042) (lf 286739)) (node (lf 319523) (lf 113254932774936) (lf 319523) (lf 319523)) (node (lf 13893165199) (lf 860285394489851912) (lf 13893165199) (lf 13893165199)) (node (lf 2007269) (lf 909801896485879816) (lf 2007269) (lf 2007269))) (node (node (lf 13490069641) (lf 1116999920441557020) (lf 13490069641) (lf 13490069641)) (node (lf 11289920813158002606098) (lf 8855419025868775440412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120770585) (lf 860280997248581652) (lf 8120770585) (lf 8120770585)) (node (lf 1153060609606975676) (lf 9002758782482003574796) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5570453523) (lf 1117024662070427760) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 1135009369000771642) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 1004418176765280294) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 7305757411287486660628) (lf 3522833) (lf 3522833))) (node (node (lf 8043618171440365453450) (lf 8043744265628499492880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7896134315035445444742) (lf 9150593976835685220424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584178253) (lf 909835982755938374) (lf 7584178253) (lf 7584178253)) (node (lf 3342663) (lf 6936804525309719674918) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 734172510832263184) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368201) (lf 1117012562409111576) (lf 1368201) (lf 1368201)) (node (lf 1080987069697294480) (lf 74773166784520) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2039929) (lf 7453313342881852227592) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559947) (lf 102265520652346) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443220117) (lf 1116988373153087534) (lf 16443220117) (lf 16443220117)) (node (lf 53332555817037) (lf 1004413777510744084) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105535) (lf 7453313345080875483148) (lf 2105535) (lf 2105535))) (node (node (lf 1243008891726479364) (lf 1134986279256260624) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685107357) (lf 981894675969933376) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 860290894866645042) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 909818389160312868) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 963856087935844376) (lf 88521223348365) (lf 88521223348365)) (node (lf 128106595147973) (lf 1008926169741606988) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 111057050501194) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 8560118005998136262698) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221601413) (lf 107212852920344) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 8264979100320919928860) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443400341) (lf 860280996711710732) (lf 16443400341) (lf 16443400341)) (node (lf 1153058410315284712) (lf 9002902895471056437256) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1171471) (lf 136352529055808) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 9150548926545760272430) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 122606955348004) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 891789698207891468) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 819734302119346192) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 1135020364117164096) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 909828286174543928) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277107) (lf 1044932977064558628) (lf 3277107) (lf 3277107))) (node (node (lf 86441664369572614215221262) (lf 837769590141796376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 9298140911126400680014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 134153237332060) (lf 7718199347) (lf 7718199347)) (node (lf 3293533) (lf 7453331383668640809016) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13355901063) (lf 136350381572120) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 9150485866255372320796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 945832893937762316) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 846753699786424332) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971784716) (lf 963883580894396494) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1405189058732695576) (lf 8855337975369133785142) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 106994141370981130044981282) (lf 12818546724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1044916484390027284) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 8043681215233716191248) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15369576645) (lf 1008916274136842312) (lf 15369576645) (lf 15369576645)) (node (lf 16175145161) (lf 891820484734795844) (lf 16175145161) (lf 16175145161)) (node (lf 3440961) (lf 891820483057057828) (lf 3440961) (lf 3440961))) (node (node (lf 2214830105) (lf 5100797976) (lf 2214830105) (lf 2214830105)) (node (lf 5167996941) (lf 9150666047623862812768) (lf 5167996941) (lf 5167996941)) (node (lf 1675407238955417700) (lf 9002641686692668473352) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3260777) (lf 8560172059089269456956) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 131948912148504) (lf 1466531) (lf 1466531)) (node (lf 13893181585) (lf 860290892048072712) (lf 13893181585) (lf 13893181585)) (node (lf 7986896951) (lf 6936723444023752441864) (lf 7986896951) (lf 7986896951))) (node (node (lf 5033517067) (lf 95668450885678) (lf 5033517067) (lf 5033517067)) (node (lf 16308953267) (lf 9150593952646429409308) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 7231889365801174908940) (lf 1056891) (lf 1056891))) (node (node (lf 14161191059) (lf 702640708586242064) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 927843783054819386) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 860285396771553322) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 7453367392674450538516) (lf 3326229) (lf 3326229))) (node (node (lf 51129237020685) (lf 9298122862643030704144) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 9298276015816687157320) (lf 1646665) (lf 1646665)) (node (lf 1024113) (lf 1004418178912763974) (lf 1024113) (lf 1024113)) (node (lf 3260747) (lf 7231970444888118886438) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 89619861864464) (lf 2483101701) (lf 2483101701)) (node (lf 1515657) (lf 1135030259721961496) (lf 1515657) (lf 1515657)) (node (lf 12470512453668972421186) (lf 1044957718224109576) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077753) (lf 7305757404690416893960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 42333143965709) (lf 1080966176089964602) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036513428) (lf 8265042160611307880494) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398229021) (lf 105013293318164) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 9002839847275296391180) (lf 2056383) (lf 2056383))) (node (node (lf 1220755) (lf 702640711807500304) (lf 1220755) (lf 1220755)) (node (lf 138551150198940) (lf 1135017065582231616) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040927463) (lf 945860937054306354) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 1098969576328445988) (lf 3211559) (lf 3211559))) (node (node (lf 6936696433977169445004) (lf 1116978477548142616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595147913) (lf 1080987063388209228) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855513644349823500462) (lf 1044957722653294666) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178841) (lf 7305793452179133595690) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1006706695) (lf 13086752792) (lf 1006706695) (lf 1006706695)) (node (lf 4093992997) (lf 85767007764508) (lf 4093992997) (lf 4093992997)) (node (lf 16376283284) (lf 860288693293219852) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410315186360) (lf 666609713080860684) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3154239499) (lf 1080973872671359048) (lf 3154239499) (lf 3154239499)) (node (lf 7010591510958326464662) (lf 837769591349788726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 105015977410596) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 8560235083095773691916) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 7379535378184181071888) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 1008926169741606976) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 1044957721445335096) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 909828284765110308) (lf 3424567) (lf 3424567))) (node (node (lf 1564833) (lf 927841584031383576) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 8855419057754612645974) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 5460866824533992112136) (lf 16443662515) (lf 16443662515)) (node (lf 3473761) (lf 9002857885863061717048) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13745036271623) (lf 783715955829489692) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040452267) (lf 981870486714155036) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951382) (lf 122604942491660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 945832893064970252) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187983) (lf 1117010366271782998) (lf 1187983) (lf 1187983)) (node (lf 2039993) (lf 1008906378532192310) (lf 2039993) (lf 2039993)) (node (lf 1876163) (lf 127550328922148) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 9002758786880050085908) (lf 3318163) (lf 3318163))) (node (node (lf 3959644179) (lf 9298059812248247402512) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 7896134315027861192776) (lf 1630279) (lf 1630279)) (node (lf 876619) (lf 945863686705791044) (lf 876619) (lf 876619)) (node (lf 3547567) (lf 108857825738788) (lf 3547567) (lf 3547567))) (node (node (lf 2214797329) (lf 123151745286168) (lf 2214797329) (lf 2214797329)) (node (lf 6241755149) (lf 134155384815679) (lf 6241755149) (lf 6241755149)) (node (lf 16980549875) (lf 6936642379230459625480) (lf 16980549875) (lf 16980549875)) (node (lf 3285391) (lf 909830484996472892) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1008919572671741976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16175079625) (lf 891787499385962504) (lf 16175079625) (lf 16175079625)) (node (lf 16712130775) (lf 7305676339897124077576) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624254603) (lf 1008901984982138926) (lf 13624254603) (lf 13624254603)) (node (lf 12416606357) (lf 819750793988456494) (lf 12416606357) (lf 12416606357)) (node (lf 67626072629275) (lf 846758100181942292) (lf 67626072629275) (lf 67626072629275)) (node (lf 1007727) (lf 8560054939110678544396) (lf 1007727) (lf 1007727))) (node (node (lf 14161240211) (lf 900799095143333904) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 1116994970222952506) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 882798991828877354) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 909808494763917332) (lf 3490077) (lf 3490077))) (node (node (lf 85837127537679366701088780) (lf 9298167898639304491024) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7047028807) (lf 1080977167783411788) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 1044943978019749958) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 9002893904764476096550) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 981874338628845584) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 783712101364776988) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 860268902083624972) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943288) (lf 7305793433487435923464) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321394720907) (lf 5100822592) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772796951) (lf 963865983540887598) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 1044916484390510612) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 7748479264659274694668) (lf 1958111) (lf 1958111))) (node (node (lf 1220741) (lf 9297861653864642740240) (lf 1220741) (lf 1220741)) (node (lf 516151) (lf 123151745384512) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1044957721042681906) (lf 16040911047) (lf 16040911047)) (node (lf 3391789) (lf 882798990016725028) (lf 3391789) (lf 3391789))) (node (node (lf 846763051944411276) (lf 900815587817930776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15638012041) (lf 1135039055815114828) (lf 15638012041) (lf 15638012041)) (node (lf 16175194345) (lf 122609640112210) (lf 16175194345) (lf 16175194345)) (node (lf 3342681) (lf 8560199070791429079082) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4765048839) (lf 10939367448) (lf 4765048839) (lf 4765048839)) (node (lf 352269) (lf 1116978477548437532) (lf 352269) (lf 352269)) (node (lf 1761367) (lf 1004410478438940684) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 6936642381429482881036) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 113260637044812) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 927841584031465526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8657838173) (lf 108858027065380) (lf 8657838173) (lf 8657838173)) (node (lf 17249050849) (lf 747678904554389524) (lf 17249050849) (lf 17249050849))) (node (node (lf 1677910025) (lf 79169937997840) (lf 1677910025) (lf 1677910025)) (node (lf 1663171) (lf 1117015860944044096) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 882808887433527356) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326265) (lf 1098979471933243428) (lf 3326265) (lf 3326265))) (node (node (lf 1564827) (lf 1116992771199516696) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 9298167937122211463254) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315699) (lf 6567671468958578475016) (lf 16846315699) (lf 16846315699)) (node (lf 3162467) (lf 882806688208945208) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9739988966106397196292) (lf 85767007789084) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1974447) (lf 1134992876326453276) (lf 1974447) (lf 1974447)) (node (lf 8120967255) (lf 1098983321835044876) (lf 8120967255) (lf 8120967255)) (node (lf 8389566525) (lf 6272640659568023879692) (lf 8389566525) (lf 8389566525))) (node (node (lf 10805715085) (lf 1008926176385433690) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 9150593966940080570422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 860280998456541222) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 765693306687799316) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 1008885487811264528) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 8043744296414825070664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 122608700588100) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 1044946171204288548) (lf 3260741) (lf 3260741))) (node (node (lf 6509830161) (lf 109956263641112) (lf 6509830161) (lf 6509830161)) (node (lf 12322848423038629232654) (lf 860268901815189512) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980582645) (lf 9002677715489687502856) (lf 16980582645) (lf 16980582645)) (node (lf 3506545) (lf 7453376426261984362564) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p30102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7c1ed42d9868a0b6216ec34505b90b7e1a282de862f0d0c18b431186860c42187c343061d08ae109822a84a70854129444986c211221c9c35d072511ee26c847a88f3136423c447789b211da16bc34505ad0b6e1a282da8537085c14d4255842a09521cac35d07290e461ae8390871b0d741c6438f86ba0e3a1efc35f07bd0f861af83e088e71364239447589b211d2256c4d7095912a626b84a8894f135c25344ab89ae12aa861c35d21b5417e10a90c2a09b13648265037868a417a407c04f206d1c664078718a1db11347ac50eb80860daa874d0ad06d5439e40185ec8eaf203c3ab50e1a1c217b2872c04321c717b41b590e18f02202286fc7151011437603280710781436e03885470729436610b866d0cce0a6a071c0e301c200ba1b5c35306d51c863bb8720a1af19b418850d5848e0c42869c5a90b4e14326fed0d31bfa06640cd8dd69bfb37f40ca8deaa1a737dc6f181971c75434635486b10d15433e26c8627070e11e2866c35f0b1214322a2c04d0f0d0c4e1a183128a8315142a086c2851f084414750cb8cda0c4a83cc6dd20f14326298805d0ab2431e04187f98fe21c0e3e887028e831fe43a050c581a609c218ac3430629430e2c480a904a5430628a8558a17f16cc2d7850ca17b25ac05a8a62a177123c5c050b9890e12042428b8e9da705b40b18e5c9d8f3b1c76983e71d9142de1d4851506d53b4e1f58ec79da60fc476350b59c32058c77c50b38d6242c63538656a15f00fc1b6c51b06d91e063e887808e2b1f4438a50ad8f061c5e3b48716a15713ec27e8678a15316841a080d304dd0d3e365833b04020ca41a750a78d9a0d32852c4cd0daa1382326c35d09b613641ca46458c8a193436150a382c604b203cc5cb021217bc03c82908e9b204c3a650a18b2e16645dd509f82421122163c33f058d427637f877aa0fb0cec83e509b80720da284cc09f07b9425e0c1817f07b942563b59093903e1d020cfc4cd09c2067c3ea871b90321c6a848c5bd0ff21e7a066c6690cce1432064c0c9002a0332847c09f07bd42362c283df07b6009c337850ca117072407750898cd61a42843c175094542162d085bca107027c1f050818cde1114254507f899a080483e84e10ee61f663ed87d8a0fb08041a846eb809a1bac017507b868619d483cc5a70d85139626a84e4a0ef135c1a186770d8541d60288374a0e7157c32741c18bfe1a3a0dfc1bf03a20702838c517043141be29a805f070141b604087ed8e5a1bfe40a86fe8e7b040406346ef8ef61bbc3f6873c8cb319b436146558cb21aa432a506b8dba1a2a834d0590ef10d961a98364a0cf13dc27883b50721419633e85eea0c3011c830506386a60db2830c0fd018d1fd640687f481f306cc07c80c28cff19fc2f746f38de6201c2f7505f8c56055c16d47918f22204c3bc505581fa0242829c51f00860db2828c10b025d4136315815708ed41261ac85c9021610f2823c12f20731cbc389c7f70e2540d632086470d853dee02783749e8719ac2544787813a030a3c2c35f0b1202a41ef46f78a261bfc38186ef0dee20143f885ed0e7b13ac2ac47358cea0c42375c113022207aa03cc74d1026200a003d0550e69000e03d807901aa03a400390350e7a3d0c2888037006a00c4063809f1dd63dec7748531208e1e143c386eb0dde1fac3c985570b32000a7bdc3ad013e3bac77683eb13fd3d0e81a873d006e00c406680c7036a027404f84510d2640e41d68f7b1e864124001504b89b616d42084f7b8a221e443c986eb0dde1fac4018787208e3ddc8298f7aa0933d0c1f58f69207709747a34f439e8609747b2503993fe166c5065035806e00d4018873d206a40dc77750358e7a00dc01880cd018e06d404e90370d2b3dac12e8f488d271a4c35386948e7b00e401b80351dce00c406680c7036a0274004cf6104ba3cfa001c009000640e237dc6fb0e791e363e8878c800f034c03d80d5007200dc01980351cae39c40038e6720a240d482584f10a2200dc019904d0dd618d4824867d1cf1001e81a8533000e1cd439d86eb0dee1fac3c690472075417635285bd103a1fe640f87f8a0b7204c3c850598dd61e12003c007000214cc10f50578f0a415640987eaa0a719f431a903ea0a3114473e504fa07a1e4a825c511006e00cc01c8e7106b600c4004800106ea0eb47398e790a620dfc31a867d2095413601b8033007239c41ad800900061e143c890471ce601c41d68391080e39d48268e78a097412c3c2504d8aee0fac1e7475f8df61d7a825c6eb20931fac401903e8f5f1bcc3d7504780120004822c53106fd410e2ac90418dde1fb281fc55909d6179a81bc527206d1d3e379874ea07b1bbc3c3503b807200dc01980311ce239cc1ad83ad06ea143c29485590c6a39f281cc577079d40d601c8037006600c481a8e71206e39ea39bc8150e6d40de1ad83b906e91e6637b8798a06b39c42938e7aa067204c39a50318a661562817c0f3205b1f5c385c7fd0e1540ae0a88155005d40a60a9814f005d409e33581830951409606980f0a0470cec1a740eb816a03aa810c1d303b606f280fca19177212045d5501d87de0fd47ed501b87ea3faa80cc1d503ba06f280bc63d02da286280ac06900da07aa1b3c35306cd404e8099015006600dc72b5015a02637c401e8dd6a02700d401d80411bb1) (ReplayFast.packedGroup 6 0xbc14a82da8dd7027410a86eaa3830b9c0a28615059146de8508bf10b362eda85dd0b9146a281c2418a24a17342e485d8bdc940746dc50151bf891612244db51b7891646da8dec15708f546ee25889b8940746e45c2848d140546e623f8481141546de244847d1451401676383ef07ea401208fc48d203d046e08f811b03d52a4e25d84bd095e2a4a8dac599147546ce21f8472a36346c425d84bf135946c650d84bd137146be0c0832f036d46b60c08314a35728f42588a2ea353088c13d50fb84021dac87d51a7863646961209114a34708048d0c241063619940bd90fb233f0bfc8cec7630ed945ce8b98368a337080487d51998cca05ec3b082fea32f424c3b58350a11707c4386871f211545068a0902da05a03ba392c72501dd465602380c2a32710fc23b50c583e243140ce519180b608828c7c58704a546360fa9140a317462c54b84c11771462e25f84bb14f946260248090a30f1e8c3eb518582ae11e2564c0d501a62b228c1c6b1095146062408bd8a2ff06040dd517d831612aa8bdc7230f4d45e603a80f0a2ef41043f05175887e41328b9c55922e341043bd516f8d6e1a428b6c049211a00ba8b5c32722c945a62a1839288c71da40ba865d039e118c25051678e36068a88cc251049a162488c5165a046068c38f8772a2c703540775161a25a0daa89fc173227d457e0be817f005d44fe192913e85a307ac168827a8e4b1c2c39247a18f861e828aec17d026a06ea387c0d30f4e1c3c3a590a904be03ba8adc6a90d621a428acc6cd065244e28abc6230d8545561e291538b4a10022edc5db0d8545462d2826ea29f15648a6d0410e59452e33a8314a29319b4348514782e60c740d1510f8656443a8a2d0e701dd450e06980eea28312fc36584e0a27f197c17f513d900e1db289dc66b221944e60fe80b9223544de12082fea26b1b7c272513380fa03c284dc201213544c60e4911aa25f0864896c7330f0544ae8498706a25319941e284a2a24f03742015125a10e03ba891c677095943e62cf90f8a243035420183a30b79447e069911aa23b0134062511ba04643f40775119831a12aa88bc721103544560bd866505fd444e38e80eea22343f4811510f8d9a408a886c1830955442e2cf8400a213151c1c9510782ea12e432e84a2a20b424c1375103831a19dc255510183e643fe36b9022a1fb1c343b9502789b210fc81350fb8db2408a84dc6d9213543e606a8400a1ef1fec2de50f582e6068a879c66b09551a5e34b9022a1e31dd440050efa10e03c2873c79f0e0d43562d28270a19303c484385bca18b03cc38ec70b0e3942de3d7877e8de31fdc37850af8f52439a853c65d0941426e84d9022a1470d3484dc7730fb21382817c1ff017240bc270508d80c2018c0f5508ba116068a3f4c1cf0fd1421e3878800a0ff147c87148138cba204a83cc0d501e141ce28c8684a07f144c81f50718746432203cc21100f1067e0fa819ea0cb00d485150458a32419233fc5210cfd209e19d907e81d707c40754825868e4352411c3f5215d208601c90b6903f19a483c48198682431240bc33b214d0db61a9836c902b0d4c84d4813899e421a406c35520891ff6106907081f3011c07c47db86be42323e8c61d20e5070636d81c086a30cec1a8426f868209ba1e9c35707a51f160fe902489c31334270437b86aa0dea1c0c35507010b2619f82c88443083c110421f841e087a10ec20f043909c61a0827084db0d0413643cf86ae0f3a165c33f05950866106821885230844148428d84220a321a6c33b06990d2e19d834a86930cec1a4436986a60da23bbc04306cd10ee1ac843a86fb0d541be437f86aa0dfa1c1c355070510de1ac843688730d6421c44a3899e128a200c4d308011c8e3bb87228eeb1ddc3ba47598eee1d623a5c7770e951c3e3bb870e839f1f6c0e7471f8fb61c7a3d2c7db0f491da63ed87c48e1b1f6c38640118ed20042399c7690e651c163b487048ea71da43a946f58fa21bd23e7c7d10f9d1ef63e887bc8f631f443d847fb8ffa1fea3d1c7fd0f451d1e3fe8746900f206440b47c390321f0a3b1c8190ec51cfe40c873e8fcb207c3f246f9903e1be23e0c81f0f811e7e40f879e8ec3207c3b04755903e1d523fbc7f7100d1f363fb87cc8f771fdc3dd475d8fee1d723e5c80d0f951e5640687948f7320543dc475b902a1d6a3efc8130fbd1ba640986e88f53204c3d446a590461a9240ec8270d491fa641286a48fcf208435247e5903a1a92277c7e509dd1f8e3f184ee8fc31f8427747df8fbe13ba394c7e909dd1c9e3f384ee839f1c9c0e747258e4a073a391c729039d1be639181ce80231be400846f58dea0042378c6f100211bb637680108dd31ba400842fd867a0bf217fc33d05fd128626784a088d3134423443ff89a60ffa202c4d308090ff626983fc8807134c20143cd86ae0f321e8c35707a10f2e1ab83ca887b0d6421e50d78686435a7a1c4d71e85433610a90cca1970d0c865507d8db241f284bc35f212d42661af9098a13f178484f508386be420a829c35320a5436e10284e4a0cf019c833508f86be423a837c35520dd41d61ad90749ef70d6c7bd508189ae420239ac3430e6909ee1a3827a8823136c208424d842a0932128c21504a1093e10a824e86eb0d6c1ba44a589ae12921f1c35f07c50f761af83dc87b7)) (q (ReplayFast.packedGroup 6 0x330e1aa8d2306ea0ee46c983970d6e1abc0eb81df00ba36646d48d49197a30fc66185310a2618d42ac87eb20b220341c083fb08c232c490b8c9309ca32dc10885cb249a1f7c2558575211d352602e8397006a058c04186ff0e5a494c01a8163247e352490b8d41247a33ea6e2c22d1ab136a61dc8d99072e1abc0eb844b247613946e2803500ba058c04186fd20b21ea46d48dc108c2042c6ddc38109d610ea6d4c531101a0e041fd8461246636ec6d48469078a11fc5164dc580ba32f4658853108c20e043c7873324ba32126ccc6af0d7a331e303864e8f6b0e0421d87598f5e1e2a30cc517229e1ff20a6cc492472367c60e8ca7029a48e401a85fb020e3372234ca2f095e28d20a6cc492472329c0b180351b3e1af40f284790d5e0d143278da50a2618d451489df13f618640a684570866485c2348d350f6a1d6466391c89b27348c1ba822f072e48e435b86af03ae077c35e8451089a193c25484e5249e37146cf8da51b32364c28986350b92372491c880b0e66497466e524d8a2615643f787f71b93179c25d84b517cd37160eb86af09ca077c35b84a90d7a193c91c81e508f237146e48dc108c249346e084611ba637240eb86af09ca1af491c81e508f21adc6ac8cf5006e0aa492a868f1ad212343408bde9b8b017435786bd0c9e14c492d8dc508c20e043c7873319f6497601b87fca4b714c428986350ab21fac82c880d07020fec23092331b520f1492cca2f24af12045f3524f83ae1abc27281df0d6e12a435e864f03ca11e4927525580ba020c37f872d1a92494e6e98cf50a4208626a4c05d01061bf482c8531247e0e042308dc481633124691837501620eec2288231089a3522928c7ed0105352635786bd0c9e075c27281df0d6e12a491c81e508f23524927cc1d186630e46168c290c6a1184926cbdd095e2f626a4c6af0d7a193c0eb84e503be1adc254923903ca11e41a1822d1ab249346a4816d13f627a451a8a2f027a12bc4db831d213535266a484611aa149365148bdd16aa2f640b686d9095e209a4c8c487091a2642924c995125a12044ce40b19892348c1ba8231072e312491c80b1197a329c1dd8bff0066490e921816d045a3262921c05d0a62020c37e905907021184658844b198648fe289863520e102c6624822f0d7a312491c81e508f202c460e87018e0205941168c128e0302b491f8c3303ae1abc0ef86bd0e0230a422581b91872193c921470183ae077c23081b9135d02c601d8c49072e02c40b1924900ba020c3808713017a04c2925c4d301ba073a924d23919b9491e0848083248b1c04389812ca48718d44db524192360b9448e40b1872e48e41a28347248208ac02a80b102c600ec04191dd8dfe1cb43fe40b180760e5c6cf81630162020c27391dca4830e5c29692411b3e02c60b1805d06aa00ec04186fd20b20e042308dc1242e112c0588d3ca48313f401d8397020e490439887fca483017401d87032073058c041410786860d140b1923d1a6a0a6c0839038a47b042481c4d23a4720d0c1a283470026005400b803100a2012c0278371045613ec27e852d0a7a095414d923d1a46348412c8cdc9a470d0c1a382551a46321412c8c8e9a470d0c1a382551a46301412c8c0aa47f065c6164d378b96486a691c35506860d1414d834704aa017492083e11a460fb404a8cef1a6e0e8c6e44d37841a01741aa8343068a0a6c91f90590dd20e04085810908be112469b52418d5e1af491d864f248602c467a924119f5490e35786bd0c9e34f46a092418756058c31a8a0a8163083408480b10ffa08642908dd281631cac39886e90e2a02c4097523d86860d1c12a8c7918c22fe4622923d074601741ef87fd07f61cac82c880ca47f1bf405c80809a47348c12c8ce2a47b31e461f8c6118a6319c5fc8c45189e0d54108810900ba025c3fe86f50e6148ee35b81df089612a291cc345068e48de2a38071045535666ac863d0c72374a6accd530c6a356291ac56b0c9d48ce1a2834707b60f74918c4fb003a08aa917c527077241d2916c09124570074062522982020a0a913c733043148960b68082a447101c3c252218a620dea90fc0670725487604b857f07a1486e31a85eca42306449084a9f953e0b9c4de52198206024290bc343068a485609085e105350ef61de921380960dd2908c67b066d2b965b182e715c9483e1a3920d8b860a0a905c74b103948261a183472409331e2e58109198e0a3c3a8874d0e2a200c09682e90bd9331e17282e3025a437c2f64c499892331a903c3a706d533fe02287fd0e621e041d2836a98930d0c1a3825b04ca33fc6249205813a0932901c3ab0ab940e609690390ff948061d1853123ff01741c051fd808204b48fdd039043147e602291c6a3ef14ec1c951f58b9e043c21d51f382ca04b28f8c6af0d7a195a8f7c7f70e5d47b619e865f0fc91d563aa876aa3d71b5c88dc1fd22353bf63ba881c8bbf01140208efc8bb7177c2ed51e98a523dea2fbc5f70c1242fa8f3c4e523cb1aa423c51798a9645e41e0515381ba454a8f1c3a52181478601b852123bf020c8eec7ed0431476e0c686770951476636d85ff0ca5475e3718652a3ab1b8c86d51d3a1fa0d428e8c1730cbe0bf28e7c6cb096213828e6c6e309c9472e0ff9162a39318640a682c8a38f148c1b551c5891a12045f151c3a052) (ReplayFast.packedGroup 6 0x3512619d2171b82042c0228343068a374c2eb82a10536354c00b801f04321cc438a8781025a0dac0b08397012230ca6a8c017004a031a614c045242e08e410c87310e2a1e041b583970192064482881311aa205846149227808e024482ac01d018d361e023922c9b03005c01280c49aef011410c87310f02418c65bc3f1196d30e633f8c39020230fa61ccd77183219fc69a8d8108b602c402280e904321cc43818d1d0e2a011407d921706860d146148c390216175c097829b0322415222dc5e3242e116a6c0c0b1008a03a410c87310e06347463c823b17f135de60c80450cfe485c0808c6d187e315c6a282a118fd3576268843a994314ec9184c198cfe34d490b8d8118b635dc6508041241e30646a2c2190b92042c39587310e5e1ea438a87f7087604b424385ec983303a402080b11b0e0a846a282190e621c0c68e80fb1831347602d816100fd19fe69a81150a060a8c33f8c5b1aba48cc12b8d1c8cff011433f8dcfa44e202a33fc2a3022a0a9c6e792390cfe08ec6b449bb85ca0ba44dd467f8b8e19fa91cc23b1ba548ce1a183471961373e08a85c7054e48cc02282190e621e0483185ed07e2373a919c04504321cc43c0829f022a13d427e836b072e18bc058821b047a48c62e18572a3bb016c04151778c6e17b269accff1a69415600b80250202031269acc5b20aa1ff40208ca124120a8c69a505598b60d1c397872d0fee41048ee8c1920aa16e49185055816214cc1a183450aae15541cb91771b0e175c14d801f008e4152918c0fb05054776058853300ea1cb4820872f0fee316c8ee85550b7247be0808dc8a3bb152c058821b22ee361c150823ca2ef485c6bb86370b92351414e867f1ab9453e24c83d0a29b009414d5065874634826e4c3470505371604087f90aad36ce31e85589b53096c68e4c6798ce00e40198c5a98cf306401f8bf8983b313c60e8c669b4b14c42ab4c49843244b41b440b1989208c40584adb95b60b9c59a4d9f8a0609526ccc1090216364e668921719d1363601c836b213a02026b6d0590ef20daa083c24f24620932058c0b1020e35066a085170a2a33626a0cd810a4633d2083c0b1020e312269ec2b9022a0aca69acd1d04ae357208ac343068a045414d4d2180ba020a611c04522c208622c7c58f0fbd041e0838d8119ea08bc61992391b3e0e740228c231b660f9c89788149963027412a4c23983a096c6934107820e32c46908d35045e308a69acc1d045e302e12d8c0a9a430f0c35b83430d820d141a38d2109f6162c115801d049934861a1834704b6093c1178c0a9963041c1178c04820f48e40838d6d19ba01141d48cb11b1a0f9c1b487830e661ff2658d239183a096c6904107820e336401c85310746017465887f10ab232f41b487790f0641643828381090e020a65ec3f119dd32c601c83a319331e041b541078a620e8c02e8037020e1ff260ec343068e303e2c480a904a9041e39587310e5a416438190410702020c2438558816302c41b78c490162143c2938529068e0d14278822b00ca0d0c279801d09ea007c14d805506860d1c12a9239020e30e460e8c33180a302c607857906aa14c41cf8635041a172c380d1770ab1041e91c86bd03ca11e40838dc50e0123668a685568e030e8435786bd0c9e0d0c1a28b8511b22c4c57884610e0233d46e08d3d006e113465e8163248d1c061d0835506860d1c12a85310ab21fac3808d411a520a242bc87de8e030e8429885590fde1fdc3808d3719a11c061d085310ab21fcc399925c820f367c66e8d351b4a00dc2e586350bda47bc3fe40b1989248e40f286bd020e11e464c80b120ea3dec1ba804b183a2ffc3808bf88163312464c8107016232c2661cd49174e047c5084cb1877608b461986af068a1af432b8c130c7a329a64cc2311891041e0588c49020e3262653ca1910bb330c57d41079b260ee435781d70d7a041c228864f09ca3522083cd9307720e5c91c8d9910ba485c65381631962058c35786bd1b3e337408385d70c9e369431a8a189963485c02e8461010637048ee8ce8994f32c42308ca690bb21746ccc037006a321242ed2391b260ee46cc8461072e21749218cbc90bb01741aa8343068e058c4f389c110ba020c37f872d1b5234f408486ed0482024c1268d269b5348fc3fe8cfb089633a26cccd9f194e337469a80351b31364e91c8343068a0d1c83a83750026005c018822b09fa14f414d8d931b3e329c66e8d351b33058c91e4d9383ae1abc1d089ff090213945b74d598e5608626a4c45f203e11fc2438a149a4713ec1ef4cc385c60b9c5a14c998162312491c81e5068a1af41a38479193214f4115801314220dd42b88cc31755326605886bd189248e40f284791422058c0b686bd189248e40f284791932284466182f71755330e35e8c492472079423c86af03ae12342728ba699331abc35e865719322eac2288d58829b042469b90df20c902c66248d2306ea08bc05883b90d7a48e40f28479072e1abc0eb8d93029a330c5ff8c331a9230e4225923b185213943038bff0216118461685311b32303c2e7843b0f5640f41bd83fb2466308c24c8a2317b212345ea4d99985a2ffc0eb81df05420a946098c17037618f40b28199136d352629885130c6a15643f587ef0f521fdc69b8c0f242e30a4230810b0b9210ea69bc5131a6d))) (q (q (ReplayFast.packedGroup 6 0xf741ed80250a0611221f1c4d709b602a42c483e29bab136426d8397074e0e3c0338c36943f135426d8a1e9aaf100c34c84e09a7f1ab426a86bb1a7d287e50f847f144134fe3278d4883cf34fc6e684d509ae355c4d881e703b207846ea82ad0375375669f82ab03cd34fe69f8cc11b9a135426b8d57027a26c269fcdd51b9a135426b8d57136206440f381d903c2048c0dd829d1a7e33e408480410a42049e8fd8126a4db136426b923aa4d70eb422a526987e6418a6abcd5703cd437e09690df0bdd355e35a86ad0d220aac34541e78d6a1ab40f3868b1aad499e16d82dd052e4996114850c9aaf373426a86ad0d76079c3288dd51aae499493386391469499e25884af1435499626b86ad0d76079c3288dd51aae18e451741e79b9a135426b81e70c1a26c64d89265145a12fc5185265896612e451b41e79aae37340ec81e103ce46ae09e81ba83cf079c35d84d7066a0a9416d91ab13b227d41728607145d46ae26a84d7235627dc4ed82e50c0e28d28d5c4b113fa27841728607235549369268db6a4c703748a8526189b2135c5d284b11759497e1f6819714e9496e306868aa4ab011467c50ada15a04a2929c493249f1ee43bd524d89ae136c84c83f518f949261fb8dcca48f1b5c2cf81fd248743dc1a8523f8dae0d2a87bd0f70ee144f689e8684a17318bc26a84d9091a42e291ec117089148ee1b0909e989b31948618c4ca473019c1c751658dbe436a898c4c1016e07c4364832b22624592919c677031a0c528ddc32b064a278a884c0712211432e19890ca936326c48dd89b2a45b1b8432b46598dba196290dc365242345c42ab4db3874a14546d951bd80a246f24c8c991249147ce289921aa37b10cc22b514f85f2094a862c05f043d414e04a83ed229d374e29d83909b831d6421b4da98cd612926ccc5e70b2a154a6bbc58907c1354e299805b043d34b604a85771a59351629883a300ba0dfa69cc577079d34d629883a30ab134be20d83909a5b0fbc1e74cb787ea0da264ec62b2379324e27984f1080e0e4462cc01d07bd2bb601e80371bc919fe6298c730cfe113c636467f8a46011433f83f10d021c4e85b90628cff126412d8c1c825f05ac22d8d3515da0adc6098c590a4601143898c9d0432042439887150f0204bc1b58191072e0e9c33f8c168e27011429182190e621e04831836b0e2a316465b8109025e06440cc8397074e1c4a62cc523008a324c69782190e621c543c0836b0c0e316464986af03ae077c09881bb09ca46fc647c48f152d31660cc8d3898731b642704c1384c63162576cd3502d6116c57682b50a4601146478523008a345c398878120c632dc0228d170e621c541a18c131a5a35140c88c389a8b05940984d178a46011410c4c138212148c02280b10e621c543c0812f025a0dac60982bd1a2d304e0c88397074e19fc6094d178d5e075c1a284e5091e122c3038afe991f314c61f8c5702120864398871523e52bb60b5845b191e314c61f8aed055631fa647c16b08b6482464782ab2412345c576825b1a512bb60848aec991f096c6474d1784b6345a69ac16b19d3316c9048da895db172c5764cd18a42172c10c828f0e9a1caa576c0410a422bb410c4ccba21e32f637c876a986707cc8b24c2d82020322576c3430e621cbc38a87f7025e48442f7491b8a4633fa389c67f18591a0608785cf0879125e15e82ea85f71dd4408416b88b63364622816b0e26334448d8c85092e33541568cfb0b96147c66b8aed000a1a042f788090f02418c09e8cd705f6335415686b706861abc0eb8cef0d1e139452984bd16492bb617d85cb05221d344018c32923733440eb81df02460adc0dd891a95cf0a443a9872893bf1b4c1a8491b99ae482466582fb0c1a0d0c48d8a530652292248dc343064e0cb4587471388b6334466c816b0e2633523d8c3f106d91c4e1a182a90556321467d81090086172c3d888090e2a04bc0c88713066d1ec68228cee8e271adc357868a82d7146c6688713190a246c05882bd05c21abc0eb83450d7a1ec467d865309ca18e40b6816b15ce2bfc60282b30db20c641a28ae7068e2a8462280fd223e254a3d8c0b1057a1abc0eb8345089e33a427285cf021e05b41478c050ea21ec421d848508c2120466e83b515d9246e64280b1057a0b8435783450d7a246c0878ce9089e33ec329863913bd274684e80829237321405882bd188a040469a8cbd19d200e42e7828f0ea21ec421e8343068a04f44e789d1123626940bd831d218932f605882bd1a6a33a42e7828f0ea21e0465e4d3581620af42278cfb0b960a3c3a688030c7217b2389ccd10212010c0b2812d0e261dfc65eccbd20c5338e275828e9873183419b467f81fa361a22dc343068a19fc622845b19f6175c14d8c19802e009439e4497a412332a22dc67f19b230646228497022a116a619c5ef0d031a0467744978a0648cc66584971b3230ca24bc5032466332c24b8c33990a0a8c12e8cd6892f140c90b8ce90b92125c4048c330bdd125e2e48496986719f46774c29876615ca24bc7b10f0210f4829849707ce420c6714c198cfe146c66c467f8a3a485c1a183451a6a19fc60c8045187230a46368c3f021630cc63f85d705420a6c62b8017003e086439887150f0204b41b58161072e02445fc4c338cfe116a614d2171aee30a46e08c33008a) (ReplayFast.packedGroup 6 0x132e46c82188467010410c412d8e9a08443ef82910aea453a02ac0550a6214cc096923d0c6a1aec2a586ad0c9e28a202ac2330a6614c42658ca50d76152c356812d0c9e48f431a880b0d6a135c02a8435189a0aa409e8c371b0a1a3c31d8499170a2a442608bec899714c4299812d247a18d427384eb0a9608cc21a8bdd089a2f22119c5310a6604b491e880b02c630242a982330995154e31a84e709d60e94872412d901614c4299854b184204b464b8552825b3084655812d17b91c4637f8710825b14cc2988c090756139c2a5803704321cc438a87030106002c0964cab901614c42998232825b154c020812c992f058c60482339baa08cc6854c218996139c67f8bdc901714cc2988caf194a325c2a58cab17ba10d402a8c4d09ce13ac67f84cb186e18ec228923d1842200c40587a90e660864002843d09323612657c54b19562f7421a85330a62325c31e84e709d6113c226923d1793132c0228bc8995714c42998c9702ca1aec2a586ad0cae18f4514c4d5146a136451484d7145e35242578d84994b136426d8d0f2186365a610c4e709d645da604c4d909b630848618c08992f136426d8d4d2186340a626c4d909b63132648c05b0ab2001c10f4bdd89b2136c5ee4c89813a094250fc4d909b648e23ccc7050f1d15e602d91de8aa7114421ac055188634240f38435191208342bc8799198a325c0f38a1f0a2e0d5c3f0904100aa310c08081e71912145c50f84d509b610b431a85b90aa51e6664480551886079c3078799194a013c61b8cbb195e0fac2258cab19691e6621a851709ae136c02287fd0e621e041b483e7213232ba2bcc5770af232bc1f18c90886b1e6421a8ca49957126426c84d706ea2e9423083ad1955342661b8cae99db027439e4ce1820210b264bc4d909ae17242e58cb52476325a667c1010f0d332608785cf15cd0156132805507c6097c667458d8b1a154a660c3a522e51e663cc839b19553236141822d04f530f68b8836a980733b43bd4bf7875220525eec5330a6233248618ce097930e94871479989b2136c1cb83a9071e019c6014055815a07640f08cc100aa32ec65781b90f31287e26c84db0a6614c464690c319551e661f68cc503ce1ab426a86bb0c9e18d450f870194fa12cc5dc443587560e7c6018dd519550156660843500aa1c043cc83ed0d5a1aec3278b8589aa136480f4a1f89ae2eca3ccc4351982015438083ed089a079c31a84d509ae371c24c8baf09b2135c23f8ba48e03079c6dc87990c6a1c023ccc6ad0d76193a380c1e7089a36b4380879907560e7c6138dd51b211e6626a84d9171e46e45c2470189aa136426b83ad1b2211845ec8bdd095e2eaa31dc4d909b614cc2988d0d218636422bed17b080115ee24c835720a61e5c3cc87af0e4e003c21e44cb89b2136c29985311a12430c6b8449da086201202ac4351982079c35684d90d76136c32780551aea362c31a84cb1a12127424c857b1af60e5c1cf91e31ae213f41c6457b8a66083c31a851306ae12646bd91e3143e171c38044cb9b1618d4289835709b2135c26d90c31ae214c41cf849d093235ec1b0909f23c634cc50f85c704221c0224ec4d509b2135c5e443c9893a126c3f440558d763304356864f086a079c02a86352492368a02ac1e700aa14cc298923c80ab079c1d2803f0a2a49a43bc905b1b7237343bd90410f061c1482c83530d761ab432784d909ae368c31d86310c7a356c22991e309fa01541b0909f06ee350c10887df0792345426590b90466348461e44cb84660f021e4c4d509ae41bc69f847f090e0f24516405597ee40cc0f384d90996136c91e8da7041e1f7c2bf857b0afa20743a5838d0c9a0ed402a8c3d0aae0204854821ea493145427585330a6248f401f90e124d148f626c84db1a2a430c6d34da3807e14541a984d509b2135c6d18db924d21de482d8dcd08a60d8484f8d4304221f7c50f8bc9a4b22f6250fc4d509b2136c1e48bd11792120450f51e389b2135c91e4dcd89b2135c27685c720a648f46e34da3807e1454934877f0fee114c28a84d909ae045c22485c70f6b19f42f344359982079c6d88dd1012a144c6c287b5086a35fc1f490630ef6410431a91e2886b079c6e885130d5a1aec2268dbf0c9e18d421a83ab073e30c46ea8d9c886b36141ab84d509b2135c26d8da308c236748618dd51a2230c4107805b0ab21fac3f886e90e0610d492b80829b47136426b84db17b22f241e28baa8f6b36140008005007e00cc6bf8c31089a37546df8d9d0b9211841cf87b49b0b136426d85330a6234448618d9c99cf09cc1154cc19982339a67cc4990d0133b6820855299cf09946444cc1889e114426a84d909ae339c6bd8d751afe12641f78cc099cf339c1328cf299cf0d4c411877920b633b41328ce699db15dc829826519d933065d28baf0902284a63ed0b70d0130de26b84db2131079e6e68c3718fa1e0c3998cc119f2079c6c28523043133060f392551b0931f60f38d851b4649541b34c3783ce36141f2924c83cf31f40f384511982058c61b8db78a5249ba69fc05f0a6a0dfa63ecd3f09ae136c9248c7d213236dc1f58dcc9a7f079c35684d509b21aec3278d3f023e2e9a938c57707d612641e54dd589b2136c93846f38de61dfa6d1cdd50732368a938c06707620e3a937c3bb242547ee26c84d709b6)) (q (ReplayFast.packedGroup 6 0x1b5c1a84b5396a6121c4fb530d88f242ea42bc2e505d2275242ac85505d2215a985c32706914c261ce8ed0a60f084c11e5305827a0ae2981c48d091e2cc2980c1631e054bfe3008650a5fb14cc30c5293a1e243fa933c2f12546499a932c2f12546055c925929324c94bee24689fea5f329ac24689aa964f4b8c0fc81f31365293e593831f0656293a593cb25063a2a62250c65d02ea12e42504a47948e0b8c4db4aff946a2bfa56cc9e905c62b62456c8ad10e12946593831f06562942593ca9d063a2c9a581ca3d05c62c0a97bc4bb09c14016260897e9d8f3b1c1fb9004a5eb017c11052f3827a06fa978c1d309c9233e36988ce958f03540698ac6a5df4a3c85d48a5914a2d12976c1f903de24ca92ac5fb0565490602f925492a7011c048494d92a6490417482e71299254e4b3892d05c6254a201c6cb08052b3e2408ace959b12342438acc822f045c22940c58032009c06249a593520b944d249cf93c60b944e7485590ae0b9442a48cf8d8e2d82456c8cf05c622b2975c48d091e235246dc8db120e122c437434d8da60d32974ca5d16160c945b052e7863e292a924d24925d24b9c51952e9891a121c5ed52e788fe289a972c53f07292c0636886d316b927764ee82e513f12b965808ae4951f12f42578a8ea5c708040fa81fb13514b866a191c2a5bf4b7c1d283ab1c694b7e7f783a71c794b766d190baa5b7149c95052d98a7e0e3296bc20709c94b5650382e9171d4b4e1748b7ca5134a2450a50bb940642ea947d297251d4b464fb81ef14b94b3e36992cd8dae2e4a965c6c10d661afc3558d97254213cc2db52c98d9a2fca963c4c109722eba962c51b221d4b0e805839d2011026e04d809903d54b0602780c2a57f01ac1c852bd8b06094295dc0a503d54ae695c8be108fa2e4a95cc48908fe2e0a95bc215042e231c8e888aea56b00741c852b382820b7a452c4b91679215e42b82e711494ac635586b924694abe3d28772a55b47b43b54cc98622332418952a7a54e0b7a220c44108ed4aae0ed8f42a3af0bdc30391d6a55311cc22583c086b308441ac52a783b60c5a952c60d19694a8e109821705b14a8629b85729a1316c4684529f85320c4a222c4451af517de2fb8cb4a5370bc4111929aa53b088c17a924aa5370a5c16c529988ee11cc0aa8390a52f0d841ae8472a52b085c1b085e10a194a4e14b82daa5233de41ce8f74a51f40ac23c528d888211ca945c0e703d54a265b79287891e2ee27f6cfed0f431e847fb51178cba05d43429117034128a60858a28a50b12f40d252838602093a940c293206d49fe0ab82dea4fb0174900927b8f3202028aad155102d49e60e884a8a2f745ec5c6848f17dd2c0617482e3160134ce1018d32a1eb0bc415c4d8b817a12f487a46ff828a362a376c6ff0dd943d60fa832121e9428e36c90a285931d5c164527787520e8c7b7527582aa08aa939c04520c5444e02e91131b4949a6245848d166949661b792578c1e14aa80ed01d1d560f9c75752558a6a0e0a926c3e706d9492e0ab82dca18b007c04848178a6a43123e1c1f30656205a0e1c7c30ed9069e18082b4834b06940e181a6a2e343048b88364a4932fbc51c848117c148f64ff8b2905d22dca8b5c09b22d548e60258090a457165c5a251e38b2e16645ba51df8c2a3bf28e8c18d062d46e686d80c8a30f016c88751858a66354c0038556a2531b4c0fc9128a2f7122c2468b92a2ef18540a287e8a2e7004c915516b835a030a8aac73b0f1a41ba8a7c3e71c1d451e8a38e0b073238328a3c3a1074e3dba85cc015217144a68e087550699448601a8e0aa23f0c1412946618cc20f42889c7f901013df611182dc9ee33df47b983eb1ee13df61f383f11ef9443e01c910e876f0edc0338dd2a21f020440ad09d102943960c083129d7b3af41f38eb89ceb39d47b883ef1ce139d61fa83e71ce9438e04e80c6a1730074048509f80ce0e42829d21106d13326052825086b30d646644cc18a2a330208fc4dd023d19fe22d867e8f6b14643da504783fa447a652c4b31949410e07d9194984314546104659868619626d9c5331b65407e1a0924a9fef03748aa4fed82f644a27f5c1fd228536e62918db89a87054c6a14dd5864e4402576c04515d9373619291d09b8f07cc88748258cea2092411c353104520861a988209b7301141b44bf78a2a2fda6d3c51f240d368e31591849b2f14dc29c86c2877b149c1de4d8b8c2a0b1a201c4e1230e100a6c2c43f1af7060c2544d7180de0e3a6adc1db03a606e26a6c53f0721352603581ea9a87089c16e4c5b81aa0ffa202c0dd0b4a101233fc67f18b534ce26d80df03d5219e109835d0a8e0332432c86510ce143268ac1f303fa07e448b4d0f8c5e35245d3848d142123de47b8481120d343668683f107ce3fda686cfed07d63faa685c59f01aa1dcc3b8870d0f4a1fec89080f09a1316b42864d0383ea1b648b548278db2209a67fc0d50b3e100a662c09d04a532d635586b30d1532be36d864e9957181c32a4ca582ea07d40d14a3585ca0b8c51a4c9783e602d406a9113228d31362e5828e98430e6c8754a2582c62892604c4d909ae12f42598ba49507135426c84d714ea2a0c2578a8497bb12c450d4bc98baa11225c2c10b23f928a6020904704312366139824c901700041b5463b8fbe35622a9c1010a89) (ReplayFast.packedGroup 6 0x34ee12680a12575349630086549a23188432b4cf3918222f4017486190c2217c0174ce98ac2159c286467f8cfe311266cc50109f215ca65dc2671cd931de194831b164130de29185171fc12fd62cc859b17e930c627d84f30ae5287e10a934a943b15b437082f50cad0a5614a82d691b3457c0db474d99b233a41328cd8876f101c1db463b8a0645322bac5330aad0f8e0fc81fd12510db629982bd0ab21fac819874d0442002c147412d825a33ca148c461240104b61b68db1052204b46bf83e718910db61f1836c852304b46bf8397052230c450f8d9d073608ec0f34291872e136426d83a9073a079c0c58d9c825b0a44096844b1b7e14a426c84d7186e013c6d8837524de11441d68c31197636740b1857508c2288c1e28a108aeb30c42258dbf09b2136c0b18461143904b6096836d84b63492096c12d0523099463b412d9ba24e9c9368d6707c636c41ab93a30a4202741b685751a7618ec3a6812d052214b489782f911b2344231dc0410a4235622bac09d00820f8c6d8835727461484106830104a609342ba84fb04e6344431d912f89b2136c02a853503ce36741d7838c86db35fc9d38dd100820f8c6d8852107ce44bc1b64dcf8a42373c8d053a79ace32ec1328c77274b02740da81012239359e1318d66a4db042c084926ca747172c2e4926d9a7649b46df443d8b9210f29d0c183040a06ea9cfc61f08e54e7630185f50a194dee1529036831714ec1c641878316061a570c04726f5276657082e905ca2762570c9f505ce2b829cdc66f0a1a0f542554b51899e13445a882e914454e662688a748ba7174c2ea8d7aa72f063433b83129037206c3ba9022830f061c0175395887e492c8d984750d62189c0ed902b0a1a0f64256539383ba12b2891c18d224519be33786730a194e4621f8baea71f1d641be50b78a3e42da9c6c3cd032e1e5c3e684c4a7171ccc3df457f887e2e6a04bc4d3099e025c2bf83d2a713134c26784d1099a2f541c28bcca70f0a04064536b87964dac26153858dc2474a9c1c09f20c14e061318d5ea6ff027c06343cd89a6133c1e650b786d642dc9bec5c9099e134421b44c3899e1334261537b813e00ba261c67d09854de626884cd02c6124c9b787a90f6d4dde3ac936ea6eb1eec3c543cb89a6133c2bb83caa443134c2689220a6e71eec24943cd812a0f329b8c19709894dbe26784d1021610e29b6c3cd26d7416c3e45369a0b248029b3c05d06f9480e31e920287a315dc1e8534181ba4d02851c20121454d961a286210d8535de0548d76a6c701c49b25015866a1a4a7dcc019004e031a7dbd015045538767db8fb907463872948ced91d9e0e8c1cd8deb24723b2293bd36324ee4a429b2c54707214d8e7098e0b073638328c7c62708f1389e183918e8bbb389c1cc8e248bb317742ec86c28ba3174c2e886c2a6c307c419680b503454d7e3368316a6bb07f49adc329204504ce099813901c54d660fe831b2045435606e90d4a10f187430d850ca10b1b5c3e2908721094d5e30f91d88acb07f42b250c983fa035436b859f2191474e30f864e8acb474c078455f8abe159406653558db61a2a9a9c203037117ce2f98cae810f11b40378392810b187c23c4001810e00040425351871a4b649a7c5430d854d366cb85728af717242bd534b842609ea9a4d05f04f52f2622e8bc908a94d1e035838ea68b07f481147418b4209c43a08a358d9e28d29a1c24125d14d062d29153026209c2905c4d3068216949058270a67f474c07741278082049a99ec27b0505444688880f2a67716141ed53398bfe1a4a99bc60d0d254cd62ff8caea5d3498c8a981318f4a1d22095c131000a04aa527ca4f25d14bb636a86cb16c9481e01a92069a3b00d468e48cf8da2233a94ec1f725d91106311844096031b3c580529b8c4a4a6a946c62125391bfe17386fea497188c94651278b4a449a6d3c0391b4d1116337844495cf18ac92543c9899e0f22231c4cf08c515f6269857c8423084457342d1868e0b42999c60d057135362068d4c91ef23dc5de4f3f84ca3cea47bcbb7091a285a380c701176521be79f88f710dd3cfe79f8869090e23d279fc48d08fe219274bce9704ca097c79f4e979d2e096c7384e959e7a3a52998c58107b53cf6133825d04c639a274acf3d1cde096c74a4f3d84ca3cf20c7c0a5061204740c745b78a6e16da997c3851b454cb60ed84a8a657418c26193298f961df2624c523008a3122993c9ef09022cea5a9cb5316bd4c9614990d69f5f096c7d753239e76097c73653218a2e0e8c02e906c9e7b097c1338f3c9bbb377412f82651c054c7e6f3839b1bd94586291804522c13cb602d805d1e594c76154845ca63700e483f45ef8b9617ba8d0c5c90bdd281e50389ed13ca26fc8d08a04a197063486552fba5f62dca6eecddd04b637624ebc2e513ad4c6602d851d20db00dc83682189d0f017402d8e86a62f01046fc53158a3a086270cce1904b6381a971cfa904b63d4a968d23b0569182e305852a964f2c9c96850f785d2285256fc6d721ee4402525c3270636292a523c2e715bd26961328f5c8ecb26945234747a34e09043b2874724c54b4697192d0a6273b041328f6aa6230c8458349a585d22692065c019004e032a57fc24124c528d62a885bc93b728d457f82e913b522b60fc81f31355215642a88aca61f)))) (q (q (q (ReplayFast.packedGroup 6 0x51a19ec1e304f5051e13e817b028e166436f8507004e0f7c10b8215108623cc86d913511160744879935f1196240445b84b7192d051e0bd8599108623cc465891101aa4562062c0cb04fa032c062827f02f610aa062c8390196051c062833d10fa032c0bd88df01aa085405a8f3d23d622f20a3c17b028e0cf620f88e682f703942da8a1e828f20e4013850707be237c269859f01aa1ce40a3841d143d051e10b821324fe23840158021004e085400c81dd03c60b7c30886b10c42443418b88e910c2238c45886cf028e07dc19e866502f61fa239cc8df0b3e134c1028839042e084c10a88a7083a09ec0ee84e522ca475436286a711da23a445e83170c2a07f41728351255a22c220ec6ab21b5032e20e80cb245110760658283083a227c44c850709f2009c00c841b08420f7c212c3751d8d107644b88990e721072065c8990e72225c065889f083b426c25e84bb095e21dc450889d204e226c24088508197226420e88310172032c27c80270a0e085400c841f08320dd41ef8e971cea0f9c12d8e9a883b1074212889e883b226439c8897004e141c84d84bd097612bc20e887681971ce444b8fb9084a227c84d80cb1f72109444f8899004e141c25d84af083b228444e841d07be44ea39cc89706360ca444a83c711411cde25c86848d3b12f484d45a38d3a0b1a2bec18d11110f1e10b82150662435a146c5af04f505de369856482cf08140dc415d8b960e7429a851f00720d4c02d820f057a4bd439d87390e6e1e3438187810e9e1f8469f8d2101020da4626828d0b460f1c06a816702ba05dc2be455f803617fc358855f195d24162c38c8891f708042cf888291f3027c88e48eb972229ac25c8b869183010c46048dd8d721aac32748c1a15a0daa45ac6cd227a0d2a447c1f503e607c44b24889842e085433b8316910b34541a448838dae490a43acd0b261d21c603e856490db147c1b5486b8dc248d2432c23b195520b62d0882c90b71b6c97f475b8eb61cb242ac3a91f79213e2b88caa908f107c141482d843609c240ac33b02ea332a389c66d06620702376c62105b9142601c88148a0b02e48e544ff82ea12dc193912e89ef1bb4041436183f24c3a1afd0571a690d767218e4b0736394a1adc333005b1b748a4402984364352011c32f22fd006e1ad835d06be0d8400d8c9d252e11d49e686a90d62074c27284a508a611549ea860d055e0ab4442802310aa3f4c19488c08047008c00d93cd10ea123448a402386ba0d8400d847503a64a5c35484e506b6114c011860d1219008e1b0835b00360d7423a81d3252e1aa4272886b279a24242298455054e048c2f1835f0d6212940ed867b0d8e4f544428889055e07bc18988b480374f549f2801b1182141427f84f70a1221941ad835f06c2220c2298455120a23e430682ad055e0a9c17488fb06563f2c7e78fc31fa63d443898fd0803724149ea835b06c24f9c00d860d08a5006e460801b090e121446e8915111e107c210890f108e44c4475401b918200b40118029003621c443a884f0906216c20f842110da20b48988860a7cb4fac48293e4a7d7142427b850509fe2194246890511f14fa62b6823ca7cf21ac2438908a7cb11fc24088709b3b0cac6ce53e3884e10c406fc0df08214f862b88654a33b0de48934dcd8dae16f2231c33b08c61dcc6e34813878a204a0d0c1f302ea0682342c65d0d9a1a1267cd19d1b9930ce05a8c328e27011429183e50e2633e29efc62105b14f763868fea9b630a4c16c82d70d6236c250ec6211439205640a8082a7b71ac43538652a5eb14d497a53d98d621a329e9c4af1fd92306460810127a62302816c1ff01dd23fe0ff8893a05a1382442c88511fe224a460c35b06be3b1c46053d78e161f5c270471d8e3a32929eac35b06c204f422a48ff91fe2432482c35b06c2181c22948ff8966241245ac8ff116a0c9488b4885910a12e425f88fe910b22242588884a7a700a400d80c6a7a31b9486d53cf85260aca9e6c61f252d4f2e0ed81d3037540ee131903aa79340247219001874640029e3d1cb2256498a825c0e520954f1613f8250a78715ac9c241a7834e0ae29e0c6050ca90f3e1fd83cea517026c94553bf864e24fa051c0a10146162a9dec6b90d56195a9ddc51d0a3614447ba53b98d5211da9dbc15108ed4ed6128824d0b0e0c4a908c3650a6648429d9c5150a66414a9d8cf5d0c6a3d7a611c52318454ebe30f8476a75b07d425984e09aaf03546ab436d8b960db2874d0e9025549fe315927ea75705b4690522580b648926e0cdc124014ea62a3822d206e08aa9d3c01d002a48629d1c429271f0a042135373880e4d8a9a5c0a90b1209426ccd3730f15102e051840b07b91e663cc8d208b1b13f427a8572801f118429883550c6a17246cc800f00160e043c59059207a1fdc3f587e10b1a179a649cc93080e0dd400980151a460e426ccc5c90a621464230863508761eac3d490411006366295dc40707214a7e02e83a108c24e3c21c526d83e64c3c3b9870d03fa468606a80b501dd44460fe8327016a44428cfc5ff0d15455e26c9156a29b176c14d512f817a30ca6e8c47107290716181829a81e72b9451c40ed81da07140794dbf867e05143914db183b60c4a6cec6cd02ea12e46194d7f81aa47aa6b3c31d220205cc8cf469d8d3a0bf26acc671253d) (ReplayFast.packedGroup 6 0x20fe4818891016a228418c87090e36329420c890a8f37008406280d3048223443cd87070e16424c3b8883b84de1a649ac479b818a450c05c88ec83eb031412088a106321d243b3815f84de1a7c89b402b85ee32aa010c0110042105445e4021802200ac0108027003207d445e84190b3633cc0af88e483eb07d42cb884283eb20e400888a10632106442084bb03e91e4e05a91408e8f12ec84d471d8c3e194a283c65d097222d2212d1d30d4e3612199cc4d0d521f0a0afc0c511420c6436c919b208e1dcc38680b9018a00ac0108027003220e4469815f10c1070e25c81c2858b10fc23a415f80fa1f12008c0c5058a034c0af8011084a228418c8507066621e436c8611a27221f2199c1ff11420c640628333016a450c38587d70ee246348cd88d1115e19b495b4507818a034c45083191166221c46491170d8a1b34369890b120e19b48cf44f98e364d82199c1ff11420c6406280b50e3a450a162c15f002210944178841106a15f441f84b311420c640fad09b106d057e0af8011084a228418c80c5105e20ec42081f502e60904974926307861d243a187a5203e1d8c89391370cb6199441f8467094a10fc41e415f80221094062815f11e2221c12081f1016a498c895914282bf0314069801111420c640af888109f2230a0afc8a10632031412093c724c602d484990fb10f1004621288a106320314008883b108220dc26985a50db2466c84d87730ed61e948a991270786057c42584b1107e060c2be84a7106a10fc44b91ec82bf22840628333227620d48d1883e8023228406285070e8e004448588f1066622cc12092e924c60f0c3a1913b0ec6469c47e4011818a034c45083190db2004489c88de8023031445083190db2411c8cd87730e1a1f14019876b21261e9484d85a522a6449c93190d507da0254008849b0f2500461d0805d06ae228418c919b0eea1dac36c81ff099a0314069834104162074232906f0f1e1e240088795243a05e437c8611058a057c429474791420c6406288c311a20ccc457824125d2498c1e1874322761d8c8d288c68a0f1d1c44e879b0a0e228a3cdc8a10632085c109919b21361dcc3b584bb09621e94849879b115249fc431848111dd1e6e0629153224e498c86a921d0f361bec97a489d91420c6406288c911e21b3482393450ee61dac38687a521261f1489390d50066084c10b88ab24fe23d41bc92f511361cec4838703090e34823a3c8a10632031444e88c90e8e23c244ec0c511420c64365889d2336426c82387730ed612ec258870d0f4a424c3e2803311be1e4e8a9912724c643541d0921d0f361e4c382903d1a42229e240906e913b07fc06288c3113a22bc2be88c7239e1f4c3eb90930e16498c12f91ca913b227445388cc913b03142d2889d0d9613341a08615103a1d2c57f48a7842e04f417b8cca8a0f085c109927f1136231423f88cc89f31b6488b4425917a109400c84f9083e0dd401080270186228418c80c5042e00ac10a85c31d2e141c46f883910fa33cc46980dd016a07c488b8feb0da61c1c38588e921261e7c3b8889b24c643548938349114e096c1cd82bd1e9d141e283802707be3b1a409c3991da11e863d08812884b3ee4283802707be031413584f900320a0c212841f06ea3b1c4508319018a00ac0108027003233cc46f883911da1d1e43b86cd0ed6411c849825f24c51096283802707be2284062802b00420064199913b084a33cc46f88b10e8e238a212c01909f2107c2124d4980de3522845c0b72115445e05a911aa1e742240dc50a7864e426a3e1c43f2556464a0e1c175214e070c3e150ef808a494468b50d78a0214f429d8073005d28d627281d3232515760fb807d21de28d22adc55d09ce156a81cc035207114fe29f934e99d308c413d401b803633a2869c01b27392b8600d8ae0a17f006c9cd466f803619ba856c01b2729061e00d818691b3006c46c50898036457a843c01b210d04ce00d8132a0af006c933502b80364992814c01b25c1342600d8d088bef006c2fb4fd18036470a375c01b0dd53f3e00d90be9f87006c8b64fbd8036434a066c01b01993cf600d90289d37006c815402f803600ba286c01b0a19168e3b7876b0eae1d842d1486f803640d42c3939c8a17142c27c85070a0221ba725c25b04ca39fa6e8ce6704be3c9a681c4b31a05084608485cb0421373610a93229a7f15ac685c61f2459332e30382b4993b07f41a8473786561cda409c4b51025325e2d08dcc992701c49d44c4d8cd61a2a50fc5431ba1071608e81c487c7145c119429584020f8a0a7c14f052917ce30d85f2922b1b64976491186624c92487c3ad1925038e00d826b018a038a486c33f22ed242625c911692030e8c93e48f385c644a2473c61f2669238636f9088919722bc0b988788c2313340628341042e084c36c919b0ee61dac0e786110fc922f6062826b0505228610a8e9502023ee244fc28111cd227632d865d0cbe4ada162c76b21261dcc1a080d303fa206416281ce9137085c10982f527bd22661f58e428c23184495940cb8f4a449a062c0cb04fa031244bc465107922562a5823c82f7183480a40c5819605ec062827f0859222617882d690ef1b349ae487581aa1592428c13d037120c60fe86d710e91fa62a88ade8e9f08546ee473983fa4c3a0a3c6b30d21031606580c504fe)) (q (ReplayFast.packedGroup 6 0x22ce2908232916342bc21d48af9d3611d2455d375092122a63dd84909147187c94c46b5a1a61ad244bc2e91401214642883368fc7225c12d82651d310c361868252893319bc25544238a3215dc1ab84990b921f8c27787950f5e108a44ece6d1eb6065c77148979ce6097c7a048919e8e097c73c488d84b63d52445c4bf096229a20c2c189030a00ba444d0410ab5221e238916891030b8c1748afa90f30f543399393082121ce23f848d144521be291927290d7038c13d486384e64d2a036c06d00d207aa429c05d0746214a430c5132061214e0b080350105212e28f90ea908b06a40f54843814a07aa420c6070ada0bdc32a483fa3c620f65b8883b8b362e5241cc2f1205120de1ef83dd0b0a12a241ac61f0cad20ce419816d02c63b8a419ce0702ca37c2007c00f1a9114fe007853e905f003c437482b801e4a2a414c00f1a75207e007914c8fbf003c9a6409b801e026a2ecc00f0bb1174600785d08f83003c9a8479d801e3eda3cdc00f26c91d9e0078d968cb3003c32c45db801e176a375c00f0dd5046e007811a8eb3003c7e142d1801e0b423a8c00f21191bd6007881e8a83003c2a04645801e1912378c00f20691b0e007907a8d7f003c36141eb801e07aa35dc3350c1a4c1235ad0870ca517b60078d4907211276289849d0bd90a2654982888d5b4d2c881469f8a2a0daa34bc5350fbd193608491fc8c2300dc30c4579806e15e22f7c037238e42742d1c03723b915f6012825289b70e7c26a412d9252249423f892c801f003c09644d98752308a26bc21b0479135623084290eb247d2251c51522e110f602190e8886b158c286442988c241ba211c3d1001a10f2200c5210bdd073e0e78a7087f3345c291912d24e50d7e020861885870cec06a887703fa32f2007c35f09aa003c16183f909aa13643038d0f17710fe650a84d909aa2e9c35d8cc3090a21ac5b7435f801e135426c84d719860d7c35a86ad233d0f1e4c284b112f90d0659e84b116890b0e00784d705860d041afc2bf001e1204930434189aa46da161c00f09aa136435a86ad233e330a15fcbdd14250a2602a8a7f096229da0f3c59714fd015625984bf1769003e007805483b31c0c81c400f89ae136c00783da80ab015426a84db19c2076202ac4d509ae136c2dc828907b60fac2e181e703b2040415f851108520e5c1d683bb1b22309c02e81e700aa155c3f587f120b21c0c14890391b5a113421a42c180264152086c05d02190a2635f86b5001e162c0ec8289057f0fc41f58d748513013c2798f7b0846438a0ecc3f707d631aa007c4f309f6135c26d91fb21320f7415f8015003a0dd4326839703b20fdc6328c8318e214641dc800f03cd0786091845683b30afc22881e103b206e426a84d907ee31946218c7124de11845fe828914490afe1f883f718bd0a266048a82850f17fc868420b82ea0f141fc879d0f3e1f04200869f094507d606a9150839f4b9c52a41a3a376269c18f89a882b70aac9bd410d88c2058c08584930f6e41643d48dba81b30d7c90040d785360a9491940bb85360a7491940218c6a0e941b2877f0ef61fdc820903e8023228418c80c50042004442583c7066a20dc41a882f03e605cc05d87670ee61a5c89b40bb818a043406b80d900222284010884b066a20bc1e3883502e6090441b81f3004e006406188290632085c1058213042a1c7c0d1815b01760a1c419927f113620f441584871089056e0088021109603141e388350482085c10a82651e7102ee10580110042212c4508335105e085410b83191052009c00c80c3106e07cc06283c7106a09040b9810d01b2035c0ad81a301761bd43a8873b042608541328f271b9a0af46718220834739a4748819d00820424374872b2629056e062810d01ae03640e58011114200844258335105e0f1c41a8173048220dc0f980270032030c41483190416085417082ab05e20d2441985a3050e0a240ad8e690346067475080410de241120adc0110042212c4508335105e02f441c410d80222284010884b066a20bc1e3883502e60314120883703e60c641a081f5021a0b841788349105620cc3b581452126073c351826e821b0044450802110960cd441783c7106a05cc0fa80c5048220dc0f98341042e084c10a810d1066056c7c38d191f460b040e7415b818a0d04109821502b6073c16182bf1f11056e10982151a020af468d410d80222284010884b066a20bc1e3883502e607d441b81f3018a0d0410b821324fe0b5c41e814109a2073a008c0c501a6228418c8027003215f41e38335018620fc008861111420cd436b86d31116223417b856d1a4903ae12080d30e921dcc41d4011914215f41e38335004e0064061883f0f360044075815b021a1dca0adc8a10632466c87f88b3083222da086c0b527ba0312075c0b5114215f419a80270032030c3cd80c501a60c641a08217042a09040b98e691d2231440fa851d0e3e1c340e7819d01d604340ad91fc907f1e6c06280d30682085c1098215119621e445780b5048207d46288e911cfe073c16181411112228a3cdc1fd03e221e22bec0210afa07f4468457d80420044062826b11421e6c45c857d065e0a0c481889102ea02d426788d1018a034c4508319068220fc075807510821dcc38f81cf033a056c439484191420c64109934506921b4c17093e91225) (ReplayFast.packedGroup 6 0x70c5d84c038a2a300c1b5515f83a606da460c3a711812b961cd8ae491130e94444511787424eaa161c4d30585386e1939116902b07cc40a48d9914223622ebc3a31c35015625e805481af175c06b4ce98b6a33a2815c62b205519c6338915e90f316b443c4a1f80de287a047c08d0116023c008802e8a83086c2a044638972118a434c86925dd2056267881498670c9c6194d5783fe355a7e8d2a31fa10d7e299835e9da70a040088ed2838b0ad40e282b8a2e32d1425f8a56919f233c3658b66a2d345a45944b2597d22f4c5698fed16492c6e5d79199163545b64fa89e313ee26f49e989f095c72e5c50682e9166d27661d08fd891b727645f6486991b64bac434848910b1278617482e513c1276e4ed8ae2a2d312245a14fe587ce3f9208ec11d03d5457e14c8310a2af0fc41fa8c72a2a30a24851514d87de3f92542c9b3090a2a128a4c485174d450618582b6a27b140c2c3862d0d7d44e674d8476962b0c7458a4ed39f7a3b4a7a3d2691e8e27b20fdc1fb13dd44de1fa83e71bd144be0528254a25b115408d8bc8a25312ec25e8a60a05340a423e848b142140a681489fe9a03340435f402d866200b288fc2b506620a6a053c0a707b9030605f80c1005d3dbe3068f6ea22719b47b750fb8da60d2a71ece3d073e38da875c2a305ad40d684490348a8302c42a048eb835a03d22d3c5a90b4d222e475888b14e212cc5c550e9870e0e2463550af830e129a45bc1df116d293618d8327149919fe33f812ea11b31440f54c2781ba482a57dc1c5184d23be4778afb008a39b283dc0431cad415631385489d2305447484fb5a49614345fec62717f93e2e2ff93548d2b1a54131869504b63ed26a4c1b51a913c9e793825b04c63e2a7d3cfa704b63d42829c33705260c5a81fc04527653a7e12d82651d3d386e28b903e9c07386c701825d1c11386e12d82631c3540fe01b91129a930a8c6a45035830a0cda756cf5504ca3ab2818c337053a365a793cf2704ba3caa814c48116d5294e2c3824e94933e4c5298a49064629827ccc05d00b63e626f0cde104ca381a79fc26304ca3aa23cdcd750f353af679f8ebca03714a41ba4ffd9cf6097c7a44fd7849a3144414464586860c04378864505693cfe1f7901a9d273a4c12f8f3e9d2739b412d8e929c47093c12684f31c453f565b78b7514c612fc7e1cb6f21362ca27dccd751f0e0d0c29f8f87060a17b27dbd27704ca216a16fc1570c560a4c16f462d8a7218b2529c31b0652294a7d1c1a3137131de63b8b0706462d127c9c327065a0c845874f8980e642227c3c24f049a13ec95a4af195e22cdc1918b049edf1b743464af186520c6c58a4adb95b6282c4e982e513d92b6e56d82e305d22bc2517d1a3145d329e4fb930316bd28069698a00910328344f689ab1b3a281242bcca710ba215c4f7485d910221727a3c48913f537ce0b2816d1be5332e2358454994b332c6524f4183aa43ca79ec0a5223d3ce6012824c9da7162c2864e99814a094a748c44308e939fe4e48acd15a11f7e29286870fbd338618b867119c139ce04f84109cd3091c19b4e23802a0dd270fc293066d387604f858a9bcf1ae435586529baf18ac41c4dcd8ce219d400d4dc58a76463a68cc3430d7e1b0c68c4137826e00ba621cc43105136ee35e81e5261935d62c38d749b5b45ec51c8a09091228ca6cbc67723a119260d986489b2314cc2988f928b4f169c86992b098a30074628482b835a026c4158013018d35d6183824e9a930c5c19b4d1b8cd64cec763485b9a364c7c1d4930885e71884179885a9a771b6c3cd4d1b9d8a3b2c1d18de4841712dc1054d198ce21432680d1570c4e1432409c8131d8a0e7c7654813874a204a679ccf31ede0e7c7ba4cf3874a0e647bc490b92162d9a5fec3870a912b8e5718bfd16bd338e0fd891c99c319d42864ccb9da605946eb4cbd9d5e0fac7594ca59da63782641c6351d69220644082e715b926462cd91b48c5314fc1c846258c521894286412d932204b2638ce2304b6384a635c66f030e12aa632c503053519266a880c702b2026a2c2c5850d7d190e32186490d7d317e1d5839f1bcd3146012815898870c140f54c27918607aa604cb3315de2e4c4798a0897fb0b9c4fb4bdd865a27f24eec16d13b9221e037888695fb02840734a7794ee18f431c8ffc95432a8417189ca95f700fc4774ae995d23fbc1cf8fe895d30e641d28ff495cb00e428a911290ab387457288551c3d2b961cd839d1c452a4e05e80b912692a0e05a8a5494ef3f5c31a8fd486db18dc289836c944b15240664a238b9618d424e490b95d20b9c4fe49079216241a471c8e31d8127760b28df6937f4c0471449a7843602c40f58f3d0f3924ce0ee81d5037523c648988f114a9244e194832714e1242e19493be9183058c90388c10f06002c3829038920f24cc19689689207013c87148fd8a6223ba444cda70c6a22243bd48f5882210b2478c32d166d23be28a905291db3dac1d48e0891d3016c2998dc491c718dc76148df954a26fc1748ab88adb026c06340ff8ada1b848598a1d0a8208aa07ac0ff01ea07aa469c51d0a2239ea468c6db119b033434548cb8b3e2b7a464c44b08e9231e0c384a8918b19bc25248c38232056245ed215056903ce57289dd01e522e65a682e315f91bb637682dd0a7215ca45bc6b70955))) (q (q (ReplayFast.packedGroup 6 0x4fb69ec8282a7d702f405c893a8043144c01053e9814a04da2bec57d0d7d1a3e36f868ea7cf01d426b53e584460a0a9efceab184639b29ecc22315cd28c62578a30a6771aa499d53d5952e12dc5f353d3876610429e6c4bd095e2a4282bc62520ad4f2616c82d725e31aa497853c78d7221aa963c94d016e1d92566c23115cd2a169638acc94c30e1c23948a5914a295a52dd3c714b629824f5ca8513d6299c24089aa91eb23d421853c7896e13045ad471182c61c4252dc4b514b539fe1d68da291eb0eb447a41cf9cfe073a862c1b103561d42256c0172189061e0c384aca75312242458a1889931f342644ae180223604570411788a6045c2244e7f8346123c3ad4be99e1a058c71a4acf8dbe44d433581d70ecd003e0d7800e959b2eec25b8be8938b39fc56689c513952b3673f8acd159d4a5e050806b01cd045e08b845c826704cc9d447118e22020a680d29717e50c461888d00938b11fc24689c4a77f18d470a53b78072010c6f84f779eee38428b8d109209a48da7bbcf7712023e0a894d12922e14eae1789236a75307740ea81b6a33f12145d54fc7864a02dc4d74b15874e0e847e349af891e120c4d74325891e120c49241cf839e2c548cf82f9064a073a9cecb33172a0cac536539b9ed64e5631a8f6c950b2a14245847d135d45b651e84bf136d2d664138b59091a45b29c9cd0920a94dee684842aa6eb046440f53658d524f629afc42b25ae109a82ac38b20a902ae0558e9a93f727ec51e832b136d4d7631a92fca6b318d46b451d1832a3b62188c6b323a10c3e188830f0d4e07442724b15962a2cda9a7c6a9269d4d460c184a6a46b2284338830f1f9e48d29a7c6b10d7234029a6c0b701d94d2631a8e7aa6771ac435c86bd1a01465e7b48ee5032e39ba7ead1971fa94c960d7856ca6230fc41fb8de4861b0294186457d8b0e0c2c2be881e895b19bc2564a4d949a4c4452b4fdb80b614cc7ed532384d64612980c97f016a29e2956c6390c7a3b7252ed2ad16c20cb452e52ad86520c9c54c479383fe1e4a85eca8321364ab21ecc3d9005d17b620785ec98b3034c8ac4bdd819a1a32421c0a110852a4e54990bc95ab2b5498089a895ab0c9c5ee42e785ce2b521c7c3f707ea4f221c6c38d071e13ec62c5019a03237b41d28de4a0330e9c1d58eca9f1340840de90191f114c7e306906aa61342f45318b2916ea36745b653058da6411a42ac85504b649da324c0c9018e00743244a8395062572328c2870ca14c0619489b88cf30c2c33c461b8c3a186a97fc3f51c8539ce04c8e72a5f71b2c4854e2f9c560f9c71752d5a5aa2cc248fc97505d2247a521c0b50ecb1d9452189a905ce297a64ecc9d21fa3faa528ca5107ea0fc475950f7967e43dc5dc4fe58a923462575caeb07e23f92007c1350352003c01752ef888e35ea94bc4b917cd3e9e01c80451c0d3cee79d8fa6946f170c11e49e3945628dc23f8a3c86474a5c4fe832313c54bb65079127138147d65a1911f967e431e24689ee9fbf447c15c4fdba18e155a7d1c29b242a4eda716c3f11eb52bae7ef83eb1fb529467ef83f71d55293e4ff8aeb165223cc5b949d99c5a276471549eb950a29aa18eca4f034612343ad41a383463e8c4fe831d13d51d6e52891f485df0bbc3ad8218a5d71b9414091b88cf3161c33c49a5934a3ad295ad36325694b9e2da842c9c7f0eac71f52e58a761042417c215105d186e358861b1da53d167a2825f1ced4b86124827aa5a716d482580e526914ade31282dca56b2b9c1c68d710a860b72003cd53000e2182959c5b501ca09ea958c26310654ab64b880b514d54aae09e845ca5474bec5b7529786520c6c4f5528b8c4a0b627a5ce7d04be3d2a79dc25d04c63cea93fc101120549f60808430a4e7285c934c5971435499e2cb8a3c8de3160c2c386f0a4cb06d461652619412165c506522ba4562d0291ac1dd04f53cfe306845c91531dfc31a88a89df3096c77c4cbba46a3cfc65d4bdf97e6121c5ef45f18572005c88f45eb8be213a42f547118e2204aa09bc13f026d320e6418eb6a28b03548a2525184ee4af2716c3a7073238b2921c017089148d675482651ea1329e7a38ca6a45345247f0521d96022fba8fad1f5161a0c945b35149872e4522905cecb04ca3dd28cbcb7516520cac5314fed8da6465c93144cb8a2e14cc2654a25996a28925accb4d155e2d647f68b0ca40f2cec4f7848716852c6e1a4882716361daa8fdcba11732121c50751ed84ca3b72764d1ed1d92066473051f594a2297a8f6c19b032a3c628f5c5b525c927ce4f9847f13f5457e0ed915ea3c7181c22e51dd8d7a1abc327411d836606b40f54119823204728e8cbfd0199473e76f81991e6534463718d108c4318843274fe383064d4a321c64321a50f6e2c083da8b0b285c5d48487177916062c08584957f2afc2408ac0968f27c42408b469fc340a45b746438b0e160c3214fd99fb23f841cc8fe29fb30e7c1d28fd8807b011401e51c7897a29c2691c4071a46427a865c1d50821367e14990ca86130c246cf829aa29340a48a48a14a387434c6f34e1f8572387c15a51418b0e389c8a08252a0f700fc83d403d807a010473051bb8d621a9c3275177a2ee29ea8dac32f0411469e6bb9397181d467e1958b04a3332f045a1832b14f945fe4908983090e25ea8bbcbbf1682) (ReplayFast.packedGroup 6 0x95609f841b04aa3a548d38bd094bf4b7c80c8a5f04c239d25e8c2811d8e20fc52f92de84ab0a041ba844d09e213cc9af86a90d4e4a6466482551d292a764d5832b13d9297e8cc848f13de26b41958a1a9133308c44c48c391421b7c5ee40a584720292443c52706e919e685f923a8afb29744788ca7064e46fa196ca9d16ce0cb452f44ab9a6e391a213ce1302c63bba08cc59916c9029607b827d0202041408c84ab084e0bdc74a857d075a0bc415b80a500de230c23684588afb3a5414082f1056e0294443806f1a9a15f434986e6884f106c21084ab02320414080827d01ee3a5417882b7084e0292255c11909560eb422e44ab85ee12ac080827d0cf20bc418c901301d20cc422e8e231d3e37744808511254616644748bd08cf312ac08c8105020209f407b82810dce4e3c20686791aea310c44386be995f434465744ab85ee0464082810104fa03dc2554679920220fa255d1350836108414086791ae212ac4808e3c9ae30a0493949019d3e0eac6ee467988420a0441f848f132112ae62184279ae20a6e236845682330bdc25581012026041413e80f7045a0bc415b81190cf23a54052915f084e3f5c22f83c1072e0adc45080e924b20dc492590ad1d360a6c1258fb5254a0a244808f9a9faf0a047bbccc31637166492444279d2a4d2c140842701be4a9437b490184c63dda33cc10501ee0adc08c84210cf21bdea0194008cf31b7c86c868c89570bc413e822d05ee117417080f702020414a028319202612ac1cb84170dee085411f8901066a0cc47eb824f049a13cc00a90ad16360a0447b8ffd0cf22d6258dc599164e47d491f8b1b0ed61c048498e41091a279c50991a3138139065ce92631581240680983970dee310c6ad89008def03a43f18e9f1bba4f5402f932101023d2c31a86f692030a0414e831905c20cdc480924911ee115c21f8e4117d724545f5490192020a24356c6ad1b2d2406140859921451cd624691b689570c64082810101ee0a040748ca72176117c4808d752696310c71181db065e0cc4255940322a23f5439a90e892031f8c74f89011bb95016140842125ae1b7ca01883e97d7166c2cc8b65153613fc5f55403850226442478bf597ea49ce5e08597177926461408991050249ca9eac7e31d3e37749908dd09a5f10846974ea187423de2604ca6f14ce121c4d54bd185023022547cbd124c62b42445c9b1067a123c4454a859ac64f5233cca85151e3a822edc5db0cf21afa851d1b7214648aa2bdc5770af5289634590d114495006140883ea7e71b7c96b453f8a7e0e4a89bc3a7074a384a5fed13717f93fce04a83d09c43388412d8e108427084c038802e9f833fcc7fd93f31ed13eb67d6825b1eb53e6e7cd8e3b26323da27c1cf8304b63f029ffce8506da3a8a966c2671c1133866ee8e9707523a7a580c2a519c111ee99d847a8e6b2c0496646718e6a19c28b7c6af22dd4ff63f183991d2d4fee6ee8e97073a1f8a143c28723b14f365cd8b3903862e8a7bace0b07563dd29cac28726694b66884827b25664b62379c51f0de54c7698e8ecb07e23b6298ec3f707ea4022955c8fb174140d60399034a5073a7c6ee83a30fc546f6884823c953b0ca41938a9c98cb0c0463292828bcf144c2f35139a3b6417c1298673094943a65358b3109fe2e1a7fece41176d19c6338850c9feb099c73d4fb3a62618d49ca82651d853a7e74f8ffc9c1b0eac1cf8e0c8bcf18d42f34e49873e0eac8de8e48814b07ac08c80a49c7b2e5c2ca8b9297df38f41d583a11fe92f6e5c68bdb09062fba750c4b717c939065f78b5d17ca2a5458084fe9ac713749e6870099c70a546714afd852a2bf40fb89649a33096c7504afd852a338c4fb482995fa2d822d4c25b1f6514ae2e192ab0a56117415493368a574c7422e852b05ee17042e2813f083e08240648415002208dc13f822d07824fe474a87851d8e330c2d4846b21d211b468c828910520c746b148999132390278fc3f107ce3c7a5fece4107de37922d4c5a917f9110e012844322714d2628a836495334d2473e4341868212ec54c4ce383fe338a9fcc455055a114a992c0c9009a4c929fbc837094d4fa668a89a893af275c4f8518b832e1d925e2c4cd09a2134c5e24fc5a3163f145e0535b897e12f44c2512f927624dc25d893e8a831504115508d8c7a33027fcc65f0cba2c6257ecb57096a2cfa54cc341095e2d6a144c055051229e454c84b51519095612a912f014242321e3c3c713323fe44bf43c795fa0f1a7fcc4b5133d3f168c58a9d097a2fca26dcfc51ff23fcc7fd84db1f352bf625d84af133509e613c8afc95c302ac23a4a85951e2a52523c7030016020a211c3eb084522e652388b8861345cc5704133914204ca02ac0551509029605283089a470ed46914a618c4e298282ac5b120a94b863718834a5231b349ad40e181c24b82674c0e519d1227e44f801091af004414088d6a27b0e5c9484bed8b0644f23efc6890fbd269e10989a688c707cc2314a9788da0e249f481ea95230ecc23c433d97da2a5c54e84b115210a5e14b862505ba3f3c19e4a4785d2291a550caa1155d02ae0ed81e301554fd67e9819b033239729f9d3211c754fc67be81e323514fbe111886aa4a308b495982829a03494435f413b827604d40174bed9a0212fc2598bec9fa73c0c7e981971d51)) (q (ReplayFast.packedGroup 6 0x9c2179c2f31a7503ae05c93dd01d5155683a82b889df3344005822086ff18d42f384eb0aa90d66066869085f308441fb8fbf121e402a108ce7b1f7e243c76882111cc6114476e83550a3a08347df859b0b22098c74f83591d821e1482f8e8d07f60c0429a805f1d4e172c27787270fee1e3417c85e886b3218c74f42119f7e243c1088ed085f30dfc241838284230d5428e8fbf0b22098c74f8ec120be4d2c17c830104e63a9c746853504220d6476e844b1dad291e02088b323fa291c3984fbf9f7e0fac1f3900907de3b6408089031f05401e08485cb21bd3efe7df8ed507ee403a7dfcfbf200e0fc480741138b8210c207ac11301ea3602842c0fd0776361e09e8d869f7f3dfc027825b19da3efa013c027210916de0ee92a68b07160c2db500d807243927e9c1152649110e00b8442821b0e8408646eb822a1baa792c57d22313c8e36f8c4c9e43189c72a4ce386c6403257ecafd108b1374671427980d209e2070c5af01c1030e02680c3052f06bc08a8844842f085c14b4645860e1912007c04d001d1b1e17890d88d4b0cfc36386150d4910d62b484348d931b3c3648b969e3b07bc0f881f312393c2e95a82829def4fd47e98eb3032a3c1a1c8c47708ea150c1c84ef19de21b443698b309de32e3c36c8b349ccb399436b86cd177d39965a086c9168937fe85993bd0b1535ae17882b49ad33bc46b590f31cca3c747918f251ad237fc07d8047046e08bc7858ef70a663c848464d699e4635a47924f239de23c8c7328f1d047608c411c8dff1dee3c2c0b685ee9e47399478e83a7074a3c8a879ce651e3a0114778507181fa3c0602590f29ccb3c0473250118c7a05b48384f019de20404481825b1e01399673282651de13c8e6ff823b1e493c861fa83e71cca4dfc7904e99808e4dfa6b4cef11ad235ae1328e649ad335a4080825b1e02240c78e83a9189135a61328e650202096c78089031e3a0fc479141e983d21b042084d499a92130425d8a6a9a93471c5c84cc587164e7a60bc983090625ea5acd0111dba065c7924a31a2124acc9a392d88eb7430c16c44f5a5424b942b9415382a60b5a15fc2bf097628c2234ccc308d22d6208ad1ef0b861d6c60b80b1043602b411e8cc5022a116c27a926e998b33141594c17a412331435b86af03be1a2c6a4475b846e331405882a90eb6335c6b48c171ad600dc1d592fc8eb71abc35b8cc50d1a1af4327920906863a6409e875a9d333a6431a8cf504ae349a74cc26319f535ae9ac8d6a998b079435781d70d7a02b4227845108ee13943a6816b0c0e308c1cb90ba97a7019c0484bcf850249820dbccc51d3206da414c4b5068220a225ac1fd06921dcc38680ef01aa2f3c5e98b9d096a2f325e9c74709622e6a5e7cba3179e12bc5e952b584e608f2951c0ad01d94a2694493a925451bc62e186f1105e10342dbc2770b6d4a9e0ed81df18854a66115801d115d4a4e13282631d0549e60c2831285a707ac18a82d30d7d49ce15182d8a37b46f412282930d721acc95350858a1a3f3c07047418aa2034c84293e70e813bf636b833b05ca185477e8738a47f114c83a8456824f4d3c2394077801601dc09351bd804a0054122886a8fdb324c88443e387c605843f640d988c203628d3c3a71845468e0cc812aa303148401b82188fdb1fb400050f380ce0ec404850e5874e48922f6c1b30bda047286bc44f08ed21ce20383c088d312bc439918108d13eae369863e82fb07740be90d6911b22347d54f3da346343200fc011002e007c6a890f29e3f257c5538b43168243944f74f19998a3cf278bcf1f1e320fac78b51a384c63dc25d2c4d1099e2e92328c68b0ca23e26334866700353cf679e81b894bf4ca483141bd837a05fc52f411191423e2207ac11101e9457e84c80a70371454690f91bc950b4ec431e86391f0927ae91480bd13d51c065428700a1e306e415481bca1d3040c05242d385a64dd2812c1ff204904e609c80529fff4b4c141452b850214aa762cbfd07420e9c7ff83ef1d8915be2b783c085e7199c334801b05e5439606985a10ab9436695a8da29ba70ecc6e950a39ea6389e1328eaa9a03389c680507b8526094a72dce5b04b6395a806c03d20f533e667c8dc69ffb4a4c64b4fd5992e43c48cd41fb83f62cfc0fc8a1483f708040fd4fc18c1a31320a3c6ab028d3ed68fb91bc9f6714ec1d992ba9f370fc41fc4a35887e28d427286b124f13b3e4ba80b514dd3a8603391889cab0e2c23c4e4d874e3932727c4851511296e4d584c11419229652d88a491e725544b489a311e624ba726c3991c990466915859b02312fae5f5839f0756393a71ece0d1d42384a6b8d2f914dd35361b88052999308fc74a4beba01a0e8472a4bdd9bd63b641d18ece97a30a048db40a585ee029254bc28108361084371935e814b08e40524a5f914204ea52ec251049a161c872457d8b0e094212acb73090e2daa052c0a5027a029412a82a90d25095612a810504fa03dc05282a902020a7c170813f24b215f4154829f1d2a469c21088a11d8e0f049fc8a97198515f6210828101d20eb42be8a5f149229749cb8bea94bf3ecc7e28fc08afb22841408cc323ea42b41448827236d095605282a90d26041413e80a50552040414f82f104aa3a548d3857d1d8e297c7ea457d9d2a0a04711857d272e329c144909b236d) (q (ReplayFast.packedGroup 6 0x204417411d810204722c0c0810b010f6e04083da8e9b020489646f581022fb2360c08118851afe0408afa8d7b020447546b781021f7a314c0810c5103fe04080fe80db020403646af8102207a04dc0810135176604085d88ba302042e8468d81021f0233fc0810f39194e04087668237020408d463b81021d622f7c0810ea116ee04086f48b5f020435f41eb810207aa2d4c1751a05142e8c9843f265913be0fb9132896b16bc8e1434d85d20d32234c1f313dd116e04090e8871b195c2b386b486bf436c2164347a2522cfa1a2c6db0bfe020430f90e90ca50d0e203838c867348dc82690c286172c0419b42ed85da0e841cc8e3485db3fa41d38e3683cb3b941768ee503be3c340f2825b12063bea176c2651cbd0b7e31a8d6883bf077c6fb81e51dca099472f804721c6096c77d41df9dca00e428d82df1e260ea4132825b1df60c2c5fb87790f061dec82c90330ebe1c1482081df1e1e0bb4779903f0b52354c2d180d3215207dc89580ee85db09cc91b822d05763c0c0b6863d24060bb404180010b76034488d430b84b63bec16f8f130752146c1f385991e22218c9a593231de50b7e11c83a71e0605b411885ef1de507960808e5f04ca3b920efd20120ca121c69a40a5810202920ebc30b14a505760ae826704ca3db20aece7d04c63b0a08acda325024eac16f40b18b564b9a040c1150162057404081e506861abc0eb83450d7a139485d844108ee3e8c225844d05690456058833923e102c6058808102ba079435781d70d7a112c272847705ee42ea058c343068e116c058826504b631fc9028d288163116c058833906860d1c132825b18f2481469340b1846e116c08a80b104ca2fe2058c45b016214cc1d5835e822b02c4299845b03be04541afc6350c21045608a80b117fe18d41af41df88b6077c1d5810121c6302a22dc33919ea08dc602845b07560454642833919ea02c43fc8cfa88b7311467d833919ea1adc3578c050d1633bc1fb867d02ba0eac5ba436d87561fe20efc1df0d5e075c27241df81020144027833902ba075c0ef91dd03720db41e7cd71237e323c4d9436d8102013c19c91dd0d7a07940eb805102ba42ec23b843f03be06e41b6815d017a4a221b6c33918e631fc63c86350e010ce60ef8339241e0f3c9a9845b06da05740f286af03ae1af4272847713d5116e90782810102149c0ae86af03ae1af422584e50472194c2b9853b1b750db619c836d079e30fa1b6c33904762fe490780e9016200d41b6823918ae34740b09244879f0204293815d20e90db6084810b18a6485c6364339901e020218fc8b913ae28820f4c51d0af105761a3815d02d71084423415d82d60b840ae83190d7a02041d681e508f202c410d86c10772152435b8343068e0c7c19c80ad009e482408080c926fe00440f4858b116e0db44e2812d08d20cd40698b53096a4564592436da1a6477219cc3390d7a02041d681e508f202c410d86c107721524357836f266a142c30688cc867305741a181d703be214218fc16b0d7a02041d681e508f20bdc661416b81020ee41dd83ce82bb228435e8081075a02c410d86c1077215241dd86b706861abc0eb81df068e08f40ae91dd0d1a05ac08a829f1d2a303c12784f309321394878844d05120c7426d416b81020d0c0eb8345068e422415b824f0c7609320aec08107760ee41d680b1043608f41a186af03ae077c1a38451054206ec8448c0f089613948b788b714920a2426d412f9e3a4a749f4408182ba02040b5812f022a31e20b5c08102ba304a040c16b046e0c7c040826518090c7e0b58081025e045411b8bf882d705ac33f816b04ca33520b5c16b0e9a00fc0588533067242320b5c0b10a661d3422d831f02d604bc02287fd022a1cac63f8c5320660af42774339815a455a040c74d06720574058808108b60c7c097811518f231fc62983a906da0aa462b408182ba3504058805b0e9a00e403a83390436304c1d488e901d202043828783047a0aa4155906d190a212c67d48e98e9a05746a08c131b9202c41d480390b723b4c05c88e89827099467a467f825e045462b45c79b660e9461e43cf89ae02c219cc33904ce099466b433982d604bc08a8c12863f437c33f415d84720f3c3a680b1068a335411d8c0502ba40341d386fd15b6416481983b319ba4bd421482bd1b2505762b883cf0476301411c8cd502ba335c3a68c1d007e0c7c19c85c6863f0d0c300816d074e27944f6831f1419171e3178cfb1a7a147c2e390e120c530760b583cf82ba4394132867f08b608e4159433987e633ba0aed0e50e9a08ec90780e902ba311460280b100b60fd41d392c482bb483c0748239047643941328c670e9a02c4357833903ae0d1c33f8c7f18ae116c5fc8c5323024c6412d82bd02ba1cac1cb8c4f183a3344630905b07ce15dc00683cf1f71439605690df822a04ba388c0350e21423e131825d1dc1422674a810101922284160900f809e42240dd47f980b6402c31a87f8a0170eac81c47f98ff22182804c407211d3b769d1852b08593b5e0b18035200d3b4e1d493b29a7734ec0cc81971d8134ee8e88ffa815702ac23c918f0d623b4a3a2c1f313bd1bce379886c8d2f145490845e99aee4e5c82f435586aa1a5a2d4c05b00720ea44748599221d002600482630b510b2616487448b234b346ec42718b42) (ReplayFast.packedGroup 6 0x131e1d2869e89870ef462e80430f210ef609a84d3089631d4637936f0f5a1e541de927118d10ef609a8529121e49bc1de43cb899e1334021851b07e24caa1decbfb0c76318a184c3b70f2231a20d4c39b1152308209ac59506120f2c620813513ae31d40d48c69121e318c592863b18f60ef45fd43cb8b2a0c2409a89d7098631bc2e4937d18ea1ea433e88030bce48bc63d43098a3e0c244eb87cb0f7e1ccc3db905b026a4974263890f19ca0f2c67844c793ae1f2c3df873324ba2c9466f430993ae147c5928635061204d44eb890f098e30bc0d48c24898f41c409a430993ae133c2668c1f1b3603f433e81a91b1e0c242f58191098e202228fc51f026a203c4eb8cbf1b9606a46da890f1b4218ec9c18c348c7713442668163074236643e4451f826a421440789d70a3e18ec3dc8cf726fa1ecc39991808f7304d440790850a3e18ec4eb937d0f561ee43e5c4d1099a1f2a31dc9d70b9230d431a937d0f52200c3da8c2e8a3f04d428f9059089a18ea3e4c4d309a24d9a31dc135210a203c4eb84d11856370c9008d95121e36ac0d48dbc8a3f04d4842880f0e56130c6158dc324ba33aa261c44d02690f2e1f583ca826b04d44eb84c30072297c261813500722a2c58e851f009a1e449bf8dae8a3f130c09a803913ae22ac4eb8a5f1971130e4eb8d7d035235cc2ca8c5d163a117447c81b5179504d658e859513ae04d462e8d7d183606a474c8d7283530fac9b54135978e2c7400884c3185e147c65c8cf1008a1e446d7809f11f206a40d781350c75147e58e80430f223a646d744c393ae147c1f884c314be2c643e487cd008a416c3bf8af306ca0e6467b8c0719ca0edc66f4bc78b2a2a2c590c045188d2c7659081010b2a2c72590c59516422f1a5e5d38119b5297e28f8a5e964300e459044c387e2130a5e3c10118b92c860808a8b93ae147c2ca8c7514bf0fc452f84c2950f027c04e8b20932700e40218c00915713442668da702c60e9c929479195e61e4492645958b2a275c01f851907ea418c3bf87cd11562ffa2cacc050b2a1f3c5ff89d709a219f41fb826504be33346bb8c0f1e46302a3e7c26519c91f2e31a83ab0921165660289d70b2a36ac9be87ad0f9622ac6d7459597f21f3c26884cd121e2f542ca8a87174e0fdc6cd89d708ae48bc4c94a8788ea11cc0ed91828b2b243c2ca897ba3661aa451a45959e46243c4eb84d309a225ec5cc8bcb07ee16545e38d9b0b86264e5928dca92f7134420c841b17ae2a1c4bd89970b2a264a543c4d1150e2eb433e8bfe950f02dc5458595150d2f5e1028d7b0d4e13925eac4d3099e13442668c13174a2f545e184190b322f5a609c90f1826307623a92f108e5304e26784cd170e4e7c5f3cbe7091e28b2607c43f1759301660289d69817133c26884cd27222e9a602c3ef09a634b43cb87cd09862ffe1328cf097ef134c2689240962f025426984cf07da4db458b4b2589a213341cf8b2496f310fc5bc48ab87ee130a3e7c7cf072e275c26984d111562fdc5fc83b90776368461a805d06fa1e2c3d783b926fa370c52183f71b952fe61328cda97ef0eb41d98d82915722ac1d689d70f9e18d41cb84d1099a12443db87a926fa35e452183f71af922ae4eb8635072e134426688ab09221edc3d4937d1b2a290c1fb8d9a915718d41cb84d1099a22aa4f5c8a913d51f3e3e783f514871344266857f082a104c521843f174d15fe26984cf09a215fc5cc47cf872e275c01f90b713d61de482c8bed1b2a0ecc3e78dc297db0e5c910839d1b860efc6154be5887e2f12592c635115722ac9104b219a3e2c7e04b8d72963b040c5fd4b1989a2133431a83a50922493c9a447cf89a213343e74b17899e13341f6937090db133c2668c25185e0fb49c646ef8a3e21b4377907e960f0e646cd4b01a67646ca454d06924411f3e1d288a910d9131e3e784c695f71b8c38e4af98736488233bc6772219290e26784cd175e16645f249d793ae33f2510c51b06d527ae28d8cb693af28845218d8913d60e9c5218d8922c2275a1cec4d309a201741ce837c95e70f9c1e549d7820214744eb804d046635a2521c2651902013c08089d693d730ec4f58a2184ca32024f5c04701fa275e12d90e31a5526ce16a82cf146d157635189b30aba2d024d9c4cd167e134459d84cf167a1b9451a455d89a62ce42668b3f09a22cec2098b29099e2cf40e689d712be27bc2ae89b31685275e2698b39099a106c59f49b38dc628d2164c2c9103126be6ec83f51c15100633e8400929f0cfc5838b1916422c5c58f8b1d0696133c32e859f23bd23ae57c8add129e2bcc39c92af19fd23a60fe933e91732da45948b7512d603543668329223522de45b83a51c9922de45b83a1073e391245bce3f200521466a2805d24f5212e9498e6686b3456c2a48358908f26bc604484380220a0c7e78c8c8d231b7c348482f94862532415ce5b04be0994770481f84ca398a3fec2a904791f7e28e87de8af7399c7998f371e5e3cc428c857a85fb05cc17e47f99c9e26da3efc5191ebd03d614182f127e1020604080f485a7020416946f181021bc23e0c0811a651e7604090c48bdb02042f647678102210a3afc0811055049e04081268eb30204680453f810214fa2edc0810bb5190e04086428c930204324400f8102003a188c081062115b6040856c8ea3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb400d83630afe11521a1c30900360e2c1fa8183033610ac20383e90612006c1fa81830aba0fb42688ba51752174c1a18a7487d3157426781cd0d36368c3dc8b6d14262bd44be82e310e10e2e0cd818309a61344209838b0afe1f2c5cc43d5873a2fdc600823519150f3600d8515061200fc1cd88a906d1066e18483e907aa0f3482d877907da006c437819b190d0f561f483ed00360c2426784cd1b5e32b40cb84c50f9a1dfc4378ce48307133c26683d503062e1c00d8309175e0fcc252847a8307133c266818307aa2a342698bcd0612105c3e78bae894b133c26684d307aa2f342038b07003511ee26784cd0a3e0f560c184cd07aa129423d838b14f1129614084cd071625fa23dc0b506110f5626984cd07162e74266838b176e0f546058da921410f56266838b07aa101c8db84d1099a2e9c4728135181618247a181db08f50d0e18486a3032e06546cd834315bd060e25283ed00360d8c35184cf038e073434d84d1099a06fc6ad831907162ebc5d381830f8228544bf855d20461dcc3b8870d0ff613bc5b78415070a2edc8bc85bc894f17142d744a5899e13342698bcd178a0fb400d8363087e11521f6c7e909520fb409a84d1099a113c1f484a5094e1ac40ed9193174d1fa625483ed099e133428f45f58f5e0f2a28fc3e9175d12a61f6801b026a133c22783e909521064209855d0a3e284c5d28bb116da41343f482e315e9147e2689103094a1ee43538b6b0bea2ea2254c3ed07d2134c26884a90f722e62254c3ed07d2134c2678b9a87d3006c18483e907e636ba1f6c38b026a133c266844f07da147c3e58809080e11cc23a86b103b612a45d74809871604d422783ed0a3e1f2c26984cd17391fa635181c7074a220a3e5c4d3099e30742038b9b0f7328d435487ca8a3f006c35184d309a2147c5cc8ba9174a2cec20991db16d617d435386e31af62eac9cc8a4d0fd117d62688b3b0d46436c9cc8a4d074a2b7a28fc4d1099a2e9a1f6c38b09a2133428f8ba70dca0fb228fc38b09a6133c28f84190dca28d45cd451f8502004409a844f0716134c26784cd173a2ebc20383d50c1e049a1f6c2810612134c268841921b61ee21c5c01b07ea0c221a1c309003600fc1cd89ea833733c458b8ce48037006c09a851f0a52066c1cb8309099a112c90985f507160d0c85d904d07da276c6aa43ed826a11441d5839f1802307c487886c8687066c1cb851f026a1144294921307160c2400d85f508960fb41a1904d10120eac6178c0123163052404cdcb197e462c6aa43ed83360e5c28f813508a214a4909838b0612006c2fa844b099e134486d85d31ab61aa423b88c517b22d446aa438b8612066c28f801b0bea04d4228838b07da0aac0df43ed872e04d42949213089611441a182a107da1aa435884e503a2074c23a890f0c1a0aac40488ab06262c5c0e78c9e87db04d4239890f055620244558b17180232cc1f68c9486870e5c26888c5186a372c65f83a124be36841a18db4918b0e5c1d5839f1802307c1a1886c871717d40cd8397217617d428f81350a52066c1cb83750032004c225838b0d624cec4628391895212940ed83d50721231626784cd17cd0e2e2fa851f026a14a40cd839706ea006400a844b099e133423b847303b62f9c25493f7071619ba3e7c0b7133117d63038134803704d428f819b072e1f3c4438019118a191c32085f50b02006a462c19b072e147c18487cf110e006400a81350a52112c26885c3121e15cc618812707c20f7c46290bb08362f5c5678fc717c626545448b5522622f82462c4d11756123c50848ab9ac20984672480999e209846b247cf8a3e04d422883090f9e09946438b1719e1192e2e181350a4a0e5c2b9864b0c8e19042c086b48f971a9c28547b995022e6405b89868ba7060c0b3419b8336147e5fc83088337147c09a84d3099e1344266852903361ee440488ab0f962e1c5bd8b8111aa174c0c190bf1a1206e41c590ca8f97356c09a83ad0f9522ae0cd8d5b09a6133c26882050372060c45583ad0826436c8f28bc2915704d426784d116fe112c9dc90da9013066c6ad8135099e13444878809040a06e484b8183082623245bf48098336243c6ad81350f97232418484d1099a0fdc5d347b997fe0c220cdc1350a520c24937819b075a0ee422587b91802307c615937707791ee63dc863b0f934de46ca47b9806604d426784d1195232fc65c8cb31b820fb42748c9520221a061508c9a833704d4294926f06ea112c00c87b90f92300465c8cb3033607941f682a519290fb626984cf021e1a0494f87ad19521e544878cad07da0f323e4c197185e4de46de47b9826a14a426984cf09a213345328a6b14ce29a44bd838b121e231228fc51f06111a7e2288d6e8b2b2fdc3e48d07046a306a28fcbf908a204d21ded2210f9230d2184c135077a3104184845118b90c261de8c41026a133c2ca8c630a3e31bc18482a7188e315463e91f88b2b165482c87790f161ebc1cc83bd188204d426784d1089e31bc21b843909d200141b5459587322fdc1ce922118962fec11a8c7a86130e941d38c7b17f62c84184451f877a3104261c44f02690f2e2e7810f1ab90ef61de8c5d039a1a6c2618c6918ea147c3bc87a926de31bc1e583f10d06302c2bf841b0826101c2ae8c6322360e644b5451f877a317402187b118e9) (ReplayFast.packedGroup 6 0x143f341a9800a1be20cdc0050e45062e002881c830f00143f241838d121a1c2d741358db61942087c063231103f644790bd214e2cdc4ae918d0f261f540e49166818735245b78d49018612fc5ba40c39a92298a04bcb9112e229ac59886cd0123386c0e48c3281030a0404e82c120c2339c51b401b8a4a1744286400f835a17b2006c53b1146062a002c00f001a010c00283a709a213340b184930f761dfc5104005800a006c60340058102006c002800d001e04d426884cd0a46025c61a8091182a05942e180650c5e08cc9c584948123024404bc00d001e0e9c0b1819a8123020400d823918690206006808102c6006c007891b180d0206006800f0086134426683a524a6131a00dc01b0122001600280970102307c00783a50476368204bc0050102307c006800f19be066c0b282371a950206002800d001e0e9c0b1819b19bd003e0068005003604d40078d6f0a523dec9378397183e112c3e4400f801e006c0408c1b012303f40484081801e003400d8135006a025c6c1853b19b6030c08086f10022347c98a872b0102416c3258b1e818704d42e18064812f003c66d83ab24ba0206006816309a2133439887bd0925003e00d808102690036002801b026a00340078ca319520206294806b875a3dea007c00d001e006c04e813508a20abc68f8cdb04ae357a007c135001e114409a844f1af20a9c1568d311a8e01ac00d804d021e173c1e587b30ea60a3c15e80810426341a007c06b003606d4450800e80d7001434f8134801b04d4006844f0036040403580970826003465c83f10afd025e035800519524e240068be5000a32a426884cd080e0e1465683e7174d01ae0358c01074e0014654800d0866134c268809716ee101c65680c316d5025e0358c01074e003426984cf16f201ac60083a7000a32a40068433099e101c656809716da030e1f281cc812f10fc006406b803600140488ca8801b001400d800d1952071c048800d1966264c600806b074e32fc0c1816d0472326a035c00d1802264c65983a5030601ac0b68c9a81230ed4033895280d704d441087790f520f2c1508c9480cb1494032400d8036040400640658a7630a2006c011026a02442928097018605b41d380650036013400284cf09a213348fc87790efe416c3d487bb092218bc0068d950a760ecc03585731f66374c0c38419170d0036002801b09a6133c2688439086e003427683d30352352c6a7806b1f6506a615681348123025c061816d012204d41568d548187024400281c70352030c6d083b50685030e0d4809100ca071c1df80c28353024403281c7000a30d460f83b301870114002801b068630d460f806b1f660dea035c01d00d5025e04881a9072e0e9c00d8309012e30d407e8342812f006c080801b026a0d0c061809f013a30946068097054e1e5c2fa8c10818700140618c1e86f71e4461240c38a76004409a85250036013426784cd00d63ecc8fb8dd3030e3a6c9d7840f09ea1064516406b80de01ac06143439b0e006a184c01b009a00146ca8c2b046b040c5e941a980ca066e26884cd24a647e20c1c4d1099a066c24940658306301c01c80650f5e1dfc3d88cf08337133c26887b70f761ea43bf843709d20daa048c0911236060e002801b01fa337c1da8ea081230e9409a80911856301c8fc87790f520f2c1538c1081230e9428a803906d61de43d484d900cb04d467583cb054e334a002c377000a01940488183033622dc1de90590ef206a461588211b8506a6261819b0306264c048806506ee22dc1de90590ef20dac28a8cbf0c7630d20cdc091000a04d40cd81a91b86113c65f41a983062be482c8779073200140d491f919d506a60c1839915f241643bc819b026a113c8fc8c868337060c04881a919ee060c0d48399012247e43bc905917ee066a0c1c065026a00146bc818300ca02446c1839f2442006c3c48795150e41820e3c1010035024611d854b00ca001409a80911af2060e60d844f0c76328a048c091000a146c0e383f103060d943bc905914862fb20e3c091000a071c4c9836b0ef241641ce8c2e839b32e40e3c135089e36f20c1c01b015a1a8c26981c7039a1a6c2668b6f16d2106420d8b7112d644942de409180ca0e641d08c1a80cb019409a85291ef6006a032c3bb026a0014228844b196618ec6154005800a006c0c187ab207a2fdc18483431946341c31d82351836488402380fd00ca360c1df80908687060c3d5903d003604d4294880f1ef649bc1cb83bc86131eac81e8005026a11445fb8d07046a48842ca8d82846b0e841cf8c1b046a360a0c1c00509a6133c268936f079610e421b800b09d60e0c3c587bb06120e7c0c1801b1946203c65f4309803604d426884cd0922060c6518c95101e32fc31e8680830704d422882a71a61001626984cf09a20e641848439086e00140c1430989a613443d587af207a1dfc1bd837d09ce202a0cdc22f1a25060e00584e91ada0df200dc19b07da006c1a18183074a0e641d38cbf19520edc600418383060c2400d83ed068632e41f9838b099e2db20c1c3ed0686006c1848183197e208c3bc9059079a0f5465443cd87da0d0c184801b19720fcc0cd840707d1060e184801b07da0d0c65c83f30716066c0c184d309a20e941e68ca90f72101c5bb43438612006c1fa818307d2106420d834287d3)) (q (ReplayFast.packedGroup 6 0x3340ac8a62819b26b40f380cd090a4d5c53a40cd83ce26b403e8a5703f21b5c371887d05c20d8441885650ede29cc0e580d30e322904242816f0b6a29d409191350bfe187c0e9845d0c9e16bc790852701990e361718d1114890cf6873919c83bf079c43e81c58bfe157c9aa41598ae234940f3411d9992498a08ac513148d03fe31a80411166186439784eb0fee47ca063c0ff0836031a07fc23902024e8c204840d0b5a14dc355828101fe4b6c443852700321ad207fc103083616b429b86ab0d7203fc1c692dd25123b1456d901c81ff08543a78e9327f605b442c40c784fa0a049658105239a4e8a031d17300c60eda040c27f0b860a0417b82c101fe08f414085c305ee2874916861d010219540088e99018d039e22985d9022d031e6ff90d2817f1b4c4744099850203242e2809905020b0420a9009013e425c19e84fb072a11ac41b409984fe0eb414081150582031c20a809901ce02fc08e81c502b102fe1da83b3075a105406385c50132077c140819100220f4c9028c89017e1b0a14dd12b03e9077e14082c103220e5427d93c507a5026608a83ad083e0a6c0ef83870132056617881588133026408e844082b30a046a882c102b1077e1d6828107660b040638415076a0e540e2809d01324eec0c8811d03bd04560638415075a0ecc1da8a372186100404c809d013e4e1c0c8827f067248dc236811d27760452200c281019210541d683b5146e430c1d990dd018e0a040c885c10b8a09fc9dd8339246e039c235846d023a0cf42d78905022b0454999840118ee002470188c103c910065758d0d1e2e059419140c7882a0ed4140804d080228dc06382810192430c0d7809b08da09fc19c4401875a1002220cf3d19851006156852a8537170c20086e105020b0414d8cc68803170c37084150802430c116883488030eb420f8415076a0a0451b86071db90f4e9dd81de879f17042d7433d8b024022162d1371ee90a6e358861f0a7d01a642080688373317c76883a11bd901a61cb82812176170c13f8ca700d206e480c822f046e2b9c14d89db08f6122c2448329063628f44f4832706b626da14dceab074a3ad20dcc0690b860e5c85d8281270e0b044a988b72746103c0dc81b5023a071623684548373170c14083970582254c45b93a3080e3cf494440698b860a0403481b9038a032404f809d01320a04780839721764a248f4813d058a380c14d811c858b0eac7df41c584fe0e5c2e1828100d23c04480934b0372007400a90bb002207141629171215e08f41bf833d0c1a4c7c6ba869286ff4bcc09e83738556115a162c015050209fc236844d0ece08240df82c5068713cc1ba42c5865e093a0dcc27f050201a40dc8f010b86240495e857d094e09fc1cb85c3050201a40dc8f01120215f41b98013058a42ec354862b08d60dfc1a143919bb2098c6f1437fa6960934891857d072e071491f931f05420aac52e828886e70e5c14080691e0206e41ba82c58b8613cc9e28900838b37ac1d58ed883730a0402780c680d30e5c85d8281002201a49868473089a07146ad81b9009e4a3a0e2c397217601a4239844b23660a0413f8441194e170c1e7832717de4e1c5ee833d0dba1a2c6ba890083730e5c85d8473089a4c346ad83970b820dca034c5c305020e5c13f84411c7a4b7485d80110d521ac40348015003a0d0c2a081b9087e1134225846f0d162fac29081c50722404c0df8219053a1cbc39687f720823d0471e85b9058a148433e840106fe3a9a1c8c6b906e739cc9d142c5803a0a0489e811d013a40ec5f741c5803a082419e809b227906e61cb801d002a42ec35886a9194e170c140801108ea06e422b813d053e0aa4463868b079e0cf419384da8373074c0ed84510c1a0a8415581bb062629245f740698d621aa4140839708824b742e190bb002201a4009837300a20d0c99d9289037211d40ed81d3058a183415581bb07220712162c04f0b86392410841b9872e170c35886a9050209fc220806900a2013c85d843f08962f74345833d037e0cbc126890080d30e5c85d86b10d520a0413f84411d224b742e18011005e3a6c45782c5089a112c034822d00e607740ea868b038a0b040dc41c5a5821242034c011005e42ec31186270d721aa411e8069057207141e98209134d110685d8e9125ba004485c8237009600bc74d928f115e110435486b9089a112c0e282b90bde0f4c1044491867a2f72241d0bb25ba49d4986447b994e276c4a6848b0db2122482389ca88e32adc64e8970867b26c4247833c88c7118c247919e88c728642418a10886f1b1c42b43f396522dd44b58b6b14c62db45b480d508c50fb672b83ef1dd50c96192892d090a26521f4cb150bb90e661cc83a707423c521f2c58b25290f5601b931687a70ad419786ae879b010445987310e2a1cac3d48dcf209212e482843cba25e4d6c802899e877b42e4023895322d603e42f743b780c204721cec3f11e0d0e666fc83991bf50b5616a81ea871702748ca40db8b3e0f141fe910b01b60e021c1cce920be412a1bec0d309dd0dee71a8e43033237e21a1c23d04fe150205fc46b08e20e2422a813b017e3f4a184c26b018a3f3a0efce030012230484781de857b2d4c4f98481091a2d52002c0050d490a3e0028efc84af001482e4213800a36fa0e6c0051219071e0028724835b) (ReplayFast.packedGroup 6 0x2b7406a8ff902ea0732125d14b048e0a0a124c8a103b317ec21a41718386112c2198421002213943538607019a031c3dc841309ba0ed41c48dd302e22934064845f072e37f4764803906ce1dfc3dd849302c605b41a882a11a9a49e20b8c0cd03ca032469d8dfd202e058c0a041398c0e17ec011813908261ee48af84e50d561a9c35486c50022107c0638065086a368c23c858b10ae4f2c11f831924560d2c3b5876102e244545da8597176105c64a78ad68273008c20987b922be070c00884e50d52110c35586a70d8a181c2fd860f083e031c954837708da0e241c3850d0b1608fc3b3802f027231dc902922b256a0b8415582f1069606ec475876b02e2253c3b0911505fe197c5da41c3a4d630720d0c9ef1436141c509414193de286c0e18a12824b294484c8aea818f44d40e990cf0842004436f860d119a43445489258810b0ba43a2876d100e1dcc3b4871f03de117c33d832b010a05d425c84a10e6e06848838d9d0866178c2f28123024a0f0c056845908761eb43ca8d2d018e1084247883e818f0fec3b587610ee6004421583ad06de0dc423a812715c222bc0a0823f0496092480f913f1545021619582e90e8a1dc43fd87730f4a1c3436981ef0f72117c5d8848f16da104c5cd859f084216f44be854d1afe41e487c8cff015e47fc82783d0806306445a18bc12332371c3b9876d0e3e1da44038bb30972068425087370cba04942e490731161006e27d84f3246100668558652802f170c018801b0dc60ee4293823906ea00642b086b50a0602141188016810b0ee429383750032031c9bd4017877200c400d86e30ac202149af803100361b8c1dc852706ea08e483a871d00321ad42818017239a115c0e890bf089102161dc80310ac2006c371875125ae12a49af407fa13627247fe8a3280370ee4218827d006215841dc8431018e4e8c11c852706ea0064009880f00fe0e4c06f801b06ea006409a837500260e4c06f934b20ea115c0428fe325a1021683a845706ea006474a8337056a0a64181867880ff00c41dc84310772149c1a28561018e08e49099075101e181c15a93db00fe4a5421f81d9121e16240428d5b1bba1f8c415816300ba0e8423d888083b3149c303855520ea0f4c711858a80ff181c91f40318772149c1ba8015246230c495085390a7600c49f183e1236642ea018c2390772149c90992310a7a14ec2c68c3106ea00540099075101e130c13e810501ee106c12884c7056a1554018849500fe1afc91d8fe31c3d01fe36384c48063130c20d83b90472149c918853d01ee041413e80e90a7614e4296858d1862203c0ec8375002a09441ef84c70aaa41d415a92130062004c35f82bb1bba3a4c3f1882b00ba058403f86fd20664644725857a898f0dd400c92131d2a0a9494584c59bba3a4c3f183a115b5130e1dc852706ea08e400a92310a7630c483a842b098648341c1904b034e0f84225913889870ee42158527246214f4254d2b32419129678f8b28892b30c491893f3159e44d421583e103aa13d2248c8470ff2302223dc16307421c4405e89fe88a7434419b44418d7a06cc2b64409815244e46bb4401814a08f219cc59901e50a36141823105190a3e861846b0671080e147820287cb3bfc12d8eec87a70ad432283e508ad0f366c0878710d5076623b847302aa374a031c3d303b239b41dd804b23d20ae40818063243107661dd840103b247a422b41d988020d441e98eb31d620f346db81d888030d441e9844b03b222cc081823b0096100475a90e31f5d100639787f70c6a17ac33e8eb321c63eb21e9c26507a610041dd844b03b202b411d8f5b113a19f40668655150a2f048b2928888030fdc7ad43d39b6e115a0ecc1d91c66012c7af81030802438c1e941d99ebe0d440b184091fce145c1d5925d001747f4398800b03b11026407840184ca3ada1e9c25b1f610ede1d08428872b26cc2a0435186a239741328ee286a30edc784839506a208ec6fa43b7872a3c141d28ee3072a308c782439d88324a221cac04f1dc604048718ef8813f027c1c6c04f0e79006e323801a86a30d441d38f0486a33c141ce8ee318923c1200dc6410b02006a01fc03f007201146ec4189949206246ac850d0496452a173d037072a150c3ad428f939e0ba4173420395b22c320dec6d925f5054e11381528183080c8ae88a1018206f40df41df85c21aea0e5caa113762a7a0b9cd0f265e4a220afc1730482057a0acd09510ed03364d680cd02b2121c53a4159819a26b40ac848f14c50566066815914f212344d64159883e295c0e58d15019a1b4c4d682e906a21dcc3d28937082629cc06a845f10f621fc53d81590b3e442c9238cff11d215dc2a6854f06ee480404a8da30f1240f452287950fc2198414741cb884229e44d6848d019b29f406689ad0916298c0e581df14f5079e6e690b28397072c53980cd082a079a0e5ca7d0dc203342e181cb05c220d453a84811359079e531848b1359072e1408937019a295c36c887500ea29f450e8a4514ae033483e876f0eae170c37081cb106a29d426b91c883970bdc53e40cd94fa29e406685c3050224dc20f8a63083229cc4d6807d01aa072c53f8a57135a1b342b282e10719072e20f85c314c626b424288e714e9056649b8a7b0dae21d453940cd94fa29e454b8a7d14f20bdc53e8a7b126e))) (q (q (ReplayFast.packedGroup 6 0x2b495a8e9285fb09f4191823d256a086c1118e1902c60d4422882fd00fa123c4c142fd96e6293c1318a8485b7058c1a8422b8342285c11580cd22ca49a2115c22b1436183489a81d503a609ac06285f70dbe27bc0d08a1706461a4c868868b0632196c33686672202279c3b7876b1ace1d5c3b0823f05fa09ec142821b05b6215c4ea91c9142211dc22182c9889a3f7a115c1a103eb165c50b41a186460a0419c85c304fe068466191f52512368c20a837110ae07d45dc8a1512fe2e745608af70da621d42d28615028a01d426b82c883eb41f43b5909304563a4c11f8367091a260c5d081f515890d9e49089c103ea283a115d07d0ee61c3436c80ad21c608ac79d848d0632248482389c0868b431c5a1422b93063fac56241a185021b948dc83230b86068419c841f247a08ac182ce9f073e1f8a115c1a10646107c91e885704fe388c940846283433a4c1a285c304fe16e444f841f1c460c04182934b06320ce41408323065e0cc40668367278a13ec279926f06ea41d424c823d1bc2004c15a93090456178c6d18c1700fa06821b3c5c304fe3a4c1a2841f1c460cc41978d750dca17042d7934b08320a041918015003a42e41ba823d09e214a41158e1f0c561134891846307e50d1613f832319763a5442b8345083e388a1a2d3cf05261144158433986720c8c1d6839d26c50ce62e182811e0208f2195c83304ca3292192cddd1d2605844154323802e32aa189c39104ca1642012c025013a21aa181c0d31fd6446c17fc7070d324412177c13d07150bae28a85c6859720b411e42718b421c1c38690930ffe09c42de821b11290a6681190ff2439092e6b38b1084931ac415182da801b0ebc006403f807e2bb470580331ce108d611b8864807b23742d685b121a500ee01e8e7100763b9a0afd0930ec2057a119ce190202240c11983f91c5508ce71583f11c6103e600e801301f203ec8b585ee839b0ea401c851b0e7640cc3c087eb06d216642ba41c38cde36120d8c6cd10361a12044c237011106ae1fb80cc811308ec0448db70ca902261dd81c3039a022409e8d871142012c0e6844d00ce00744578089047607342288a770356124476781b10649073602583bb06ea14a415c41c3820648e20ddd2c710b906c605a81ab84763b047548e6f0a2e06ac228844b03ca3afc0b28b8483573b0c76085131d52178c4718e6f05660a140d58de302da0eac8c080370c2247842bc87310e5e1cb4177852f00b21c0c3ae904100020bac90181fd05961d5487f41ab9d8239bc754891b1d72178c15c88e3035608bc7418533093a17242268ebe8357178c15c80491d820e5c1cf82351d7504960928da6831f4c4c0c2c2631fe9056e0b291fc822b058c1d5811482830eac43041258f061c1480640a7837e37f406640a3864e1a72042c1ab036207aa018d1cd024a0eb40518141014e00c422781e51e2e0aac0ad885706a100c60e182ad0826031c20f84210146413427286c50302029c0a08125075a178c3dc845f15d6061409780cd034200c40428b3d12122d120c2c13d0385029e092841f0f72104c0539099081607ac0ab846d03860abc1568cbb03030ce442b4141824a1ee420981230282029c20581eb08da070a0a0c125076a0eb40a08181030a063c0b181651c5d063e0a08181024a0eb41c484131ba64eec26e845f072e124c3df873304663dc20c2c141030204941d680a3055634320c0c413083e10840518125076a048c05680c70f7206044be898512be367406681bb0385060605681711cca48ac9a287730e1a058c076417193de285c4908d7f141d050609283b50246028c1d683890826374c9dd85e3018e1ee41cb8d4d1d8e05c40a081810556236470480cd02c606820c0c1231ea620cc0d0843c8283048c0b88125076a0e242098dd3075a05040c04171824a215c0ad92f302e106066f08e2709b226920a0c125076a353405183ad0712178c06387b9072e0b8415588d9019a06846118be8827701149db41398086010489040a381460c6409283b5084200441c38389018e04e4064860f0bf60a84156850d1a9a050209cc125076a10841d680c70f72104c1cb813d0046457c09c83231e2e3dc40b188988147108420f93ed0632049421080110712028c86d86a9030a076c0bf818108ee04ec0c4d2150561061618c91aa81470c6406380a3089e0a9c27286a90d4e11dc0ed83131491028e18c8125084200441c3841f0f72104c0e185d508da139435386ab0c1e0ac494a92150146092c30782b10a1a063c2c54085810a2efc5d1926d1309028e3ed80a707ba4cc405181ea828329240c48671104a06149da4125983a4734227844b0842368c20f87b908260e5c0a082ab024a215c0e680cd019222746118e26839b368c8e691e708261ee4063841f0842112c22784e50d8a050418c82ab024a215c6ad80ad24560d2c3b9870d037601d407689850b2e26020ddc44f089604e2092c3390249050630791cd0896479c0f184211b46492c20f87b9082605040dd83c1067208e409241bb867206ec7638a510f0a210a0ddd099046e2baa0a0c44f23ce076c0dd91cd0842368c42b80cd0282032411b8ef68283139436291cd08be031c22791e703b606ec06687b90866368c42b81410062107c8bb8413279a167c210812f08960f042a582491106092c4af8b45167a) (ReplayFast.packedGroup 6 0x1bd41b383090b15007e19b82050322149430385c3046201940be920d0706004415282390a9617ec86d93c908aa1b14353850d072e158c21a801f089244341e190cd051a033c19e831f098203ca19ec23b0c0e170c03282390466223419e83508a1b181c2e18065241a0e0c215417d8476170c30385250202108402992310d6e0cdc0be8166831308e422781888a0f427488b450382da0c4a185c5250ac60c2a0f4cf9503d23d6a1eac4ed07a60f5430982fa8363134c4e94197a562118a053c1bf00f6029c066816d1ded06564d58a09140a27b450681f3032a1b2454e8908832b220450289ed141a06540cb81b08a0308e416d44f99bba05b474944ed8b2e27f2274ca3b1ffa2732273c5ad27a5136e11c85e3046627641a8816300f6296c4f688b514190b6e16d823289af040480e44d38c2a0bea223c02724190bee7d582fb13bd0f66635844707b1133e267892e89a3098c70544cf933e12344d144cda2fe16149039247082647ea263c8a1201d131698a87310e0607a46908f9c8987423c0f244c18b3e4244885413982723b9a25fd15b0b7508ce70382331bc112ee19891128973159c9e044a9897640ba253c6cb0976224a217c15f0ed50ebe4f68cf913c903f629383af1941030e969842e815317fc65785ff0022159c2b088d0814302840548410812f23c4061809701fa209c52a41138862044c253438b81f60e2a24ec3511be2403476f4371864a0dc474b849987e201ea0e3c3a10f3210a20c9c193038d002e28e816300164c5224ac13d0a8905c625f8170892707cc2598c3888f709c47f5446d891a2e42186c587061911a67a582651a31118e4ee89be88b32e4c1748b3288871834868443b850236b20c0c281030110de260908a88374f5c9a6440b84722b321f9c61f216236121eaca270b2e28aa1e9d26714710f4604e8758873b23c456a848f06590e4698892ff1bd50e2629885331f410e1e1f583d086f302642b743719122096c1328e9c86cf140c316858086c316ac43543559a863f421a6c6d9119d0cf602e871086733b349ff8eca866700e47694323841e0d520bec1db02f907d628081f4804b0054012403b99c600ea022c04507a90bf60f78468859707e41a641d183a216da15fc5bf0b0509560d9875e8457145490d41b79e3206da0bec17f02f9081e95c8bda83eb13c49c941e1842a190a0e1c29305ad067625f80cc82e702e405e893c82e31e4c8c681c909f21f52065c6cb25ed02ae191928880f701ec50d802903e901ee4f78029142e05c48b280cd1baa1dcc38f832708d202ac4ff860d0dae19ec9f98921019202d470d9111039201ec1d5819d0246164c22e86930196005c14e8b59200e3a9a0b8ca15015627fc3068489143248a436d871d0472474a055c0ab084227bc01480ab22ca03341938921016a104c0b840ab815618340148a1713de1b5c50a81fb02e6248480a80cd064e375470d80b50ee607242d48cc30e3e284c0ce843f03c105ce50a80ab0c1a00a450b89ef0dae05cc0668dd50ee61f6466193ad0666284a0b9c9ef22ca28540ef8029142e02ac50c86cf0676080483e847f0ee61dd450887d90f4a409c5098417141e167c47d90a50c6209f40c589c10936454a055c6db10be08aa014c9ef0b8600a450a86d901560b840e18a1910ae330c319817322ea4a049ec8ae7141e284c4f389c10436199461341c385c232aa055c5c30052285410381c3198627bc83e876b21261dcc3d2870d0db20a04490885f082a283c8e58875015a01d413f89c106ce4bb48a9823f06ee0f0c1e0924b06e20dbc05541c3840e217c37081c3045717fc2af868a8387217c1038029142a27bc83e87730fb2070c2d38a110dc21e943b787570b8608ac8d882bf088a181c32a91bb0c421f4429592ef221a27541b8836f078643348e484150436283c4359153138108ae3b987d913de00a450a86d9050224840fe84e08387081c4f78029142a1b642e18281124207f442f93c30452070c27042298c3e4f0c370855f0be617f47de85ae8387217c15f8603087e29840e14207805228542e189ef0502248442f8207045241f4413877320521e949c2861f0c064cd40e191b1057e10fc8d99351198a0ddc1e18c5b141d08a61038029142a170c1708d0b2051081e9448029840e0a0449080d513de00a450c86d31c364f44066402985ee106420f89ff0b864b8450889ef04fe283c1bc89c125da08a43d380750e9600a451b42298502248420c87c5067a283a0e1c2bf038646c2103c419141d032e11581a10646032c50c8a17138227bc4ff85510b42118c64b88010ff61dd410389210e821ce42938c312056215a103c7b914264fcc50d865d000a27546d18ae70452089c69740cb864608ac0d08255040e44d441f8463091e2ef45a18ac508362e8421b85a103f20d844418773073e032a12ac1a1064612940fc8255091e0ba45b8896b15661ce406985a10ed605dc441909300ea152c165425583420c8c2528011177a260c5b98ac50dae034c231807d0f8a15941388857009642e46eb422b83420c8c00b822b04fa0ce421582fd1e0208bc82592b31aee1ee4231825485fb0c8c17e823d0446215a19cc01706460eec19c823d256a088c42b8e188673104c1dd83ad04fa08ac00b81a1064605b40b18351089a30742c2920722fe47ec36b80d511d2)) (q (ReplayFast.packedGroup 6 0x1fc00f83b9072e006411d8065249601cc22782b1242a008c119851d06a2058c0f485791f223e3c0cc88c080470ee411d8045072e228421a8c2300461d941bd816d098901ce11c85250c0e170c02980c1003e00644508065024e11cc23a86a90d621ae40ed81d303c60554018842d10f2139c1eb8d77026e0b4c15840538c0e04bc00f80cf018201fc1dc80190476181c2e182310472152c02982a727921834064841300e6068c03d40739d8e29441c887850eca4b1c8d3830f1f263ae2029c05301ea138c00f83b908aa175420980cf0182006411d8607047218b40398bc907b6360476380a680e7181c2ea862d003e104c00c818924660afc83b40538c0e170c032823b01ea0754292823103a601cc00f83b908aa033c00c88a104724adc9e484fb2476044402983d881eb007c1dc84550826033c06080190476170c11c84e50d521aac15881212476032415880a71d8e1e1407a80d68223030406440cf803e0ee400c80cf040a04f449993a10e99033e060801f0032228430385c300ca10b41418ce9209616246bb84450869030600f80190476181c2e18065046208e42a5827d020a040421080cf2492056c06080130221056e4e285a1057a2c9c7fe8883030236c4306831c819f040400c8607046208e45738181197501fe3038231047201fc22f8ae7019e06040be40cf819e0054009815b0032228409b40cf82b608e429286070b8608c403f82a7003e00644508065089e29844579255088d01fe0ca816902b6007c1dc8397003208ec30385c300ca08e42a58197020223e47b881b1019e481c306807f05d246620d8c607003e056c0ca854b0472170c11d83b902d2065c08080ad0a4a08c415e9249025a158c0d889c5223a17ec01341b18dae034c23d4197832e068e66180cf0842104c0b691fb240e45fc8648584832f26bc0b68a50832b04f40ad417d803e0ee41cb823b0c0e170c0328231047208cc7a98f291eaa3d6c01c906f20d21ec20b4c15b027a183400f83b9072e006411d86070b86019456a807f02b6181c00f83b90476170c03282310472113c1198f531e523d547ac8039038d056e11c823b02b608cc1a8803502c6007c1dc83970c0e170c03282311ea63cb428d89d106d5056e00f83b9072e006411d86070b860194118823900fe056c7058ee71e5a1c440cc8f7282b720cc0ad8df10a3610f40cc8e1082b704ec0ad87831441056e09d88330e2e1c14912849d239e04aa03fcf611ec6382401c851b0a0e0daa011c67525e646b408082472419007e30385c3003208ec032801f00fe008c0ad8adb0c1a05a4228839d05d905a600c823b0472065c306801f00fe2b5400f807f0046181c0ad876515b6170c00c823b00ca05a40f2415b803e01fc30385c30a4a48c429c801904760194118823915ce0b643768491050a074c89a82a71b62073c0f2846302b605a6176880f089637f48cb83a10a3a47f40858ff082b70ebc5064023803e01fc30385c30a4a48c429c80190476019411882390466008c16c86ed03a644d41538db10a020d440d180351f9a3d441d0800a80ff006430385c300ca081409e92f327964e84407915d23ce2f22011c07f047208ec11986070b86006403285e30a960a9c22889d9004605a40ad8b93166a220c2cf85a116fa2ae482585e919d1056e11c823b046605a430385c300ca11444ec801b0032228429285e30a96121c0ad8b2d089e049a0adc2fb09a61a844418aee80ff08e411d82330c0e170c03285e30a96140401189d90742203c756402393da282c4e988ad09a5007e3038525246214e400d8019114208ec2e180650472178c2a58ca725ba42ec9868127089e112c9e58b27003e14044ec81b11415007e96e8adb13b60bb424584890c1a27ea00cc6070b86019429282310472152c18c801f02b6336400d923125421adc29c86e7055e16bc65390bb261a2c040e981e30032008c1838b27111609ec1f2807f02ca3eb20adc2390c0e08c40ad8ae702fa06040ca817d082e007c2e186070a9606dc03d91f511ee06ee24692aa836f08e40be8101077229420cac17d020208e4303823102b62b9c1dc801f0bc6152c4ed8a5113b607ec8fa8bb909a62bda0bec5c3003e10b4292860702b601949258283209633a42b190cc82b7007c303812f8b863dda00fc2af003d033e21084cc803f08ec1188239003e2b9c097815b0772108420980c9019e01ec763878506e1056e09782390a4a181c2e18231003e2b9c1528319047601942f1854b19b2006c91886b7024e2c046e283370896076c0e981e309ca1a9c18b8d7709ea056c28089d90329056e0798765063e165c465890a825f149430385c30462007c0328205025e336400d92312542049c6e2832f0896078c0db817d267904be1028030819f08ec3038239194a06ec16d401f802e181c29282a5063208ec2e18065046208e400f832f0662076466c801b251604bc13e8105020203dc02980cf03d6314412883170cb6136c9fe8ada825f181c29282390b86336411882a500364a2c11d8065025e0a348a389d907320fa428e810902b50a3611d85c30c0e178c2a58adb0a020f5450441d986620cbc303823b0b8601941188421002248340648053019e0c2c12381d8819f076c0ee9034803f181c29282a50b8608c411c817d0022483400f86b70d121a1c2fc84352792) (ReplayFast.packedGroup 6 0xb84030827d27b209ac0a8801d237a00548fb80c280c32b6c11182e1047a0b8456d806101be088c135818101c64b540258db104a6059a071c27d2171037e111814f04fa08f408780491efa070c07186b9235242e4129406195b60b84111827d27b209ac0c084fb09e6018411e8075021e487c6c392d505ae070c15182a725a6230c0ae80df031e2b8c31b8b35020a25d2030c26b03024b5402580610cd21a420b3c2e115b6059c02580610c1a43d20b3c223029e09f411e918900924f1c6a1404d85c22b6c1358015018a4f64111801b0476006412982b3057228c410b850f0a4e3a540be804d0d6220e2030c15124c2054422c859715c5012e1708adb044609ac00a827d02ce062411e92390096350c0a980610d720a4c8d4834304a50626111826b018a006c293928b20f6085a0b3c26b002a062413580c505c22b6c111929b04fa08f41de819505260a940cb816727e2495c18441678d7246a40ee816708a5065e82f8ec72479065611182d905ae35ac35c81db03c6183c3068167235239a4945418985c22b6c0a8801b00320ad4149825319d20ad4149818903a608142298f7c831309f40c48f7d0d521ac435c91a903ba0d7c92d90528313076c0f182d10d561acc0c4401585c22b6c94d827d27b2088c0a8801d2172005435c86ab0d6616d48f583091efa143c0ed823d04ee0064293817d03134a941af905282fb2b6c15d82e11e4e00243478e03007205f47cc821d19321cea00acadb04460b8413e8015029e4fbc9ec82e1217200740a88fb5014210aa0c0c8df15b60b849ec8a0282fb0c646d88af082a305440be815121760a0448f81fd247a2b6c13f88df05760b8420c8a010b4a034c2e182810b7202e48a1870721261e7c40c826f224e086c02f8535044208fc81987eb047a489c4698da51d3d05f659a816993da121c5964151a47a05a420c92d51de22b6c17093d911be0a040a8891f01a607f40ab862b02fa129c82388ff063212bc8c99337171505f614081510172247a0b4cadb05c243620a8cadb05c2436420c8ca6826b292c5c78b1312ea2ae4537919b01a610ba08fc3290e8d042659591451fed041e29885331f3904160fe887721fa41e2081c35d02034b0c1d4900081f7034c06a8ab481ef253442b89db069a40ba07ac95512d20b8c49740ab9926430a053c599168501961228758807b00e41b5402b80ca029c015843b0b324a22015c2f7007a00ac10a8601026900f6015803d014b180417b90d123b100f601e827d020201940538103014a3a4c0a881ca814b02941558e94807b00ac952803d11360bca01ec10100ca029c9d183fb00564a9401e810301d202ac30582f1007e08f407d93732212219c2c5902a8157102c85d40658156029c593828101ee152c2b883b301ea040413e82391d2606046d18e950632019207ac0f7076615c401580ab014e0a0407a81810212047a07ac27d01ee08fc2b8854b082e02ac07a84170f0a00ac01e81030c1a029426b40f5814e0a04066807b01ea06540dd834481ef105c015803d014e040407b810504fa065c116817d02d21e140c484d719760cc4360810702ae330a0c4c4170f0a00f401580ab014e0604763811f819a01ec87b811f068a367c1748d63214d05a60cb822d02fa040401580ab014e06240c082271222047c0be8181082e0e5c01e810301d2377474b8e9f03320fc40b441999d2a0f8c990882b0fc60a8c1734189832e08b40c441978056040c3068400832b2cfc72090951ba905f6692802a823f01ec52690f7068a047c246909b22ea1c02029d10316ad00ae055828102fa00ac0ca81971536014c34e8bbe832f166c194819d213506561408118805705f40ca81970b2e0654140817d04fa02ac0538b2709162b54274909b0aa200ac8b64197891613b20cac17d0502165c0ca8991091a2fd417b884e832b05f413e80ab11e22f3c55d8b37091a3f545cb802b8a9600aa0bec0a717a102ae055810302fa0aac052417d82024bca055c17d03be00f405380ab027a478a0bec17d03130404749417d84fa00f49a584d70202040c03d813d065505a673c83f51ee5056e15a81a71e7231920a8c9db15b60a0485d8ca70912122c1e98443266e0cc43e18a2f0405037e5be8897165500f60ad80a7007a02ae14089910e6a2fd201ec03d075a02ac06f90d108f2076c73f8103014a09f40828017080219fc27e8151059211ca055c0ab02b7037c00b845b0ca905564f191c517bd04be55f8e4124c612045cc412787de3942088c5c90f69014602881e481bf183406f41099b462c6a06fc991014e0a048db848d0c0e2fd2055c0a71fad01460b18312807b0144303845b0079014601e8103014a183437b403d807a029c055403d802e00f469280a70b3210ea01ec017020609f4983823d014e00f42288051089a41d432a84f122e242ec96e9298807b005c081810104fa4c1c11e80a727460fec0749013021203ec43180df0d7200f42d8848282130a0400b8103020209f411e80a7274610343f69171221211ac225843f0caa1b9c2ed8325132103ee94187e31bba214474f40f596822b0c5cf8bbd03f23fb2067c01714a103063c28e92814f2a5ca02407f9c963742039c0fb05dd019692482bd1ffa2712029c28115360c9c5b2402397261234504401f821213da00cc2390c0e170c118805315ce)))) (q (q (q (ReplayFast.packedGroup 6 0x19ec42080f702a20a042dc80e90832038c04b40e981fa210407b81510d9a0ca41a5876b21261dcc3d2867b050209fc08480fb22b203a2084c96b12da250c8a98ff715fe0f0c4b7910312ad03f642080f702a20a0407e841904fe04240868a93021e25ac4ba896d128624d436980dd064e1d1427f876b12de057c470833112ad043e0fe80fb11d203bc369870b14de1dc4985410d81fa042413f884101ee0a044898977172e29c455d80b52609042613f8419108203dc0a8828122ca25dc5cb8b7501f61b4c05c88e881fb0424358810d01fa0cd48ad410d90820544140931f012d042642081510502042404b827f108203dc7788151050204345358971016a11c2086c0f704021b7413f88410502170432c85af026a19ac2468a06821305ec07ec841172e11b450640f781ee03f413f8aa508322cac4208b35166e2ca40848b2f0f424f4452a41098f7205a207ec8411e8e2cc207bc841166a27b4981828112ba27b40fb827f08322ca4140916515062cac4ae8aa50212458c597870711c23c8c84982a515fe1ab458240e9850216e45ba8b2911722a4c071c01b0b860ca414088d701c61b8413f80e9274603dc3a3897118b22ada07bc32916de3f0c2588fe116da474c1f984451b0a180c11681f50cdd03a68ea80e38b36006c9e8928881530064970401b907a00ac054801b22f62822011c02b0861006e5b8802316664b3c00d8b8901c613fc53640e396e2459441d4023a3aa2824599802301c62e52011c8d71f163e249ca401b80462e543358f8b003628243dc80e91705008e00d87b91706008c50480e3166503a62438b92804747545c984871411006e599801b00460ca45ca402380360c645c6866b0382008a00dc01b171a03a407b8b9501fa29b434e8b7081fb409c054820681ef2e343a38b7081c729b40fc86cd0cf64e748118773005625cc21b8b7081bf006411e40bb828a185c0c385cd058d00360448e0901ee3d9c05d83a1075604347b180c31cde03f4487862f001a3d947b483fb1a5a1e5c00c87f702223db205dc0bb01c611442948f7b01be39ba071c0171eda3da433e80f701761a4c7b385c901864e6c2f38b97100a1954820886101c503de07b844d03c903de0448e090246058c2258f6d1ed21a4c33e80f7037e465c4dc40f7901e03da086c0891c120eac085c80f018502ee05d8e6f1ed20fdc1dc83ad1ec6037c228844d1eda4e6c3498f670cfa11845e0939f175902ee1dc83ad1ec600ac06185110112382405d8451089a4e6c06c8f6681773da406180891c12079401a816301763db42258f6702161184148810d0f1e1e2c38b87af025212cc21c40bb818614440448e0903ca00d48088f511ed2013c2f186350cfa0db40a684571e563d3409085e1059a438c05d84490bd6117c9b4880281ef3db406180891c12079415c836d01c708b479540df815a3da40df91970355035e8818f2514a645f2061c0c3015a063a061c0c31d81031609e88f8818700ac0618fef009e438c34a40c39ed63e6c7fd406782c60792026c5c300ce01241408011045e2b9c062804b00ea023402681df129a276c0de83b510ae03dc25784a924b242b446d404d809202341cb82810b7201348718e991e7606d41a883b50776223457592e30086312447e8f5c809b04f413f8e93269626941178049072e16e402683b12146407462486971e51013613f8e93045e019c573804d134a364402483970b72356c4648a5111de428a033c0490776012c0628cc30502012c062812d017208bc02482bd00ce0e5c9ef81df04fe05544e286cd0652411a033c281025a011c66190e31aa20d840bd89c518b20552030cf4f04ca3a9a024c04b050242e42e180c500c2012408791891b0e019c85d92dd10d211d4358844d089e41ac0618cbb1fb21e7404b40c385020544034813d105d0186062828104fe08bc025807500c2035c0618319039625344ed90250e161dc48cd8ca681af0a0403083bd018a09fc85c804b1d2609340e891b50bde48e4528928881872b9c85d4061818a0a0413f822f009601d403081512176329c5739333039625344ed9025091612243858a3d0ee20d3a030c2812172418465d404b883e1064140804b002e49bc27990670a52195491390b9278a3a4c182815080971b9486d804a809b056c15c404b818a030c2e1827f045e01340308281083e489c025841921724f1412684fb213e204c679882f01be035c18082d7021e0ad206bc04b0502107c913881301ae037e1308ae881af0a04409882f054a4f22062c5c31955030e2e1841f0096054432a860702a10186025841f0dca01840a886570caa181430d4061883e0a049138e97074a3a7a026c281083e170c02690b900c1030674b8e9f05d601fa030c655143a0a04372841f08321e1491383dd21b612b406b8d971d2a349419b404d8502107c03084190f0a489c02593fd02a1012e20f84190dca0a0403a85c304fe489c0258fd900ce01343144061a172348a026ccbb1aea3a4a025c281018240744b58b6916522acc74987c5047e0a6a00dc02b12e50056015801502a20a0a00ac06115b6088c135818105c24b5400a804d0036012c35c9272802b2b6c11182e1002a09ac0c092d5018a0a4c6d88153026e012a00dc26b03020b8456d80610036005496a822304a601348d4804b03c643aa00acadb0446) (ReplayFast.packedGroup 6 0xcfc0b3865d000a06b43d1875719fe45548e0807a815f059c06a833f117622fc17e817520f203bc0cd8213006602bc0a58148828b09fc0a281670352033417e830723422ce2183c11308262ca416782eb96860b96247807a85a31ee459e42cf814a2d1413f828d8b2e2d020d4d0db02250516383828d019a01ec08987b9167a05d417e870715ba0cfc0b381450352035459c84131652123c5a1861f23ad0a3608987b9167a2d0456e833f23aa459403d8b43168a399430a848f0cba061c594859f0393104c59c411382ce044c16784151672035459f81ff0b86447c5a1827f154e16949938d3f03924f0c30f8b45051a08dc201837725510b3e16791f4851b187c99a8113167e0d041a3850b087e10943398a6105190b3e59f93270c3e044c2b893350231044e0118167059e02945a28b3f022605c4066411382ce2ca4089807d00f5044e16780e904fe2cfc5948081062637746ba811308fa187c59d42cfa2d22cfa0a4c14909ed09de2ff845d002e32ba130c0b9056109560239043199e387209cc0b50daa04e2114c8ed01b5078e6f990b4839315ac11441418c6a05020afc32102bd06de12a8c2c833b17141e740b787562ff2014c19d072e06643dc817313ea27e49e88419005226a44f880b701aa082c1b18c2d2032067e11b8048833b05cc2e189f882e7166403d416fa55a320a0aac173019a02d40ec413b817a0ac209cc19f039223fa095c21d025a469412940118b66004206dc00d1ec1035e9a580d6817709fc91b4079863e07d40d8848f03c601e420f819c80f307d40d881b7025604e40a8831905d60b2c3b787a71022123c24381550f7204d40f18413042e1d5c37f87190ed61dcc0a281f90da6185419f859f031602ec33180db0c7e14640aa87b9026a19940f18413042e167c167827704c201e40b7805b027614d41fe42cf878a051a09dc6630e4e1ca43c686fb20de087c80f849f0809036e0aa87b9026a078c209821704ee0984299854f0e4e1e3406d8146827306c418c877502a20b2c0fa412b83620b940a840458276011409c4087985a04f4095808701fa08b4616804f071a33b401282e70d560c1a043c087185a04f4095c2ab08b9021e2e08c2d027a06cc1c693d1025647a4043412b882a026416786b1185a4f4493f804f00d608b411c8237027a064418c80ad05c20bc41688473087e04ac41482c882570e5c2dc8f8307ca0e2428885570fe21c5409581631c410b3e616804f088217042e2813d0b5e0b3c15582d108de115a008c011096900ae01593ea818b00ac06240f5805603d2192c02b09290c7e01584ce838b00440e241138056044a114c011045105ce015817283cf00440f3431d8056129218bc02b07990c46015882e861f0044512430b80564a5a058c02b01610c1e015835e8603004421a42fb80564f9212ac02b04a90bce0158ffe85df00ac64642eb805623ca173c02b24a10b8e00888cc85b700ac57e42d98056211216bc02b1fa50b4e0088fe485a300ac32442cd80560f2a164c02b078d0b1e008928a8583004482b4279805609e215fc02b11e90af60088310826f004409b42bb80562a4a158c02b26010a9e01582c08537004431242958056241a149c02b11090a3600890d2850b00ac14a42838022421a140c02b12990826015820884fb00ac495427780562132130c02b109100be008802e84a700ac4ac42458056256a115c02b1261089e015894a844700ac4a242218056250210ec02b128d085e015898c842b00ac4c5420780562622101c02b124507ee015896083eb00ac49741e9805626720f1c02b12ed0776015897883b700ac4bf41d98056260a0e7c02b12a1072e015898e838f00ac48c41c3805625220e0c02b125106f60158924837700ac49641b7805625520d8c02b134506ae0158916834f00ac49e41a3805624ea0cec02b13410666015891c832f00ac4b241958056259a0c4c02b12710606015893e82fb00ac2154169805610b20b3c02b12bd056e015899e82ab00ac4cb4151805625a20a3c02b130904d6015899a825b00ac4cc41298056249a090c02b12c50446015897c802300ac008410d82c63762084c145102902a60548afa81f732f41fb914c81ef114403140c98626042407d802b019210c48b280f7107d04262dc80fb003603de70180f717de00ac7048903244638d471c83e707f103ee07b80c31c12145c015839701f616e404c8e370a62155c3f987331a2e043471a40fb872e00ac064817b0056032471d819101f62fd409e81e5021e38d41f880f7018618f4714822d1c2e14cc084822a821f00ac086c9031c0504261f887770b2e01ec3bf848d099103ee01580fb03ca125470140fb9c1203ec31780f7018600ac020822d1c06385c48185331c6a4b7c6608599180503ee0408e0301ee00ac78540f781ee0ee41d980fb1c1103de704810901ee38d2084ce090b860d8c01580fb07f20f9c21584071c7103f6015828281f738d41768c228037025c00d40f7901e09946f1406b81ee3dbc33584bf210619b434986dd028e0a0400885c304fe32c407d8237045a03f4294806b06b103f62e185b90012380c7938f3d06661a5207dc28101ee032425f8f6f0cda09fc65881df1e7503de14083350191026e11b8378810f026c7bd93a308ae13c40438e7281d308dc02640e39d120994797409781fa)) (q (ReplayFast.packedGroup 6 0x4c4137409b800a01a426e93a30a0a0b6c04ac199091a09fc1108397001e16e42ad87eb20b2065404a87d321261e7c86a88a7224d025606581c502a101a613f80690b86106420a8097012a026c0cf809d12024d2c089800e813b01ac0408b6109122d9a034c09d082a025c04d8419017201a204ec0b7013a025420c815b02f6068a05bc415012e02dc2458489021e02940dd410f812a07d2060c06b010206c205bc09b082a025c007819f01720eac05b40bb84c639c205bc6d9040203b4385877120460e9418c84d1021e0c4a04ec191185a026c20a80970b8609fc007819f075624049a580b68137105420c8097012a01ec2458bbb014a4a1a04ac415012e106413f859b000a0b6c03d92910ee61c3424581db06fa2b02038c27f1aea4c7a036c27900da0b542a0405d882a107c13f8d7503a20c2c0ce8a1f041207aa026c63502b9012e6f782651c2901265dd81db02b23902019c2370095007e13282c4801f00cc00f800f01360122019c01f0092003c04c83bb0139007e00782370092007c05d83970b864eec01f920b0066312473d403380920e5c1b4877d0fea1de482d8353000a003c1168415009a1e142e185b904ca384c79a8f7f041e461c02d80950aee049c69685090dd216740bc81430585007e03885c3009a063c13f801f01260cbc126401f801e170c11b801f1bda08b4746805b1cf600dc1068049082a01343c28ed50aee0d5c469818f072e0eb4768805d053a1bf4030903306461ba414592f4803f170c007804d031e08dc1168049082a1e141cb826502363dfc79a803306ae0254107805b075a3de414e8061003e3bbc26a844d1f01007e0b1801e80e3012420a800f05c2170c20f80bb019a013411f827f030a2c9c00283490ee61dac386909300e203e405a914323962af205dc0bb0b863efa05dc049082a0302024c5c304fe02ec61680491f7e4d2c026407183b62b041588fea80930124038411b9c2603ee1328dec809302ec066800503e630b413f800f009216e400d82e10b8610641938e9f069208fc3b5909300f603e405a807d1bd903e6111926303b902ee02485b90036170c9e893a300e23efc20388b7013e084417c83f701f101c69d1800f045a16e400d85c3251245240409055270a07840264049846e003e2dc8071009228dc00785c31f7e02ec9b980f6817702ec00785c3013e084205dc00f07ee170c02480710b72006c05680bb05f203e61d08e528177170c0078fbf00e2012451b93730b72006c2e1838e80e3003c2e180bb00e103063c2804c8177003c04c80c0809b170c74f4049801e170c0268c2d009201c620a8fbf0f0a3a7a007c5c3001e01ec026804b185a01d403880bb056243dc75a40bb819a001424686d922220762038c00f00e2213c04b4071872e0122007c27f01f20e5c51b81a10b86003c372841926c649dc42a826504c6216c06182a7120a06dc1ca83d0801f03e41cb93a30b8609fc07c81a1116e106403d8397146e068405d80710a8e0e4c207862b02ae067407d811b05ae003c48284c31e760584638411b831e35d474f40fb841230b40f5830d19c103e607c81a10b8603ec73d8c491d9503ee13f80f9146e06842e18097082a16e4132825f1e92063c6ba819d051e03da07cc09703420de207bc3c1116e006a060cc2d009a170c2dc80c100363efc04f88b68183170c616804d0782027c7df409d8b86021c06183c1013e3efc0438c2d071a05fc93f806b0b8631dc18a86b10d4e1acc116836f05a501762e1805d24fe30b4043809f027a027202ec5c31da2017481c8e630552063a04ec4c302c63efc03d403b9d2600ec0604073a6c64afc13d4063847a4ad41198eb5075603f404b841500c60f042e085c519760a3c6ba85ae80c708f495a80fd10c603ec0d0404787f239b2017c02f047608ca017c06304663d4c61b90a325c6098c0238073013a0e2c7e58351032201340d980f901fa00bc13a811b14523f72031c2330776018c11780f7121e4e9c937844d09e60f841ef804923b60bca07bc233047603dc1178063028a3d747af8f5b1e523d5c1078533084643b20a2c23300c6421411d80f7045e08341328eb51d023adc7578eb30a66108c2268eb0824f0fbc7f94113875602de05b8deb07d637a205bc3f7024d02be05b8fbe800b02bc0029206815f0b3c0578b2902d6044a057c0051676121403d40058226059c00280af16520514052928d143a0bd403d8e65154e2d0497080d3047609c427741459686052c057c0050226413421980af019a059c3dc80c7167a22945a2817509421f1c3909360815f044c8ea8005015e0bc49ec40af800a044c6d1837727a22d040b3807b03ee2a9c18e841316721c3c8934005822600148b28b45015e2ca420f828c815f044c00291d5022600141cb814527a20c72002c0af1682044c20f8b29000a0294175400582261ee459e80af1682107c5948145154e106459c85a5019a0bf40b380d315ba2d140a4865d1686001438587a301e20e8489340af8b7205140578113018e029418e40af819a02bc0a4c61f23ae044a057c11316860b4456e86150b7239945a28145154e168419f81130cba095c002818b0aa21c2c05781c91651051608981450dc62d0c0a4814b85ca2ca20a4cadd022605143718b430dbe2d14362827f168209ac22f839708262ce4168859f0c2a) (ReplayFast.packedGroup 6 0x4019841f012e01f46168095801e383413281b880e3170c0008033083e025c03e8c2d120208fc034827f001e088c0ee80dd00e101e603e8001185a107c04b803300d2170c03c8a3726c602540d08fb6812b000420f8069006601e451b93630b86025c03e8c2d120209fc04a859b17ba035c0c084b70269025603e80bd0b36060203cc07d052a00a417082930b860004019841f012e01f46168901047e01a413f87730ed61e94849809501f20bc417b859b00f1000603e8001005201a413f8207043a068c06e809b24c608fc052815b1b8e1dcc3d280b7046e025417890310382073c084812c816f0004034820704fe087403e81a3005202940ad8dc70ee61c7c04d9263047e0c9c61682cd027607047498165034902960008069040e09fc10e802900fa026c931823f15fe094c03583311d29026e0d18327164e424c3b58dc720460d240ad86d305c20a1c0f4407d800200a4034827f00fa0d6c8b28253040e087418d934315fe0f0c3a1913b0ec604aa03ec27f00fa026c3b9876b0f4a424c05280c1016e051c1138ff722a62bfc09a83c30cee0912060c0a501d201f404d87730f4a02543b59093000209fc10e8aff065e094a05bc0a501d201f404d87730f4a02543b5909300d209fc2e1841f040a025c06080cb0b3601a413f822301f20684893823f045a02da065c8550b3608fc07c40c1812e01a413f85c50b864d8c7dc8a37010e2402052c00100d2171486d8206812b01f40008069001e16e406480950182449c05282068183003c03e80c9000209fc10e80a5883e0eac04b409b80d200a400080cb04fe029407485c10b8a170c04d810f02b6107c04b81f503f20b2c1a480c1036203d43cd8900821f03a401486cd25220d2c0fc82e1146e086c86a93410e921e94142841f00f6025c1e2919d02521ee40de40cb842e4a440fc8202814b089c94881f9038d026e2dc800f0192025401480dd224e02743d3823f0e963a5486a821b146e0b841a590fb0d9a030204acae50bae036a03ec001005201a413f800f0652056c10b8227083e037404b825d00e30e7c04e4001805201a413f80010fa61f748498775069e466c83e8319064e0b8403880e9146e086c0ef821721aa089a038c181031208ac035811c800301c400081ab0052080436c84e10002137416685c5097a124c7e08110800301c4034820309ba01a49d1839701d201c4014827f001e16e404a847f0ab61fc43818001038e026c1a7807d2335026e3b590930ee61e9426e806927460e5c2dc800f005211fc2ad87eb20b6080436c84e10676169406e912722a6498c23384650792090c1c3409589ba01a49d1839701d201c401482010db2138419d827f0b82171400785c30b72071c2d280950f1e416438287eb0002156c318863d20fa08cc3b9876b045a1e948498187224e454c931865b093636941e1823f221a162c28782c9057a072a04ac27f00e2137403493a3038e0e5c014800f012a014c31e907c812b137403493a3072e03a40388029040209fc00785b90ab602543f880530e060d3c8cd800100fb030418c831280e300a410086d909c201a413f800f0b72123424584810ab61fac82c807101d201f404a8053069e466c83e80c10632140a04ac2230386032c052822680fb077410a80cb014a085a038c4dd059a01c48cd807d00a6077425e818880fb088c25e822a80e30c641939339034d014e3b9876b0f4a424c893906f21a900a6034827f0b8a170c002805303f62aa405c80d300e22d3c0358095083e00cc8b28b2b14b224040f8934b22861c1c0af8b090cda026c5ee8deb0d1a01f4014409b896e440c5a4409580a601a40388b4f04fe2aa40fd80d3000a02e45a5902d0e0e424c04a835b16120904137869911fe12bc5a49027168d0256002806900a607ec05c827f1552034c5a5902d0e121c6c0388b4f14b212f46c588ff16121b443898b4c80e3166c0024053800a09fc007809b0e0e1e7c0298221017203540388aad083e025c04a8aab078a0ffc1cd820b147e166c8b28ab0812b09fc0298071155a107c04b80330b8a170c06b810f120101c613f80530442001404d870b0fae1c2438d87070f3e01a426e93a300e2355c1f58c5a80e3170c13f8221017207fc06a84a7156201ac4698397001e16e46d287eb0fe240cc3818817012a049c038884a824f01ac13f800f045a01c465d93390c7a2aba04ac22101723a5403f8319045e08b46ee8e9310a6077c9428a3e80a7026c383879f2126001403485a501ba2bfc13790d51fee449c8a9823f04360f0c05b93a300a6065c16c809480a701a410d80b7274600142e180b900a607fc253812700d630b45878b5b01d208f40439232824f0e5c00785c30b72234c6d287f10f02049c73a91f91d2d049e02f800f0a660e5c2dc85c311a636943f5905907021fc438183bb1bba0edc2408fdb0b460486809844d1ced014e0298b0a816f003c2e1841f0066025c51b83a31202021c701409b800a09fc00785c30b72026c05b80b901aa458c07681f70242234c4de81270746006c20f89f6824f01d400785c30b72449c04e87a7047e1d2c48087e321aa006c7ed83ad007d02762d2809d224d048604d80b7000a02e48b185c5185a436c16d40b78b8a065c05b810fa1b630b205bc41f012e00cc13f8221000a170c480823f25d20f1406b8120813b))) (q (q (ReplayFast.packedGroup 6 0x1174073824908f2101c76388570466428c02383a70575029e27280e703a6395201ac9df261e00d202ec0a700b9010e48589e1160500be021839700ea308c017404380ea00bc059835100860e5c28d836b0ef21dec82c9041045e08ec7948f5d0a6643041da8f5520de121c24c8f5a816701d40178397184601d4017851b072e0ed41df8f551eba14c4716836509461de45429059089e3d64214822f1e51027e9c1809f10e502be674806a8103026c1748080815709ac03540a58ba6021c9d04001800249f204ec0010531026e0008bf481330004732409780020bea04ac00105cd021600082be8103000408c407d800203ca03cc001107d01c6000891480db00048db406b800203f2034c00104f9018e0008a9480bf0004519405d80022d8a029c00116b9014600089b4809300044fc4041800205f201dc00102d1008e0008022806b00045de4033800228ea016c00116c900ae0008bbe805300045f84021800235dc173933105dd007602d900a8027010431e8618801f00ac158400d897a106a001cdd907de383a000c5c30026000420f8033012e02549758001800600841cb8013005200040fe806904fe003c2e185b9001a01d407b802d003a08b401a8e9500fe1f8c18c805b06921dcc3b5870d212600ec317855b0fd61fc482c90330e0620341488d532016498c7f5882b04b211347a2403b805200040fe802d000600d474a831906921dcc386827f00d2003400e822d0b863a5403a81fd00f203bc05c807b02c61ff4415403584fe01a401480010042000c006802d003a08b42dc8397001e30b4043813d1e4e130c0b180350a223f6a00ece93015a020403c8fad003a137c474402d8b72004c2e1800d00ea03dc0018001005201a413f800f05c218f40b681a1017200b43f188d32022036401b8120805b01ac0408ac922b228f2006c00300260004014806904fe003c2e185b9001a0b8431e802d01ee380c6ee81a1063202b403580811592446c8ac86d917e500b601083970b72003c2ad87ef0fee1fac82c800d05c2000c00980010052170c1dd80e9045e30b401d8e9500fe1f8c02f880d055e04142f58468801b000c006823701d230b4749400d9c063774043823280070004014806904fe003c0018075001a18bc31e807902ed003600180e90716008411b83bb00ea09fc9a5823f000200a403485c3001a0c64193802d0199003600686d922223b1c066400d83fa2b1c006826101e221dc181870721260142001c021000649fc1bc400d958e1dcc3b5870d212603bc05c8e40800709fc9a5823f00420e5c014800103fa01a400785c30b720034469800306320c0c0248063069208b43b9870d01de03b406a8ac7230a2af441383eb01c5012613f80031aea067411f80290002003418c830303a216e400985c301ee01a42e2800f05c218f451b81a1043609e403681d30092014c65280850411012606a8ac715921d1c6928aca8007170c00688d30b72004c07b823f00420e5c000802900d209fc007831300920b84901863d02da28dc0d087f104361c0c02980d10006020a029c23f03fa03bc8ac87070e16424c3eb826d00a21b6427084af01ae271a028ca8f1a4a2b4a024c5c311a60004014800f0b7232ec116884b230a034c7f582ff11d100362dc80130b8603dc01083970002003c05c80b303420b84116804900f6099c028800d08a24a4c9ae815c809308fc0108397005200040fe806904fe003c2dc83191aea0d240ce876b2126390403d848d025e12042ad861f0fd62e84562905900a5008603493a2803b02b40358081017e4b244744013803a00a400081fd00d2003c2e18013012e4d8c51b82e1004200fc18c83490ee61c341d592a3120100fe1d58e02804301a4009827f0b8a0084482832524fe0674665868c804301a413f801d00264d8c51b80970b8a003c00f8d75033a1a3423582a906e5007e1d5831280270074009802900d209fc20f8099075a007c9a58021146e00fc763854305c208fc024882701ae0a2429581e1198611ac1bf403f803a09fc034801f004228dc170934b047e02641d6803f083e0e5c0098001005217042e2800f033a35d4529907700e2012441382890a5640840df90d700b901c62dc80b91cea132c425405d86ee0004014806904fe00b4024807b157e1204069809d173100b673a82631d79008614780ab03ae067200fc099003a0eb401f839700d209fc00785b91d2a377474b888908d2007c1708a37054a02aa00fce950632170c9dd8029000207f400785b91d260d24116877300e201fc38680b91fd6461200ec3b5033d004e03585c3003e0eb404b8901075a01a413f85c51f0e19b43148013003a0d0c128401f80d6170c0108097003e4062010c27f00d200b4010828f00d600fc1cb807122b60cd402e4071801e16e474b93b300fd0086035867b04fe170400785bb0cb2093c74a8e9703060084234402d80d60004034827f0b8217142e185b9017201c400d83ad005a346c0ce402d8b72170c2e285c104fe01a400080b900e2006c20f8029051e28dc170802d01724e5403c88e9017e1b6459180eb15a101e606a80d315922b1c24689c280e301ac1cb890120323e1c32c866d0c524344009901a800301a413f85c50b8601f4000841f0066025c6168901269601e4038809b1f0e19b43148013015e406c25d409b8b86) (ReplayFast.packedGroup 6 0x4411c822d009e308c1329018809f004402293150e5e1fdc014804f1c8a12ac712404f8022011498a872d208209947658ecd02823a12005c04f0016004400ec2630191002e00b804f0016098c061400b8016007409e8c2c803b098c02781e5006e014a005c04f00220c4c0278017031e002c156804f045a099492e872d2082098c74181411d85002e02a804f045a00741338037002e004405b800a803b497439887030e2a00741d581632346168c745401d803a3a0a02ac04f04c60792027c087009d014e1d5800a809f013c00b801101f6013c15582a90022404c98a872f0fee099401480111bde34dc6ef404f8556005c154801120264c543959033045a01ac000826504d60e5c027800b103d013e6a98e8f01fe3962016c0ab1aa500a6016802900aa014c14f804f002200cc676808080ab00a400b802d00a608b4035826b00220a7c80993150e5640cc008818f0626354c94940538052012e00b802a807f019c064402d8052005c14e802a805300b411c802d003200a40008397057204f46118c2d003d00b601582a1053e117200fc01f012d00a615180288057004401f4029854a1172011c3970001004e2038040802300441dd80008023008c117806b002230b420e8028802300040358235046e01d401a808b072e08bc11d8011026e04f492c8c2301c2004c00f8088804701ac011808b045e004409b83b5007602c405092b280270a8c1578339058e0c42008c23700020eec000808d006608ec03a8035072e08bc1da8c230022041c009863d0c32096c0348ced0bbd00a601290608023059478d4005807602d4054800d00ba0004028819100d609ac0028f93066e4b4c06483b3075a004475c4005805601ac2da80e5000202d40548029001a01740169103010a3b1c02a800501320242016c23900a201ac9598397081221cc22580950b2e012a015c05100d64acc1238001016a02a4014800d00ba0644015812301764f84029818d005a3f140b79081060100b602e800d016a02a40158123005a00a2029c05d00aa00b609c806c80573294019402980ba00a40b8802b014600b2014c05d00d9003603a805d005201c40b8800d22222d12014c07500ba02d4076870b0ee2014c6ea88770051014e5b0859700a5017600080b500a207c40c8860d00d64cdc18c805f00ea08dc046823b27c203b43858771196a0c5c0b7803300ba02745af405fa66e01ac306867b00020e5c05a80a9196a012c02f82750662417c9e9803a80bf08e400b807e8097234c0498051047a01ac039829d009601bc73d806102363b5c40f404ba026014402f8dd900964d746ed405f91a601ac1358051015e017c72c800b1ccd02be54c93150e5640cc6a986351d1d024e6ee84691d3e18d4049409580a20574189884b012a08e4469818f0c6a017a04ac05110960c4c11e8cbb002e049404a405d891a466c02e40a9832230b2040ce0302c6130a03fc0511d2611a403f8ddd024a3a5a013c02700d500360ff800c80cb0204019401181860044032407d83e207bc023407984ca382a000c00100f2123c019404380fa077c021407385524ad2037d1ed1f09019602892931e5500460e68d52800302cc000806b004600543718073066e0bdc00884b900c90046028806f0166008c00a800100e60bdc11e80a9066e1b8c0358079146212e400881e70cae0c1412a828280e7008c8ea80b280df008c05991d5004602cc2b386e3002a01ac000833700ca02bc020406580ca091c14140699cc20994773403f80a208f2000c001047602cc11b8caa803f099c04a40018166007c00091d51859007e01f80b3267201e400f8313031e006411c82b9197605b409e8ad4807f01e4064806f007e49fc00f80c3047201a465d403f9d2a00fc085406f819202cc03c805125be0bb400c82390a76379c15c806b017201bc959807280df09d403785528177014406f40b7816e032205cc3a7012d02de1d580c280df06bc14b806f0dd502ce04d80150045029e03e80438b2e010a044c089012f036c1328eb880f3008c00a80788127014474f807f00bf01ac135853319210146049822f045a017c028409581763ae2049c27300d5017e116822f00be01ac1398f3b1c0601a60b6803280bf08bc116806b04e630b40da80331066096c0f1405189f200ca024c3b50a9100ce03d8599012600cc034805f009212f40bd805080931664049803300d2017c04a81df104e012204ac59900d2017c02890a70091024e2cc806900be047c02440698b3200542cd8032808f05cc0344035805e08ca00ac60d0dbe1a2c3338c4d002a031c08b8017075a0dbc18782e3044a01aa00ac6df09ca074c626869300820054154845d08ae00d4345866705c60dd47909242806b1b7c8b2801509ca1a4c154845d002e09dc170804107f607540f6868b0cda196c18c8c4d185a143c0108095046e08fc8a090130126011c066800500f600d404b824b0035025e3b6873f185a025c2478154812f09a410c872b20b634e46f483ab1da9011e6168fbf0226166400d401580821b7c8b284e503aa074c34586670cda19a465a90d1189a1a4c61691d9008e029c05984f1002a025c16e4015808202dc226847722a210446bb83e11d264e9c9418014816f22f422b40b385820dd483a85f0814f1b7c65a90d1189a182c05382e2808f0104616823b002e)) (q (ReplayFast.packedGroup 5 0xab4154829f000e00040078325027a4cdc005400f827a0aa415682f70d260cb4026818e8017292492c9234800f002411480090186036c064939b1eda00e43774003800200240198427000601ac13582f7045a0e5c003800b001e0024058803b004a027c1c6904b1c160e148a78cc2801f00241cb806b04d6058c76f85110a66354c39d90330f021fac2ac8487007a455477383ad1dd1002e0048033084e0bdc116800b0012005461680a518320a9c04d82050c6a385401884c71791002e0048397084e01ac13581631dbe14446a9873b0f0230b4153803d040a131c7734003800200cc009800300d609ac17b822d072e001c979800a800f0024213829d0556001c7008e051c2a14cc51140078012109c0b180111dbe001c6b4400b82aa123400740038066002400a82f700d6002c2e98205235e006c099803f004231dc1f681630005006e00484270556006c70a86350135006e008809a8017004c17b800b04ce00fa009c0090025002e0048427053a0aac005815500224efa009c10d1cad002e004800b1bb10046004842702c60b7a005c0091cae39f4735814d1cf5002600480110176002c00480290566499415a400b802200ac00b800b002601e46f2401380020e5c611400b803a004c01b93150e5e1d740058009005200440118051017609942cc823d0566006c932801f019e0ecc743816d21dd00760118c49002600dc98a872f0eba002c0048029005608c400c82b304ca096c00f93a5003900ae004802a803b00a47dd8f8d1f4a00747d4401f80523b347428eab1d46007631c816d092d004e004804a80170024008802901760ad2004c0130552004400e80130012002c00f80c5047213647df400b847208b40048037262a1cac00982ad0016007c1f883f506a600dc28e8029041a4c747528e8b1db60ea429985cb0b1e132a00fc3f90013007c00982a900160c94004401f80260aa400f401380160bdc0088045262a013c009802d008e08e415580c90c1a014c1fc8c2307ce004472883970082101c08140478052021c15b402d8016004402293150e5e1fdc009802d05560072016c0290022389472385cb208a390a009c00b005a08e47cd804707f23efc611839700260402029c7310f020fc43418db900f6123c5e0404789b200b611c802d001614740148163008e19347e44047805a058c02380110016011498a87310e061474805811500ae016402d807700fa00b402780ad001608b47cf8d050556064c7cb402d801608e478d8011008a4c543959033045a00b477a404f809e00440298f9b04ca37aa029c04f04ca3e6c11c84d91db1013e027801f8016007a027c2ab0016) (q (ReplayFast.packedGroup 3 0xd41cb800b0156014411e80df001e005c00687df00b600447d38da71b1a1de43c1800520661c14460821f01060d44275931b0de612342cb813d00c500261d98008800f006c0008051003a005c2b480190ac601940ef8f3f000e004c00f802726ca04fc1aa401f8546004c0a98027026d0076028800b0479006e42780008017000401788650016005400d80a680172194000802f0016006e000823b045e004c0a7808f0036496400e80270536012200ec30900d5006e070806a80274a6c035400980123d52008c0091ea5003e0048f28801b00247af400b850200340218764800f0a040028764800708dc116806b0006) (ReplayFast.packedGroup 1 0x10472000a000c0ab000201440028035003a005c00c8006800b001400a801b00c9001e008800d001e369c3bc9033102e0022002c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30102 : (runProg 6 (evenMask 217) (s30102,get4 s30102 0) p30102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h44 h54 h76 h82 h84 h86 h88 h90 h96 h102 h104 h106 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R Z7737 u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z5013 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),Z5959,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z3004 90),(R Z6748 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z164 u20 20),Z4158,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5166,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2249 44),Z6099,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3196,Z6920,Z3196,Z3196⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4698,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1478,Z5650,Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6235,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,Z7081,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z647 79),(R Z4873 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z5775,Z1789,Z1789⟩,⟨(R u113 Z2738 113),Z6558,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,(R Z7280 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5034 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2074 104),Z5996,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3051 127),(R Z6789 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4366,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1318 90),Z5441,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2318,Z6130,Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z6945,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4742 u76 76) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1508 22),(R Z5679 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2550 49),Z6314,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z7151,Z3458,Z3458⟩⟩,⟨⟨Z694,Z4902,Z694,Z694⟩,⟨(R u44 Z1827 44),(R Z5794 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u63 Z2815 63),Z6591,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3682,(R Z7366 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1025 22),(R Z5093 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u106 Z2112 106),Z6031,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3099,Z6840,Z3099,Z3099⟩⟩,⟨⟨Z284,(R (R Z4520 u96 96) u102 102),Z284,Z284⟩,⟨Z1349,(R Z5477 u102 102),Z1349,Z1349⟩,⟨Z2368,Z6160,Z2368,Z2368⟩,⟨(R u127 Z3261 127),Z6989,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,(R Z4802 u96 96),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5722 u96 96) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6446,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R Z7193 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4957 u76 76) u102 102),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1868 u108 108),(R Z5816 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6662,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3733,(R Z7483 u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4088 u76 76) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1093 22),(R Z5147 u96 96),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u44 Z2191 44),Z6066,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3136 63),Z6891,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4598 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z5603 u96 96),Z1394,Z1394⟩,⟨(R Z2478 u40 40),(R Z6200 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3295 127),(R Z7038 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z579,(R Z4851 u96 96),Z579,Z579⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5749 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2682 84),Z6503,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3589,(R Z7238 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z750 79),(R Z4990 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),Z5860,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2958 113),Z6719,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3767,Z7649,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3848,(R Z7763 u110 110),(R u1 Z7 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5018 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2006 104),Z5968,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3008 106),(R Z6753 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u84 Z173 84),Z4176,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1248,Z5181,Z1248,Z1248⟩,⟨(R u44 Z2259 44),(R Z6104 u82 82),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3216,Z6924,Z3216,Z3216⟩⟩,⟨⟨(R u1 Z414 1),Z4716,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R Z5655 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6256,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3393,Z7115,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z658 79),Z4879,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,Z5780,Z1800,Z1800⟩,⟨(R u113 Z2745 113),Z6567,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,Z7295,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3895,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R Z5045 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6006,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3062 127),Z6818,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4438,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1326 90),(R Z5456 u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2344 u110 110),Z6135,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3249 127),Z6971,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4747 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u22 Z1515 22),(R (R Z5708 u96 96) u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2575 113),Z6346,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,(R Z7176 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z702,(R (R Z4910 u76 76) u96 96),Z702,Z702⟩,⟨Z1834,(R Z5804 u102 102),Z1834,Z1834⟩,⟨(R u127 Z2837 127),Z6606,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,Z7424,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R Z5127 u96 96),Z1065,Z1065⟩,⟨Z2135,Z6038,Z2135,Z2135⟩,⟨Z3110,Z6850,Z3110,Z3110⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4538 u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1366,Z5486,Z1366,Z1366⟩,⟨(R Z2374 u42 42),(R Z6172 u82 82),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3266 63),(R Z6997 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4811,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1627 u24 24),(R Z5727 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6458,Z2645,Z2645⟩,⟨Z3542,(R Z7199 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z732 15),(R Z4962 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨(R u49 Z2920 49),(R Z6690 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3742,Z7594,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4106 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5152,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2215,Z6071,Z2215,Z2215⟩,⟨(R u127 Z3152 127),(R Z6902 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z353,(R Z4614 u102 102),Z353,Z353⟩,⟨Z1413,(R Z5607 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2511 49),(R Z6210 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z7044 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z583 44),(R Z4858 u96 96),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1735,(R Z5753 u102 102),Z1735,Z1735⟩,⟨(R u84 Z2689 84),Z6522,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3613,(R (R Z7244 u82 82) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),(R Z5000 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1931,Z5865,Z1931,Z1931⟩,⟨(R Z2987 u26 26),Z6723,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3774,Z7688,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7850 u110 110),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5023 u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z5979,Z2029,Z2029⟩,⟨Z3018,(R (R Z6760 u82 82) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R Z189 u76 76),Z4186,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1260 u26 26),Z5185,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6112,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨(R (R Z3227 u110 110) u118 118),Z6933,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4726,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1495,(R Z5663 u102 102),Z1495,Z1495⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z6280 u110 110),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3413,Z7120,Z3413,Z3413⟩⟩,⟨⟨Z671,Z4890,Z671,Z671⟩,⟨Z1814,Z5785,Z1814,Z1814⟩,⟨(R u54 (R u22 Z2763 22) 54),Z6572,(R u54 (R u22 Z2763 22) 54),(R u54 (R u22 Z2763 22) 54)⟩,⟨Z3661,Z7333,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3990,Z35,Z35⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5050 u76 76),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6016 u110 110),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u44 Z3079 44),(R Z6825 u110 110),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z256,(R Z4478 u102 102),Z256,Z256⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5463 u96 96),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2351,Z6146,Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z6976,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4753,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1533 90),(R Z5713 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),Z6411,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R Z7182 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z709,(R Z4916 u76 76),Z709,Z709⟩,⟨Z1848,(R Z5808 u102 102),Z1848,Z1848⟩,⟨(R u127 Z2849 127),(R Z6616 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3704,Z7433,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),Z5136,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2182 106),Z6043,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3119,(R Z6859 u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z305 15),(R Z4550 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1381,Z5504,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z7006,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4834,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),(R Z5738 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2664,Z6470,Z2664,Z2664⟩,⟨Z3560,(R Z7227 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4980 u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,Z5833,Z1896,Z1896⟩,⟨(R u113 Z2940 113),(R Z6700 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3756,Z7637,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4116 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z5156,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z6907 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4634,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5615,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2525 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,(R Z7052 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z618,Z4864,Z618,Z618⟩,⟨(R u106 Z1753 106),(R Z5758 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2693 84),Z6536,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3617,(R Z7249 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5004 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u54 Z1941 54),Z5870,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6731 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3799,Z7699,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5027 u76 76) u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2064 104),Z5990,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3037 63),Z6781,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4334 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1268 90),Z5189,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,Z6122,Z2300,Z2300⟩,⟨(R u63 Z3234 63),Z6937,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4736 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,(R Z5675 u102 102),Z1500,Z1500⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6299,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3434,(R Z7133 u110 110),Z3434,Z3434⟩⟩,⟨⟨Z690,Z4894,Z690,Z690⟩,⟨(R u44 Z1820 44),(R Z5790 u102 102),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u54 (R u22 Z2769 22) 54),(R Z6586 u110 110),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩,⟨Z3668,Z7344,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4014 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5054 u76 76),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2105 u42 42),Z6026,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u44 Z3087 44),Z6831,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u22 Z263 22),Z4510,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5471,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2358,(R Z6155 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z6982,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4760,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1553,(R (R Z5717 u96 96) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2622 113),(R Z6434 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3503,(R Z7189 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R Z719 u110 110),(R Z4920 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z1856 104),(R Z5812 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2859,Z6628,Z2859,Z2859⟩,⟨Z3726,Z7450,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4082 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1082 22),(R Z5140 u96 96),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6058,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z3123 u108 108),Z6885,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z317 15),Z4581,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1389,Z5596,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7031 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4845,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5745 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u20 20),Z6490,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3579,(R Z7232 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z746 79),(R Z4986 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1917,Z5855,Z1917,Z1917⟩,⟨(R u113 Z2952 113),(R Z6714 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3762,Z7643,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z152,(R Z4146 u96 96),Z152,Z152⟩,⟨Z1167,(R Z5161 u102 102),Z1167,Z1167⟩,⟨(R Z2240 u108 108),Z6090,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R (R Z6913 u82 82) u110 110),Z3175,Z3175⟩⟩,⟨⟨Z390,Z4688,Z390,Z390⟩,⟨Z1447,(R Z5622 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z6224 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z7070,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z631 15),(R Z4868 u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1770,Z5763,Z1770,Z1770⟩,⟨(R u54 (R u49 Z2707 49) 54),Z6547,(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3632,(R Z7262 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5009 u76 76) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1946 u40 40),Z5954,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u90 Z2998 90),Z6738,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3826,(R Z7719 u110 110),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,Z7738,(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z5015 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2002 u40 40),Z5960,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3005 106),(R Z6749 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z165 u20 20),Z4168,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5178,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u44 Z2250 44),Z6100,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u54 Z3197 54),Z6921,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4706,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1479,Z5652,Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6248,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z648 79),(R Z4874 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1791,Z5776,Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z6559,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,(R (R Z7287 u82 82) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z948 84),(R Z5042 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2075 104),Z5998,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3056 127),Z6790,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4426 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1320 90),(R Z5445 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2319,Z6131,Z2319,Z2319⟩,⟨(R u63 Z3244 63),Z6961,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z459,(R Z4743 u76 76),Z459,Z459⟩,⟨(R u22 Z1509 22),Z5703,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2551 49),Z6318,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7169 u110 110),Z3460,Z3460⟩⟩,⟨⟨Z695,Z4903,Z695,Z695⟩,⟨Z1828,(R Z5795 u102 102),Z1828,Z1828⟩,⟨(R u63 Z2820 63),Z6592,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3684,Z7411,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4038,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1026 22),(R Z5116 u96 96),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u106 Z2113 106),Z6032,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3101,(R Z6844 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R Z294 u86 86),(R Z4522 u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1355,(R Z5478 u102 102),Z1355,Z1355⟩,⟨(R Z2369 u42 42),Z6166,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3263 127),Z6991,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4803,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5723 u96 96) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6448,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,(R Z7194 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z726 15),(R Z4958 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6663,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3735,Z7567,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4090 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u54 (R u22 Z1094 22) 54),(R Z5148 u102 102),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨(R u44 Z2193 44),Z6067,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3138 63),Z6898,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4602 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R Z5604 u96 96),Z1400,Z1400⟩,⟨(R u104 Z2500 104),(R Z6202 u82 82),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3296 127),(R Z7041 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4854 u96 96),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1712,(R Z5750 u96 96),Z1712,Z1712⟩,⟨(R u84 Z2683 84),(R Z6518 u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3591,(R Z7239 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4991 u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z5862,Z1923,Z1923⟩,⟨Z2965,Z6720,Z2965,Z2965⟩,⟨Z3769,Z7657,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R Z7791 u110 110),(R u1 Z9 1)⟩,⟨Z811,(R Z5019 u76 76),Z811,Z811⟩,⟨(R u104 Z2007 104),Z5970,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z3009 90),(R Z6754 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u84 Z177 84),Z4178,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1251,Z5182,Z1251,Z1251⟩,⟨(R u44 Z2260 44),Z6107,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6928 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z415 1),Z4718,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R Z5659 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6260,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z7117,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),Z4881,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,Z5782,Z1808,Z1808⟩,⟨(R Z2750 u118 118),Z6568,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3647,Z7296,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3974 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5046 u76 76),Z969,Z969⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6007,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3063 127),Z6819,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z244,Z4454,Z244,Z244⟩,⟨(R u90 Z1327 90),(R Z5459 u96 96),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2345 u110 110),Z6136,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3250 127),Z6972,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4748 u76 76),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1516,(R Z5709 u96 96),Z1516,Z1516⟩,⟨(R (R Z2593 u82 82) u118 118),Z6347,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3488,(R Z7177 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z703,(R Z4911 u76 76),Z703,Z703⟩,⟨(R u44 Z1838 44),(R Z5805 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3699,Z7425,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1069,Z5128,Z1069,Z1069⟩,⟨(R u106 Z2170 106),Z6039,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3112,(R Z6852 u110 110),Z3112,Z3112⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4542 u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1367,Z5487,Z1367,Z1367⟩,⟨Z2401,(R Z6174 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z6998,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4812,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1628 u24 24),(R Z5728 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z6459,Z2647,Z2647⟩,⟨Z3543,(R Z7201 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z735 15),(R Z4964 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1892,Z5827,Z1892,Z1892⟩,⟨(R u49 Z2921 49),(R Z6691 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3745,Z7633,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4108 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z5153,Z1129,Z1129⟩,⟨Z2229,Z6072,Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R Z6904 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4616 u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5608 u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),(R Z6211 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7045 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u44 Z584 44),(R Z4859 u102 102),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1736 u42 42),(R Z5755 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2690,Z6530,Z2690,Z2690⟩,⟨Z3614,(R Z7245 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z757 79),(R Z5001 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u54 Z1932 54),Z5867,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6727 u110 110),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3793,Z7689,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5024 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2061 104),Z5982,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3024 63),(R Z6761 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z194,Z4188,Z194,Z194⟩,⟨(R u90 Z1262 90),Z5186,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6118,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R (R Z3228 u110 110) u118 118),Z6934,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z4730,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,Z5670,Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6283,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,Z7125,Z3417,Z3417⟩⟩,⟨⟨Z677,Z4891,Z677,Z677⟩,⟨Z1815,Z5786,Z1815,Z1815⟩,⟨(R u54 (R u22 Z2766 22) 54),Z6578,(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩,⟨Z3663,Z7334,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R Z5051 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R u44 Z3081 44),Z6828,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u22 Z259 22),Z4498,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5464 u102 102),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2352,Z6147,Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z6978 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4757 u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1536,(R Z5714 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2598 49),Z6412,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R (R Z7184 u82 82) u110 110),Z3496,Z3496⟩⟩,⟨⟨Z711,(R Z4917 u76 76),Z711,Z711⟩,⟨(R u104 Z1850 104),(R Z5809 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2850 127),Z6618,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3706,Z7434,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4070 u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1074 u86 86),Z5137,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6050,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R Z3120 u108 108),(R Z6878 u110 110),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4554 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1383,Z5505,Z1383,Z1383⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6183 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7012 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4836,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2668,Z6482,Z2668,Z2668⟩,⟨Z3561,(R Z7228 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z743 79),(R Z4981 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z5834,Z1897,Z1897⟩,⟨(R u113 Z2943 113),Z6706,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3758,(R Z7639 u110 110),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z139,(R Z4118 u76 76),Z139,Z139⟩,⟨(R u88 Z1156 88),(R Z5157 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2236 u108 108),(R Z6086 u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6908 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4638,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1424 90),(R Z5617 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2526 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7057,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),Z4865,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z1758 106),(R Z5759 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2694,Z6539,Z2694,Z2694⟩,⟨Z3618,(R (R Z7253 u82 82) u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5006 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1942,Z5871,Z1942,Z1942⟩,⟨Z2992,Z6733,Z2992,Z2992⟩,⟨Z3800,(R Z7701 u110 110),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R (R Z5028 u76 76) u102 102),Z917,Z917⟩,⟨(R u104 Z2065 104),Z5991,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3045 127),Z6782,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4346,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,Z5191,Z1287,Z1287⟩,⟨Z2303,Z6123,Z2303,Z2303⟩,⟨(R u63 Z3235 63),Z6938,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4738 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1502 22),(R Z5676 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6303,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3452,Z7134,Z3452,Z3452⟩⟩,⟨⟨Z691,Z4897,Z691,Z691⟩,⟨Z1821,(R Z5791 u102 102),Z1821,Z1821⟩,⟨(R u54 (R u22 Z2773 22) 54),(R Z6587 u110 110),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩,⟨Z3670,(R Z7349 u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4018,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5055 u76 76),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2107 u42 42),Z6027,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u44 Z3088 44),(R Z6835 u110 110),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z4517 u96 96) u102 102),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1341,Z5472,Z1341,Z1341⟩,⟨Z2362,(R Z6156 u110 110),Z2362,Z2362⟩,⟨(R u127 Z3258 127),Z6983,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4764,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5719 u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6436 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R Z7190 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R Z720 u110 110),(R Z4953 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u104 Z1857 104),(R Z5813 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u54 Z2870 54),(R Z6658 u110 110),(R u54 Z2870 54),(R u54 Z2870 54)⟩,⟨Z3729,Z7452,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4084 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u54 (R u22 Z1083 22) 54),(R Z5143 u96 96),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6062,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3124,Z6886,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z318 15),Z4582,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1390,(R Z5598 u96 96),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6195 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7033 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z567,Z4848,Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5746 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u20 20),Z6492,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3582,(R (R Z7234 u82 82) u110 110),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z747 79),(R Z4987 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),Z5857,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2953 113),Z6715,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3763,Z7644,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z154,(R Z4153 u102 102),Z154,Z154⟩,⟨Z1181,(R Z5162 u102 102),Z1181,Z1181⟩,⟨Z2241,Z6091,Z2241,Z2241⟩,⟨Z3177,(R Z6914 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z391 88),Z4692,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1452,(R Z5623 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z6230 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,Z7071,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),(R Z4870 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1786,Z5764,Z1786,Z1786⟩,⟨(R u49 Z2712 49),Z6548,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3633,(R Z7264 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5010 u76 76) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,Z5955,Z1977,Z1977⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6739,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,⟨Z3829,(R Z7727 u110 110),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,(R Z7744 u110 110),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R Z5016 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2003,(R Z5962 u82 82),Z2003,Z2003⟩,⟨(R u90 Z3006 90),(R Z6751 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z166 u20 20),Z4172,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨(R u44 Z2251 44),(R Z6102 u82 82),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3200,Z6922,Z3200,Z3200⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4708,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1481,(R Z5653 u96 96),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z6253,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z656 79),(R Z4875 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,Z5777,Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z6560,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R Z7291 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R Z5043 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2076 104),Z5999,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3057 127),Z6808,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4428 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1321 90),(R Z5454 u96 96),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2342 u110 110),Z6132,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3247 63),(R Z6967 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z460,(R Z4745 u76 76),Z460,Z460⟩,⟨Z1510,Z5704,Z1510,Z1510⟩,⟨(R u113 Z2569 113),(R Z6336 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3464,Z7171,Z3464,Z3464⟩⟩,⟨⟨Z696,(R Z4908 u76 76),Z696,Z696⟩,⟨(R u44 Z1832 44),(R Z5802 u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u63 Z2826 63),Z6598,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,Z7413,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1063,(R Z5118 u102 102),Z1063,Z1063⟩,⟨(R u106 Z2115 106),(R Z6034 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3106,Z6845,Z3106,Z3106⟩⟩,⟨⟨(R Z295 u102 102),(R Z4530 u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1361,(R Z5479 u102 102),Z1361,Z1361⟩,⟨(R Z2370 u42 42),Z6168,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3264,Z6992,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z518 15),(R Z4804 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5724 u96 96) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6454,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3539,(R Z7196 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z728 15),(R Z4960 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,Z5824,Z1873,Z1873⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6670,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3739,(R Z7584 u110 110),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4098 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u54 (R u22 Z1095 22) 54),Z5149,(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R u44 Z2197 44),Z6068,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3140 63),Z6900,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4606 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R Z5605 u96 96),Z1401,Z1401⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6203 u82 82),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3298 127),(R Z7042 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4855 u96 96),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1733 u42 42),(R Z5751 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2687,(R Z6519 u110 110),Z2687,Z2687⟩,⟨Z3594,(R Z7240 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z752 79),(R Z4992 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,Z5863,Z1929,Z1929⟩,⟨Z2966,Z6721,Z2966,Z2966⟩,⟨Z3771,(R Z7663 u110 110),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7795,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5020 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2009 104),Z5971,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6755 u82 82),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u84 Z183 84),Z4182,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1257 u26 26),Z5183,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2261 44),Z6108,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3225 u118 118),Z6929,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u1 Z420 1),Z4720,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1493,(R Z5661 u96 96),Z1493,Z1493⟩,⟨(R u113 Z2540 113),Z6264,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,Z7118,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z660 79),Z4882,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1812,Z5783,Z1812,Z1812⟩,⟨(R u54 Z2755 54),Z6570,(R u54 Z2755 54),(R u54 Z2755 54)⟩,⟨Z3649,Z7297,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3976 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5047 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6014 u110 110),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3068,Z6820,Z3068,Z3068⟩⟩,⟨⟨Z247,Z4464,Z247,Z247⟩,⟨(R u90 Z1330 90),(R Z5460 u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2347,Z6139,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z6973,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4749 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u22 Z1520 22),(R Z5711 u96 96),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2594,Z6402,Z2594,Z2594⟩,⟨Z3489,(R Z7179 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z705,(R (R Z4912 u76 76) u102 102),Z705,Z705⟩,⟨(R u104 Z1845 104),(R Z5806 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2846 127),Z6608,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,(R Z7430 u110 110),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4047,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),(R Z5129 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2171 106),Z6040,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3115,Z6853,Z3115,Z3115⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4546 u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1369,Z5495,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6175 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),Z7000,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4827 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R Z5730 u96 96),Z1629,Z1629⟩,⟨Z2652,Z6460,Z2652,Z2652⟩,⟨Z3553,(R Z7216 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z739 15),(R Z4965 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1893,Z5828,Z1893,Z1893⟩,⟨(R u49 Z2930 49),(R Z6692 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3746,Z7634,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4112 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),Z5154,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z6905 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4618 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1419 u20 20),Z5613,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u49 Z2518 49),(R Z6212 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R (R Z7049 u82 82) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u44 Z585 44),Z4860,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1737 u42 42),(R Z5756 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2691 84),Z6534,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3615,(R Z7247 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z758,(R (R Z5002 u76 76) u96 96),Z758,Z758⟩,⟨Z1933,Z5868,Z1933,Z1933⟩,⟨(R (R Z2989 u26 26) u42 42),Z6728,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3794,(R Z7693 u110 110),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5025 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2062 104),Z5983,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3025 63),(R Z6763 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4322,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1264 90),Z5187,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6119,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R (R Z3229 u110 110) u118 118),Z6935,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,Z5671,Z1497,Z1497⟩,⟨(R u49 Z2544 49),Z6292,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z7128,Z3418,Z3418⟩⟩,⟨⟨Z688,Z4892,Z688,Z688⟩,⟨Z1817,Z5787,Z1817,Z1817⟩,⟨(R u54 Z2767 54),Z6579,(R u54 Z2767 54),(R u54 Z2767 54)⟩,⟨Z3665,(R Z7339 u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4002,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1006 84),(R Z5052 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2096,Z6019,Z2096,Z2096⟩,⟨(R u44 Z3085 44),Z6829,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u22 Z261 22),Z4500,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5465,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2356,Z6148,Z2356,Z2356⟩,⟨(R u127 Z3255 127),Z6979,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4758,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u90 Z1545 90),(R Z5715 u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2610 49),Z6414,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7185 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z714,(R Z4918 u76 76),Z714,Z714⟩,⟨(R u104 Z1851 104),(R Z5810 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2852 127),Z6619,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3724,Z7441,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z88,(R Z4072 u76 76),Z88,Z88⟩,⟨Z1075,(R Z5138 u96 96),Z1075,Z1075⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6051,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R Z3121 u108 108),Z6882,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4574,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1387,(R Z5587 u96 96),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),Z7013,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4837,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5741 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u20 20),Z6483,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3572,(R Z7229 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4982 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,Z5853,Z1911,Z1911⟩,⟨(R u113 Z2946 113),Z6708,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3759,Z7640,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4120 u76 76),Z141,Z141⟩,⟨(R u88 Z1158 88),(R Z5159 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2237 u108 108),(R Z6087 u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6909 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4678,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u84 Z1429 84),(R Z5620 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2527 113),(R Z6222 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7058,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),Z4866,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1761 u102 102),(R Z5760 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2700,Z6540,Z2700,Z2700⟩,⟨Z3619,(R Z7254 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5007 u76 76) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u54 Z1943 54),Z5872,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u106 Z2994 106),Z6736,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3813,Z7702,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),(R Z5030 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2066 104),Z5994,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3049 127),Z6783,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4350,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1315 90),Z5192,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2304,Z6126,Z2304,Z2304⟩,⟨(R u63 Z3237 63),(R Z6942 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4740 u76 76) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R Z5677 u102 102),Z1503,Z1503⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6310,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3455,Z7136,Z3455,Z3455⟩⟩,⟨⟨Z692,Z4899,Z692,Z692⟩,⟨Z1822,(R Z5792 u102 102),Z1822,Z1822⟩,⟨(R u54 Z2774 54),(R Z6588 u110 110),(R u54 Z2774 54),(R u54 Z2774 54)⟩,⟨Z3671,Z7353,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4026,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5056 u76 76),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2108 u42 42),Z6028,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u44 Z3091 44),Z6836,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4518 u96 96) u102 102),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1343,(R Z5473 u102 102),Z1343,Z1343⟩,⟨Z2363,Z6158,Z2363,Z2363⟩,⟨(R u127 Z3259 127),Z6984,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4766,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5720 u96 96) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6438,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R Z7191 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4955 u76 76) u96 96),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1860,(R Z5814 u102 102),Z1860,Z1860⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6659 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3730,Z7458,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4085 u76 76) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u54 (R u22 Z1085 22) 54),(R Z5144 u96 96),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6063,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u63 Z3127 63),Z6889,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4584,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1392,(R (R Z5599 u96 96) u102 102),Z1392,Z1392⟩,⟨Z2454,(R Z6198 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3292 127),Z7035,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z573,(R Z4849 u96 96),Z573,Z573⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5747 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u20 20),Z6494,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3585,(R Z7235 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z748 79),(R Z4988 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),Z5858,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2955 113),Z6716,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3764,Z7646,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z159,(R Z4154 u102 102),Z159,Z159⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5163 u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2247 44),Z6092,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u54 Z3194 54),(R Z6916 u82 82),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u104 Z392 104),Z4694,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1470,Z5630,Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R Z6231 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,Z7072,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z645 79),(R Z4871 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1787,Z5766,Z1787,Z1787⟩,⟨(R u49 Z2717 49),(R Z6555 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3635,(R (R Z7268 u82 82) u110 110),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5011 u76 76) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1998 u40 40),Z5956,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3002,(R Z6744 u110 110),Z3002,Z3002⟩,⟨Z3830,Z7731,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,Z7745,(R u1 Z6 1)⟩,⟨(R u79 Z793 79),(R Z5017 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2004 104),(R Z5963 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6752 u82 82),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R Z167 u20 20),Z4174,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1247,Z5180,Z1247,Z1247⟩,⟨(R u44 Z2252 44),(R Z6103 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3210,Z6923,Z3210,Z3210⟩⟩,⟨⟨Z406,Z4714,Z406,Z406⟩,⟨Z1482,(R (R Z5654 u96 96) u102 102),Z1482,Z1482⟩,⟨(R u113 Z2536 113),Z6255,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R Z7114 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z657 79),Z4877,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,Z5779,Z1799,Z1799⟩,⟨(R u113 Z2744 113),Z6566,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,Z7294,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z951 84),(R Z5044 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6000,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z3061 127),Z6809,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4434 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1324 90),(R (R Z5455 u96 96) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2343 u110 110),Z6134,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3248 127),Z6968,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4746 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u22 Z1514 22),Z5707,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2570 113),Z6338,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3465,(R Z7173 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z697,(R Z4909 u76 76),Z697,Z697⟩,⟨(R u44 Z1833 44),(R Z5803 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u127 Z2834 127),Z6600,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3688,Z7423,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,Z5125,Z1064,Z1064⟩,⟨(R u106 Z2116 106),(R Z6035 u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3108,Z6847,Z3108,Z3108⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4534 u96 96),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1364,Z5484,Z1364,Z1364⟩,⟨(R Z2371 u42 42),(R Z6170 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3265 63),Z6993,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4809,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5726 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6455,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,(R (R Z7198 u82 82) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z730 15),(R Z4961 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1874,Z5825,Z1874,Z1874⟩,⟨Z2912,Z6672,Z2912,Z2912⟩,⟨Z3741,Z7588,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4100 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u54 (R u22 Z1096 22) 54),Z5151,(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨(R u44 Z2198 44),Z6070,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3151 127),(R Z6901 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z349,(R Z4610 u102 102),Z349,Z349⟩,⟨Z1404,(R Z5606 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R Z6204 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u96 96),(R Z7043 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z582,(R Z4857 u96 96),Z582,Z582⟩,⟨(R Z1734 u42 42),(R Z5752 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u84 Z2688 84),(R Z6520 u110 110),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3595,(R Z7242 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4993 u76 76) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u54 Z1930 54),Z5864,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2986 u42 42),Z6722,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3773,Z7686,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R Z7812 u110 110),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5021 u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2010 104),Z5978,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6756 u82 82),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u84 Z186 84),Z4184,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1259 u26 26),Z5184,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2262 44),Z6110,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3226 u110 110),Z6931,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u1 Z426 1),Z4724,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,(R Z5662 u96 96),Z1494,Z1494⟩,⟨Z2541,Z6272,Z2541,Z2541⟩,⟨Z3399,Z7119,Z3399,Z3399⟩⟩,⟨⟨Z669,Z4889,Z669,Z669⟩,⟨Z1813,Z5784,Z1813,Z1813⟩,⟨(R u54 Z2756 54),Z6571,(R u54 Z2756 54),(R u54 Z2756 54)⟩,⟨Z3651,Z7332,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3978,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5049 u76 76),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2081 104),(R Z6015 u110 110),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3071,Z6821,Z3071,Z3071⟩⟩,⟨⟨Z249,(R Z4470 u96 96),Z249,Z249⟩,⟨(R u90 Z1333 90),(R Z5462 u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2350,Z6140,Z2350,Z2350⟩,⟨(R u127 Z3252 127),Z6974,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4750 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1532 90),(R Z5712 u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2596 49),Z6406,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,(R Z7180 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z708,(R Z4915 u76 76),Z708,Z708⟩,⟨Z1847,(R Z5807 u102 102),Z1847,Z1847⟩,⟨(R u127 Z2847 127),(R Z6615 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,Z7431,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4052 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1071 u86 86),Z5134,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2172 106),Z6042,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3118 u108 108),Z6855,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z300,(R Z4548 u96 96),Z300,Z300⟩,⟨Z1377,Z5497,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7005 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4829 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),(R Z5731 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2658,Z6463,Z2658,Z2658⟩,⟨Z3559,(R Z7224 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z741 15),(R Z4979 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,Z5831,Z1894,Z1894⟩,⟨(R u49 Z2932 49),(R Z6698 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3747,Z7635,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4114 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z5155,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2231,Z6079,Z2231,Z2231⟩,⟨(R u127 Z3162 127),(R Z6906 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4626,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5614,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7050 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z586,Z4863,Z586,Z586⟩,⟨(R u106 Z1752 106),(R Z5757 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2692 84),Z6535,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3616,(R Z7248 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u54 Z1934 54),Z5869,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6730,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3797,Z7694,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5026 u76 76) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2063 104),Z5986,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3031 63),Z6768,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4326 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1265 90),Z5188,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨(R u63 Z3232 63),Z6936,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4733 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1499,(R Z5672 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2545 49),Z6298,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z7129,Z3420,Z3420⟩⟩,⟨⟨Z689,Z4893,Z689,Z689⟩,⟨Z1818,Z5788,Z1818,Z1818⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6580,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,⟨Z3666,Z7343,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4006 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5053 u76 76),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2104 u42 42),Z6020,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3086,Z6830,Z3086,Z3086⟩⟩,⟨⟨Z262,Z4502,Z262,Z262⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5469,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2357,(R Z6154 u110 110),Z2357,Z2357⟩,⟨(R u127 Z3256 127),Z6981,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4759 u102 102),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5716 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),Z6426,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R Z7187 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z718,(R Z4919 u76 76),Z718,Z718⟩,⟨Z1854,(R Z5811 u102 102),Z1854,Z1854⟩,⟨Z2855,Z6620,Z2855,Z2855⟩,⟨Z3725,Z7444,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4080 u76 76) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1081 22),(R (R Z5139 u96 96) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6054,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R Z3122 u108 108),(R Z6884 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z314 15),Z4578,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1388,(R Z5589 u102 102),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6190 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7024,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4839,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5743 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u20 20),Z6484,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3575,(R Z7230 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z745 79),(R Z4983 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,Z5854,Z1913,Z1913⟩,⟨(R u113 Z2947 113),Z6713,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3761,Z7642,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z146,Z4130,Z146,Z146⟩,⟨(R u88 Z1159 88),(R Z5160 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2238 u108 108),(R Z6088 u110 110),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6911 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4686,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5621 u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2528 113),(R Z6223 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z7067,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z630 15),Z4867,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,Z5762,Z1765,Z1765⟩,⟨(R u54 (R u49 Z2706 49) 54),Z6546,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3620,(R (R Z7261 u82 82) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5008 u76 76) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u54 Z1944 54),Z5950,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u106 Z2997 106),Z6737,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3823,(R Z7708 u110 110),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z5032 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2073 104),Z5995,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3050 127),Z6784,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4354,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1317 90),(R Z5432 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2315,Z6127,Z2315,Z2315⟩,⟨(R u63 Z3238 63),Z6943,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4741 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,(R Z5678 u102 102),Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6311,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7148 u110 110),Z3456,Z3456⟩⟩,⟨⟨Z693,Z4900,Z693,Z693⟩,⟨(R u44 Z1826 44),(R Z5793 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u63 Z2814 63),Z6590,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,Z7361,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4030,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5091 u96 96),Z1023,Z1023⟩,⟨(R u106 Z2110 106),Z6030,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3093,Z6839,Z3093,Z3093⟩⟩,⟨⟨Z275,(R (R Z4519 u96 96) u102 102),Z275,Z275⟩,⟨Z1344,(R Z5475 u102 102),Z1344,Z1344⟩,⟨Z2364,Z6159,Z2364,Z2364⟩,⟨(R u127 Z3260 127),Z6986,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4767,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5721 u96 96) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6440,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3528,(R Z7192 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R Z722 u110 110),(R Z4956 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u104 Z1863 104),(R Z5815 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u88 Z2892 88),(R Z6660 u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3732,Z7465,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4086 u76 76) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R Z5146 u96 96),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6890,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4590 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,(R Z5600 u96 96),Z1393,Z1393⟩,⟨(R u44 Z2466 44),(R Z6199 u82 82),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u127 Z3293 127),(R Z7037 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4850 u96 96) u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2681,Z6495,Z2681,Z2681⟩,⟨Z3587,(R Z7237 u82 82),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z749 79),(R Z4989 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),Z5859,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2956 113),Z6718,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3765,(R Z7648 u110 110),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4155 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5164 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2248 44),Z6098,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u54 Z3195 54),Z6917,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u88 Z393 88),Z4696,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1471,Z5648,Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6234,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z7078 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R Z4872 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5774,Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R Z6556 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R Z7269 u82 82),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5012 u76 76) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1999 u40 40),Z5958,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u106 Z3003 106),Z6747,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3831,Z7733,Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30102 ok30102)
