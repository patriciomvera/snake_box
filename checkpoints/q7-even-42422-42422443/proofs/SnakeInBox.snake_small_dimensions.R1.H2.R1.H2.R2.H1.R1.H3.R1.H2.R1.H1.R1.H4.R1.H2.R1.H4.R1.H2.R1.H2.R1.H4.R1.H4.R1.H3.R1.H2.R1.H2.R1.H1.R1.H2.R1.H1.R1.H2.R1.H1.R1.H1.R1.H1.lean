import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33576 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 1080980466318344236) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717199) (lf 103363220307976) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 8117414162626811232298) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 1335392) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 8855392031758801862734) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007239381) (lf 120955675049996) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389615707) (lf 7305793462074738245692) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 981863890047156240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 81370840555540) (lf 8120639513) (lf 8120639513)) (node (lf 14832853205) (lf 8707709960891962720276) (lf 14832853205) (lf 14832853205)) (node (lf 9445859000902036996286) (lf 990907373722501202) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230805) (lf 102265050841116) (lf 121506572230805) (lf 121506572230805)) (node (lf 5302181895) (lf 882803389875388466) (lf 5302181895) (lf 5302181895)) (node (lf 108807751488355205487820840) (lf 11946229810) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293509))) (node (node (node (lf 1597579) (lf 13086588952) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 11677728814) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 828737103596027912) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 103359462211632) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940485) (lf 117660831187030) (lf 9731940485) (lf 9731940485)) (node (lf 11215841098488869093392) (lf 9298239993616737894484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672278) (lf 972880883000770572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419804) (lf 990910677894529084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237015) (lf 819747494782369816) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 13289119814) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 8117513229723985657876) (lf 1827035) (lf 1827035)) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 1080949679992864796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094341) (lf 122610043617348) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314408036) (lf 12617121852) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342675))) (node (node (node (lf 882786900221427845) (lf 13087604776) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361377491) (lf 891787498379329544) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 990900775847247920) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842263877932630150) (lf 702640713149677584) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236851) (lf 122604673695752) (lf 7852236851) (lf 7852236851)) (node (lf 136354006221012) (lf 9932767252) (lf 136354006221012) (lf 136354006221012)) (node (lf 139104664527037) (lf 1098986069003206724) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345598996) (lf 11677319192) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 14764728412) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925351) (lf 11140923430) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 1826977) (lf 117659019165736) (lf 1826977) (lf 1826977)) (node (lf 15772278987) (lf 1004418179181199434) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 14497136710) (lf 7449731119) (lf 7449731119)) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 138551552344108) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538393350157) (lf 136353669906516) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132995510293) (lf 666609716033650700) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872496543863466164280) (lf 8707709980683172020280) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 87970662170760) (lf 113259361976336) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669479) (lf 14966423564) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 118757188304916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 118760544010310) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 131948912312344) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 105015708942384) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 13153894448) (lf 16443613413) (lf 16443613413)) (lf 3506479)) (node (node (lf 6509830169) (lf 11677319212) (lf 6509830169) (lf 6509830169)) (node (lf 15906414733) (lf 120953259155548) (lf 15906414733) (lf 15906414733)) (node (lf 70926084153393) (lf 14765719644) (lf 70926084153393) (lf 70926084153393)) (lf 3506545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878287698908119056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 119853210615852) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998050958) (lf 120955406614536) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 882806686598234160) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664227982) (lf 1080977167783559246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 765688909446594572) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980599019) (lf 882808888037507132) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190542357) (lf 1134986279256850448) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 12819185706) (lf 16644513974) (lf 16644513974)) (node (lf 14832853149) (lf 8117450179329202356244) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 120960775422044) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914654638229) (lf 10469769244) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023044231) (lf 1004410481391730744) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 107764488110136) (lf 16040960235) (lf 16040960235)) (lf 3162443))) (node (node (node (lf 1089541) (lf 1597464) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 8043735274921919152174) (lf 57727649128457) (lf 57727649128457)) (node (lf 63228026200147) (lf 7305757404690416893960) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028053) (lf 103361072824368) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3154255887) (lf 138549404860512) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 1080983764853325914) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 118756651696140) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792886373586534460) (lf 1062952873401057340) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838675991) (lf 963862685005709336) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 13556768842) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600452128) (lf 118757188763668) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293453)) (node (node (lf 270351) (lf 11274649640) (lf 270351) (lf 270351)) (node (lf 1477224662940811272) (lf 1062957271447494724) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 13429788193594314358828) (lf 12617318460) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 107214597963820) (lf 10134560903) (lf 10134560903)) (node (lf 129204361715851) (lf 138550948364346) (lf 129204361715851) (lf 129204361715851)) (node (lf 8043744303020015894674) (lf 74773770665992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 6979977264) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398541) (lf 92368640737296) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852204053) (lf 909801897895477256) (lf 7852204053) (lf 7852204053)) (node (lf 1794139) (lf 9932963860) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 8707809066472044118084) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 13825064984) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 1826920) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 103365502009386) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 1826971) (lf 136350717116456) (lf 1826971) (lf 1826971)) (node (lf 15772246155) (lf 111057654505546) (lf 15772246155) (lf 15772246155)) (node (lf 16175194287) (lf 13556645962) (lf 16175194287) (lf 16175194287)) (lf 3260771))) (node (node (node (lf 756683911430455428) (lf 12215148598) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068532865973856059404) (lf 136353804124246) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12544308438262509764628) (lf 91268860657676) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775554745) (lf 882806689014251576) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 9664462864) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 945832893937762316) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 1098959680723877908) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 118760544206918) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 6862945485923151052828) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 122608700391472) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 14093533232) (lf 7047274567) (lf 7047274567)) (lf 3359031)) (node (node (lf 319523) (lf 13825065004) (lf 319523) (lf 319523)) (node (lf 129755929673868) (lf 6936606350433440595976) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991730552880) (lf 14764802140) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 927831143100301328) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1117024657037197356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965263) (lf 828737101985349640) (lf 7583965263) (lf 7583965263)) (node (lf 9224480056519836713138) (lf 118759604289584) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 16912769148) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688749) (lf 9298239990318203011150) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470204565) (lf 76971183046668) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 891816087292264508) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108525670547) (lf 783712100156669976) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 14966734898) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 891794095449096212) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 1098999263142936668) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386137229) (lf 927827291588378652) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 891820484734795844) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 14497022008) (lf 16040943819) (lf 16040943819)) (lf 3359055))) (node (node (node (lf 4630618117) (lf 837759151358033948) (lf 4630618117) (lf 4630618117)) (node (lf 101166412513416) (lf 117659958689846) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 846751503716155400) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 107757508788272) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956871) (lf 756683904919994384) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322978) (lf 1135039055815114848) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 93468420816916) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180253) (lf 8117459212916736180292) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159251) (lf 1134999473395925016) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 1826896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 8707854076080038838292) (lf 876645) (lf 876645)) (lf 3490065)) (node (node (lf 778267) (lf 92365419544616) (lf 778267) (lf 778267)) (node (lf 58829979639883) (lf 122608834707526) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 13153992772) (lf 139104396091621) (lf 139104396091621)) (lf 3244381))) (node (node (node (lf 13355835527) (lf 548908) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 116562057658446) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1744981) (lf 9002956938666584981512) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 120960775323696) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072140) (lf 9664036880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 1004418174752014344) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 765693305882492948) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872510601273245884) (lf 1062968272469459012) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361555) (lf 16107044888) (lf 10537361555) (lf 10537361555)) (node (lf 16912982202) (lf 16376127604) (lf 16912982202) (lf 16912982202)) (node (lf 8929278100447367282850) (lf 14496907306) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424553)) (node (node (lf 1564815) (lf 8043735271623384268840) (lf 1564815) (lf 1564815)) (node (lf 14832722117) (lf 122610043732050) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 1769552) (lf 16040911023) (lf 16040911023)) (lf 3178861))) (node (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 138553095848026) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307530389) (lf 101164465455116) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641107641) (lf 118759604486200) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10403094675) (lf 7822347307946563190800) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 14966489108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 828743700665794580) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 120960775323728) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 8855193845887406506012) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1728707) (lf 14965932080) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 15838576688) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 1400995) (lf 786476) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 7748299118475156291592) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 16375513192) (lf 140753663541484) (lf 140753663541484)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1080971122617221136) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 113261375242286) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434513) (lf 74772159791112) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599349) (lf 1098979471933243440) (lf 8389599349) (lf 8389599349))) (node (node (lf 86321394720907) (lf 1080977173353726030) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941055115281) (lf 8855419056655101018196) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002017000365523092) (lf 1062926485121531916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 990895278289190972) (lf 2072701) (lf 2072701))) (node (node (lf 116558702747794) (lf 85768349646872) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124557991190806554) (lf 14966816828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794719) (lf 990873288056635412) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 981870487116922908) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4765294601) (lf 122608700489796) (lf 4765294601) (lf 4765294601)) (node (lf 15772246187) (lf 134152767569976) (lf 15772246187) (lf 15772246187)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 89620667432988) (lf 13221568645) (lf 13221568645)) (node (lf 101166412513416) (lf 8855401025763917086774) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 972885280778911752) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982748884) (lf 107759119401008) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892706443) (lf 85771570872336) (lf 13892706443) (lf 13892706443)) (node (lf 4094107699) (lf 666607518017028104) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002144061472918) (lf 103364025614356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224719037) (lf 118760409792580) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429905047) (lf 119852807585816) (lf 14429905047) (lf 14429905047)) (node (lf 4094124077) (lf 1769663) (lf 4094124077) (lf 4094124077)) (node (lf 1925349) (lf 11140464678) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 1319067) (lf 100066832859176) (lf 1319067) (lf 1319067)) (node (lf 12175328513094792527882) (lf 990900776048754758) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063399416036) (lf 13154189380) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408225))) (node (node (node (lf 1122313) (lf 117658683621420) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 138552290541646) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135158341) (lf 1098953083654569992) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 120953259130928) (lf 16577650871) (lf 16577650871))) (node (node (lf 720655664502898824) (lf 1080943082922672144) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957927) (lf 74773770788872) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 882786895388868628) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 9003002007648207601732) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 116554675683352) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 882798991828877354) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 134151828045866) (lf 7047258181) (lf 7047258181)) (lf 3440941)) (node (node (lf 2214830105) (lf 1080956277062631464) (lf 2214830105) (lf 2214830105)) (node (lf 14832722061) (lf 122610312216668) (lf 14832722061) (lf 14832722061)) (node (lf 62129856913457) (lf 16375513168) (lf 62129856913457) (lf 62129856913457)) (lf 3285391))) (node (node (node (lf 9597722763) (lf 14228676692) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 136355548954736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470319301) (lf 111060070252556) (lf 134704470319301) (lf 134704470319301)) (node (lf 1121531563521802424) (lf 9002956965054864048184) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 9298086833846011674640) (lf 14161207443) (lf 14161207443)) (node (lf 8120639543) (lf 122605479264276) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556701) (lf 9002839851673342902292) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 1098999263142838352) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 85768349777948) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14295801989) (lf 129755190755376) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 107764085456946) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 113256140750892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 93467615510536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 8117414160427787976742) (lf 7852679251) (lf 7852679251)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 100616656707719) (lf 1117009263874179116) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532684431) (lf 107761266884616) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 118758664962090) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 1597536) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 963883576398102606) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237781) (lf 9396092940) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389615675) (lf 882808886426894396) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 8855419019271705673744) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 1062972117538930708) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766869) (lf 882786896194338836) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 8707854110164899299410) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186381) (lf 113260167282716) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023109831) (lf 118759201955890) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 129754318340146) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 1335443) (lf 286744) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 131953073193006) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771728) (lf 972878683709046792) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136905641320661) (lf 945859281344233520) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537279629) (lf 119857706958938) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 981902372954128470) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 8707709956493916209164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658419772) (lf 118759873118268) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910035) (lf 11274616856) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393259) (lf 13288333382) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 945837292588253204) (lf 1827031) (lf 1827031)) (lf 3318163)) (node (node (lf 8117414157133615890572) (lf 9298239962830412316700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436383241) (lf 990899676335603775) (lf 5436383241) (lf 5436383241)) (node (lf 13429734148749317144620) (lf 115461338054716) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 95668450738220) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 119859250413626) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953375891) (lf 972886380290555912) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 108858631045168) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 8855139796094808195088) (lf 1187857) (lf 1187857)) (node (lf 7852154901) (lf 1004403881100640264) (lf 7852154901) (lf 7852154901)) (node (lf 136354006221012) (lf 115458653700116) (lf 136354006221012) (lf 136354006221012)) (node (lf 139104664395965) (lf 972892981386952772) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330428896601853558792) (lf 12214255640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 14967079004) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 129753513033766) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 1269911) (lf 119858042454056) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 118760812568650) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 13288407110) (lf 16175194347) (lf 16175194347)) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 11678277678) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477755949) (lf 138552693194836) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327672045589) (lf 972858892767887372) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259417144) (lf 7305793459875714990136) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 87970662154376) (lf 116557896908816) (lf 87970662154376) (lf 87970662154376)) (node (lf 135802102669463) (lf 765688908842614796) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956382669815962) (lf 990873288056373268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 990900775847329862) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 138546787385368) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 103360468844592) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 13288128560) (lf 15906676933) (lf 15906676933)) (lf 3178801)) (node (node (lf 6509830161) (lf 95663954444332) (lf 6509830161) (lf 6509830161)) (node (lf 15906611341) (lf 129749620686943) (lf 15906611341) (lf 15906611341)) (node (lf 62129454063665) (lf 1769576) (lf 62129454063665) (lf 62129454063665)) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 878301992559493136) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 1135026961187029036) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998018190) (lf 9127657480) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 891813885987192880) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 16107724912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1117005965339394126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 828739301008605196) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980599003) (lf 891816085681651772) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893637) (lf 9298239956233342550032) (lf 1677893637) (lf 1677893637)) (node (lf 136351858475176) (lf 14966669354) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766813) (lf 882786897804951572) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 1098999269853921372) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 131951865233436) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575865442498) (lf 1004411580903374904) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 111063023042616) (lf 16846266603) (lf 16846266603)) (lf 3244363))) (node (node (node (lf 872488965) (lf 10939531288) (lf 872488965) (lf 872488965)) (node (lf 57728185999369) (lf 963865984212058158) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026216531) (lf 846751502105542664) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205973) (lf 1062952873400696880) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5301739535) (lf 138551552344160) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 1117012562409160794) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 990868890010124300) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245805) (lf 9003074060844199149628) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691175955) (lf 981877083783626776) (lf 3691175955) (lf 3691175955)) (node (lf 138001260044443) (lf 14966931530) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695200) (lf 1062968269248233492) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326221)) (node (node (lf 778273) (lf 927833887449907240) (lf 778273) (lf 778273)) (node (lf 1477237857751449608) (lf 1062972120760156228) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 139104396091627) (lf 129754989428796) (lf 139104396091627) (lf 139104396091627)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 102265520603180) (lf 11208302727) (lf 11208302727)) (node (lf 837765199679471754) (lf 8043735281518988918842) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929188018558074372242) (lf 1062924286098538504) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 134148203872304) (lf 16712130791) (lf 16712130791))) (node (node (lf 44533509398537) (lf 7600815242275805528080) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852236821) (lf 1004413776705437704) (lf 7852236821) (lf 7852236821)) (node (lf 51133398278219) (lf 129752305074196) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345000124) (lf 9002956971651933814852) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959660571) (lf 14227767320) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 15839256684) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925283) (lf 107763548586026) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 1237135) (lf 138549740404776) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 122609640030288) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 129755928952906) (lf 16040943823) (lf 16040943823)) (lf 3309923))) (node (node (node (lf 92368171745412) (lf 13087719478) (lf 92368171745412) (lf 92368171745412)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (node (lf 121510599237843) (lf 93467883945996) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905775325369) (lf 9002893914660080746552) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570256915) (lf 131951059927056) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 118756651819020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 9002812830075578630164) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 8707854103567829532742) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 92369446043676) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 122608834625584) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1769520) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 352291) (lf 14227767340) (lf 352291) (lf 352291)) (node (lf 129757137682572) (lf 81372987424776) (lf 129757137682572) (lf 129757137682572)) (node (lf 140753663541484) (lf 129757136912476) (lf 140753663541484) (lf 140753663541484)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 927848735286345744) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1135039055815114796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465169) (lf 846751500763267080) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 990893079265738800) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 16913031292) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189333009) (lf 963886874932985940) (lf 26941189333009) (lf 26941189333009)) (node (lf 9003002018649834406084) (lf 118756651433996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846250203) (lf 909830484191166524) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670533) (lf 10469212184) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064487979) (lf 12819300408) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 972886381095862292) (lf 16980353181) (lf 16980353181)) (lf 17249050865)) (node (node (lf 121506572181645) (lf 8855364982673246896156) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 1004411581708681284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 120958627840056) (lf 16040943787) (lf 16040943787)) (lf 3440975))) (node (node (node (lf 4630683653) (lf 10940022812) (lf 4630683653) (lf 4630683653)) (node (lf 12349415590) (lf 12214599734) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020456222074355730) (lf 7305793433487435923464) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863572) (lf 945863679390810160) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745239183) (lf 79167790186512) (lf 11745239183) (lf 11745239183)) (node (lf 1089971177395601554) (lf 1826879) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571270) (lf 9932505108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105067180221) (lf 891820485338775620) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642899) (lf 95660598984728) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 14094426194) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 9003001981259928535060) (lf 942187) (lf 942187)) (lf 3375385)) (node (node (lf 188431) (lf 1080956277062205480) (lf 188431) (lf 188431)) (node (lf 50033081278475) (lf 945864779774967878) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177957) (lf 115461874925636) (lf 16175177957) (lf 16175177957)) (lf 3277149))) (node (node (node (lf 11208417415) (lf 1597484) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 13825212494) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 118756383457288) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 14496366640) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849072136) (lf 927820693310373904) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 118756383383560) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139091) (lf 8117333085738890510356) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 1098997069488488516) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 16643981336) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198940) (lf 16375513183) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 120957688315946) (lf 1876069) (lf 1876069)) (lf 3162411)) (node (node (lf 1826959) (lf 8855392010868080934952) (lf 1826959) (lf 1826959)) (node (lf 15906463941) (lf 990907373118521426) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 14764703824) (lf 16040714415) (lf 16040714415)) (lf 3244397))) (node (node (node (lf 2885787659) (lf 102265520914490) (lf 2885787659) (lf 2885787659)) (node (lf 91276186993368266130636814) (lf 16107044960) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510330785989) (lf 103363488743436) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956054201) (lf 990893079265935416) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013707411) (lf 8043708236831480463376) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 891794096455729172) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 7748461254658811691028) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056383) (lf 14496366672) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 10469343260) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 14496292912) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 16375513136) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 1466531) (lf 16107044908) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 8117233999950018412552) (lf 44535523139655) (lf 44535523139655)) (node (lf 17181843694) (lf 134156257230956) (lf 17181843694) (lf 17181843694)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 1116999919636250640) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 116559910174766) (lf 26940786663433) (lf 26940786663433)) (node (lf 7584096337) (lf 118756382998536) (lf 7584096337) (lf 7584096337)) (node (lf 8121131093) (lf 882808885621522480) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731940491) (lf 116559172075604) (lf 9731940491) (lf 9731940491)) (node (lf 62125695672361) (lf 1080980466318442580) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834291348) (lf 7231952416195958210572) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70926889558109) (lf 103361072988220) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 116558232961156) (lf 1080949679992307736) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 13154902084) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 81370840432660) (lf 778331) (lf 778331)) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 8855419025868775440412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047094343) (lf 945863680263340100) (lf 7047094343) (lf 7047094343)) (node (lf 9224444023324234301610) (lf 107764756545596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162451))) (node (node (node (lf 10000375941) (lf 107212853477404) (lf 10000375941) (lf 10000375941)) (node (lf 12349415560) (lf 981884780768084022) (lf 12349415560) (lf 12349415560)) (node (lf 133605361361107) (lf 8117450172732132589576) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 1098986069003108400) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 7600761199080276983824) (lf 11745222791) (lf 11745222791)) (node (lf 3825623061) (lf 1004384089891045384) (lf 3825623061) (lf 3825623061)) (node (lf 9076798001593970114710) (lf 107762072190996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653533) (lf 990899676335702084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 6442811416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 1769567) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 101166210285606) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 1319063) (lf 102265856147496) (lf 1319063) (lf 1319063)) (node (lf 12175328519691862294538) (lf 108858631249990) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999)) (lf 3440993))) (node (node (node (lf 1677860873) (lf 117660831105068) (lf 1677860873) (lf 1677860873)) (node (lf 33538124898317) (lf 117661971955796) (lf 33538124898317) (lf 33538124898317)) (node (lf 46734814781461) (lf 81373255860236) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1062970465587003440) (lf 2039929) (lf 2039929))) (node (node (lf 720655664502898824) (lf 95667175669776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 1062924286098661384) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 891794094777827348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 1062957271447568452) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 1080980466318344216) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 118758665084970) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 11945787440) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 2214830097) (lf 9150666016837537234984) (lf 2214830097) (lf 2214830097)) (node (lf 15906463885) (lf 14496366687) (lf 15906463885) (lf 15906463885)) (node (lf 62129722695761) (lf 120960372670546) (lf 62129722695761) (lf 62129722695761)) (lf 3441009))) (node (node (node (lf 10403029131) (lf 14362894422) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 138554572243056) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 9395896332) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315055288) (lf 118759604682808) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013756563) (lf 954842292282884112) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 945837291984273428) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861204) (lf 846758099175309332) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1958111) (lf 134148204068944) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 1134992876326191132) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026937276495052932) (lf 129749620613168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121098345) (lf 108863597101106) (lf 8121098345) (lf 8121098345)) (lf 3178821)) (node (node (lf 88859811120682653817520134) (lf 1080977167783411756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 9127198728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 828755793683021866) (lf 7852679219) (lf 7852679219)) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 1135023662652096556) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998051014) (lf 9127460872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 1098997067743658026) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 16107044899) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 981897974907617358) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 129751768203276) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255135803) (lf 972885284268572732) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677893651) (lf 9298140877041540218896) (lf 1677893651) (lf 1677893651)) (node (lf 136901614297257) (lf 12819152934) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733455517) (lf 7748515297854340235284) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 9003002015344788996178) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730843) (lf 116558702215196) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393151111) (lf 122610043469874) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 134152364916786) (lf 7315742763) (lf 7315742763)) (lf 3424585))) (node (node (node (lf 1597587) (lf 1335320) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 136351119769646) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728595) (lf 828737105206640648) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 118759872757808) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537246853) (lf 119859854442586) (lf 10537246853) (lf 10537246853)) (node (lf 3959873587) (lf 1080981565830070358) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 8707745985290935238668) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 1098997068951617596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910023) (lf 927833887449874456) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 14966898758) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 9002956945263654748180) (lf 1827023) (lf 1827023)) (lf 3178765)) (node (node (lf 270363) (lf 819747494782402600) (lf 270363) (lf 270363)) (node (lf 7046995977) (lf 990899676537126980) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314407980) (lf 14497054780) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3359063))) (node (node (node (lf 4765048839) (lf 107214061027372) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 12483035194) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 891787499989942280) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896951) (lf 14496170032) (lf 7986896951) (lf 7986896951))) (node (node (lf 26939175837705) (lf 9297861653864642740240) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094107669) (lf 882780300131205128) (lf 4094107669) (lf 4094107669)) (node (lf 16644776150) (lf 14496727060) (lf 16644776150) (lf 16644776150)) (node (lf 139104127525053) (lf 8117513256112264724548) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10330428900450345598984) (lf 1080963973643681816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094009373) (lf 1564776) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 11408900138) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 1269903) (lf 11275075624) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 122610043666506) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 129755660517446) (lf 16175194343) (lf 16175194343)) (lf 3162467))) (node (node (node (lf 756683911430455428) (lf 13087653934) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926672416781) (lf 14362083414) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 8117234002149041668108) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710125199416) (lf 882806687403638840) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1204243) (lf 117657408552976) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 882782499154460684) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 81370840170516) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 108858631127110) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 1117024657037197336) (lf 15944730714125) (lf 15944730714125)) (node (lf 565315) (lf 122608163455024) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 13556596784) (lf 16443547845) (lf 16443547845)) (lf 3391797)) (node (node (lf 10805813393) (lf 12214255660) (lf 10805813393) (lf 10805813393)) (node (lf 129757137682628) (lf 76974940848136) (lf 129757137682628) (lf 129757137682628)) (node (lf 111225898279995991999184976) (lf 15839461484) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 10939924496) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 131948912312364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 129751499767816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 101160438923312) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 16644333688) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 1135020364117311566) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330671253) (lf 846753699786522636) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980598971) (lf 972886383780216892) (lf 16980598971) (lf 16980598971))) (node (node (lf 5704458261) (lf 756690501989793816) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475176) (lf 1564720) (lf 136351858475176) (lf 136351858475176)) (node (lf 16980353237) (lf 8707745989688981749780) (lf 16980353237) (lf 16980353237)) (node (lf 8658034785) (lf 134154915053672) (lf 8658034785) (lf 8658034785))) (node (node (lf 103914654638221) (lf 136349911810076) (lf 103914654638221) (lf 103914654638221)) (node (lf 963883583311200390) (lf 118760075100216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726091) (lf 12348686392) (lf 15906726091) (lf 15906726091)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 131954482479128) (lf 1409359877) (lf 1409359877)) (node (lf 10920940896786848227336) (lf 113261912113206) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 102158438020456222141603906) (lf 972880882732335112) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461525) (lf 1098981670956531760) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5301985295) (lf 1117024662070427760) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 1135026961187078234) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415255) (lf 990910674673303564) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245789) (lf 891820483728162884) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838659603) (lf 92365419511832) (lf 5838659603) (lf 5838659603)) (node (lf 7010609527555859234970) (lf 1564752) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 1098997066267262996) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3440913)) (node (node (lf 221207) (lf 954855485616783400) (lf 221207) (lf 221207)) (node (lf 1477237857751433224) (lf 1099000917779185732) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16175177963) (lf 134153036005436) (lf 16175177963) (lf 16175177963)) (lf 3178845))) (node (node (node (lf 13355786375) (lf 360483) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422562) (lf 954865382027067450) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206032956583854226) (lf 1098953083654373384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 990907372917112880) (lf 16712130775) (lf 16712130775))) (node (node (lf 82208726765350394861289480) (lf 756683908678221840) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11363716799950966112276) (lf 122604673957896) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626072694859) (lf 134150351650836) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872513899808129212) (lf 990910678431400004) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107144219) (lf 14362001432) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 15838576735) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 108863060230186) (lf 1990851) (lf 1990851)) (lf 3211559)) (node (node (lf 1564823) (lf 927833888658145320) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 14967046224) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943791) (lf 134153975529546) (lf 16040943791) (lf 16040943791)) (lf 3228009))) (node (node (node (lf 92368641532038) (lf 1080971125167358006) (lf 92368641532038) (lf 92368641532038)) (node (lf 26941189349415) (lf 14630518874) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307530437) (lf 9395634188) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956283609) (lf 891813886658396216) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570453523) (lf 136349106503696) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 76972794044428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 7231952420594004721684) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 990902975675990090) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 7822176177757792567324) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 122609103093808) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 14764703792) (lf 6912794663) (lf 6912794663)) (lf 3506487)) (node (node (lf 417827) (lf 14362001452) (lf 417827) (lf 417827)) (node (lf 1062970471896088716) (lf 7231790284410349322248) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140753663541484) (lf 134155183489116) (lf 140753663541484) (lf 140753663541484)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 89619862126608) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 882780298319101960) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306159701) (lf 101162049536048) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9887652997285959254020) (lf 113260637192270) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695688745) (lf 8855401042256591503444) (lf 62125695688745) (lf 62125695688745)) (node (lf 8117540287063797563540) (lf 990868890009862156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846250171) (lf 8117477222917199183932) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771907383428) (lf 927827290380009496) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 14966784056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703452) (lf 8117459186528457113620) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 17249018097)) (node (node (lf 121508719730837) (lf 954848889352650780) (lf 121508719730837) (lf 121508719730837)) (node (lf 5436399685) (lf 909834883244310596) (lf 5436399685) (lf 5436399685)) (node (lf 16846250187) (lf 12348883000) (lf 16846250187) (lf 16846250187)) (lf 3457359))) (node (node (node (lf 9463472261) (lf 13087506460) (lf 9463472261) (lf 9463472261)) (node (lf 11342758024) (lf 131953610063926) (lf 11342758024) (lf 11342758024)) (node (lf 120410953392339) (lf 882780299124572168) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004498644) (lf 118760409694256) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892722831) (lf 9663873040) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 12818645087) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191327264458147414166) (lf 97866467393556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719085) (lf 8117477227315245695044) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 360472) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 14093639762) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1062930883168501780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408153)) (node (node (lf 778263) (lf 1116985074618040360) (lf 778263) (lf 778263)) (node (lf 12175328519692063694914) (lf 1004418178912763974) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980517101) (lf 14497120324) (lf 16980517101) (lf 16980517101)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 113260637044780) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350187) (lf 131955220676686) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327672045651) (lf 9003001974662858768392) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 129756868476976) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724190736521) (lf 954842291477250064) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 122610043125768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 828743699055116308) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 990899677141106756) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 16912449560) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 16376389748) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 11409358890) (lf 7315726437) (lf 7315726437)) (lf 3244331)) (node (node (lf 8191210140627507527822) (lf 9298113868637915480104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13624713357) (lf 115455701016658) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 852048) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309933))) (node (node (node (lf 5033271307) (lf 1080966176089964602) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 16643981408) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206611) (lf 107761535320076) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410315284696) (lf 101162049732664) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161191059) (lf 927820694518611984) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 1004411578487455764) (lf 3825655849) (lf 3825655849)) (node (lf 53332555767837) (lf 8117396136133673811988) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023663) (lf 129756868477008) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 954848888547016732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565910645915652) (lf 14967046192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 101167015591986) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 1368103) (lf 16643981356) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 666607518621007880) (lf 43435743043599) (lf 43435743043599)) (node (lf 17181843692) (lf 91264834207782) (lf 17181843692) (lf 17181843692)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 107212852920344) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 117659421818926) (lf 57727649128487) (lf 57727649128487)) (node (lf 6510223377) (lf 74773770403848) (lf 6510223377) (lf 6510223377)) (node (lf 8389566549) (lf 891816085010481200) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537246859) (lf 116561319559252) (lf 10537246859) (lf 10537246859)) (node (lf 62125695672337) (lf 1135023662652194900) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 828739302619283468) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 1062952873400860732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 954848892909928580) (lf 1134992876326060056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 13154115652) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 1062930883168305172) (lf 778327) (lf 778327)) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 9150566931048665137180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436399625) (lf 1004418178778546244) (lf 5436399625) (lf 5436399625)) (node (lf 1941613) (lf 108864268189756) (lf 1941613) (lf 1941613)) (lf 3227987))) (node (node (node (lf 13221601413) (lf 1135014318951071772) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 882780300735184904) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147507) (lf 108857020432432) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706439) (lf 7822122127965194256400) (lf 13892706439) (lf 13892706439)) (node (lf 7852204083) (lf 9127583752) (lf 7852204083) (lf 7852204083)) (node (lf 136903762043093) (lf 108861583835156) (lf 136903762043093) (lf 136903762043093)) (node (lf 141304224653501) (lf 107759119499332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31337759285257) (lf 131948911886360) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 1827032) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 103365233573926) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 1319055) (lf 113260972589096) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 1062972120894373958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 134153572876356) (lf 7584211023) (lf 7584211023)) (lf 3473761))) (node (node (node (lf 2751602697) (lf 10939531308) (lf 2751602697) (lf 2751602697)) (node (lf 59927477723179) (lf 14227865684) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158293) (lf 666609713886167052) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 1098999263142838320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724123619464) (lf 100065222246416) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669491) (lf 666609717040283660) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 81369229557780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 1098986069003403332) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 119853210615832) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 122610043404330) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 12348489776) (lf 7315693637) (lf 7315693637)) (lf 3408175)) (node (node (lf 6509830173) (lf 9298239969427482083368) (lf 6509830173) (lf 6509830173)) (node (lf 15906611397) (lf 14967046248) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695729) (lf 129756465823826) (lf 62129722695729) (lf 62129722695729)) (lf 3457393))) (node (node (node (lf 11476770955) (lf 14631067738) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 138555109113976) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 115458116829196) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410180837560) (lf 1098997068683182136) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161240211) (lf 8855391997673941401616) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 118757188689940) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 972880883537641492) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958079) (lf 990910679370924114) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 95667980976156) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 129757338239024) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 11946033202) (lf 7584161833) (lf 7584161833)) (lf 3227973)) (node (node (lf 100617059377319) (lf 981901273039798316) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 97865662087176) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 846770192460939306) (lf 7718199347) (lf 7718199347)) (lf 3539325))))) (node (node (node (node (node (lf 155659) (lf 107212047581200) (lf 155659) (lf 155659)) (node (lf 127004935774343) (lf 117654187327532) (lf 127004935774343) (lf 127004935774343)) (node (lf 999912930287337614) (lf 14496628744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 846777889042399280) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260750) (lf 9150566958536455831630) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 134149814779916) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980599027) (lf 8117450201319434911804) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946361877) (lf 1080943082923098128) (lf 1946361877) (lf 1946361877)) (node (lf 12416630952) (lf 14966636582) (lf 12416630952) (lf 12416630952)) (node (lf 16980353243) (lf 972885281584218132) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 1098993765584797778) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 119857237147676) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486173319) (lf 97863514972210) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 103366441533496) (lf 7181262891) (lf 7181262891)) (lf 3457353))) (node (node (node (lf 7158066364012550996100) (lf 548888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 138550143057966) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033618231379) (lf 7231970428395444469768) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 990895278289027120) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 702640716170477700) (lf 131952334995552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102816619585683) (lf 1135024762163822678) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 8707754992490189996044) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672121417788) (lf 8707854098070271393852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691192343) (lf 954855485616750616) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 13557555274) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695248) (lf 990910675210174484) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3244301)) (node (node (lf 270359) (lf 837761893560320040) (lf 270359) (lf 270359)) (node (lf 7047094281) (lf 107759119622212) (lf 7047094281) (lf 7047094281)) (node (lf 13429788191944845590572) (lf 120958896275516) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 100066497314860) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056162730178) (lf 118756383260680) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 120952453726256) (lf 7986667575) (lf 7986667575))) (node (node (lf 44531361882121) (lf 756683905188560912) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852236857) (lf 891787499385962504) (lf 7852236857) (lf 7852236857)) (node (lf 16644776148) (lf 120956211920916) (lf 16644776148) (lf 16644776148)) (node (lf 9445872513900345131228) (lf 945863680867319876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345582600) (lf 12482723864) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107757) (lf 852063) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 101166478721066) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 1564827) (lf 131952670539816) (lf 1564827) (lf 1564827)) (node (lf 14698504331) (lf 990902975072010314) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 134153707094086) (lf 16175194319) (lf 16175194319)) (lf 3228003))) (node (node (node (lf 79174032212100) (lf 95668451147822) (lf 79174032212100) (lf 79174032212100)) (node (lf 59927477723149) (lf 131955757547606) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262509879316) (lf 8707529812508821061644) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775554777) (lf 7748515317645549535288) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1812111379) (lf 119856431841296) (lf 1812111379) (lf 1812111379)) (node (lf 135801968418983) (lf 909804096918732812) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 1062930883168043028) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105583) (lf 990910678565617734) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069837) (lf 756690502258327580) (lf 51129237069837) (lf 51129237069837)) (node (lf 614467) (lf 107764957872176) (lf 614467) (lf 614467)) (node (lf 134156258156740) (lf 655408) (lf 134156258156740) (lf 134156258156740)) (lf 3424565)) (node (node (lf 10805805200) (lf 12482723884) (lf 10805805200) (lf 10805805200)) (node (lf 120959836651660) (lf 6789032397843495747592) (lf 120959836651660) (lf 120959836651660)) (node (lf 111225898279995991998988336) (lf 16376332404) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 138546787385388) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6510223439) (lf 134149546344456) (lf 6510223439) (lf 6510223439)) (node (lf 16309182643) (lf 945857082320945200) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365777) (lf 9150666037728258162766) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007206549) (lf 891789696731316236) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315739) (lf 8117459208518689669180) (lf 16846315739) (lf 16846315739))) (node (node (lf 5704491029) (lf 85764859985944) (lf 5704491029) (lf 5704491029)) (node (lf 16644513960) (lf 12819251250) (lf 16644513960) (lf 16644513960)) (node (lf 14832803997) (lf 9002893894868871446548) (lf 14832803997) (lf 14832803997)) (node (lf 8657969249) (lf 1062970465587101788) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719763613) (lf 138548935098396) (lf 121508719763613) (lf 121508719763613)) (node (lf 1035941177349128326) (lf 122610043519032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 115461069619256) (lf 15906726059) (lf 15906726059)) (lf 3293515))) (node (node (node (lf 1409392645) (lf 89620667007004) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 116560447045686) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 8117414143935113560072) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513108) (lf 891820483057057840) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9731956875) (lf 702640708586242064) (lf 9731956875) (lf 9731956875)) (node (lf 837769598262853778) (lf 9298239996915272777818) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 8707854071681992327180) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 972886384317087812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838921751) (lf 1080956277062172696) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 778320) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450596896) (lf 990873288862040084) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3457297)) (node (node (lf 221199) (lf 963862685005742120) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1004413780866187334) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 108864805060676) (lf 16980484331) (lf 16980484331)) (lf 3195229))) (node (node (node (lf 11208351879) (lf 1335340) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981793255562) (lf 963872581281824826) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 8117513223126915891208) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 1098993765584617520) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907356971112272592904) (lf 8855193839290336739344) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1387172460931514388) (lf 945830694914506760) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 104576584825608357357961242) (lf 6789167512429386874900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9335178535360133824700) (lf 118760409989188) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6107389979) (lf 786456) (lf 6107389979) (lf 6107389979)) (node (lf 12685099164) (lf 15839518828) (lf 12685099164) (lf 12685099164)) (node (lf 1990819) (lf 11409162282) (lf 1990819) (lf 1990819)) (lf 3227943)) (node (node (lf 1826967) (lf 8855364989270316662824) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 118761349439570) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 14093533264) (lf 16040911055) (lf 16040911055)) (lf 3309929))) (node (node (node (lf 92368641532036) (lf 12483584058) (lf 92368641532036) (lf 92368641532036)) (node (lf 26941189316623) (lf 131956025983066) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771155) (lf 97865930522636) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303956283577) (lf 891813888269008952) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 12819005460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 7453313349478921994260) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 990907372917112912) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 8043537106642709839900) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663171) (lf 12818448432) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 852016) (lf 16040911047) (lf 16040911047)) (lf 3522871)) (node (node (lf 1368227) (lf 14630469676) (lf 1368227) (lf 1368227)) (node (lf 129757137633420) (lf 666607517010395144) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175186156) (lf 15838576744) (lf 16175186156) (lf 16175186156)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 1080953530431176720) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 891787497708060680) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867093) (lf 1062950674377408560) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997286160605188) (lf 1080977171206242382) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 62125695688721) (lf 981901273442500692) (lf 62125695688721) (lf 62125695688721)) (node (lf 9003002018649834406036) (lf 76972793659404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846119099) (lf 118759872921660) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848892909928580) (lf 981870486713761816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 12819333180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 118757188567060) (lf 1826911) (lf 1826911)) (lf 141304157634800)) (node (node (lf 121508719730829) (lf 8855392004271011168284) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047012421) (lf 1004413780731969604) (lf 7047012421) (lf 7047012421)) (node (lf 16846250155) (lf 129754720993336) (lf 16846250155) (lf 16846250155)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 927848736091652124) (lf 10000343173) (lf 10000343173)) (node (lf 101166412513416) (lf 136351656640566) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 7748515291257270468616) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513980628) (lf 990899676335603760) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222795) (lf 954842291477086224) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 630578720997998600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 101165002326036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719069) (lf 945863679390908484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 116553870049304) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 14966997074) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1098959680724336660) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 86441664369572614215221262) (lf 95668786282536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175256455500754599946) (lf 122610043633734) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 120959433146436) (lf 16980484325) (lf 16980484325)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 113262784528428) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 136353267253326) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995624981) (lf 1062924286098735112) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 134154915053616) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 79171280011280) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 990866691188293640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 846758097833033748) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 8707854102468317904964) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 1135020364117164056) (lf 14698127515) (lf 14698127515)) (node (lf 16912982172) (lf 1004410480183771174) (lf 16912982172) (lf 16912982172)) (node (lf 7852597349) (lf 129753781469226) (lf 7852597349) (lf 7852597349)) (lf 3309867)) (node (node (lf 1318945) (lf 8855419032465845207080) (lf 1318945) (lf 1318945)) (node (lf 15906611403) (lf 120960775348316) (lf 15906611403) (lf 15906611403)) (node (lf 1974385) (lf 15838576720) (lf 1974385) (lf 1974385)) (lf 3342701))) (node (node (node (lf 5033517067) (lf 13826023502) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 16912449632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785941) (lf 108861046964236) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315284664) (lf 1062950674377605176) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12013723795) (lf 8855364976076177129488) (lf 12013723795) (lf 12013723795)) (node (lf 3825655833) (lf 909808494965243924) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 8707691946493453205524) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 134154915053648) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 981870486713892892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369674949) (lf 120959097602096) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 103366038880306) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 30239724216359) (lf 16912449580) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465414) (lf 91268592222216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 846767994779959334) (lf 1990771) (lf 1990771)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 10939105304) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 119858445107246) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 7231952413996934955016) (lf 7583965201) (lf 7583965201)) (node (lf 112434676557187077582389332) (lf 909830483788398640) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321394720901) (lf 117658683703382) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695639569) (lf 9150666041026793046100) (lf 62125695639569) (lf 62125695639569)) (node (lf 12617996332616565440534) (lf 846753701128798220) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329235005) (lf 1098981670956695612) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 116558702747780) (lf 92361929850904) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393267) (lf 14966882372) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 972892978165727252) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 9298140883638609985564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047012361) (lf 118760409915460) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930605) (lf 111063291478076) (lf 68727060930605) (lf 68727060930605)) (lf 3277139))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 113262180548666) (lf 32438747504683) (lf 32438747504683)) (node (lf 133604958691475) (lf 9002893888271801679880) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147495) (lf 118760543928368) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892968591) (lf 8043483056850111528976) (lf 13892968591) (lf 13892968591)) (node (lf 4094058517) (lf 14966390792) (lf 4094058517) (lf 4094058517)) (node (lf 14564376788) (lf 111060607123476) (lf 14564376788) (lf 14564376788)) (node (lf 139104664527069) (lf 1062957271447371844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330320810210796666888) (lf 136347495268376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064438813) (lf 14765514844) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876131) (lf 11140726822) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 1564833) (lf 116559507521576) (lf 1564833) (lf 1564833)) (node (lf 14698537163) (lf 945866978798223434) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 13288210502) (lf 7584210991) (lf 7584210991)) (lf 3490145))) (node (node (node (lf 2751668233) (lf 138549404860460) (lf 2751668233) (lf 2751668233)) (node (lf 59926403964941) (lf 131955623329876) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 6789068428839538032652) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 8117414167024857743410) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87970662170764) (lf 102264245534736) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107859607) (lf 12818939916) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 945837291111579668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974943) (lf 8117477228414757322822) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 1135026961187029016) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 93465468461098) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 12616958000) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 2214797329) (lf 819750793317302316) (lf 2214797329) (lf 2214797329)) (node (lf 14832672909) (lf 129757339123820) (lf 14832672909) (lf 14832672909)) (node (lf 62129722499121) (lf 134154512400466) (lf 62129722499121) (lf 62129722499121)) (lf 3482023))) (node (node (node (lf 13624254603) (lf 14631329882) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 954876377143345230) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237829) (lf 14496661516) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056315) (lf 1062950674377801784) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 8855401004873196158992) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 122610043224084) (lf 8120639529) (lf 8120639529)) (node (lf 12839492372788973043740) (lf 846758100785922068) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1827007) (lf 1062968273408983122) (lf 1827007) (lf 1827007))) (node (node (lf 103914386186389) (lf 100066027552796) (lf 103914386186389) (lf 103914386186389)) (node (lf 5839118407) (lf 134153237332016) (lf 5839118407) (lf 5839118407)) (node (lf 8121032745) (lf 14496972850) (lf 8121032745) (lf 8121032745)) (lf 3260741)) (node (node (lf 96218610196615) (lf 116554675683372) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 101164197019656) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 118758664699946) (lf 16577896691) (lf 16577896691)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p33576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd2197c35f065d0cb61af832c842707bc109420f83de083a10ac1ef042909460f88250855f07cc15742b383e60aca227c371089d11261b88448841b07bc106439186da0e4225dc523097512e629184b8896f148c25b42ed86c20bb215bc1f3056d0ac60f982b0856b07cc15a425383e2094a1c9c36d07250e3e1b6838e87170db41c5438d86da0e32226c371089912ce29184b2896b148c25a501d8b8e3ce2271c52109c5137e29084de89bb148426e44e18a421382803c36d200d3f9e1b88fe69f9f07c47e74f6b8a463daa7c7c1f31f1d3dd61b08f74a03717242f950198282405e3dd87378fda1cda80ac0f502391d0e3a181b6a027150c31847518fda1d42808c03f02291dae3f6876aa01f013c0ea500d8aea19da805c5ab0b621542804c15f023d0a06380828103a9401e02b85770725401605d80b7004d32566718e2702d23252801c299053623aa761cec308ba11646834ec39a3e1194761444b86e2112a800c363016616a27ffc45d1d893ff6232845d1d8d3fee38684f51fea376e0ee87c302ea1cfe3bc873e9b6f1a341974db39bb636cc65d84571b6d14be28c852e86f700e41bd4ff98b8a170c2a84ff78f761fae3f687ea9feb14640ee84f50a553fce52f8a67084e29ba782c03700c93b666998ed908b63c127f8c6e50dda1b1a225c60f01fe112a7f7c36f0b321542198c35f06613fb67f28fe89fd7148c2604fe98096084a7f3c5210a46111a7f2c5750ae21c027f1c29714493f86131826718d93f7e1b880f508953f7634683309bb7376c6618453198d376e230845b1bb53f6e1b8844a9fb300dc0354fd7815209da7eac1e5069a144c7e8433386be0cca7e9c35f0d1a0cca7e8c155033d3f3e2cc808904a13f3638286190d490a261b182889f970a147e4c5d10b9a15427e3cfc71d9e0e7c757475384be1d4a7e3c3a507323ba25f3cbe71822031c6454be78192032c5f34fc58dda1b8c33d4fc38e0e1a927e0c35f0c02181419a4fbf80621e0279dc35f0c021814197424383d601dc1214c558c66180c24a47818aba0dd23a9c55d0b0a0d940f580730062090c3a983748eb71ed43c047578ac21b043184755890218ca3a7cc4f18aa116461d472f8aee3cea322c10f02e904ae21081e30e1e14642df835d01520c443db87bd10021f7c3a0875b0ffe1cbc3ee8fbd04ee034406985e70bd208f42b5804300e600ac2c2855504861d5c3aa87b50fca1c843e3874f001214d40fd812b0c8a06dc37081490cfe0cca7dec5bf06ba0a5c05482749f77146438784210a593ee67d087110e01038e03b824081bb038c0de80dc9f6f0a5446d4fb5816a036a7d9c0ff089d0b561ad82d49f630db402880bf07253ebe16c8f3a9f5b009c79f82ab05d93eae2918f41004e05440ea4fa990021d6a7d3c1bf03a2036a7d2c7b91f471fe439d4fa18d121a1c2a84f9f8b221752108c1ef04213cee0f78f3a9f3b1a2c28586cc9f3716fc14a85e88813149405f84089f331a3c21d84de8f7f1f043df4f9780763d640134f9586be1a542e187009f2714841af86970e013e4631486ca9f1f183c07f82b2834717fc2a8864b0c6906860d081b903453e0e29a8f830b4d3e362e485f08cfb00ec0c881148cf319f437286789f171c4c3634f898f4a20043994f878d3a169a7c2c02b018e024a7c1c7d10fe21f127c0c5dd0b453dfe2ed8f7d8b06168a7bdc049008e002c7b98f79864207527bbc77d0fa71f943e94f73831a035c05347539ee61d4a7bac65902720bb23c4c7891ee71fc43bd4f71802a00340334f6f8abe00cc23283749edb183434b82b49ed7196409c84b69ed307740db852b0e8220043db409782d6025a7b3c1290c823d960a28f638cc63d8639c87c10fdd3d7e24481189ebb171c2f847e7837a06ec14486f505dd16a62e482888b4b0d6c093864305ae198c3b488010fcd047e34584de8233047c007811880df2f941328c0c80db01bc005806c8a6316a429885a48beb3d6408a45ef8bde1b9c2fa4f5b8b06169a7acc0f101de07527abc5631bdd10262e98408850f0d8c14346d18a4a174c20646cf8d9e1b8c3684f2983e63ca27aac52508111e3e3c787529ea71fc43c44f518fe21d4a3cfc0a7003a045238fc71f0f3d3d3e3c587e50f391c8e39187569e9b1e243c7c7f10fa11d363f9874c85070d8c14147238e461e3a7a5c4871e911d2e3f8874a9e930dac1bd4f4781ea11c408e4f458f7a3d0e3ef872e9e8304cc09b80269e7f04d409880269e7b1a2c0ab84de9e77015c1094f398a420efc2044f3781e60aca31cc06100c6009a319c6390a7618ca79acf35146e0bd44e44f3585f20bfc4dc4f339e660c0417c89429e6728dc17b89529e6331b46b8825f1a893cbe6f28d6b04ca31fa796cdf31e5735cc1328c8694873cac521833913de139c4f84a43948a139c5214f2b93d60ce45204e7f8bc6177c73f4f2981e618141594f278376070c0cf4f25837a07140cf4f23872e0e946214f2185b20c2278dc1ef0a860aa410a4f179d523c6c78b4f1f9b1a368415c8d7c9e373c6c6d64ea99d520b1c15c8d849e3b35741638d729e370af46bb4f199116203c14b88649e2f361c754cd99058235d2715ce2b0bbe176c7144e2b9c56178c7544f15809e014c0ea4f1380760472016c02d1e2600ac62d4f1397d600b6016802f17c9097612e82631a89) (ReplayFast.packedGroup 6 0x5da889c0bb04120a22888c035014d1cb60ed810700b61cb40a35101a202056c157510f8ac218c2886c04303f53ef62e98fbca2170a0c0e582f0a213016c0a251019f1e440415851078b2e0942882c6810d4d440e39c876ca203183426f50ff806e019a87ec74700cd43ee1fc87958f2a1ef287cc1510222066a87bc4f303c243c287ac0f3055d43ce09c84b8a1e3407c7bdcf7b0d4943be22784989f0f1c247c350eda00a0a22875c37106de13727dec0bf05111d7611f8fbd0eba0c5a874c64705a94306093841d2181439e2048fcf1f210f1e1e3815f09c1439601b806721c7005c08a50e18176019a86dc3bf21b5437e30e810f1a6541de83b8792a1bb056c0ea50db8dc61b9c86cc4e121af07147aa47758dca1b9c86547738ffa05da39ec73d0ee91d763b9875ca1ab1ff435250d38076029a39dc4f70e7543461ac87710e420c5409082a305d9133e0a684cea19f071427050cd824e0502864c1fd050a0a0c37a90c8a19707f414490c983960bba863c57700ae0e42862c43507213e4605f8f90a1871cac3c150c185ee41ba85fc0a31f6942f601b8747004d42ee7bd901ea173071407050b78b323d52825c68b209542460ee810921223fd285ac4911e9142ce079811aa16314e42a38634a15f093c125859920ad42b63d387baa1571eac3dc50a981560342853c50f0c65429610482a7004d428e0a881530c71428604c909f813e3eaa84ec15102a6009a84dc15903a942660fa82ee8e5b1cb4069509782aa3f4a84ac15102220672849c52f2123405c0a350898b7e02a43db87bd1f523d0c3ee8fbd21120342847c6e50dda1b323ebc72b0fad37f611f8dfca11b1944380508b8b820fe2304c6090e01422612f85e6a10f00c404a5085809a019a841c59704a5420634a83329f3713dc384852c8fbf1ef43ee8f430f6e3ea414f80a90b7e3e6c3ef822301a504ae14b812aa0ff052c3418316a0fb163c126507b8aca3d223c3c7870f7941e60fe82ef039616a283bc7a7094541d602d80d2a0e7055c8255023a046179a3fdc7fb20e31efc293506f83c6016c836c52f202e0512835c0a50226066a834c28305121734128472d8e6e1cb2833c0ad07f54196210852ea0c71a5c271506186fe417e323905d825e128a82dc1fd1e6540ae2de902aa0b31a440ac82ad0669415e0b084e0a0ab3e8c3a147fd8e7e1ff2829c0b501c1414602582109f0f3e1c296504f82ae1382826c59d07dd412e1df84e0a093028c0f29038a08f0f0c0455045877e1022821c0b52083028c06f503f877e40f60b0869709c140ee0848174a07302d406f503781660a1a81ac5b70c5a1b1a819c16b19c940c67d28176a05f16d47ae502d81663eb2815c0ab07f140a62428d6aa04f052c0bb50258b7a0dfc1fd50238fc214ba810c37f07553fb601a874700d13f5e0a686811f97109c2674fb78a5a1f863df87e09f5b17241434f918ba60a1a7c3c6a71ef71f643dc4f739f763da67a280d2900b088c6b74803890604623a3c04700920752004c0090e8d20062e3840a80cb005403247ff8b920a123fcc0ff0c1e0ad23fbc08d01b904ae1af812a85030d8c14047f386c23eb23f8c5191ed11fb600a8f7a8fcf0d8c7e547e583de3fb2295c70d0a55025e01780968fc7156c7c345a585f616923efc35d1fad1f0614f8fb68f030d943c040e38b0e038a3dac1bf0fcd1e5e01a8f728ef31c447c8427586ba09d2120c1eb04810ef61b383bc8a5b146429642d786b60b5a0fdc1e903f507e60f481f884ef0d7413b427386ba09ca1dcc367077109e61ae827886eb0d941ba442f86d210ba216c369085910ce1b4843287f3147c1fc47458ef21d123b7c7790edd1cf63e0873c8eef1f043cb47318f821cc239cc7c10e711cae3bb872a80131ed400447298f6a1ca23eec7df0fb91e563ef87948f0f1f7c3c3475f8fbe1d7a3d1c7ed0f451d9e3f687668f4f1fb43d347858fda1e123ecc7f90fed1eae3fc87aa8ee71fe43b947658ff21d923e3c8010f8d1c8640087208f5320043d447a590021e923c8c8010f211dc640087708ed320043b447cb8fb21f8a3d9c7d90f651ec63f287b08f171f943c547278fca1c9a3ccc7f30f311d263f887488e331fc438c479b8fe21e6a370c8050dc11f2640186e08f8f1ffc37045358f9214d23e2c7c70a691d263e285348e8f1f2c29a41b78e8e06da3a2c749036d1d063a281b68e431d040db40098e42002238ec71d00111c6e38d80088e331c64004473b83ba146429687b90ff21cec0a581750fee1a0c35287b710021dc4161831486330d6418c431586b20c5218bc359062d133e28d84ce89431474250449f8a3a127a251c51d09450fde28f83f687f7147c1fd43b786ce0eda1ddc36707750ed61b383b488630da4218501f8a3214aa293c5190a4d14a628c8528a01314848044db786be36da1bdc36b06f5047e290811e9fd307bc7f44fef83e23fba7eec35f1fb93f560518fd49f5f15dc7d74fbb83c63eea121c58704853ece3078fb29edf0d947b74f6d83e63db27ccc5211f3116a61b185a89e7b142c79e428586c60a12145c36305151036292840c849707c4125424f83e2093a126c1f10499136e29084da879f0dbc1e74f3783e63cda203c525080d101629284048817149420542eb86c20baa177c36105dd0bc61b082f0888f0dc4223433586be)) (q (ReplayFast.packedGroup 6 0x2eba072cb1916aa14cc5ec8b3d163e114c0188b490ab20dd43bd879b099610c4075842d025a03947a98075076e1dfc3d987cb0f061cac28b8b57006e474430f869b022a058c04884fd082e02ac0f1852f0f6e2acc3904b57963e2d241d28abe8ad3148c292856b0ad22d5c8038b92a40f00dc901c22f23a92f669039203090e2f628ffc03f23fb158c7a44b19963247f48ff9202a40f477c5ec52058b1e16e2811c70f2045480e04683e6a4030e9456551ff8aca45ca8fed1df15fd2c6658c8af096bb132c2fe4b1989122f645a48451092211f42448b1916ba2f1458f85870ab200c41ba877b1ea6468459b51fb8c0a03cc15a4b1988fa12442288b49163e2d0c59b8b2b0ab200c41ba84cb00ea1dec3c1877f0f361cac3d985fd1622181407982b506362c640b78095068e13fa577c60515dd47e612f918721861e028fbcff70cc547d623891d2a3e704a40f0870923e3406480f51ef8a4614948e751ed8a860aca8f5c47b23a547a6236837a8fc7097c3f151e78a4214948f2c0890b320f3a8f1c6050569478600a80a6a3bf148c25f51dd86360d427d9c5230a423eca8edc5230a4214941c5838d0a8200541e751d985e20c224b1c03f12bf121c08d4917922e258c4ae84f712bd258e27584f112c51f8633b84c48e4f16d42f645e98fc217a238ec7270e39475e37d86e90be52f765ee8ad5074e2f328eac04b00d5474e291852123a53f9e3018fe6a3a703d42244fb386e23eca8e8c5230cb613128e7c04d0719473638486a8a3971a5c0b08332a38b160c2ae91c4a39307bc119491d8a3213cc30b852b1fee197a48bc917123a24628c9c47906f5464638a867aa31b03e42378fda97fb2ff41618beaa2c314cc2184f478dde136a5a8c71522c219d259fc68b09b5024e03a8092966719cc3804b17898e2c3c38a87009627055c2714b0f898e193425f41f98ad6010c0fc4aef86360ad21dcc0750b060ee23a6c2d904251c6e3a6871a95bf0b641594a4b8cb245022fec0ed0bfa10c24fec5610c6d1d6e2c285a68dff1bfc4fe875b16262c3c58b82c11e8d1d6e37f8b0f163627f45898adf06be1d6c8c68aee8eb72b7c525875b16660b0c5a84b338faa0d7c8c8835116121a643608b4b0aba16142d3825916191d6e019835f0eb60b0c5a883510d821e045a54a4ba3262ccc228835f14962cfc0cb83530d862d442328aef01ea3c4a8c9c4591e8f2ce48c18b50949711845778b39007606447a34a29899610c24fecb0f15be27f4577835f0572463458b49fd85762c3a37fcadf23260d7c1b08363055e43d4158801d0a8e18141298b0923920d445998b1b15de116c379835f0dfe1bac1b1834f032e3cf459f84990d8e0f6c59384cb149628a411f89fca3932d4457782cb162d471e3bf8f6ea38b0dd42d1cf770b45470e1af83508fc716143f151a180ea132c1dd4b7988de19ea5b3cb6707c22de2590c28f14452c165a28b0523422c841cd8b2ca383012c87f51bf8c063f6a8dec54704a546ee17d89e486270c4c4f351b9825244f48dbcf61028146d614b8a1aa367122433d51b18a8e18c28d7cb1b23422d141cb8b20a35b002c00b811aa3570ac415785432353005c10a51a780e6024a8d2c5990112094a8d1c587077146861b08363233f15dc02b8214a33b12948cdc04d0721466603b85870775465e25284bea32b285417d8940a3270d7c1b080ff0c1e0ada8c8c35f06c645f28c7c35f06c641f28c6c191069d462e2aa8f80a3131814158518780e602528c2c01d023542d601f90b4a3070d848c0c671061145fe1b08308a2fb01f41254fdf894a3f7a8bdc5fd01da10ba8bcc03708fa45de07a811aa2eb1594242837aa16b159485a5173807e3d228b8c56506f545be1b08306a2db0d841b1916b809608321acc3590d061f1a222c543071e11128b4c1f103de0a12222c4450975459e38a85ec8c13183430451658d061a9a8b1c6250c5a3f22845c0ad2115458637a85eca1f7078c05590fb0a5d457e05181e5033d45760b0869709bd43c638490f0a2b7078402d841d2125456605780b1004d0c560a586830629455e32b82f0a2ab1c24274852c82cb076c3db87bd0e423d0c0b280cea153078c20b90a8a2a7078c20e852ea2a3191c09782d6a0ff0d2c11f907ea29f13dc0bb514d82521904250514b9c860e6471c514997fe36541148d5c8edf14bc8a2876f0f853e5e03e81f11f2d2a3e20d8a8ea28f106c2078992a06307740a684eb2062407a18bc1dd062d03f617d80fca28b0bec09391438c860b5a631cc8304ca35ba505cc7104ca35724bdc16d02de318a4bbc977141613ac4bd497789d213dc4bb5141827212ea48ec4e9123944fe0f08144a27b190432f40fd824e44ca07cc0fd01f2075289dc57d075544e601c806aa26f09946f55135801a005403551338e1a41b60f0906ca2631a042768fc2a25f0d7c0aa81d4a25b055419940db802e006400d801503ca028c31c80b101b544ae37185f2a253143c83590f9004d42de12785cb216d449e05180dc951f103c54751258ba602fc205512382a6411e05c9046a1d304bc874512183123d6288fc07d223b163c127511b8b6a17ba88cc24f010201f406f5097869a425a88bca75081e295a88ac5130d9942be0aa8fdc8ebb181431a473d878e058485783328d0b1a143ae431782961a1427583170e7a) (ReplayFast.packedGroup 6 0x36ac189825523ce355c8e98d43043a453c1a28970862736ac4d9821d04520c4c6a151f58ba62f2a8f5c39f1b89479e8f3826304c232128f3cc7304ca36aa8e9c5390a6e474a82bc6ef0dce1b346d38dab0bba09646a4807d1606093c13e8d3d043a453c4ee897109e2415c4eb51d19b760e9460643138a7214dc606804b20a21d3413e91d11b060c4c6ab478f83ca0362120cdab18e617744d9822918024144135827d1a921614120878f23153b066d08ec104c6375a760d18d1bad313676083a51899474e13e8211002a093a8e8c6ef065e0cc413e91c5810a093a8c9c27d049946362ee89f2a2db375c1318da0a2c3087469f514f8146271c464829d13511df63be918ca127078484951418dde44aa852c1f32149422614e90888fe715343f9442b8ab610aa48ec705123943ee20b90fa98c7318c6f750f783ba453a86fc70921ed1cf634b873ca0df13e486f4b93883a41ba39dc33d0e751f968b687e496db2e4c5b64ac189d62b02514c457145144f601883749eb715747ad4f7f8aaa3dfa835c50f20d540d62869034a04b10448124fd789de3f5a295c5190a55090612f8240976304d45d84b578cb22d5a86ec56523250c561a183149fbf11c47ef4f9b83ba3e6a825c507209541ce28490729f7f0d947df40e383d6038a400c0b510013cf62908f3ca18706e40e280de9b5f0e6c1d08daea17f0e6c6e05031907e0a344274feb83e607c47f3c3511f0b0d5c7c0c15506693dde8a4822718150906039858504811fb603e804700961fb4759d06904953ab601b811a9b7f19648794c3d8a0a30f216ac64305a9311603e8079050d3106296879507f530f621a8c32986b17bc1f080dc9867055c26f48f391e610742098a8491e7240420788f297bf00e40334bdd8592303a544c6f50dde18447fc490780aa0e3247bc1c30376066a222c0170266111247ac8f711ea104c20f8a8891eb23dc47a8411120d2f662c883ce91ef107420d840f11ed2f36287850908992f2e2b7838e97831bf437a8523026e12e45dac05103a92ec610182ee975f08941158d6e975b104c5294bab998a0afc6bf40b183ca02c40ea4ba188be11946974b7597422eac5c9839f16e92eae5d08b6d186a0e6c61e4ba197562e4c5d08b7497572db46194ba197260e9c7564b7596ea3af25c9c3a317252e661cb83a11b7d2e4e1d283991dc92dd61d3839d1d652db65b68c49072e31025b6c3a1072a31125b5c60905692da629280b503a92d960f7836d0aee3e825abd141027211bc25c44ff89fe2cde3d8879c96572cac087810712952cae489810d13092c662e5855096231bbc7aa4b0b8b3e1c1c2f34b07815610642de83fa960701f41284af98dce1bbc3634ad18e2219d2566c52121b92b2e0f290be958305345574abb83ba05d2557c1dd02ed1f8e386913c8d370b0c58845338fc61a6c2994a2981d228a2552c603089d2a5602580669503181431847e38fc62a045cc839b0a652a0624291de92071c3481848fd95022a6c20b88fc91ff132c8b091a08fc70e5c299c5230a4a14ca3eac0f302391e0e1c6800b1e911df62378fe68e9300e4901473f8c520d5a370c5230a4a0e2a30fc22f1fd1169e03e824e8ad30b64158448f832a0462214c02b1345024e558840f15210006000809307a62d24075cabb163d024e578809300022cf45a491e71616123c5a1842901d62c7a214c58504be01cc2aa8365006210a45aa8b3d23ea2cdc2298fbf0ea61dec3c1877d06221e6c39587d323f602542d38b1109e217f2247c903167911de39f86e088571a7430f442986ca117c3f18f771f7d024e5a480930001039600e811c81272c0c8ed8bbd072e2f7c0758baa80572abc2758ab0800b16d41ab400381e60452000c0e5025a024c01887d516921bec37485ed120600ac23b8b4f00022b448f78bb507362f2a000c08d03a60704000848d01be23fc5e640018aaa00c400280010006148c5cb8b690ad2160c2ee82651f021f447a98749077617e42158429175a123c54a48ff80560e6c2ed88ff01922b048f78b6a91ff148c29088fe9207120c8ef45a386ea430c04a409381ca024c5a785a30fab0f7458f45a395762d22049c0e5025a168c3ea8b2b0b3a11dc04947d58b4604b4072826504ce2d940ca8af88b47039409684830faa168c1328b748fab160c5e245a381ca04b424684511692155423b87d517822db45cb83690bba168c7df47d581ca04b4241848d08a22d245d091c50bb617745b843b98fa23d4c1dc40939692155437d86e9166217ac7bf87d501261f447a983b907e647bc59248ff91fa240c21388fe8fab01d42aa8f7f0fae3e12049c5550a462b2c5688acd00ea160c2ed8f7f0fa21f547a9872907720eec04984171536109c5524af9823204b257ac58f04a12aee1d28a87872e0e845d891ef159911de23b91d28a672c1c8038b2481cb0394096cb4915f20e6c57a91ef074e2aea072cb1917b20394096853301d647ac37486f70cea14842928bd109962aac543840f179914ce072853315672d245ee8789a3de2edc34dc39b179914ce32d84871fd504b65e280eb890e477a072cbd9167a2c7c0728b2b1692156409683a501d504b6018845323421e241ba40eb969247d407540e5967a2c7c5a491f501ca0e94075cad123de0e5c5da40e5963e2d24072920101ca2c7c5a491ef072e))) (q (q (ReplayFast.packedGroup 6 0x14dc030926b01c62f0463192a7045e31a4901839b1a860e3c2e9839107fa430c29c86fd0dde1bd492f84a516d2138c0eb81e51b8e093418d82f1061229cc28c83370dde1b9c33884bd06ae1b1c2728951146a288c537898b14be0d6c093826f029a41543224dc7a4d6495c92992ab0a6e01840718bc118c64a9c1178c6924060e6c6a1838f0ba6497c37e90c316d207941c883a1254a15946e384c708fe49626e3c4bd0232288c595826d19612f0607192572556035406b925300c60184117926b0a7a14e429b86fd178217542d3928b25220e841cd92a5255e4a5c2b2925f16d2060c03d802707be05649464bc18a7a14dc37e86fb249e48245e081d500fa3d046e390bf9ba242fc6f14dc7898a12fc33883770acd35ee6e38cbd058635ea952d2a51b754abe6a682591b89498e03d9262a557495c92980e3255649aa200c40107c94aae117853725554ab69108dbaa1fb3dc401a926321f94aae9018b210ba64aac63192a707363d446a152aba49e43f67b886fd0df600d43cb90fca553012425d52019a86318c1cb92012443099463a4d4398ee09946e24c699a8609946345003a442400c14e88c8a4a74aa4071925724d649bc05985d324a6480c94d92a6a4a7035c01a91d524a54aa60369256a54f375c1328c7aa54b09646a5529994f228d4539864324954a2628386c6a503301c6e883a31b6949be9408291053626da92bd28924d6038c9379256a50b0e7c63b526f8a7203749379285253149be29c823501ba14dc37792850baa169c05a80e103720794952856724da015c10a82d924dd4a96338834f1e420cd2951c1610669495e901928924d6495c0715291a52237ba92bd25725034a044e352a180ae084294fcbf7043a302a92bc5d3253a482405985390dea03740708b030376495a94ec539251e4a6e52a840f14e5496e029925aa533169c94b5289a51249aa94bcde504b2354294acde30bba3792949cd5704ae3212948c2591aa9356612c8d58a48b02dc9224c0f84ca09646354bfd97fa303a947cdd72516099413e85a718f54a3657c8354a517375c12c8d4ea513480c590928524414a1e2098a54a50b174c11a81ff04fa2f2c8f5d1eb04b235546a783a717f128e6094812714713c8e5398a5514f2078c05584170e1a0fec3ca852e9873314c7918c38a49f07149278282a5071e9491f525f80aa12ac1c8431d863a0ad292ec6c7032e0d3a7d8c1e11f612c8659088ea9f63190c093870d24bd2f065e0925d1f614a061468a22a4ff0e3c5ba5221a442400c467525f8a5e1eec16ac7370ed61fac16a4fb18ba61bf437d83931f62005492f42d585aa0504161865e9d7f177475f4d1d9a6a34725e0c5d3178149762e986fd0df612ac5e58015017649725d0cd0b174234da69ac5e30bbe34d268ecd1d0bba346a916c1e5014648b293ec10d0c360b3a93dc57f1b2949e689a824ea4ef19c42b352758096012417852738e1a49c60f0852ea3c3002c8f0526f866a0d3a936c0dd07aa101a935d20313e549a66ec82bd1af9491e92389f4a40337bc9008dc4a4cf24d418089f4a4cb0bdc4f252638306029a91cc03b24714986093906ca4bf015492ed0691ef20a0a5e0cbcb0716005405d8bc120d20c84141525380d61bf437d80150e8e494c904525b85be084a92ccaf906ad495e18d82f1060d480e90192518bbe494292ac671061d494e1909068a407480c6f751eb9bde47ac60652518bba37527abcf570cba37ca4d7c9e906fe27b24d5c9af13551e1e3c3852ea42b1c2c90a524f8642021483449af86fe26ba926c05f1351492e3869230a4930c0c4d4524785f22792922c07d0505490e0839241a03214ba91fc37f094548f60868140a47726a414a89e0a45b48b4502c1cb01b1280e5028619140548e60c8879ea46f007405352358a1a1b1a919c9e1052e2342911c0a306ad463630e89ea81c7038c911918ca46347dc297522f860224d2911cda904c6488c4f94975821a25d2916c5390a6e1bf47ef80d916d202cc2ea522b8ce248a624084c6a44f19c426352258c86198a911c5df1ba9488614c89c6a43f105c4fd521d91a20a7c4d4521b87463a6a90ccff70a5d485e1818934a42b190c2f286630fd61f6a904c0b3050546360718dee86271ef43ee85e481c714e41899209231a098c12c91e71a9201f4127827d0466038c6d0521384fa08ca908ca7906022542907ca7b0c3229e2904c3130a7248246d591e71b2e09541138d5700fa093c13e82332406271a906c347144d482e1488a24a41327cc901c5e31bad48061cb8dbaa31709f42ea514f93ce0cf44fb505783ca03827efc1b9038a0362760c0f705652a860f281988fa304a483643138a7614e437786e71d82178c18987d10482479c13182591a9201f412785d30742366c2b2837707be0f543648dad1b4e367c34e8aa11522118c22a83f31b4a32e46d18fdf1b391f462f185390a6e1bbc3738dab0fa209548f38d5700fa093c2e9827d046a0e846dd856507be0f543648df31bd6372c34f8a9107e637147a8c04d071d1f462f186ef0dce1f442b283770d9237cc500861d14251f461d08dba86273b0418980e304c609062f189f281c714e4071914f23ce0f7c1ea905681c7178c29b89b3043a08a469e8c010482474c8288d4904d616148c587d11ea2038c6cf83d5229f0e846cd43138bc6) (ReplayFast.packedGroup 6 0x2d403086fd2142262c53c870d03c216742db8a7b09ee0d2c80f87b90fb2483c35452e783ca2da296ed20b25b3075c4f9523382523f1c7c4cf890289075e0eb923b0ba60c5c071923325b142860f290a101bd48ce14d89bd0ac2248c208829b00b21b9c37a92331b8e19dc33a89c505e61c3c83690930252270425e810d137d48ce14d859d0b7615ec4e2841524654b662ce89e9135216ec49a857d082227c4919c1e1062548b65909232a0b704cc2264d139a0e344c1cb8d2883af0c5c02c80e30ac2167437386f5245a0a740eb8b2111d2174c38788e1082a416c6ac8677060a0bcc46e92611169416e14e88e91642174c47085bb116a10540f092de83af48b414881d70836288420885d314a5075e0718317245a075c1488a210ba614dc7a8856320432e646ea4ee594660bec97341d7862e48b407190210ac21bd43738677060a0164179870f0a6e416c2e98f511462252405980610ac62e642ce86fd0b760c4c77281d703ba0dfc06f89132142253282dc70f05224bb49308a14a0431c3c02c859d0a6e16ec37a92ff0ba63d4482d92d91292254c2bd85e50fb61e143f590210cc6253432192cf12854b6629b85d31ea21c3c02c859d0dea4b64836812702524b6c96e92cf83fa4b3c119505b8b3a4bfc179905b04654bfe97892eca5fb0434849522d862e038c2ce856100b248b24f1c41b13c6174c20889f897332e646d852cfa59e4822916c6e70b761bd44f889350e1e106c0f083130af627d433b830505e649844f24fc782524bf218bd22d1f8e271c18b85d314aa29cc2078c059baa08a460252f983860bc2916d30105363f1c4e283170ba6495c4de89dd01c6158429b86e70b761bd497f922d0cee19d44b582f303ba4be497d837d07161eec3db84bd0e6e1e444df892307f604240d98140a603038c7e389dd062e174c2ce85bb245a4c02813c1dd067e409a97cd2f901c54bfe7e389dd062e174c071859d0b7648b4980829b1b8e495c4e2896b0af64bfa980c9a913d227c44b9857d08224bfe0ee8312a5fb0dfc32084a2a5f71c3c29752f98ac62dd216bc2d70e654bde11a81fd25eb0c2411d50a18a7e14f4850476f93e224d40f0893513e227944f489f50e1e10543b74fc781c64bd418b4c399f8e30e295ac57b25694bd62b1823503fe4b0e2e98bcb16e90c5e91d831724db2c8491989f2a47749bc91d89f2862f14dc07185390baa08ec11a92c325de02d42b1859d0dde0374940926d01c202342d38057218e0ff40dc81e5042a129418282d909c60cd49788a731446291c4c58a6f047e0ce418b52f3980a36c41d28dd4a5e30a4496a92d914414b0e29c80e3046a08ec29b85d513e6167405a85bb258649b4070805703ae085418289f525be27c2977c95125db0a444a052eba49e0752974cf5902754b9e53a921514654b962088a52a5c7028479f52e1864a0752518d09320da048409381291462043425c84bd145d4b7e2bd8312a5bb15ec51b52db8af629a296cc1e10b76106c18952d78c860bec33152d5852215ec51243138e1e0c4c29752d381f607527b1c5e31ec54b46208841b13f14b3e117853f0a7a292c09c82f101fe1fe41228638a59b1c3c20d906ca59724d44f589f713e204343839092a593105407e52c7a1fa08d2962c4c7086a1312071c53f01c54b0e20d89f0a583127426252bf82c20564226526d816a49b45ba52bd828a3d8432f52bb82720bba95cc483091d4ade20d88d6994f0e6465352b58e161692959c03915294ac675692af802e019a952c9e9254a27b2955c41d0e1a484a952c37f160d49ae37786e7243b0d34366521383c614bc900cf45019d47d60cb8af8a1fb07f418450f7883e104446942d78ed20b5a18ec0fb063941be07c844c88ef05343b99104834b043c500417982f206940bd41a78a3211dc87b41478e1a424a0a1c147034e050a5e0c1ad02e92776801921d13e51cee384873a93a727744b8906f13a51ed61c780bb05050866950805723e9038e93580e317821ed410c90fd2426018460785390a6e1b9c37a823304fa464c10a831b1eea0e4490085650fc23cba909d26b21fa2f0410c8c0f24262c82948c4c7098a11ac25d528f928a0a746ac91d385f2237287ec7b521fa0864030926b178214e429b86e70dea08cc94791d30b4e4a4463483a1254a159433b920aa3a708cc2e9827d071e4a441cd92aea1fb038c87e87b49eaf0a744714d59853a23b2634cd9704b2351a3f6c1590c7108665e0926b0fda49bc2e98c0f23a625946348219254e271c14d9256941735d41618cb68fdb038c9358bc10f6a480c3f68a0b138e28f611382191a81282e29c91d3251e4a44505856507424a92505d2910dce1bd433b85671b8e3d5c32e8d588fdb00d437e86fb1b2e09646a387ed00d525965058d96928b259418082f91289259651e82f712c94a766ec82c919814a4e46788cb251b105446647b5978208ec3da4b2196420a7414888daa4174844148920b24b30c044a04e7f9cfe39dc2ee8e74a4af26f420a89c4a4a729cc4c5890314dd41564e38303860625423dac0e324d62f04929900320aa1ed2929cbff1b2a0e9c6c647b59e6a400c93780b30ba6480c070929d0f6947468e88deea0ab1b9c37a86770c4e48b41ab4dc793920a6c53c4d438536167c4e54c0f981e4a4a5e0d26b17823cbc92b92532556)) (q (ReplayFast.packedGroup 6 0x16482b410b83be042a0b2c6f502c9025604a85c913e5278e27a81090a52214680b813e83f304e40fc8a4a909b059418b8550903f0d244b9476f887630ca1d6c10d0c3646da1c0c1fd02723dac0fcc60f05e102564f880951269059625e876e812b002413589e3012a02cc0b283ad03f2049c1c0897320ae016417b92cc87031c3c18cc12703c20bdc92141f983c24bec49b85d30dea214c7e487b70f221dc43dd87a713d227940fe83052376482417782eb13da08f409082a30552409491f89e7035e1b5c18c4165926a002404a89f50ba627a42e880c304d6278c1d682170b9a1bd40f092cf0f761e9c3f58fc713da039c15081f881cf07f442a81391ea20bc43f78a4a812b174c4f4870f0a3209ac4f183ad0b761bd4426885111a2078c055915321f61eec3db87bd0e6e1e447a192a5160e0e0440f893500b6033c03a91bb13ca0d6c0938721027e039c0b2802f012946ee0fe83052575207e2e989e911a21c3c8a987b70f222c1c1be92a504d6278c4fa857b1de624d44fa80090ba2173440f854f04d6278c02d84c701fa4c9c4f2485783fa0bc490482a9160521560fe82349043138c4f7481f909e214c2a8476f886e1d8e25b84b3026e0e3a18bc37106da12ca150d1bb13e907e638782a113ca1dbc3b18317244a1d2c0fc47ef83e60dc430785508eef207c41085508cc7215442b85508353190438792310cc606a43f7877720490eb62e483ad13e526be01a806a875b24d42e9826b0dea278c4d4857d00be27c40f0870f25f61eec3c287eb07560eb41be89af249227d417e906d024212e425e89eb0e1e4bf2924c5d313d217244ee89370012492433092c9028e2794232932713d54cae1618d7ea033078408490191fe94ca613e82f0a64f292c1b884371f9124de0f881ef24111b4e4ba8937021e243a332c6030c69198633286d30cc13dde8b1850d15f108967bb822522914c1e9838a26a64b286c14689bea64723a41478a20a643103c4f4531f8b6617ba98ec0c103a94c0628384e0a41b1c3446d931d241a289c30c91530f764c6c3f584f309d21f8c50d9301143d4c76386920d144e25f430c915309ee4c6a501c61b1405234e20788d2a6371eec3dc87eb0fb2197c36b8fcc955f2abc2945319869a1b2282dc4b920b612ca98bc081049d4c562639310a62727dc513828d13954c4694b85a71e5d4c3e7798eb9072e3b82986c4e3038612ea4b6c10d12d94c2e0568f67825e3d9a984c681029a1a9635287fd02e94c1e512861714354c16510828d13894c0e491828d12814c0661e8a1c9ecf0dfc3238f66a5bb131496e84c694631c2451852ed8b4e4b7e127808101b139b673a8e6d072e3992941c46d097545868b08dd480134a0c2f78008a5bb10d452552338452086c6a0491d83c2247430b86d721bd1c760ab850909c105c6285904e8217016c919410593e224d4180870502162784426885113d243ec0b8805b01520412085c705069224d44f0884d10a227a44f8805b015243ec082d21300ea0c0402d81471726042c0828125012b1c7404a51b7a36e197a96cc31b0499434634190d0a1430c0438690a0a59f1c342975299a03214a214cc2992532234414688daa533232414cd29905320a4c4f0529993520a3c4db528782720bc20a3c40f028d4a0e2d98008a177076438284f7217647325fec63d1af60e7c5fe44a1825e1282442c41b110948569229068a2a3041c8a8520f8c3604346665151821a265a874ccc10bc633224bac10712e942861a2817183c214bc3dc8fa3020e490484981ad018a05c26edcddb0a5941de0fe8232a08307840ef88cc8c7b332431e8df09f4b376466082c31af92abe7d28aae9d5f186438287350e721f643f786a30dae197a6a3cc7104ae351a444c25718e922162bd92148c7f0134203463d858636021d9c3951b710ec620d92de862f049c38580fd227e178c0ebc7390fde48920a2c1272599002600481d712a1038e0f290408013038c2b086f50dce154c2b1831703ae051491d85370ba63d444f98a55001219dc179805914e6103c1d88a67025244fc83687330da64a0a1d8c1d7028a48ec2e98a5501c6158437a86e70aa6158c18b85371ea227cc00486750cee0bcc02c84bd14be2954539840f021a3abc8494009938e16ec6e3857f20aa2224442805914e60784207870d246248cc899852f21264a6475e863d0c7e299c0d98123024a1edc0198a4b1b7e1e4426383f9086a29bc1d883b300113d9e83b83fa828b075c0a289508d53109c25042a584c231fa0a2c1d725b20c5c07185630a6e051459088eb0ba64a1c7a89020828b075c53981e1062e016407185610dfa1b9c37a80610d5219dc182867505e628d409381450e661e9415285d3016629547b3906114cd0a9607185610dea1b9c33b82f303c20c5c02c81d7146a049c0a287330ed21cdc1ad86750a3214e429b86fd0dde175451180b51ece299c1c8915121d209bc15182a50e82291c0a48335049e02242034f67897a297c8508eaf8e1216dc53d46a983ae29cc0f0831700b214dc37a8a790e1a1aa42e98f5114aa103c29780fd0f7628d43d392cf1f8e299a354c1d714e629e4386831700c2078496c805901c6158c29b920f25ba1aa4533839102523d9c83683a107363aba850d0912142262a907c1d714e60c5c96c80e3098a1aa629c85370baa) (q (ReplayFast.packedGroup 6 0x5d43fe8fcc8c8b049c32191b6820b24d44fa81af020a191488d8a0c82a3028c289915f02a6054431c8fde9cfb14440f280a30b6a43cc1f790c30922066a322c1050c8a48bc73e53278c0a3f7273ec1af001227cc42788531ff239f438681e10c3604348dc89ed25da27bc273901f0cc31eec39b87a30fd6050c23483a50cc14bb62208f3c92eb144c2da8af88c8b04140d78009245e25d438689f3109e214c4b98ff9259219124bad22f0e1a04140d78095001225d296fc5b507c925d637789f3109e214c4b985c31ff2041c4ba8bc109ea39f696489ea92eb0cdc19d8e7d13cd04164f8922f02090a860f29242820b0414150897503ca213c4299242a38b0bb41758135042125d64fb81e112e939f61548a03865e471419849758e1a4c9c4b942a192ea0a841848633140639f284cc15d049d25d60d789f3020a025400489749cfb131c73e49758dde170c4ba81e5140618cc91785c521320cdc1a881552596217c154911906694b2e48e89eaa13342648a784c71d4925d65018633023225d42638d2ca5931894879c6ef0dce43ca8f8c70923e14926384810709ee2f02424c1cb01c1211e42488471ff1490e051850f01ba037c86190f9033600dc8ac5235814644560e580dea1e716d491a50258dde1bd4154933b05e1218637784351496136c2b783bf1f3d217e42f88610aa1041646889f5245e041449a464593d619144f2410593e206bc4f98009204a25cc879884f10a604147fc89f70b6a4ce2082c095035e27cc2e389e9082e16ec08250f3812a06bc4f985c713d2105c2dd81e1259e1edc3c887bb0fd61c344f089eb13d202a4086861b07f6424c1cf8660a133170c3778155225a0cc40f8824f05524262812c70d2049434621b84b6a13300847fc5091824212ea812c10722b533fe2da86c69463105c7d846a589f21a92322c127203109e63828278835f06bc49a427983ba4c9a0d7c09513e2175c91d81af0836490c0f281e10e1e492437386f50a5e1eec3d382790c8a18a482186770cea0c1425e89e513da41844f44645812a175c91d82790c8a0bcc4f881e1035e106c387852f0f6e1e4492181e50dea0bdc4f28bb1208602544f092490dea27a45e580ad204a27b425e90f28c8b27dc0d7924303ca410c04a89e104f227c40f081af08361c3c29787b70f22492492185bb0dea27a40569067204a0df44f684bd097236fc0e590fb146109e604a89eb13e207842eb923b08361c3c29787bb0e6e04343228cff05e60bdc4f089e504f204fc02c823a9f531bbc373911484f30bcc04a85d724761bd45d889f103c206bc20d870f0a5e1edc7d4924303ca16ec0d9812102520bb417789ed03ea09e411e90970ff2292c8218bca99ff191404a89eb021a27c40f085d7247606bc20d870f0a5e1eec39b924924861bf437786fb0dce1bd4849814100b20484093812913ca27b41828bb105da0bbc7f28fd515961fe4675c38f1495191604a89eb021a27c40f081af08361c3c29787b90fb21eec3d187370f6e490c0f286ef13ee13cc30e8467109e214c212864505e60bdc4f28ceb027e016467f8337229e44b42c992ec99ff44c49644ceb93ee078428c86f5036606b499789e7229e4342322c09513d604344f889f709e607842eb923b035e106c387852f0f761e8c30e8467084a490c0f292490dea47c496591f3024e01644f689e514960c145d89053179506be4f88645012a25cc38785d72476492437386f5035e18a420d831913ca20861828676835f02544b9810703c21c3c92185bb0dea27dc1ab84f70692407c5e087bb0f6e1ee417982f70e6e3ea47d189e113ca2aec0d7814d029627bc4f391cb25be08f40dd909904f119164b989f103c21c3c92189eb021213d47fa87bb0f721cdc7d18cff0232191455d8179035a023409f805901b9191604a81e109ea1c3c7fa87b91f46042484882f30c8a279c17b89e510a6213c4f087b70f221eec3d1924900121bbc15c82c708ce1094997882113d2173c2e585510c420aa4675482186ba1c3c20a80ad21161fc41d78149029a2082997c0950bae48ec37a8bb100121bf437786fb0dce048409482ed05de27b41548fe514964cbc2a852df83c21bbc55d8179035a0524046813f066601642c992de8c8b052c19d864499ff27c44b989eb021227dc3878ff50f721f6427a83490c3a0d5c08c91cd0bba33fa848c70f1fea1ee47d184f5021207849219091203201640d687f702e547c60f0810d09e647c280bd017203d4cee0e18334a6731bbc37385110c4a1b1a999c43b077e136a0ebc1e1024e1c2c7d881070bc6075c0a0532d80760452966c5890b71492692489f0a54b143c0d0524983c227d49969249245e4a9428881e1259a4ccc57c52a593ea27dc30c92a4a65b27d4924932d13e14cde0f781f305d54b362dd92cca66b164c2d3532d92e60764917932d2667184c952c70b08364a927fbcff70cc14cb6385897303b248bc99389f7020e16ec998833726594cc637786e70a1a1b2a993c349264d4cbe2e58bcaa65b2f0427292cd15f12f060ec901f0f761ee439b8fa317820502993c4f70c324c6e98d901ea59b16741d852c993de1424619524993e227d44f5841b03c21c3c29787bb0fd648bc30d9248a54b14bc3dd87eb249315ec33052438bae0254916523f85f63ec258cc5cf1631454e2638f6aa1f7) (ReplayFast.packedGroup 6 0x218c4328ff902f2042c2808355075a285c700902704be45920bcc1d90e1a13dc80f87b91f460d2c9838a1b217604241328178859f039c04a82cf116a0a3c4a042cf85aa039c04a82cf0cbe0a3c4748009012a0a3c4068b21101e3fe447781e10cc222e41a3850511c60c0448e45058dde0254004880d1642203c7fc83470a0a239c34084e90c3243c2330c1e10e0a0a3c1a584f7203e1edc3dc87711f461f6483f838111be239c08588e30212185c0bc82652399197e5108095059e1bbc180920c85ab039c04a800916420b3c16a865f10c621947fc93230b8e286420b86ef0dce42844be85b50a261b3499c83371016286a32fc2d501ce236a16ac09501ce0b3c14788e900120254147880d1642203c7fc865f11720b5418081e10e1a186c08681af11ca4bb447384e70cc214aa32fc301020a0b5696488e2859f289414788ec84df041c0ec87050c321912134c6250c21059e0f0870d05aa1eec80f84e50eb2049c321851906ba041c16781410c261ccc57c87690b3a4514136826f0e82059c13441758d0213c40a68174859f041c32f87e90eca0b3a3bbc633098e379a3b7c6190e1a4c6a085c1610215198e275814d0fe11796280915c870313dc386890304ca44120ebccb104b2332a082c70d020905ce04a80e70bae482c07380950522075c4be838102e602540518fd5075a4b54978826504b232220ebc0e7012a0a442f28a15052228940eb8a208bcb025414880e7144a2884148870b020a286c0f085d7068a041c5e084e509d6287c4308a1d0c8204a40a08f6324810eb62c9824c8703039c04a8291144e167c97f41738bae48b2082c1e109ea1dbc0848ff5203209843dc81ad1f4605ca073c0e7020a253a14dc015017641a20d7c1290c820c041d640e781ce04142e48a7281cf06bc49b8381020a220c0738f7701ce131c94a40e7801202540828a750e16174c529829b138a17342e885bb0dea16742bd84110bca1f6c3d38fc714ca039c7724381812a04140048381035e17249668a75014615ec6314381812a0a6c0828009035e24dc2e492cd0dea29d44c48883138a29dc385834b1f92167c4c481d914ee29d41ab8301020e186468091b91cc23aac53283091ebe0e020d7c095053a041447441a98e0a076408486170c89042e2808f98820b04144a981050b9225440828009012a0a6c20d8923105220947e4810b12860c2479986430af61c342dd8885246239ec2ce859f03ba131c4aa93391225042e2bd85d3129217342e886f520ee039c17981a9129904162e4810514f2041400480950e1e042c6ac81af146e0bdc2e485d3151e078438781af146e049c059906d2482016482b8107131906be2e485d3151e17342e886f520ee215407382f300b21f44534410b812a17246e341058b92174c082810b0fd617243bb82fb1469042e08285c90ba61fac0d780090b92042c83b82f3020a17342e885d30dea198c40980e700b244cc0948a668cc717240828009021624dc33147eb881e29523bbcfb11469198e4458fc8835f04142e49055061e49ec4e341058602002404a810b126e06bc0f0841b259e1eec3f585cd0ba2174c37a81050cc615ec1848e748cc7204c0738059098a44cc779812925b5041638685d31f9215ec3bb9225020a21aa0d7c1e108364b3c3dd87a7053617442e985bb0dea198c4de857b07623f247e3859d1a8627040d78af90a1a131c77941af8c0618942638762821707842e485d3012a16ec37a88f5035e20b480183011f6228d44758a5503fa042c7918a6706fa07e2416c5bb24a20ec240dc2591a91206637786e70d920f8c365476fa03206b440345058a0a1dba409c0b301c203740dd88569017078496787bb0ece0c0493e480782123fea16ac1270c860b523bbc70d10ee20a443d841503c24b3c32091f6835f172404a8009035e210c7e488130eee201c14e886d05f620b2403c80b05f6201a3bbc0950b92174c3bb4813915a0a7440d47778eee21b440c882d146222623bbc29d1016204c3bb88069087221c14e880c8eef10547d841af8b921bd40d78fc911160a744074663853621020d7c1f103de07cc88541058dea04e40828a4b06da3f240f781f305e104162e685d10dea0dc43f78fc903de0bc204ac9f1001204140d78cff0b8a171c2e180950dce16ec37a88470cf619dc25e86230c5221143bb86631086217c0f08709245d211e2dd8095035e17142e3885b020a33fc0048305108e05947e648478b8a171c2e185bb0dea198c42188471ece211425e884f109933fe67f89f08753104c0ef805b075133fe0048105035e216c49a85c30b8e171494c86f50dce19ec25f932f13d64c2c9328cfea6174c2c17b8846a65f1bd45d88f7502722f2c3f784baa53324d4179830513d64c2c67fc9e519fe049c8f8862113ed33fe0f085c713d22794093810d081e47c494c8cff13ed4c2e2e285c30eee211c09391f12236217a42dc9f1035e171c99081af0b8a02544d4916120a2301242cc6c10c6d211642d88591ff1210e42288431ff11e4e28684be893f019c01c83e887530dfc09490670f261cdc3c287a7027e0ea422d849ea45f103c1bf922f0a5d06be0d789f29f9b27a42078fcca45f1e5483351b7883a234a7efc019071d3d9e056840f1ecd3f364f089e913da4c2c4f24cff8dde1b9c2728cfe8ffb150c2a385d482eb))))) (q (q (q (ReplayFast.packedGroup 6 0x9f40b3485f83e6217a38dc0e90e3529663078a58948b29144c44f0f84ba357a772cc0f0129390e7708dc71c720e547214ee19c6238f41cb8e4884bb09746b84a45948a0cfc4f84a2d85f628b2755c4c71cc74a0c26248079cda0e841cd8e628cc3201c330444981f21122752d2fb0af617a273ec6fd0df641ba690cd2108b23422730ce3f1ca60e5c71a4abb829a13ac55d4e05a536106c9724dc787360e847174d43877e101a696c09b25c533fe6db90991fb932762638439098932262b08a808fc71c3490c87e298af140c3634c538c2e13cc8784c4b80ce08d2624cf710469311e64e80c5184107ee3fc8a4a808b01140fd4c4389f240ea137c2fb04dd30b601b80f1022d261e4c388dc978308ec16f8234975b281411a4a95a36a297a547c1d9117119767388ef70cba3bca42fc85f004d204e37e86fb1026403c10a4a7d847608cc01a8a9494e348042964a6b81e64cb2534c18d03cd296607f844c91db23b418088b492af0c044ab4987930e28d251bc173097528c614b897c944f29ec14b8a26940b00d403349c1a3a623b24c3c2971429255e386805b083a2e4c0d99212929b23a44a68a7292ab23b47f18a78929b0a5c51048cb975a23a2456c50d0c69226686387e8911b431c11a48858dde1bd4986486d86de0dac1f44861861208ca42fc6fd0df603dc96947ed82ba1fb242dc2ed045e0bc23c3c4c71b210eae3c383aa90af177c787484d931229141a18a76909315bc1c948479d3a177474d484599960b0c6c148439086178c2ee8c4a908731242ef8c5690831814159482d816a101a412c70d14e509a637786f5087e09a2409c0530209202e21c84b68fd31fa440583a70736310a405cc53073a3ba2403c1dd03c2244a3fbcf331b211fc67518e85074a30b23f5c59304a51fa66238ef3073e3b823edcf2104691e960f089508eef15bc1c5476983762812322c5370c891d9653d898b0686291a3abcea31d1a0e7c616473383762122330c94f03b22622322c5390ba9186e3168af88a0b1bbc37a854d0c2210fc01341058dfa1bbc37d86e7020901ee03d807903a90b5601e80a6859f1bf437d827d04fe4baa150c6fd0df60eb498b8f78835f233420788ca82e701441c741678b26093a0a8c08503a905067a48b74820b3f9410a40e7881e21da06dc095020a039c9778095020a039c981809501ce170c16780db0b6a4c5473e82d52621036e16786ef0282054428780da82a3039c16781050282002405180dd0a0a13144a789530b8e37443bb8619081e255a0a0c10501ce253c00489530b8617142e385bb02820bcc799932f12821c344a48913129a0774917414192aa09e4489413f821e2462085c1b92171041609f80e7247604fc0b982cf020a042c44588870541042e09f81730cc204144458887059e05440b9813f0cc2041404a810b14f2039c52f861b241629cc38681e1021a191451a81af14ce0d341d68a47047e131c7b58e05252e180c3ab41058cc204fc04a810b02e6039c0828a792416262c53981d9020e0d143868167178228d427284eb14de2184533812923720504309873326621e941a7914d084a4572082c13f012a05cc0738a792416262c52f810514e5198609f8095021605cc16780e70dde16ec53d8a7924161c141a3866103ca1d9453981e10ede13a48218a6f14aa30f49178a668ecb29ec1a38a7914be2474539466194f629e44c5827914e504fe88d813f059e19840f2888f111a490c09f809514fa0d1c3198a610c3a043453a84c709e63a94696848f1e151d6624a849b0c0618c2330d11b0cc11d0607a81148cc304fc2e38095131a0d5c1a291171b41197e012802320b23fe209fd11b027d14162e185c50b8e1bd40308f510a0a08cc99782148a0b0c241178a4b070304e43f782f085ab171c37786e70b6a43cc286846f090a0fbc1f286cd01362f641a78161023d05d66d082551a9d04fe167813f02ea0b5444988910542263a16ac2cf02ea002404a810b051a04fc16a83810a0a079414690311082490a282c2cf02ea1bbc06dc1e50146036c86180df22be02bc7f5912906de0dac1f34381859e05d4004809502160a3409f850f05ab1bbc4b58833106a3fe44c481e1106a20cc1a383010ede139427482d5130d05d609f810b059e05d44c781e50b8e29642dd86f514ee131c38681e1245e103c53592cf0f6e1e44833837d246a12e20bac6190eed04fe004809501ce0d140ec82cf0dde04fc1c08a771102220c9828ff9020e05d4536850105a90e061678009012a039c1a286ef0e1a0c04924889311224c4c7fc8107178213942758a7105ab3e641e383808353140426d413f859e0764004813f14ee22044418a5d0e0a13e430b8ff902124c245368301035246e45198a650882454a09fc13f14c605ee1808278827f1c340ec81091fea13d440387bb0f7206b439b8fa3027e0b540bd4381837207140ad863901c10b5602c87f6821705cc0738a232236039c0858a2482f306ec88a410b81ce05e40858a2682f3039c510410b82160b3c073817910c62194150897c82f3042c16780e7012a00242e186ef10c621949838a1b12fa3fe40f280a32232430c06f80dd015e05e450b912d20b20cd419b863905523cd448e41798d060d0486f410b81ce28840738a270e1a07640b1809500120d2c27b901f0f723e8c3ec8381143e) (ReplayFast.packedGroup 6 0x2b1c27d8b3b06f51ece23983a100520e6c1d38b91158e11fc1bd447396a61ec41d08473173e1ecc5eb84fb179d1ece23987b100522d4c1d38ad3179e0dec1e8845117862ad47a783b488e70e845cf847315d61ecc1ef8bd68f672d4c3d883a1173e176c2ab869d0b420f545e1447396a61ec41d08b9f0bb600a428f8519074e2b4c1bd845108e62f5c59b87af0f321ecc2114b1d9eaa02d40334af787422c72574c39b17211ec61d087b116392b9e1d38ac49593146c28e8519094a473c1df8aa2956f00dc84247b381922dca3d8c02916a6146c28c8b4d07c20f741e987b115d62f5c5e192a10f1a1c7c3d983a715a60dec22884fd156a05ac5e7847b15f91ec601487b108a20dec5a98ab708c60e9c5714ab7874e2b5a3d8c02916a61ec41bd8ac9074e2ada564c37b15ce4a841d38ac895cf0dec3c687b3074e2b5c1bd851b0a3213f40b58ae3a2e62ae23d8c51b0a32121c23687b10f3a2ad45748bd3177e2bec950816b0f1a1ecc27e47b18a3e146c28c878b0f622b9c1db807700e22b8c88e8af5081240f454247b18f621e2c28d851925422f1c8568af68aa700f47a443bd8b1a154203bc51f0a3601dc2c383bc80532d4c01485530ac62d322a9cb470aa60e6c1d385db17662c8c59483b50b421e3438f861d156916862c183b51e9a16825d9c3a707364aec5914b3b88da2eca591c537157a2c8c59d919d16694aee27d83d1168129ae0c88a6a805300a45a952a18a3e146c9504b378a3614649644ab58a3614742fc842c805314fc29e85530a6e146c28b851d163a0e8c1d0839515b22ad45ed8bbb1ea2497c026919b094a2f5422c85f9085a1c7c3bf8b37016a0dd47b7802900622c0457692cf25752cde033802906e913ee28d851d0bf2115427d8b37085913ee28d85190d3a115427d407f80fe009a967c07b01ae2812964c69d09f54aee01380d71eb14aa603c807f1ea90ed628f851b0b060ed2950c075076d42b60b584fc8777160c1dd44a3a5f642b4251529f875a46947aa529b8c42189c58c529986c2193c38052838b924262932c05724c949f632686769e2b3c5410a52658aee0e3a928c6550971441e1919106997732ec1618d78a48317242d49235a46a0a12764c6090561182e00a80b7042616a2303c60b0c0e1c02686cd0d1dae115c7645235816e0942919c6010bfe1c02918c22f00d905de0ed834b011e05da916c68f266548963468334a4371a0427686a09ef704440899004971f1c24279861d0d063dec2934b8d971e2e340ea52198c9619242a8520d8e2a402c32486210ced480632684bd0ce944260ef9108a0cb1c3c83251f78e221b1a832c1e320c931be62d82c318dd474e0f28aa10d8a066a8e6c62115a146ee0cd91b9811a1bfa8dac64d0971468e60d8e53074a38d2899d133138d2a5654a88e2a32735748c5cd6f044234e28b2c58d079d454e2b98700a29b14e41e7514b87d647f41f35133936e0a5c4644ffda18e0a242e987769e0f114c22f8f069a6f45a4013900500960a225d0cd371ffa2e8288cc1ef05152a9624d8aa5092934466888d1aa22f3b5422b8ec6a22b150c31a405180a21012223c603088d3d5e4f58f5714bd34de69b8edc9ab327d46ac8a789c93392471a4fdf8a8a3f7a885d14f1abd43ce2a1817299d333a471b8e5d08ca338a719c4611c65437e29b85410b7101461c880511ea9434671b8e4d08b6338a23bc1db0696023c23b45a58afe169285dc58b0b7142e628686ce9d4b1c2c20d8ea4a15f38ac71050a18dde1b8c2f845338a662d2284cc7150be540ce0b5816f19ad325e8198c969a23340c1cb8d10a01f0db480749d59ade27466b3839b1ac525be4b789d509d2274253dc70f0e1229ea83fc98914ee39be2788a6c9cdb2aa455884f1134125be27a896e852b0a544e248079cda201c73483951cdd3cc66078f30936b164c4da4a8f83be2a3a837c65121a120963858824a0db193c8dd41f98cb207e2833c5c120cd41a62c99192888b194422241718d1605c282ac6592575410e2bb92a0a0770d348575031809a4aa210cc5710431406625d84c4a01f15bc2a8485183c22142801c00f002e01aa4d2c9a51bad0e061c08f6a9feb45846b34fe3802200640354fcd9d460e847424fc7809a2f2a54cc997153613ac54c4fb79f9e0f9a73dc39507423a42720ce590736390271dc56f07fa3d426a0c04b1cd534de783845b1a6d33a66a08ce908be33626a0c46308c238ea107c571041d179e3878fb70bcd20166a08804936b15c48c549a598f6097c6a740fd934a26c448f80fd1369308e7388c23074e39ea7d8ce151c120e946084f9980ee468a628c45f08a631424b7c4e712dd39e612d8bf89a8348cc94f4cf98abe37c2676cced19f211646794bf787be1b1a10fc21f18162fdc1108bfe843f39e4115821f1a8139e669d82231b2915762ae85591bdd39ae2b88210896312c42714e679cce119422d8e789ccf39ac22e8e669c93395c2328ce0900b2fec4028d389c7338fc60d839f1ca50a565398295144138c652584c4983b305460ccc191c920e947184c15983a0e841d38c14983b30741d18e389c5f1ccc08580e116d205ca60bce2f183a305c1cb8c149c5f452c1cf83a51c5d3de67328c21074a39d27bbcd0b07462fd27b1cf631862309c1d08c2a9ec73d8c1d383a51d053d8e90d8e889e47)) (q (ReplayFast.packedGroup 6 0x1584807807714e512c601a84b1201e021c26ac3a115cd12c60048c14886713e41a190d518850ed62b28f49002215420e6c5cf0706102a076c55f07422ba2043c0290c0618142fb808680ef00a430186050bee021c2ed83a10bc60e9c1da81cd170201dc07641cd8c0614ec22891751e920f74567803f15ae115c55c40ed8a3614745ca8b9b15ca03b42198f4f254101de28d851d039a0f845ca8b9b16b203b42198f4f00ed0ed65d4917515b5073688f8b7a810f146c28e8bc9170e2f5407684330f3a1e2c1da807725422f8c5af911f15d9020e014851b0a3a12c404185cb0ba607342fb86050c06021c1fe8bc3179e2e0c07684330f3a1e2c03b92a116b6169c57541cd8dea172c228802920b621742b28f490022403a041c4510052145c7aa840b039a0e0c42e836f0aca3d240088082877b0dbc2b083bc896312c479c41cda466180c2ff81cd096d12c644f802909aa180c37a83170b96173c2588550913f00a4433c56510bb2e7c1d08bda89ab1bd404384b707fa108a258c6ef09aa070c1df84b1080d135600885d30b8e172c37e86ef0dea11440148519097212dc1fe8f4920e6229c4338839083e205444f8b6909aa05841f2887310ba16e419f82910d822d8a44fc54f08a200a40dc904b0c6d22762a1854507061e6658c840508160f2c0e592510aa112d65cf83a315a5108e0e181cb1622138a0d4c1c507fe138a043c4b50966072c37a840a805300a42118bda81070f042a840298a3e146c28e85190106021c5518a8500521294202882d0b8e240420f8aa8805306a4211802916a611445ea845908ba1e623d8c405080e1bd40e584ba862b07142714087862a020c014851d0a321ec40438371113a227c55388a91141227e18a8083113e141c2f8489f810e06a42289196913b147428c8f55080a0714252904b154d021e3d88315010600a428c889d0d1e0db40438f550f660714454868b09c5021e04186ef09c62c4c18a87b1113a1a3c1c284410352108c0148b530a32227c20f8507121222a4043489f81060c542e387b1088214642838ab0913b110428e85190a0e2a9a3d8c1a90c3a2d4a043c15b02be06e41b68451004e02847da805906f6021c5d345f1880a101c37790ce8883136c26e86ef21ad0c5628f851916a606a418a85f08877058483143158352108c0148b530a0e11443d841a98106147c28e8519062a1fd40d48a8314fe2a3421a8503167d06a628e851908761fd418a80830052146422084bd0351110644d889d153a1ecc3458b190882221628384da835300a404187f5062a146426392c503523d5420281c506da13743d98503115106a63fa92c5098e020c37781a8862b2d4c28d8519113e0c5454b84bd0c322aaa3fac5190a3629b218ac89f16a6147c28c831514fe12f430c8a8a862b00a4041889f0a320c547aa8405038a0db425287b309ba1dc6280889a862b020c44f86ef062a10d40d443158b8e1bbc37a80290106227c36d86d50a32226c44e8a9b1632107c22088fb110a136c58984e30c2202d41c284e5132a06e40af81610546217c526831501420d0c3b88fb50fea0dec353859d07d122862208b18913f147428c843b9526147428c80830a3e2a0c2048a2b0a362a8c211802908763d5420280b9017a0e442a08501207a293c1298b5f047e281a21dc51d0a32227c28f8a830a362a8c45086ef163210ec0d447b3880a3d542528383038a13ec271468f910a101227dc68f0d2615421e2c5c71ea9020e28f851d0a320f141df8a83078a0efc041842300522d4c5f087b10846114421a84fb17a91ec628f85190f6229fa1e2c08308462f843d983c5098e114427d8bd5094a11b42afcbbb072a2e9a27dc42316a613ec55a8be30e3e0f4c1ed877f174e2bb42af913c957b02d420547b381060f14211802916a6146c28c84bd152e1ec65f0845f08c61e665d3917316010f1628d851d0a322a8a041c51b0a3a14640418aa30a3e147428c83bf1505020e04183d108462e9a043c46508b22bec6168ace81071ecc3cc83c51592020c04383cf038a070c1b7802916a62af420584a907062b1c24187b0958f146428d88a3038e145c54b8ac708ca11640c08afa95931e641b7802916a6147c28d85170a3206ec0de81bf11462a143d98abd081612a41c18ac9152e119422c8afb03162b1a564c5190f32146c1d18423097a257455583010dbe06ac0da86d51ec92b1e28a8fb9098d2af637a83fd09751ece21184a5072a2eea041c7990a3e146c28c8a850f66129404181d10dfa102a041c7990f6611ac25384a506de2d4c28d85170a32075404188a3152e119428b839507462bcc56380f521791ece3d9879908462d4c55e845917a92af6241851b0a322a5a3d9cb530abe0f6459a8459156a1c7c3bf8f6f06ea00c456e47b188462d4c5ea8b0108b22ad438f91c68f5f0e8c56c479996a6147c28c8507077e140453f85f18c3a2a32239c0110046045a072c00d01c90f161e284728b431c4c2f844738a3e146c28c83c11509108e57b842308e600a423f837b074e2af2211c5a116820e9c0148b5308461144231837b15c5108e5a987b10bb61ecc28f8519166e1ebc3cc842301862af4562c039210916863d9847316a61ec41d085db0aae2e9427d869d173616845ca83a715922b123d9c7b308e62d4c3d883a100520e6c1d38b911772) (q (ReplayFast.packedGroup 6 0x2b1a5c3c04d227126b699289ac970748ec5c0c7150be62dee2e38fc696e732ec6de4b6385ee26e25afc5610ce92d6e2c4858b0e012d365a6923a96b3049c17d913e96a701ec98e4b4d93ba036c54b43818cb20e025a3c5b30aa12d0628783e6967f180c31b4b1184f6426c57a4ab59f9215442c78286892b2c4455a83d709292cee17292e0966f4544087891a966b1b8c3084b29a13a07940ea80df01323cfa591c7110cf52c4e59590e890bb21746624b1187ae126a580c5890b1e40da57ec8d915f7487c5064af78a7246c2579c9cf082e2762578c64702523e2482e4aed81fe3daa575ca3505ee2542405c64d10152ba637a86e70cf50f3605c83cc8abb15746dd85551b712b9e31086270aa12b9657285e31d7d2b9675e85df1db5211e715884695c739940648c9a95bb143424d4adb8c9e0bc256cc64d096d2b5e38a807e9593095c5644ad3851216a4567c00925992b260188ac8954f163c5534ac98192469a3e0ccc9057e3602149c7c114460a4c4754ac79a7608746ca4ab98e2617ca55ac60307792aae3728aa98dea17ca553caf5049a020414443cd879a3d52551c2271bc52a762e38848952f02cc1444a93816a0f12545ca4f15a12a162c78b028f0b106c3c292fa949f4a6c3138fb88f0b1eec3c28a4e950703b49004a4f883644ea48fc33723ce3f846b848b3812a17b202ec05d118e017c459405d80ba016c48f4a4d8cb24a1a268c4750c0613442264a3b83fa0a220d4c4270db206a2515c5c7070a102a0fdc1fb1ee9281e12580b9253d266629c85470c6d18c662a86308923124408c496185762e324aec48d01c922a629992329147148c84647278e261c9a450c0b301c5179621a85e4913f182415b489d8b92168244dc1390cb23dd417881fd061d056e0ad843d09b9219e7ac811a90bb37842318de6909b194c41cc30f05dd1c9e2e48726905749946df47f5858635ca34dcaf10d362d523b8c24b049a00743b847b3841e17ca3d7c5370a8618da0a8c24b010205422f4c2970b7e1c3c83284210bd11e663879065084242223b9ce6719d916960fb85a48ee315042a382b523891d5652c8a4a8e333a24741839b1d011b7e97481d48db70f9c8b283ee8dab252420889508d1f156467c455f83e2446228ec715060a19ea098c36102624b4c28dc64f05d9145e7fc85ec89ab0074006811489a73d6475644cf9a563b4422d8efe896b40cc62e816d191912c606f88f483d707ac03987188883126425f4433874a2d22218c62915a1108e074845d04df17e421841b5925e041c4b841b1a08602fc93241aba07605547e8819d007642ca0d4c4ef099d03b631586230aa1021e1b185d10e0101fe7fc85f280ef00d403f40298a32147c52980ed113e01dc3fa80870052436c35b85010c6d057e38a87130c5d03b63fa8077005219b486d86b70ea9021e04380290c06153c2a6853b00ee1bac37386e50a36147428c8aa301da12dc7b581c30376072c0998a3b12ba3d541e18f4102be06a4312862320d62ab4555826f133106a628d85170a322a5c5e78ad306f642f45cf845b15f9057e28d851900b2016c25a890107aa1da2076c08700ee00a433680ed090a131a076c51b0a3200a436f81ab036a1b540af80591556184c258895c810f00a430180770dce1b8c1df840503523d5203bc0290a3201dc2198441010e180c2ff80ed09a6108c25b848114b903b628d8519077e29b2043c441086601dc014851909aa157c0438481113603b458c83bf0f6503b628c807700521104043848109aa15847ae8a9b077e00a42b0856509ca184c36d81b103561464284850707d2265454e808d069203b2043c89f086613542af844100ee145c28c8771010d157e1b8836f06da1a3a043cb19113a1e6427d855107963d540e880870e011356220807709a700a428d8519152e122c240885c8883146c28c844114d912c618092bc888310cc03b80290a320efc22085f106e2180c21a8383094a226c25890d90d2613ec1da856107c912c601485cb076a2172225c3bf21b110ce21980770a321474549851b0a32147455183bf0a36146428e8aa300521104237847910b910ce28e851900ee2a4c28d85011545100e30086031865020e0b0843b0896020a076c7731f85020e34b833080ef01dc28e851914c901de03b81d1016a020c20180290a36145c28c88a511462404555864d083e2aa42e392330e0217ac2b0858b0aa20e0c07683d30809100e28d8519010601dc05a890108a200a420f8aa90b8e100c2b085ea8807074428b80290a36146405a8901083e2aa42e392330cb640bc317415f89aa1ebc5d340878dda12bc0d44083810601dc0e2904b03a2145c014923308a2021c31784c710cd021e04183bf080a0e0c1b68077038a412c0e88517005248cc05e80b50396114436d81b103561b5428c864d1f261c0434983b5010e12dc26983e7140a12d2043c45107060db41da83bf0c2612942208509086615442b083e9140a21341a98f62810701dc0e5845100521bd42e785cb080612ec1b88603076a03b203bc7f51e721fd4377808308a2350c25283fd09c6056c0af843b08822c4c2e985c70b960e141b681cd0052184c36d81b103561b5428c85070866009c2589175076a00fc0438077074e25848a88ab8886722a44158839086621ca258c36d004e00a428c84b107d2) (ReplayFast.packedGroup 6 0x21fc8aa87b90fb21a04384850f10f2153429e888f0c5e185c6298aa324352a96133826321512a8e725826310a52a7e2728835107621dc40789ad1106105c0f180ab00420dac009836d06de0dc442980a7011e459c447870d242614b43dc87bd1f463d0c81390a910e210ec43f8ac104c6329c65246a5821e187435249ad901e26b4445829d10a52a2e30e86a0935b203c4d68a8380b620a24d6c80f111620ec43b8419015626b444149d3910a21fa4d6c1e301a63d0c3de9064910b0dbc1b8868b110920ee2e9883a915721c4340843b10fd20f643f896f106920ee1b6836f017e103241bc1c303760672404c879101220dc41d883c914b3c0422d8d2e907b0dac1b684bf1dce3b341cb8f08907720ec1b68371107a193425d81c306da0dac5ba801b0026457c033483d906e153429e836b06e218bc2638efd1d9a1164785483b8b6a1c4c36686ef0bd920de4b7836b06de20dc45284ed25be22aa41bc96f09ce21fa404c80910f120762e38404901320ec1b5836f101213cc96f883c901320ec1b680250026045c4048801106e103c1b58ebb06e2346422d8eee9013207400d836b00262024033805b135a274c61d845b17e5274e22b845317d926b61b5837117e2313c2308c3692df055c875485d86d60db47438e8f073230ba3c2c80f10a60a3c43246d1817e1b42381c5370a86145a152c2a51b4906c63978fbc82bf06c42f7815f03622dec1b191ef0e062b1c38a91410e011c0e0af81b10f0a15dc381484d809a26ba3c2c15f1ea23ef43978bb91f22163c26b913504a204e43c2831b061e0bb23c2c15f1ea23e447de872f09ae06c45bd9169226a21347a88f910b1e44d43c28250909b163c128836d1eea0aa45a347859ea23ef47d7804d246226bc861914106611c0e800806c89af431c7de91ce8363057c02681b11099089e3458431089906c603690c70e5e057c1138faf1136089c0d886711f5e01340358039006e13467d2863d07422dca0d8c22724ca057c0d890e686070c0c66682c119690c0e15f82cb1b0906c6863872f02722ee425b8faf24ca01341b691ef03de06c410c89af200615dc7c8824706c6430c06f8f5503ca0c3c545835706621b8c26b8a830e05089e932804d02be431c3978f91177226bc03580390272089c7ba8303096e1fe418d89a9054a3f3474b4303843206c493290c70e5e04e40af836309a22da47aa81e51eea01341b691ef1f222ee40358039006e400c2bb8227094a0c0c873836305520c9c7f787010e2e12f4336856707ae2c4c4e943039eea07bc18184c70f0a0aa41938fef154a1c023c2d1e30ecb143424c44d1809a26bc861432b9f7a2f2c144422782be0d8c8f7836d12de07bc93285770e5e2ee4113832b15160c3c4d6432b865625bc863872f02722ee411384b724ca01b402689af00d600e4801815f1f2208642bb81b101be07947aa904507de134428a856720de3fba195c96f24ca08640d8899716760cac1b6815f12de07bc0d88577218e1cbc09c8bb9044e12dc3c2806d009a26bc0358039006e400c8f7805906fa126c3b28b8310ba256c54d8a9f0e1a2a8a5c1d1ef02be25bc3978bb900da01344d7900300d600dc01c822706562cec3b2836d03de06c42bb90c7027212dc3c286791f5e3e923b2d26520920db40f781b10aee431c3978139096e1e1424d821906c6430c7aa8b830dc61c5c33c8faf06ae0cc43b28fcc97071c0426b870296770cac1b6815f12de07bc0d88577218e1cbc09c8bb9044e12dc3c2804d00d600e401b821906c647bc5688b330936217454f857f1bc50cae4b781b124ca08644cb832a96671aec3588700932f0f5c7aa432b86da057c4b781ef036215dc863872f02722ee411384b70f0a01340358039006e016424d837d10ba0caa3c2c603149d089e4b7872f02be06c411389970f0a0c3c2bb90c703de0db47ba86052406293e2b08ab48f0b25bc932804d044e265c26390c7094a01ac01c8037043206c424c87851ea9265e86384a524ca01340358039006e08640d8805906fa12f41958f551b661e161eb92028657252c52e81e10f090c0e3888a4f24f9089e0af896f24ca08640d8806d06da47bc2bb872f1772431c09c804d135e01ac01b8039094a0c0c25e90e71f220d8c123822703aa2cec1958b330a35089e0f28f55044e146c33987011f261a3428a8db314bd089e0f782d906360aa419385510e0219b42b383d71706089c5d08c831b5237a40b7899697071dcc52f4aa58c5a126435d8566860725bc863872f02be0c0c44d4aa383c22e6a181ca7912de1cbc16c830324f526b65518d9092df057c026884d9f7a2f2c14480b300d9057e0af806c8e07181c22645a597720bba227c41b138d057e5c19043169a17bc5df9135223a410c5c18b4d1752036c5d9804d00d600e401b8fe3200626bc1b680b5152640e42c681790be60794381815f089e21345dd444f9e6a0c346a385a482bf1c4c29b8543039a131480e83d7089e2a940af896f135a3b0c7854bbfa26a44748218b83175201344d791cf061e415479a8d4713512eee98f8550977315cc32c919a976727145d4cb8320860c3c51e4ba78e1e15ec1d54ba59d723bdc2328d16973f103c4f84b9b8afe0eaa2d2c9a913ea24d44f085a513c92e5627b81dd1f0d2e4638886770cf618a425f4ac78ae619348cd4a3d947a)))) (q (q (ReplayFast.packedGroup 6 0x1a96352884b068a20c2352c339067620ba14fc863053e24dc406429f853e20fc0f780c30d4a08d214fc86303de07c43ff829e8abf48941a7429f90c6157c49b829f0f7e1e1440b8417112d1efe0f78ff4853f218c49b88a7102a0a7c6b3878590c6157c3df878510291efe431855f0842106444a47999afa363415d8cc08f0b1054408476f81460d3a3a2c1f303e23e0239dc84f11220d0443746178c2e3a7a2afc0bf0ba6157a390c81b1b551c1e0f88d5f0d4f31cc12b8d488d471c1c2cf86a28a9305842a446a58022006403346a1854e0cd2341c331065a165c2d346818cce19b438046638dea1b9c33a46438c9615e2034c03900d116f627784f909ea2ab225ac4b5192915b62e390988a9b327c74c816b19f515260f981f10d2e0cd2149c293226514f629e8c27073e3a2229ec399072e30c2293c5c11ecd0dc632383708a3f1c5433b451d8dde1b2a28cc64f05dd133637686ca86e3109c250436f820e2aea1b6c21504690dae288849886b3351c6ae435383c61e621a1c0b314750c5e2e0922e86274a5c6b541dd83921c020bbc64f05d5052e0aa832c82573a341cb8ea2822f4c3c1ca83a11dd1039e6da8dc1072a3742068cf6d09b5033e09584210fbd0116327851c804b15b402240218dda1b2200dca3d2325004e441836d00360dbc4168877081e033c43280ad0b821464009889306ba0dc44428025004221fc41a84eb03ba14a43db87910e420fec1bf831310f50086442802106d6144c05186da804b004c449888510fe006c0a4814d029e20d44388513069a457a009c02501a2220c009883509ca13a42a64025804a1674441836b06de045c073880e822f108420b888b068621da068c8830e12033c432814b101e02a40f1852d0f7a3d0c08b808d01a1039e07383e88297039c08bc0250b3a21b2068c78501a1039e00980a3106900964418709002620d40a580e706a625bc43f84e9004a1fec3504025822e21e4067886506ba052c441802501ce0d4c009883512de21fc274835902ee223c18b887b06d60dc43098499020620a40f091f3058e3e1a1acc7090a3241c43e4411788a2220c009883506a625bc43f84e901ce045c44587090296149c3dc87d90d4e0cdc404435391061c2400988350296139428788791516139407388830e121fea073c1171116220c073834386da0dbc40e411786d60dbc009883511060d4c27283430146143c1b6882d10ee045c06788650b7e1c241b8817910520784917930f0d0221ea1a9c5d71106004c41a896f10fe13a41a18699002620d429e854906d60dbc05185b907d9045e1b6836f082a045a1a1c0cf10ca16fc2eb880f1e32078c21085e68027004c4414313949621ac093882882970dbc1b886831155004e0128013111e1c140bb80cf10ca0d741b783710a32077427b901f0f6e1efc3e4835911550096067886506da0dbc2dd85c1080a21da009c14b11061c24009802510fe0c5c43d80cf10ca0d7433181291051052e067886506da0dbc05480ad101e045e4168876804b004c441836d06de0dc421d850109b643ac37781c5081a21dc438834309ee058c34c836d06de0d4c39d8e8f07e63a52009c88303ba1c241b7837110f2004c21d887102960d0c34186a4802721e444184f703ba058c34c802506d6004c1b6837110fe1454189887b149621ac4148117024e042468a8d09072a0e644f1431389ee07743848fd72156407a067c83b10ee220c2078643062620d41b8836f019e10ec43f814d1126220c384834903ba13c46ed81071051033e0678643062621c44498835107621dc010854911061cec20a888b04a240b21facb731af60e5c31e431393a6220c41e883b10ee033c1b5836d06e20c4c20783e30a1a05e43b7930e8627190c41a8883107a20ec43b814d09d607742ce851f06d60db41b8840f0a521edc3e188530b6a222c2de870f062621747628ba31d6213341fa837f0f8e1d1443d863b2121217620784eb06da0e5c771485389d60dac1b6836f1d6a3b7c1cb8eec907b0dac1b7883d10f214341f2483d90da0234441836b06de0f9432188350a0e21fc0a684f510a6077441d8877081e0d14557476f897e1a0658784ba8c872284067464185c2084a317c6f50509138e0f0876e8037006c1b5801306da019c5ba4317897a0c5a23bc5bd2045033e06785c913590c5e326831682ef0db41b886430c8221ac525887a819f214c4d6888306de0dac271880f107621dc20b817707da0234010801306e2029c0b1896f10fe11dc449862f10f220242738191019e3434698845b1e0518be046883b10ee02ac1b5837115064aac44786290d9e064424c40cf882e078c05580210a9214a43de8f432152033c552825900b221741a682511aa511de4b7887f011a20ec43b841703c602ac1b583710e1218bc274868114e21ef402c8f4322ce223c23b8aa510ba43c462981910c26126443c447786d60db477583991dad05de0f1859d0b6a214c44987090c5e1ee43ec8177106a25bc43f84e908ed05de27b81768c5f3e6c8aa883c8a9b25bc43f44e3907621dc40789ad1106105c0f184e50a9a16742da885311261c2429687b90fb205dc41a850910fe11de1a3910482ef078c384852d0f723e8c1b78371069605dc23b8b95029221fc33f84e28a9b2a7c4d691670a26224c441880f03c620ec43b84170a12) (ReplayFast.packedGroup 6 0x134a098c0010261112600084488fc300045b5407b800201ea303c0010c0d1e2600092328f07000478a474b80024a62058c00101611d1e0008b168c13000430447018002448237bc001225d1bc6000884a81f3000407c46e9800220d2370c0010e8d0a0600082808d3700047f245f580021f92299c001105d14960008f948a4700042fa452180023d62219c0010e01075600081d484df0bcc5d7822517f5088e0f28868844300040be85f483a7102485b41cf800207bc35586b50b5e3f942a841c993a640f20e0c421139900060008b4907362cc2000cab300022d0c2918525164a47bc5a48abf074a2c7c370847f0a6e1e0a096c48b22e103ae2b0826e81270074128402b8016438a012c4831d5900060e4800101d623fa000c00101260bdc551802b090a024c5a4853304420004096813d08a22c7c019877b0e96009459291ef157d00ae000802b0d361e245a440938056024c5c48b49074a2b0c1cb81ce812700ac55186e90a461bdc37884850fc100060e981c100562afc58a8b1f04462d540498ae105920002111d1751679074e5a481c1150d073e8f78b8a8383070409681c98392148c2628b3c839300ac55186e90dee46cc33b41c180562a8c37486f70206088c21981c116f219da0e0c103044610cc7d981c1039e00ac0e98523039213144b08b8488672a8c47f8433173a12145e8422380b200ac0818b4915461ba437b842511fe14cc11185210996268c545867b074a121458f4a8b9692148c26291db073e2eda4d1caa308662e5c2428aa08a4300ac29981f50a4208e449548ff80562a8c27286e90a461bdc33b84c5092d23167a9879b11fd22fe051926c8df70bdc51946f1805607240e981cf03822e3234dc1d3039e07040e48a8a8b0b00dc08a402b8056148c59e867109890eee265899e84df163c36085b8800f0eec003826e896316147c140eb9f661a6a049cb551692139437d86f10dd2148429283e116621b1c2f58b4f11ea1a742ed80a3085100ae5a48b5501d62d248eb84b116620f8437486f109ca1b1c04981d30382149447a85e301c2028c8f7802b07362ef2015c6e90de2139436385210d3a00ac45f40938a4a2dc45be85db0d3a024a258d1d703a6070429284b1166122fe27286f10dd21b1c5a785dd0d3a268a1bac8c5117e13a446040338ab200cc1ba4a8b971a2b5409e8afe94ff2a2c53f4aa3a3be2cf2550cbc509962f42323c50d0c523fc2250c64709412a7e2d685b30aa12a6e2d785b710e52a2e20b841915352a2601a8a05004e035c03d416182c21a5c8e5833113a63e3c21d4a838d164a223f1c4210fc520fe526830880330064406883e94e316fc81141c7838e06fc8dd48598ac2216202ac0551769293e41a819a94570794051850f13c721dc0cd49d38112166412749ad9b5a0b0c6bb4997817a009a4b7c0a3154122ae3618603257e3f72454d043114f102493248978842078c7b9489588324a321ecd15d07b210ea449c6f50dce19da448c03f01ea11ec08d488f8ade454a009c01315ad222e0098ab4910b004c59448838026293a440c01315cd1c0e009870290ff004c87640ed802603b21dac013076901de009807689f7004c27d45178026145a03fc01300fd21f60098d3690f7004c7bd48798026427a43bc013213921d6009920c90e7004c90c487180264a6a42fc01310bd21be0098d2c8fdb004c3f6486d8026428a435c013163121a6009924290cb004c54448638026458a42ec01322b1214e00991289097004c7cb483d80263f2241dc013214920d600990bc9067004c805483180263fe23f3c0130fcd20be0098fb89053004c7d541a38026068a40dc0131f41205e0098f3e902b004c7a04639802618e2013c013004d154600985509027353c12b8c7a9023430c045453198de321a04bc531199614c404b8c848a631a74298480f84fa3b923fac7f51ab5203610b81ef1fc62012405c3e709b611b48a5430d861a3cd41ac41dd838e0772404c1f303de2b6a3fdc0b5132d1fce58288a88fbf1a2c62b42cf859e0a822a4c4370a91153e7f58148847f153c11f46a182b21a823e4c4bd10151f1e05e8a2a8f7f172451d47858d164c023bec64923991cee280922c8e0f01f488343cd8b960f32014c029165d1a96009826b053e4012282c54f0a091a160ec89e28543164c15041658a86059233fc349249115262a18cea85a736bc5cc42718c061df211fc6530fe5069e2b888128293213c13881490f0a08fa0a7c14f0d090526427814904e20a7c0f881a71bf90a3e05a8f54829307cc0f881491b6e21ba138c1f303e205246db886f0672213a00cc01903de0044625423f909e0a3c13881f303e205246db829f047e21cc0f981f1029236dc14f823f0d4a07c478781f3029236dc2da887508363882147c271109e09543e34271909e07cc0f881491b6e21bc0f88833067e35220d3c29f051e20320a4c14910de07c4427873b053e08fc6a441498e7607bc38381491a7a1cec0f88d49053e213c0f8826d1e1d05260f981f1065a055404688331122152443e84f10f7e21a40a4832f0cfe1cec14f835d03de0f8c72f8e011bf2220416982710e12069a383c73b0e0e213a39dc891109e07cc0f8834b0e76052c41947c7853e07bc0f88d5f1a9209b469e47c3957a1b6a3dfc1f303de07c4197832d0dda4be23c2c0a30e0d)) (q (ReplayFast.packedGroup 6 0xcfc52347198dd61bf42f643978e3239ec74d83971d152e260a487ed06652e161f083db051e13625a9cc9d20310e761ce8c31170a30aa1cecb531d220e7474d4b5396a62e161cd83a718512d5643986768a7b14f45aa8e8096a70e7c7454b479eaa136259dc579103503160628c9e937b17445a3499d87b2459c79940c58192031461546418aea1902453c7130bda002406d88310c42224a442c9170b710f6657583bb053a0bdc46e43bb916a0a744a842a5860229e2130c1f5160a075440b878284b31c44364417584c205d459d8885114e3ef412c88f5133a16a2131c01710f909660ba88a71f7a221459d80b305123f1c1dd8259114e05d40598289001240042e88261054a01f444292031f7a1bbc1ec8fc71676098c52a8dc507e6372a453c25902ea098459d88a704c636a41d0839b1379229e6f783a1073636ec4538dc4967709648b649bd9b36229c6ce488584b222141318b531b5122166068dd7074e37ba12cc26102ea09644de8b3b11092e0e465840f11c1221613083e1169d06760e281bd03391c8644d92f50425096613081750e4209640258a05205a035c5a442598e42012c13083e102ea0964502888516fb366c34f8da096f31bb43718676910b311401a887d00960d8c0a480b301ae2c0481b888501ee26bc100822f11063aa25a7d2f3169e300c1d38db8969f0e841d18c0a8e4309841f0817507b6102426cd26516e90f662cc83cf07b213642cc8fcf07b21fbc19842a5854a1c824dec0b313791cf66d9873c84b3052400480db0b1209625a4c5c9188a00d443e8363150a22140ac80f722560cc25a3c6f50dce002406d8589259a220433b43d980fa16647e783d9079d09865a38175016603748f38b4f04c231ec1d0839b18ea31dc0268b49065509865a782611b422d1c0ba80b301ba479c1d08d9b07a610241cd8d9d16e30134932832a91070d8c4414b47968e09846418c7b07420e6c1d38c7518ee2b145f248838ac2220c35385b8968f36a46d08b4716a52dae3778149006a035c03087ed10be0cc25adc3d51ea9229e1ea88a696ab3a441d28c2896930f4c45349bd829226f259dc149133a26f656982890b6e036c41e86211031267605d8a04922f21cc299473d89323d5a353c6b50f11096696685711102206212ac7890aa105d60ba825904c637bc12a8c0d074e375a12ccda916a609560ba91e704b209541318d570b4e150499a89d31bde1a9c1478dd71ea20e6c6e2425982ea479c6d582591a92169c2a0933513a636a439e828f1b423d4459d473d82ea1a9e2f7926c854b09541318d5682eb05d4152469f874236a21ddcb3b1b510a965a48b4f01ba1a9c4e9891704c231e42c7824d223a020400680df18f607944ce83a118ea0a942b18f4907ba45d42da846d090e320439e8c8718fa316c0b6869f077526761308c7b0bc61a9c88e808101be07944e98c79001a0e8463a82a50ac63d241ee920508da121c640900918fa316c0b689bc922f1a9c4e98d9f0b1e093488e8081001a037c6d081e516aa0e841cd8d9b054a36742b18f4907ba45d4236848716f616d46d3873d1b5a368c65c9099122e132c083899d0c32267a5aacda10bc61a9c88e808101be07944e98d9f18e60e846cd82a50ac60dec1ee920508da121c6d390091b4632e40b589bd8996266a353c6a704aa0984635428d851a26f25a4cb4902eb447c1f0817516aa0e846d482551aa92d566cd82551a952d265a78b4916a6098463d83a717c92d4e6d083a718012d3e6d4826119052d265a4825504c22cf46354b499b422d1e1d0839b1b362b146ce436da1be0db25a1c2d9233d2cfe60083a51b51092e01a804b04952cf67b8911c963f0b246d6424b8b4e01f42a08b1f04952cee1cd8d9c96673dc48884b318d36085253cca25052229e2597d1910cf215844394b29a23a2c967b8823a963f0524013821502b20a9c3414b1981e6009a45ec5b3002518fe023863e916f159423c8b3e915f22dc086810f115d22de45b810711792c5e0f2815503352c5640d86c691a70b246b944138826234a589d2a71acd2c4664091371ad92bfe0df81d101bd2b9e07b813a93f300e423684c5097640c40bc806691af38941658e56882746dc20989f891a7234c46b4ae18136009a56fc04700cd0a361468a1895b70dfc71f41eba34e07ac3924ad7a516359a56ac8131acd2b0e30482b28f8b10444c846478b2a0f3a29ac6470a65001e2ad858306ce132c2fc87c50a6a1e2c38f8006958305744e6c159004d06be0d78413083a273255fce431f8e307255dc3db15252ad67c2832e939f079437b49ad935a32e21e5c3cb083610444668abd13990f2e4ec88cf081e2af44e7431587961a4c18a840c95670c6c3fc428b8d4a0a2a557c053009e0752556c0ff0c1e2b7a552c17d03a9148e01b852295472a8c5528d2508be3412552c45308aa343a551cd211a652a86821919f060a3dd2545c5c71eaa102498b470d8e1a4b5c7b08b58951302140ea4a8784fa1faa527c1d510ee148a110c0d701aa08840ea40558dea15cc147838e8003000402a49a380023fb24b0c0011511223e000888e91ff0004527468180021a0244fc0011d9122160008b1090d300045a9486780022d6a425c001166520d600088848dbf000436f482f8002219a0a8c00102a11f96000889e810f000404344d38002) (q (ReplayFast.packedGroup 6 0x135e037816509ae08cc0ff8a048a63165421944d782ea0594037803524c60d8c1179245053b1e5c3708a0484cb05941dd8265053a08cc4b281fd251d0a761dd826518c6059406d806f045e0a2405d806700724ab41d092a684cb01bc06d8c45006a21f400b816500cd01be1dd836302ea08d411d81fd09ae303c407829d00de3cbc339867117363cb41919107113e003400e895f108a0994298429d846a07f40fa81650539135e11a81ff03fa080411d8165077609ac14f836302ea135c97b876d03062f2c13d827d00fa1c1c0ea8b9d110600f440a889891072dd4135829f06c602740528391105209ec94b476d84d60a7c1b1817506ae0d3c346876d17964b0c4de476d869e0d5c3468711007a0f7c5df9263014e1b1c912801d0c420aca26bc16514d205d20b2c4d7177a0eec3b68165046607f4441485190a249c2441c96518c64a9c2f18aea82cb018403180b304d60a7c1b18175045e3ef49278a970012036c41e8f49060a2f0c0b281e50dbe28aa3b6c4d7177a0eec0ba876d15a6220c119820101462f3e383826b053e0d5c1a78711048e0f7c44086c69107028c5e1476d977a018c1dd80db152e08040fe861f0146036c622903701ae02cc0ba834f048e2e8c2629295128a364226bcbbd077605d426b8ad311061db45e7824501120fb42898350979f220c3b681e5177a09ac14f886d0776018403180b306c620a47978853097d1db61dd8883177a135c5698bcf046609f410081751e5e1db4122834e8edb09ac14f8363220e1a042b383570eda0d3a5e7c3bb11062ef426b8ad300c202cc135829f06c605d41178305249e2a5c37a86ef001217442e6883d178607940ea8bcf003a091409d8351055e22045688bd1894e18425e7c26b053e08bc54b8009107a1bbc37a80b300c2018c1b1863910be03e430886711e5d2f0e135829f045e2a5c004883d0b9a174437a8fbd15a605d41ab834f11022f0c5684883977a135c4418ad384d60a7c0ba9209206e08040fe861f0dde002441e88930c0a18847f34883977a135c1dd88a106c6035c0ba870700fa09ac14f8ad30466080413e8357069e091c440888295a70d8c059826b053e18e407c806100c605d41178a9706ae1bd400485d10b9a20f442f88810c21135e5de83bb01b62a5c10081fd0c3e135c799896489af036c54b81fd177a080430f903700c202cc135829f06c6035c03e8ad310f2135c799880695a72ef406d8a9703fa080430f903700c605d4799834f048e2b4a5dec23507762f2c13e823b01660d8c0ba8bbd25ee2f3c3c78357069e3cbc3468b9a979f028c5dfc707177e0d5a5e5cf9124ca47aa5dfc71106c609f43b98bf6977b08d40ff823b01660eec135829f06c605d426c92c316ea431c0378c450e0e4bdc5cd87730c9a2b441ab81e510f101be631806f074a48848e84b7398b6099466549bd848e1dcc441c567122d1dce334866f08651db612389168e7b2dcc6c643bb8eda1cf411981ff177a2f7c5de83bb0e7a08cc0ff81fd04021db43b98a0517951dce135829f137a163c13d88830cf2019c1ec8037100e135c25284bd0ee52ef6135829f0e7a26f4409823304020d8c1dd8b010b6e22125b9cd89074236521ddc73d046607f40fa8b73053b35641dd928f05392dce39e8233040209ac14f89bd02ea2c045b985630b720f4c35986bd08122ef493290be96e705d4135829f0e7a26f411982010eda07f440986b30d7a3ccc1b180b304d60a7c40384d7114616dc4454ad3a06e02cc06b8c45100e2e8c26b4813978a05d239ec76d04d60a7c0ba822f0e7a00e42b183e106f62b4c37a86ef01b620f4966886315a22efc033846d10260a6c18d861095a700e41178a9721c20a2239ec76d045e05d45e78bbf060a2b4c35986bd0d8a1b0408b8047009a0a6c141834d063600ac1fa41179f7a019c01b81171f8e0fd47c7873c822f00dc007836315862e6c2198b73158e045a569c3bb02ea493c7de90df15a60d5c7a881bd0176019c01b906b1eae043447a8d10979f1db411780db050a05d45e4831b06460a2405d8a9706c6019c01b8bcf0d7a1b04219830917720fd25e7c76d045e036c14480bb152e019c01b83bb050a28142c780b7037a35640ba924f04d60a7c2dc856106ae483c4298f568edb08d40ff820104764bdc3b6856307c22ebc06e88128edb0d8c0ba92c30eda13640ba8bcf06a113667c884d8979f4b0c1b1817506462e6c940476d8d661af45cd84330c9a431c61c47398b6e2eba14ec29d256a451409388eb0eda1ce48844bcb87b20d625e4caa705092f1e2c78550978b22841ab4bbf80c2018c059826b053e0d8c0ba822f060a3ef49278a9715a6482437a86e7001220f436286c115a22efc5e1834f03ca066c380811b24021b7a5e1c06100c609ac14f8245063618e42828445097d2efe54b86ef0dea018403180b304d60a7c1b1924501ae18e442f80f90c21204e7c888f510252ef6059826b053e0d8c2db888b114613125ddc01d02752ede6aa825719052ed663f82571aa10a7646e829d14692ece3628356975f09ac14f83630b1e09f44424ba384d60a7c1b18251102a2e8a5d4c321010a2bd25d1c32103a92e8635986bd08652e761848b9b8cd619cc21947738ee63d5a17dc2fb129d2e6682a84c4972f070c3f68150972b11fc1f54b8d8c7221740454b8b9316) (ReplayFast.packedGroup 6 0x8d453c8219233e095c88e8015020a4264184474d846a1d34102817506a201bc5058019043216cc2d68a9f0b162dd414d9265166f274c5454a8787863d5253cc2190b6a08d411d806f223e08640ba835706a2060c1f08b751686450419a4a0b81ba028c10c85ef02ea001410c49db800a17ba4ebd151166e256a4b8c2a710b921be0008390841b2abc1064849898a0c4a10cc06f1642086406e478fa3da0e3a3b4c1e503351d3603782350c93467c5ba45358dd60d7c379925c843306d40378b2124de2d3c0858235047614d432482d9040a07d45828175043247ac9128e2f03ca0d3a10cc03d04760c1406d823505b201bc0ba89d30e0e169c14782190a72499435c8f4917fa121c3f446498c9205d229ac1f5160a07bc037919f16ea00f41f091eb0b4e4cd42a085391e9214d418447498a8209820dac06f036a05d22e8c175066e0a442e88a791442240c50f46498d661af410c45f58d361e0a2e8c29112f913660ba833724a629e210cc1f5160a0b8418280db086506d645f835680df01bc0da821909b240b403644d980de08640af81b504d60a7c0ba89dd206e482437386ef0012036c2e885cd009617d441e829b10922204903874d0e920fd210cc649036a01bc4ee90372412086426c87688c9306d43ff87691f22499426cc4d907c2095e3248257176e187c1cf8bf88ed306d45e547218b9209ac14f836306ab16ac38985b10d660c8608b843285d71bb418f82ec85370d441548ab484270d8c1428287009e084a131c01504c508965058d98836b06d417585ee836b0d5403789dd01660bac0ba81b5069a028c2898fcf0f1e0fb489c804b053506d60ba834f02ea0c6c12383230ed206d403789dd06aa0bac0bc82250c9e4ca4441422584d60a7c187889b05da3cbc3728117206a13020dac76902ea0d541918321048e0c6c03789dd01660bac135829f06c621bc0ea80d7036a1bd499441b580de2774059826b053e0a24889820b11060c3c39082ed044a1b9408b90350232130494a81b51989220e388874a8ed301bc0ba83550646277405982eb060e2124144876901ba17d44b287111e691da603789dd01420d54059830710920a248ea876890931744441476980de0d540ba8307044a2714046832305d60d8c19b872f16ea0f7c1ea903d0ed21c4434d8bce8ed30c1c799876886ab01bc4ee80b305d605d44248fcf06aa028c3c7815f226a400c1288eb3150e21f42a0854700723fa407383ed0a1e2f3452584be914700fc7a5484982ea0c84122831b00de277405982eb04d60a7c1b18849014607943c781d50dc2057c03588532272318c01b80e707ea2dcc25f92550272259457582bb0bba360a424c35702e91da673f89d712e2240c4ed42eb85d616d40ba806f13ba02cc3b4834d01462bd489a878e8ed305d41a7824506360bac2da806f13ba16dc36086b30d7a163c135829f06c6228c4398675086619dc13e85d3107a0c1c1788a4d0c2204d443788170ed221248f4803707e9228e2da85b702ea1b0435986bd04d60a7c1b180db169a10cc34d81170aa2084c451802b098a1cf2224c4c501cd0bae0ba835106460d5c2c7806f16be16cc45089b9089205d41a883231752091418d82ea93731724135829f06c61c54439843288930c3c036822485d701bc0ba835716be22842e489c513961674135829f06c617cc3728715061e26e444d82ed05d606ec0e58817041641ac54f863309821844224901d0a12401c2708b9d87a6039a4dcc175066e3cd44648923139226e4757923f01962d625afc8a113b9084e34d8212911322246a5461f98ee095c6a6406f80de05d430f8b5f1f1a1c4c1a84b5f8c3e01bc0ba85b506a12b4e2308aa294db2a8c2328ed88c932edc9428be48c3f01bc2f7806f0c921ffc0fe820114da187c7d6804f205a28141ac92831e651bee37d894e94db29b4324806f0ffe07f41008fad038a1724135829f06c608ec184871515a60cd43048a9e95a71bb45af858a94db01bc32487ff04023eb40e285c904d60a7c1b1823b14da162c19a8b9b1e41162e2c586910aa129b62d9806e933b0434551464980de1c9c32442638016098a409c8a30caa154239eccc52656379a324c17506a20c6c324806f0b921cf42d482330396257c2f9473d82ea0d4419182471026192403785c9040207f40ff861f140a019c01c899d14da01bc2e4899d04d60a7c2d98a9f0e7a188c439851e8e7b3ccc39e499d933a2592536c5c904d60a7c1b18747165e1fda534c54704a128ce07183569457131c79749bd898e49f425f495f8dca1c5442d830889db13b453648fb86460d4217dca3305f629d2324c06f0e4e1922478c0a5008119261b1817506a208d40fe806f0b9208ec1918b9d040209ac14f830922ce1c543b986750c922a7a44cc1e11169181e3038498910709ac14f80db0b9a203e44088928d2b1a542a844d791e2105447d446b81f23f6a1ecc50d07d90eee632825719a5099623284631d990596447838e822f195c329855080df05941dd84d700de08cc4b281fd07b101be1dd84d7181e09940378165045e0c1479781751ee2441c7de826b053e0d8c33586730ce22e6c00485cd1f8e20f4128831b0c2211ac8f483f5032a05d49278363022e0fd40c486e088d70d5c57c880308d60dec1fa476d837a43e22cac71104d60a7c33480871101)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240af8801001208640a283e100de057c1469305081e40820a2c00900de49bc0a285ee836b44745d4918f015e07520a2c0090432057c0379135223a075a004c21902ea051400481b505421c6414e42a1828a16d40048219036a05d40a2806f0542036c2f986eb053b00d49318f7105390a8601a926300321c542f986fd006a0d441ab818d0dc2197a148c8730ce9071e3898651086506d60a285ef001208640378b3d04322b545db81d7074201345ef8888801305d40a281b50012036c0e341b5828a002406d8ab9028a17bc0ba835700de079406f80af223a2ed400480db028a05d40da81c78be61c4c91141b58012036c0a28ab9028a17bc0ba8357001206d40f290390dca1b8c0bc84c7098a037c61e80af22ca088c7ef8044836b051400480db0be501162638e6325220f9a004c14502ea1c540da80090bde17cc0e38662801306d40a280450efa16d4607916703e20024418404580de051410c8061036a05d4022835703ca40e41488c0f22ce07c437a80090b8a198c150816710620074301876302750a460a2817500de08641ab81e51702075c110d11d015e037a0dac1450bde05142da81b50cd619c418281450e2a0864030806f02ea0d441ab81e50522028c11042918a4a0d7c0f88323049e0c6c98b8433003a1bdc00484a68443051410c8b8103af2edc30f839b15a906d60a28715043201840378175239208cc0eb81b50d82229a0dac145239201bc10c80610e2a08cc0eb866702ea0d441ab87ed0a4a079405181b503ea2c1419193170bea1a6c37b813901da12fa0dacc0f1f8222f20a2c06f24da0a440a2806f044208640318061036a05d40bc8233181e318c2cd92a707424ab47a485370a72085496c851a852308840a2821900c601840da823300de05d41b790df042a07d4582829102f2146c1ab8351106a0bac18d86a110b90dbe35e86c103ad05160378221043205d403181b5028a303c4e983231e5e2bfc2cd83e9173600247a4414584420c140da836f05e605d457f8179028a19bc33483bb8d82158443385b8828b01bc9778145043205d433184490c9a46d456890df06ae0dfe8248f5085230a7c148888686df088418282f300de4bbc1b78145110d0dbe11083050432018c0da806f25de0bcc0a286730cd619c410c805902ea0cdc57f90c310ce0eec25e844914722b3c5398223227e0dfc4c5873520963e8c1b78a6e8777430c03791fd0776079406f9317176e2b541d08888877701bc97782f3028a05d408c83571656134436286b31f1e4b6426f899d15320eea0ebd00d0cee193c10a41c78d82488a0dac1b500de08843a4821902ea071c0eb444980de4bbc10c805914e6288c51a8a670f4a2bc4293837d157a29520ebc1b5239201bc11087490432035406b806104661744945809b0c7204c4082919f157a38120e3c06124461af436086b3112619dc3a586f909b106d60e3806f04421d2410c80d501ae01840da817516724a5c38393350de245f418d87730e7906d60e3806f04421d24182821902ea0bcc97786710ce6051444381d7036a1dbc06a80d70d2e1a345fb41d7844219c40e387490432035406b8061006a05d425e86df0a6a20bc0eb82a5069d075e0ba87490432018406b80d50dbe071c01a8449069a01f459581d68dbf0d5c8e182a5813221e20e3c1750e92088491186c107c208640e38ad10cc62b1c55e8e05261d071e1f0806f04421d24182821902ea0bcc97780d501ae018401a86710cd619cc0a28887054a1a5c1a8834f0d8a1acc04c8191038e10cc42f84d08d2f01841af87ed03aa1b7c57384d0854b035406b8061006a0a941a8834f0d8a02640c881c710510a9606a80d7006a0d7c04d8448828b086402c806f052228840a28a1484430884152859b14550c8e2cb83228b3701bc60789d307d20fac23f8f2e854b0a943a482210d2d0fd62cd8116854b45fc11083f5044208643a4806100de29e442482190e92035406b8035011a01bc184883502720a94566896094f3035406b8035172e01f40ea881706111d260378b208d2f01bc10c91c9046617449058c688ba307d458280d501ae00d45cb85a700fa1d22224c7ed102a07521fad203110d0ece34b92a286ff28d4533898b14aa0dfc0ec8af0844301bc93680db043201bc0ba806104420fd48e483b30d7a1acc224856315fe16bc219811709b32cc4119444987ea05d41d986bd0d660864030823303ea2c1406d8433043201bc119869b042a0b9c7ba8bb908910fd60ba83b30d661af411080db06120d84219865910ca13140f88bb48767095c86f821900c605d41ab83b30ac6088c7a443b3843241247a880e70446131a169c2d320420ecc6e142a58ba21362110c3e100de086403080db02ea4bbc11092230d7a1acc11991af054a10cc34d880717720852110c3e10432018c06d817514f21af436086b306120d842198bb905c60b7411083f494f3488c0ba465f8b66447c04e865f004d268e01a92631345282e2b08af70b7121962db85af022d152e3c4910e84af152c29f85b8843308642f7806f1416095c14c44a78276129c4324833802a2eea328c88f07221944419474d9eea431a191c3230499095e10c85b50e9a158c0ba835706a20554037823b046a08642d683d32282095c5e0830505b20b8419a911d151600349328f491cc61fa212bc06f0476) (ReplayFast.packedGroup 6 0x8d445e42f9903e27da0a3c14703ca17bc2da82f3000a27c44148934828f17bc2da82f913360bcc426800513e200144fa89352282153c02c89e913ee051c33f810d12e6088c4f5484d909a40e24cdc305117b07dc00289a8909b2aec2f742f985f20c222bfd32113e10be62f790010afe018c03080050ada426404a87490b8a170c8a090c301be02bc98b931f05f245042f785b50a9e009c45e844506a2001404a87151ad619c425f8505044643d44cd84b512e515fe1858715000a17bc2bf85f3109a0f84406c095157d15fe8a0800515fe430c81c86e106161c542f9806b02ca025401c8e42843735745ff821b1a750be617c81f3066912363018100879f0c7c1584341955e08420fbd11b03ee00142bf880c83ef0d0440685c9042e44d47f181f70dea350424683ce813f026404f8026891b00d424648358452301a406c80d0bde03741f08b75042e203441a80dd0bde0f6c4544835900a203610b8aab101a0f3c01a89af23aa01342bc43cf842e07dc1a08aab101a44d42a08179106a47542bb80391002039c02292dd079d20a64fb867f12e52036002834110de085c2f7914103ee44d4406883520a247548168b01007200dc01a825121860cc416c8c891052057c4034835842e0d04187801a901b085c1a0880d155607dc41a803502f220e482880b30e1920a678e8e0711a6335a1a0c5ef0b6a0d02386c357139e0d421a0c3410e2a17cc002857f812a17bc41480dc86831c542f98005012a07dc2f7901b2282085c89a8fe31a82447445e90250536442a0fbc1f7000a085c49a89e513ea27c41a0857f0e1926361f0856313f20dea0fbc715042e26342f985c7000a025480089e113ca27a40fb8b9f1be90a9609b82a4933700142f785f3012a263e1ee8abe931b1c5480d87b2909b40e4400884d20a5258637786cc8abf157c1ab486fa42e27d234dcb050d3520ee526904314951746447886e8683493449a424b962e0d420dac9f113ea24d496589f6800b17bc2da883b0bde0f842e8883b036a05242f78009006a450412583e1000a028c04d83411c860ccc02689cc849720ec06b81b50bde447c12590009077037488d80050bde06d434b858f12c21cd23b7c331048a20ea002c1b500123884714876f001206d47148e21000a0e845c38e1a92c3228498b80e2833f05240cf81a1006e21da4afcc8104b6354a0acc33302b22b0c197469586c2205c01381d501f60bc2186cda518fe096c6a841b5836a17bc2da895e836b17bc2d985ad0b6a0c3438a8005036a1a547f1913516aa0d5c1a880a303ca05541af86e11f82214c4fe46958e2a406c2f785ad0b6a4c5c51941b58bde16d4911830d0e2a406c2f785b5000a45042f981791a820d5c1a8854f060e06d481288bc80271c5455580130ac219da186c695061a0372137c26f2291257e91180dc92a70f0c54942ff85fa0bfc4a945258caa15e2186c6950bde16d4186904906ad0c36186800502f22aac41c9135218645042f7895f0a4a45941eb859b258a137a4afc5ef0b6a00145e29050861b00140bc85ef0b6a0c340da835691130d7c0ea41b58bde079445081b489cf139c4cf48879ef221e643c83a7074639a243ccc1f0742309242fc67722ea19ea41ad1d5106921265ca8f48906b44d4246c81710710d2e01f8f49091a0faa1a0c34b13020d044c7482b8bf63762303c82b1499149e2628e2486970d2c19f8a48800b17bc00286070a4d20a61f08c1c8a4f0374002c0090a4e00142f7856d21321d261f08abe800b149c0028009059e1a5c2c78749045e400498b90990e4e037c5bd81e50f4a16d439a47a59c521dbe1cd8e1c8e930014167852700c205241199099250605e444981050a36158430280128a4f002429385ef07c235bc393874587423582125cb4904951cf67108e290742386a293c06300c200140a48009059e2bfc86186970b1e1c648a08527045e400483e9317066220d4154807f1abe1cd61a28347131d149e00282cf0d2e1c640bc81490a4e08cc0fe820520fa0aa454f47278012359a38cc3090dbd1a5e00486970e32096c6a24719801231b2378ce53074238d236fcf330cbd1a5e0048d5e8a6b16ac2d8881b06410b3e004891f1abd001634a80dd000a17bc29a8063228242642e28589263e16d41a883570a9e0be407140058bde14d40bc9099059e079400245358a6a1a5605189da8d2300246b0465f80123572328c3d3157d14d632891410a6a16d41ab82230e8a0d42328c4c70b3501fe38985b100fd187e0048b0c8b3700246b545358a6a3cc212fc0091bf6385c12f8c8a8a6b17bc29a911f2002166c303c3e10ba3002460e459ba23e0804059807d0b1e002403180d707c22e8c8cd8e428a6b03742f785350b1e08bc80092d902f20c244af8aa905e114d606e853501661c9c06f81e506ad14d603085ef0466163c4e98a9325b205e429385250429149e55582ec8a4b49940048575008a13667298e3f07363912175c0d705d513462c68f5480cb00d403287971345129e18d82b10a8e2c0a224c247063610a608b82f087eb1e24303436f8cb20c2217cc55120b22172175c0d50a4218e2150c3350d221a5214ec98d05f225fa146c42909ee13a44cd421995da3dd20ebcaf90a650516348833480df1bb41fa400984320024036800900de05142f7926e828b0024037926f0432)) (q (ReplayFast.packedGroup 6 0x103e506840f13f5006e00d89af009a27525c7c06d003600145ca89ae88e705240c884729717193c34a4b73800a48ec04a8a9696c7176c72d4b4d8bb6339a5a4c18d03060752558d20517423f72037c6f500dd2a4629b90129217242c558841715212cf65c78cb2909b03dc4264aff971627ca551c937131b17142bc41f783ee2a8c231898c95d727fc0764acf85fa2d8a561c56110ce1aac2dc4a7985e205748f14a3d99b2114c66f4a399c6a33842308e5093570c1c28c4943a07a1fe2444c8410c0a1bc607d80f711120ac22c8ca391bf50ef617e893485eb3cc418d82ce80d70bf417a89428037006c5b9806a852b1c4433b406b967a006e6b3801b077a00e45c3806b14f2475451e829480370ef45c3806b00da164400d8abd05fe19b637a86e710bd006e2c8806d02f20ef4035803914f2475400d4591877a2e1c0358ace8a33234c6ae43bd94f20ef40af8b4d224a48ea1e5c6050c6d0ef60368aff02f2430c5758b6903ca1bc403583cb15860bfc7f189ab1c8638ec1df8591097e0e0c469866d0f120f0428c83bd07dd1646026900305fe12f41c890c70a8616942c882b30576356a575c06d02f201ac53c8ac31c86499400dc01b05fd2b0e03588128a3303b444085148037006c28c8aea8de32d24378459199b20e8467245318b2214c214ace05224a113c14a49938d2e26a217cc2ab05e101ae53c806b15862cf2058c095206e48ea035c30f060e193c1b0806d1fc644d480190c302f2264c5cb8b8700d619c426c406b80da05e4861803900d602c48018fe310ba2e1c1e58a7917462af489285cb07a60f4457c92790e1a3cc417c4ba38daa1f140838cb2973f041c0a1499386c2264a5cec8650f09234e4698cb2972f35841d08d6e971f0b2c6b943cb94f20f2c5c78ac380722b0a5cac09504c648ea5c7c3cb167b057c16949aba0062e3c036496b858235f2416c14303c2405a3c2c09510950f2e59e8a790f0a0bcc17f806d2006030c5cb8b87007245d48ea889323160f2c4b1929c8f0b01b48018aff218605e45c7896b00da05e48618aff20062cf453c8b97170e00e4424882d00d6475429d80b11aba0c3c18389ab097e292c226878506ae0b3c17cc2f90f4926ae23f84bd172a38f45898ff513552e5e1f4896b967a2e3403680391fc62e1c416856306f6088c24391d507ba29e44b58b959c821f146b7839b191e05ac66d496b992233747fa8e4702d625aa5c7cfd9016216125c6cd611ade0e846b34993a40e264c1784b81a39e466c2e7828e9393021c92d828085ff0bfc491830113912dee441830696e700e453c8ac296bf14cc5d08148932700dc4c9800295d7495c5754b598c4e14ca59ec06d167a057c4168dd1169b29e47024b4982be039a59ecb21170e1362590c6f11c8927fe2cb85930ee523564ff88d4962f1afc5054b0b86c2193c43347f58fea32ca580c983211625f2579c71116a92bc638886ca86430d841904aed9d3232ac0b48d18836306c48924ae7995a05a469342b7864a46f415b46d19f223f3c3684ad39c1238341d08e14959f383470a839b1c1507ae01881ea958702545614acd9d9e34a42328f0c958748ec131806a84a7055412947a58f4a388255dc6ed0dc619d24ffc9ff0842280255cc4370aa12aa637a86ef0c2221aa54fc9d31e6126862b1837a9327079437447c5a28e1f144d0445b9c12335422d8e0e8c3f187c5d08696918714ec2dc48959326230c20b89a083834a4c5799293112a070254cc83d05112a4e0188c6c94f300140364a6f837606622e0c0091ac5073e2db81ce875317041d44a6d83c248f2113c687044d222e2d8888a94cf00246b747358e6a0be2455c475115521fe8b4887e916700244594a39806247e212ec00904b928d60048f0e9467002458547e78b621f9a1e7c60d079d0c562e58314926f24dc54f4a2b883240aa3e4c1330f9124de00280188b6324dc00c45ab8b6216ac00280190aa11a6e0fa869a844f1bb411341ab869a06aa4fcc41b174d0cf619e8b8e82eb05d46b74095801202524edc2ad0661273e06081d493470024659486f90de26a24cfcecd1da6118c68347539caa38d46ff87531925267694e8d8c891b1814246499b85da4cdc40b4811804e2174408498d88ae2b4c7654953841616a245ec8310e9515262628549098d21d61808a60909b03ec0ea48298fea335240fc14910b9204e70a83a11c1120361578445056120065d58da48e07205425b4435886a13722bfc7130e0617b42e188810cc5094e042825283ef3b645368fff1545051e38985f30bde171444988750d820522002c1f7000a051c800857f03fa26a22bfc005028e203480081f50b9217bc49a881f00b227c44fa89e5228a440c5ac4147828e22f411d85ef102607bc2bf88bd040a2a7c2d6931f04062aac406814700c608fc00e895301360e3c0bc90c310b61fbc78d84bb20fa13145ce8b8c8aff204c0a388290476204c406919f000a051c9238aab0bde15fc738898d100d15fe40080050afd20a62f7916b041e207e5c280dc9027051c11988bc901b1c540a38005155617cc04a85c7157e1c5442f8c348a9f204c21941478bde16d445e8147250602cc3df8308828f051c45e85ef045e03741f091410216001488f854f1e420cd47f3914f1ec5153e0a385ef045e03741f08005213215b44064147828e) (q (ReplayFast.packedGroup 6 0x2824278897889af23f453f84d6878f40f434583c715e9257e32284f8917743dc57e489592be369a3d8ca630f6113e628e92cc8833106427c88f88833225420c8421112a22ec20c4c2b85122f240e28fdc94ff108453f4c299cf23002613c2fb138210844a249a78676269a4c0c34506722602524c08b15d90d1e19c834714912bb60898111004d15362a68aec81df03bc25d4c25812a2f249364c238b1e33fc83e4c1f812610ca07dc2b3056203ec7e9427f84fe4c5a60ac58f262d0b061608d5a982731ec6a7825b1b41194e2a1865323892c7e14b88de85970b2c6098b1f1971304e16382c519990b2e6c38d99059632da4e5c6e5139529d66c68dd9058e36823a7ca750e9d303e42682ae981b2cc411a4c0b83a21bf47aa41539016056c7b6408b82a6022a603c36105ba219a5d1cf55080e173c1c84a638c1e03fc5fc44e789ce26145d18a629807012c0344bfd99c2395c2318e50977710248218bba97f3265c4358f5497af3c84181454d97ae15325f9ce4d19c6117472e4bf191ea39125f7d26508122ef2095c12b1d092fa62388e3097cf06240bf86e097c7003c957468f8d1e36f42ab8db88b170d7c2c58b9a863f0b7418f843297c3106c1464a87804e265c5434bab8ade466a321c64316bd2b864cb8077080d289e11a830e8f6b1ed48cf43a395c22eac1d083a318b123be51388ee8f6b3e443da438d9ffa02ec05f838c92534b1c18747e79a06346c1d28bee8f6b1f9c93285370f69031e0c38928818b03140634bdb9c3e389c2658e2297af05b40b78c6097ab045c15492f91fb92f4e3528282979f08a46044bcda1a2115c7194bcb83e2080413e8916978b08d4182919e97870b648d54bbf857e356a5ded0c71ed6467a520ca4106762612170c2e106112eee2038405017a39aa4e7caaf05be273a5dbc4a5200d1f9e7c892650fce43cc14144c1907e130217cc1fd05f110a657b8429061118be0e281bd03310be631782f88f0707d458244ed846a0c143c144e789ce13b25dacc051acd0ca6567811b102e03cc17842f98fce0a0c0e582f90d49077616d82dd065207740ea4bab987e0e9c76e4ba389ee39ba467c41d0836233a2eac5d50865265e05c8996973321ac4b54ae1989a3bea28ec6e70a39133637284cc9177105445d496b870614920c5c96b1b4106060c5818103a92b3e00691848bab1a6c2ea4a8d9de23bdc22f8eb88c1b1834896432983aa0ca45cb4a89902e0bc253bcf071d8e115476e44599e223b5422c8f0094eb314461b8455187d2406372890094673bbc77c84591d7513b62768a769323115475b49018dda1bd42a747fd94b2472c3fc415982b20ac43fe889e82b30ccc0ac81c50ffa24024b5c96b1bb123066d28de7058235fa20cc895118210644c849cb8dda1bd437c854e8de31bc415949b1911e154249fcda11bb20b2c66047e5a4b22892115c22b1bd1024e2cb832701261f9249dc1951fe124e6289819a8197278483389e88193206c36440c5818a03240658be8818f323471080c71825231e36c88c692630204544492f801e48da490c3ef12420fa2487c07b21a519ee07987e08cef00249234177897e059425d40fd82ee03f438a80950be505de07e890f02ee1c5432786770c0a4154002801900261c5432786770c0a19ec00280190a2e18ac25f490f847201ac7d849038d5e1a021fac383097d0a767aa85bd017a0e42118c4bd07ea43ba07ec23101f9086e49d893f121e240c49c40fd81fa0c5426290551e6903f611c821b053a001418a8b9901f90a760048fb081fb03f44d8841d118d023e047829c925b270420e82fa81fb017407e492b929e0c0453a4929822205f40008026924b18943168550924705dc03544a383962b62035c06b094524861df8514920f1a6c1a0438ba4ca0e2a480c84d056522c678e8d5e8fbb028457046d997ce311c706438ba0aa0e2c483857305dd0d2e1a583e88d47444c01345ab8b5e1542225c5010895167e1e083e489472b3c49144a189e2240218ac315094221bc6c844a1862a0bfc5d14315862a308a1b8c64d23210c5613786d900322ce45d58ae91f8a0ef42cf892d11620c54497871523221e243a5864b0c9a24844948371126216ac2f543719162078c20e87090a5e1eec3d3905f06fa1fa218ac1e3083a3f14574861320ca1eec3dc87bd0f4e1f643ee86a312622c8c3138629110618ec3268873124e24844949061094204bc2518371124a10941be831512551a8e1a386a31465167e7e28ae90c2641044e28a8d159e167c38a874a8b3f272c1a3859e8db32eac1de89231f8a2ba430989c5151a1b641a389ca951b220c56746d9800a07842cfc009151a271c4e592fb0b3e1ee481187d90d471b643514bab9b2219e417f4ba9857a356a5d3c0b3262d2e8e0048e10972f213415a43bd877a26a25cacf1d1c0d273607984968b7b21ac202432f865e0cc412289cc89cf16f427984e6971f341c68f84531a4d230e2a388c2967714341f74a8d889e2712537c6d5020e1f124eac5c9000a00642d68937022e082c2bc469594de1a52485c9d5129d23e648588f91212106454648f9882a108447c4a7995f22cea415c82b1af911de20a847694df007453c81d4935b36f41608d7886070c0c4d649fb8d6a1aac19049d5916a105c4a449af838629ba0c7c18f030a075200dcb8f0035) (ReplayFast.packedGroup 6 0x327e01f8487216532763608a0a9937158485d92cd0ee6282a64ac22f0035324602684bd1702019a5b9cb730531323e38989dc901b1fe4525880c967b2cf46af4c8d8a92156a5a3c9dd012a006c06e83db07c202c488f80b3168e2a5a642c4330d0242c40d147d780ea3d6c3eb908690eb21d44a547eb907a1faa640c6c90b4131fe7fb927280431b940104c7d8d1a487258ad26d0fe914e62a0853921622c522eac1f5160a1abc85885d498f7006c7d845919c2e322c2c88e0898f308cc00d4b7996f21b1a152c149054a3c9a63bc38b149531d6883827f086531ce10b801b04dd31be338875c8eb7461c3eb875a98d749b48d1430d861a31923c1c78304691fc61ab87f08de31bac37986ca83bb07743784c6984760c52632c1a10e3625ca62ecf8f22ba44025d2c6cf220e47da40bc09d102d2df60a68fca96b302548b3926c962f07d458281ef16b12b3632790ca94f71c240f0852f14f61eea536c12705ee29b253dc73702524422416c01b06290e4e08c8ce08483002402c82f3000a24d436e8a7b0efa20b20a5c3e302f20f74117806100c60c245be824102322b3c57e848f11424124289911d02960e4c1a383968483001458b83dd000a131c62c8e49174a2b34004824098b32a745904b7d87ba143c2868bb30e6a2df262bc24f0abd315600d80dc98a3006c0704c3b88e245da51fca3f0865008e0088023023530a696c87f49247248c17f4c1f90960f9a606c2cb1e2e000c859850f22bd141628284be97ef02544424be5800a38125f0cbe120fd2f3e54e8a8302122f3a4b0c6e712c12b9e0368314959710cc16e889e92bf144c0d04525894a149242ac1c51875182e3058af486db30a45f24257955e1902064d127019221541828ae704ae2b2c002811906da16dc28684f901ba0f6c147895f04690db6015800506d92b2e45080dd046a00ac1ed83e10402102493f4257a24e032442a8ae7060a095c2d785b715961af4359802b18192b2e45080dd021608d41a78a6b1796489212bc00511860d5c1a88f3701462b2c0ca817f1142415c12b83e7015e45944e983b2970b144c3674ae795ce037259ac0ef097d2b9e42a80c90076028c08a81190f9230f485c8735046a431c1ce450581662a5c2828a98955b1b9459a433f95fe291423b833e94df106c522495f87c600144af8b8490ab03740648309046a21545a7803b0146045407a8119090e2ef43f44a3f8b2e093a4bdc2d90abd1df65e7810715051c6e38d897b15cd1c6e67e8ca102d63a8236ec00913e119ce36e924a8c9305245688abb15360962064c0c901b913760028a6e894f0da438d40c9814613743be8305094e08d440c86730c921c440028201206e1ce4064477d894e28fa339c3e107be1b3a253c4dd0ce60d3c3468711060a08d434d8aad094e2fdc3be8663056640dc8d44bf78ce60c1455684a7046a13741a7868d0e222e6c04a8bd70f6a305a5ebc3e117ed2ab633984dd069e1a34388823503de042c912807d1e462e6c2198a9b0d8e1f6e1ef92808eaf01f485b467389ba19cc0858235069e0c24790922503fa447a339c235000a0c2416c87f518a22a0a26ec357183e137439a82350e662ab47908ad90cc64a041ea828f200e1d5a26ec7db0cd619cc182873506ae307c11a8f6302163e3c39a83e107aa0f7c26e8bd716860e725ebc73517ae09f451a8b6391fa369a3edc7db183d178e2f18b62983f0d5c1814bd7983e40da12bd0df0ac6095c90282a094d30b643784a0f85b629a40ea4a09894e1ed2278ca0909e2283a51fcbd704690cfe4f48983067e28fa42bc5e310ad314e19d89e6979f00244b9498193022f3a628c00912e600240838c4f9a3a27ca198c3310dda2aec8ec4a83801224d253cc6c71fe229e23f8c7350fe1191e54186470d8d207e0ca881f03011b2637386ef0d91211e42390ae84ab159433789ff04a9159e4478390872729348ab8392819305242b380c8989b02543fa40b1800a02c23aac7551ee9269e1ed88191ea9259e0f78057004d0ce619c89a712cd0cb62af832c845708ac6c94c4b8a6e4452623c14910362bc2534c085064a29a45cb4c45939612ea621c629217130fe61192048f831f046d44bcf93ce0cec4b94ac38dda1b8c5614835979e37a22adcd6b106a378a2aac5551bde156c6f845558aae15546f94693a2ba3f3c128869309b530f61ab834f0a1a1a348fb42b783aa213415b48fd92ee23f234ac3610d2930de61b81df11d130ee0e58101132d30de44c894e986b230c4fe4439803a10e43814c33801227d2618cc230d2d25a638a8968985f02745764a3b812a28ec9364c2d83fa3ef24d6c9ad1b35302604a926d06c610ca44cc1e311312c6600c80271632029a54ec00913d526c643389b08b571df4568864b0b6e16aa4b4ca9d0be5021e32b80868b5700642d54339868a0ce44b44bc7840a0c225b5c88110e6021a53bc69b042929267928a4881df046c8bb80ee88b329dc22c422b8456302220cc41909ad2c6643b81008a6b0d8429a4a2d945a295a271c30109c50ade04282b6953316c454c4347868e453a4b5c09d2245164e2e7896a84ff164c13f4afd83e62c6253fc1f1178d033e38780ce8edf1dbc19945358e2614d2009c0130bdd11260f8844884c307bc130400788aa001a531c0d516d501fe03f85ee92f33d5445d48fd941e)))) (q (q (ReplayFast.packedGroup 6 0x447c542807d0142206455882a70d45091607292050ac64a020b0c01b045e13c454b80951c8904ce33c8d9124ce03ae0048b2081cb03ac0b080e506c601143048b4681d7058404a80e5065e03ac02292050ac604cc222912482670d8c059813300362dc4122413383e22a1403e8132848b0e5c0f883c707ce09148b2863922ba110c21e84be888b0cbc072801b01660a2464a806301d601140f88b7121ce1fb41ab8c0c865f058407280b3008a163c0f8809505123254197856307a60f845798221081205e45b88eaa865f058407280450b1e07c4222801b016602541448c9503fa0804030806300120d8c0f8884b17420a542639247100e2dc48ce840921ce1264044868d15fa0cba222c5b704410cfe254838c82c305842db80e502c2011419f81f106c602cc542807d07c204cc399810b07c60f6c0508409088a2afc54b444583e2163c1108a850d1a03941b1804504fa49945d08ab115e21dbc2628f8f188911061b180450c1104ce00d80d70fda18e417583e303aa04cc07c8440867f0394075859d0cc2111412290e717ca0cfc1a78e20888b03940b080450b6e31540f880dd0c722bd4030806302f2430c05983630b1e08842a78b7116a62f2c4b482ad088a14122a7c68d06c6174c6628ba113b6222a0b0c0e5240a158c0b080b30a9e0f8c1eb80dd08122dc4721454f9c8e39641d08e3689e32f9464a8fbc82c348142b184e502c20f1e5428fb682c348142b180e501d613940598161208a40f41ed80dd17ca2dc4770416197c2359a072d11f01ca48144e9856302c20f9a120c00912e613c4120439797661cd41cb416181ca163c127800d240a158c4e9907d223e03ac06e8c55078e052c1828bb30e6a058428a8c91072d0f1e075804510062ecc16540e58b1e463c127907d002a1a341e380e5098a153c3f986bd25b23dd431747f38a9e0f1c2db858f049e44d483e801d002a07c46118c790f273c6c2a882050565153e07283c70b6e13142c7824f226a0114075822f0a9e161232ac54d0e4e25ca2c2c58f049e44d4117801d001a274c83e81f10b0a0c245ea8bf917ca24fa2a7d2d9107d03962db858f049e41f407280450d1a2bc400e80eb078e161496c918f03e22bcc6268b9a878f0114072858f049e03ac26a83c70a9e463c304454fa47614621e3c04520fa1a348c7858f019248ec1878c2915e108864e58873098903963c9850d231e163c12786c501d6011407282211096025459e42218d76163c0f886f50caa153a075c8a1223e079411040458ac2481407585610b1e07c435a80450aa218141e381f50fe609f461f43c7972215840f8858f008a24941bd85510c0a220400d806101d6463c61186a701660cac04a84c71cc101162b085430d6a1aac34d8969223e2e44075858f03e2463c1e3888f187e093c4e9801d18f2210443289fb05b601144358be51ba12e462b0920501d607c45c880dd223e2a14085932710792e462b09205231e1a9c0e781f10b1e27ec0758a97187e2cc6127801d056525a60598a98878f1afc31481f10ac21c442c786ab16d6220488f8873231e30fc12789d3111e0f1c52c801d1082292c5c8830518a9214e2b183d310d60a3a317cb3118f1096e6418d5504b636a22a7c5b71036153a207d2d1081d150634883a114cd127e9328c78870f499411941c797ea0e845f641b5833206d47228e53074e306a0ccc5cf080a0e1c1478bdf038e127c29b85410b9e302c14784050ae63d5405c81992222307c2dc41c7838e173c2028383070e25a20ccc5cf080a0e1c147849f038e3d541c18573181625a40de81c50a8214dc5028199174216e224fc5cf080a0e1c1478a05093d071e0da85cf080a0e0c2628d6a833343fc0cc41b58b9e0a3c204926d0812173c14784051eaa02e40de81c507060e1c605854512d217bc8a081c7036909e60ce83e30c5d06d600489f118660a642bb823504662adc4fb81b505e60024502819904f225ca0dac577053208d4119800905e6151419b8357140a214c0da4cc59f7a15dc89247478b8e1d1a65dcbe304693146331909897af473c11a4b878be6171c55f4b7f8c5208c2012cbe300492dde0d0841316df15344b94b678012104a59cc1c5037a066a518c1a112e51e7e244922689ef00ec27b879e92ef205462246e99176062a27bc4870906067c0c3817d0032027401d80c7032242543748b74851b0a3473644a189ee1282278c97709e1243e00c819f037a072c03c80bd15da243a47cc19f013a1ba2379c1930d9d168e4c58a311171067e04686ff033e168c0e881bf18a1168e5b08363033e0a4c2d183d516fe0dcc37986fd03a21bac5eb83df16ce2dbc7aa8b770d3a23e20cfc19f16721e0e24384c6833f168c37586f90cea00ec2438119235a06443c1819f00cd2d8637e86eb0be5168e2d1916f06c201ac58281f506c62dcc5b045a3960a07d459c9183046514fe2438118833f121c05181e506f614fc29b85a3170e01347a8925f10da067c5b483d11815168e2438037161e2cd21bfc5a3090e0dec29b8b0f06fe12fa656c00513e50dfe01b837f01dd168e5f18962806300c42d14cab940a012c63c4c75810231d2653c38d22493296202827f080d08de11b83148c13032411d41dd8c1207721adc35b13c925b6083896c9203001436a4833906624c2259c901096532862b284850aa5) (ReplayFast.packedGroup 6 0x2b1411a4243999e33d46798c5f048633ba4b7c97303b62342231c931220d115e5f9845708c6393a21ec107197106fe0df843c85d706fc175420d837e08321e7c1bf079d25260df92e68e8f06fc3a3493f837e2dfa419c1bf106524ce0df8be6926306fc4984917837e3212259c1bf096501960df8064854b06fc152490f837e2fda064c1bf0191242e0df8aca8acf06fc2b34907837e283a0eec1bf03b9207e0df881e83af06fc0eb4255837e0952481c1bf15d524060df8c0e863f06fc18f48ff837e26c21a0c1bf06810ade0df82b686ab06fc1aa40c7837e031a0acc1bf02b106060df818089db06fc276467b837e19ea46fc1bf120505de0df8176812706fc04948cf837e241a466c1bf172d21360df884c831f06fc0c748cb837e2b0a450c1bf13fd11ae0df846a8f0b06fc3c2489f837e2d22298c1bf0a6122660df8b5e877706fc1dd488f837e2e822e8c1bf0ba1152e0df854a82cb06fc0b245f5837e17d23b9c1bf0ee5222e0df8b9a8d4f06fc3534885837e245a434c1bf1109219e0df8aae90b706fc5274523837e148a000c1bf0001214e0df888e909706fc47f4681837e1a02420c1bf113d20fe0df8868905f06fc43347e1837e212a3c4c1bf105d05460df815089a706fc269474f837e1f8203dc1bf00f51c060df87888dc306fc5b44533837e1c0207cc1bf01f114860df86e088b306fc2994433837e14821d1c1bf086507560df81d483ef11640fb90ff07461d3c1d383a5132228ca40ccb83083a232a11fc23f0aa1201643b896e8d47118435147f3890a41ea3f5c33b19711f9e0e58a3683bf077c83a47cf919e233420f89d88f9b03ec6db47b1a46a2a620e7c1bf039d1de641e9036818306fc8d680c1105d067e0cf801a8edf076486646739d4a15ec20d86728e5326d41194723897a1d52386c57b18fd12d616784b514611bfe7f78cc513a509c60df84a504e113862b081ef0c0a32242a886ab0d6a1a6a223c10109c2111a37ec2170036201237cc83122cd1bc689289d319491bae86387c912cd1a8e22f8ccc8d3f176c4d94643a56e23622f0c03f0005052e0df814a85730ae41628cb48b030e9c6b3455980da307229fc1bf19350cc619883bf1e8d0d8e00480d506c32fec6b3835f874e35ba13fc23b046a2d0c2af426d837e09fc51f421d821e24320e8ca2d129106fe10e81d1037e09b406f86fd165a2d6c5f2426d86c62c345b0926c84730dfc29f421d961a46e411c836306be09b48d283610bc20114184865b16962d14582821d001215ac58d85590bba16043e687d30c8517861368b0503ea0d7c37e8aa706c61bf437585ed24d909b658281f506c609b411a8b7284db2c6c37f8b0904da1f3c3948ac9165909b65828b0904da016411c869f168a0874004856b163615641b083630612196c2c083a10bc224cc4ef92610db91a7e1798239960a07d463c8b0503ea0d8c11c80fd1f4e0a4a332c33b11bd190e7be8b2682d305a44b942318a1a1c4436583050d0e1a34158868b099a147437886cf240205242db8665045e190c5eb823110a6368434f89ac8463013456290ff17c608c2332c3050e221b2c55d86870d1a0ac41818487167e26b22c3c997080d12064e5870282df11e4332416982d23404633816f1a61090e2c382430e4646820b6c48118dd05a6351816d02d232ba351cca302d63a9a132c99f04ca118478541c78fce3ddc3f383a7038d083616f820c8cef11bc263464997720bc21e7c305079e2e6a317cbbb11e914468f485372339142e288850b14b10bae0e181bb0396213416d8fd3055d067e0cf82ea8c3f074463a4609816a243a0f8c1f10fd513be2778b7c84af1be412b4439801e10e2049c6e301251616182801a8a03226461b4045800a0112053c03b014e061c0cf8aa482ef2c3c0bb41538a02054a214ca81085113b6276823a846308c424d40cf83c6033a2a7c361139d0a76435829c8a2f07cc3d84329806a2b82063c03b018d008e01183288a0b2f1411d44f18b662752254c61f1e61024e3778092888b2404485444386c22e72220c56113f50e5e0de906b132d0cc61df828e865f1a34288834d0ef1091631491f6829724c41274133a142001400c87130d8e189428b40e5807e11ec80a408587a6390a022c2450266481404280e5008a052c1978679066202546b5433181121af4359858f03e20c841478be51c8a19dc738432f803619e488e90770fed0216122801b02960114122858f174e018c19783d70662074c0428c0c865f04cc022824502964814031806109f21334197833197ca29d2197c58f174e07c44d3828f150e430c4e9854f1f9d05860048c64829704cc902824501ca01140b08649003608bc0a584f9152e2a9c7ea858482c3006c2c781f10d7a0a440b0911f25b205e4184811710b504ce2c78ba70266038c2db8356826703942b1853b048a0114099801b045e0cc40a5832f078e447c03e8a63152d0cc62c783050cc62aec54b8aa71662280a197d0c3003605e4117856303e2052c18483c707ce0cc404482a70c7104ce2b18132848b0cbc122858f174e03840dd870d0b6e07941a78441072e09f42244245865e163c5d382450883463c0728045087a110418a443d81920c1a197d11f01b9091612280e103720cbc06e439781ca0a2410581fd175e0c3c18a432f83e221942db918f008a)) (q (ReplayFast.packedGroup 6 0x37c039802d069a06240bf86bd0d66075409d852100a608d209dc01921fe04ea045c5b70b5e037c039802d0032022c1a6818902fe1af4359853309a607548d6813b846a0b7c34d90f5061204ec2a8887317a20a42045c073011604d601d81870f11022e289800107ce16d406f8073235a43fc04589c11839022e289851d078e274c346903b05122bc47904001a3fe01cc1e985b507ba037c24380010a3a3d5447a8dd0800311ec039848707ba16d41f083d3000216bc2b1802d01be00641a6818902fe1af43598af520fa075400a90e702ca12cc41981fd05b621943088a98800300fc06f80191382022c6b38135031205fc299802711ea00042c341358a3a1a5c4bc407380e6037c2da803f038a00648fe811110f60e5c936808191ea359a039c0df037a00b400c85130b6a16bc2db8073001249b404a887b017e103c7ab81ab151a309411084c70402223c62340738b6a037c039872711ea02f487f8c1c80e716d428980df00e60f9c6b388bb017a0ffc87f8c1680e716d428980df003200ec6b388bb0c1202f44cb88d501ea07da02ec8bb1acd00b603980df13f600b450d404380ba3042016c073005a04d4021820b069a06440c4817f0d7a1acc447867b0102006c0ea8315095a084c57a8aa705d220ca109c359050e233c491408184160d34021802d00e61af433d8191026a072c040882106b102060408af4841704d40a7c0091161010e10580730dea04d401680df069a0644109814f00860d620a7c01b0b121bd4004877120d249047de821f029d084e004806b1ab904d6004802d026a1bd437386ef042606240bf82d103960a040e586f500360c1c18782f101e61bd40048ad112c63072140c281119d0b46016817f03121bbc37386f5003610cc0ea8307061e04e456889630ba2305a109c1350417144c28e413580e600b406f8019060e0c3c32787111106223c3f0868d0cf604d429a89591e4a254c6184135861e1c44016830711061a3433d80730c9e223c09a81bb030e0bc434b8c3104161ce209ac0730b6e0c3c388802d060e220c346867b00e6193c3f0888f01be0064623821318560bc461881cb026a00ec04e8b8a8427193c5b2820b15a230c427b803b1669065606f801910c901ce01686f300e62e140c4819515f2084c7988307061e220c388846305be0c8a109c02d170a065457c80730036037c183830f0e2228b402e89dd17f501ce5c280df00e6084c3888c8f10de3572109c073077a037c01686f3069a06547f886c7042606240b18af900360c5416884a7090e26f2253cc7b05320fb47c880b70c8d0b4600d831508660a1c4b182990b223864709845f1c11084e0ca81891f9e187c8838433002a3c1418a896307d901ce01681951fe21bcc4b28043852a0bfa016c213001214640168711061d00b62ba82130012283c1a680df0dda00b4021907d0e4201cc2e9814f8382359a039caf5003a0054359888f11062a9c3a7864105fe20a2021c513005a15d41098009141e2be4363860b064500b6376814f0aea084c0048d6f0036283c10989a305a200241a6802d0fea182c69c87f918da35145fd81e90ad635a40398043094e4432376c5750426002430586fc829f084c004857501be283c1a68197029e182e3fa82d90a31053e19b86fd0c162be436385ed0d161c1c14288c91376271c4e1814f136d182e37e80090fea1fe422b83e1093226fa2bac213001226aa1aac2af0fe90c8e37683230c3e0a22109ca0f069a037c00c8a1b13ba0a6404a8c8f11661acc1aa888f1792084c2ba860a945b42843a54a1b81be017400d8bfa941f2e1459e89ff81be27ee2da89dc93bf002459e49398b6a23d2427cbcd147a43423b4c009109d037e0f280a3218624e428981e50146037c0578c5501ba018c861852115fa40ec3b480b3016a05e4351815113be45dc79e86da93bf2bb456a884e8ed3079405180df015e02cc05a8c5501ba018c861852102f21a8c2898f250ed20d3444881511e7a2b544ef884f15d9277e8ff8f49229a0faa379c1910de5276e06a8234933f037c05a8be48d4741245f24265933e09943518d26841f1724329820f01f927662628ae6932b0f4c2f546e38dc61c4c7f34985841a219c41f495987c21d3638a9099012a2e1a33bc6710ced11ce3a687b4813f03d401d901508e605f40c3809f10ba04dc0ea48858ac21ad42d788530aa1216687f823a8f5b11f4301885889fb1eb427e482180d6146c17f480f8a1e14243aa84be8fa319044e44751812a0e8a332c665117115f64ac810713290bf62898af8845b203c44241d9898e384206cc789006e00ec06c405f853e286c02f89eb14c221d40028a5f1296002452e81e10ce5017e0028a5f129627ac02f898502322cac1a28cb906ae0d3c3468a5d0e1e1c440ec841b25f60c643dd8a2f0e6e193c3a5808713b217344df88811041017e52e89eb000a297c38780091296106c93887bb0ea21f444df857d00be0bf411647d1800a297c20d894b0e1e002405989db21f61f449308a5b20da28ba4edc94b05e60bdc517906d185a0e2c52d84bf15b629424ecc05f05fa2e7a4eac6d319c1115e5f9845719be115466649c1812a0a1c936408fa48e023c4e047b184021ec24e7c019046a2b1453c49b59b16363c2658d929367321c0b58dec936308ec4d3d2b304650bbe51382ee9323) (q (ReplayFast.packedGroup 6 0x64301886b0aca0fba09bc50b24d61fe207cc0df0032000403d887101f205fc790823b026e3dc4791417f80f603e407b85cb0ba608d409b92d912bd04de000860501be425c5f182b481f3000407b80df003201ec2e785cb124a21c42e9816320760eb409b80f8828f26bc36188f681f30254798926701f2065209bc9b101f302540bf40f780f600040eb853b0aca03dc0a380f90322069a07cc0f7028e06340cb80df003200042e785cb124a21c4200889f1cfa03e42358171027204dc03b92f481ef174c99a9097056a03dc28989610802227a0d3c0df003200042e785cb124a21c404a8147032e213c0d341d781be006400085cf0b962494438809510d6180c3028147032e06440eb8553109d084e63c823683af02540d3c87502fe35720a3c09512c2064c016407b81be051c03d8a7c828f01ec04a86ef0dce000406f80190d32058c119823b0d36012c289926b20d23cc45ef855d034e499c31081470c4e20f47cf83ec834f3cc47048e171bf6322c549875a832b116c2c8407b8a2649ac03d80df032a0fac2f78fcf1e6222ea0cac0951acd05fe9138d6a80f7144c377800101be25840c1818d00f617342ca813b25ed01ee4b0818d0306037c0bf823500f6069a0bfc961031a037c0c1813b8a42281203dc235178201ec2a7402d9abe2efc65940018a260002010d097159e4472000c13b0b6a00b400080df004201c209dc02d0042000406f8af90b4201c69368518805b00b403886f301be008409d926d07d62a7c02e402d80e21b3c0c4817f0de6037c0168001047600640ca8be3109506564b58031126101ce57e899a80e3037c0108001005a0064038807320fa075c35e817f03121acc119823b0bea219c34d8037032a20bc2db896b047d075e01080df027649b400088b080e70084000802d01be2ca484b40718042037c09d926d1ace037c47a4021800200b483b8021000202542e985c901be224c79988f51c1900862898071004201cc8508f8a80e701c42da802080e3144c000802d219607f47f884cd069a2f22010c00101be01c41a680731e66008487388f51cee39d4706819b8bba024e00489f2804301cc79980710002037c00c888f0b6e16bc110802080e701c4000851301be00640398a9b111d01ce3888b7880e3144c266800101be0a547998b95001207dc53a40219ce2384400481f68003075c038809300e60084000802d0a262be40cd820b837a43f4144419b833643f492741f78c86107420f8a0c83af024c010830901be04ec9368071069a01cc00087f50c161fe416e82db03ae144c5fe84971e5e27aa0ebc021000200b406f84c706d62644755407181260d3400086bd0d6601c437a890b0fea024c09d834d004200b406f8c2521fa49b2038c13b01261acc06f86bd1812223c00080730d8a23dc1a68021005a16dc03881d709321fe43fa41d78032359c47a886b21ce1fd43078bc3092e08d42628ac5097501c60398093027616dc35980df0d7a302444780010d8a0d3401681d700e20dec305823483af33a41f38d6709ae0ff4721413b8b6a25d42d0409380e600044af40738042037c03981f7012649b405f8009117635644f9857b1ba9024e09d834d03ae1fe40fb8093032e2be40398001005a037c105836b0ff2115c6b384d711aa35841f283ff072a1702105c3d51ace23d42048405178626420ebc0010fea07dc039800101be002493680bf03ad07de09d80730042000401680df113e0c2416d8a3b0fe904ee5c2809380e60084000802d01be144c04986bd033a2cf451d83088127037c039800101260674365868d150a270459e40938042037c00c86b301260e8c088c8650611024e1f08095171901ce2da8713190247d42f64021804216d406f8021005a01cc182801924da025438885af0b6e2a6c487888f0746150c1008c2b012603ea039c0010fea000401683051ace00842da80730cd6037c59e8d6f069a223c15780170e8a2f7c11a91ab0ba623d2039c02101be16aa038d1fd001e0d52010c02d01be00843358073022201c42898711003204ec4e74071805a0c1438880710a760ac4088889d00021fd431e800913e617744228df283af22ec7d2411185fa037c016871100e20c14000916710822c52039c0210cd61c44038802d01be006493b807316b2025444584590d0e1a243d84073804249dc335802d01be0064088851300e604ee10081d682231c44038802d060a037c08882af178632ea088c0010fe901ce57c8285051202dc5d240718d1a4c62010cad10a263fc2000c001004201cc56880708117219c11a40718002144c0398b8515f200b406f80710b424bdc9368d6a80e701cc3c180010a261bcc1f7407380022e1406f8071005a00042898b850e2205fc0c486f307de258c243801d0a6601cc32383ea80e702fc276853722e501c649990fe804324ec0104031809243fa000c00101be00b400c81630a2616d42d785b701161144088851d099a04ec34780730e220cbc62382910cf6081c10084f718462bb493684a900e226b40188c6c80e700b409d822f0a260444266851d0116044c2da807301be0064790830925ee308c16f820310b62bb40c3896b09521ba209dc5130222147404585b70b6a000406f8073005a0a24936813b061208d455b8be9164104ee266851d188e08d455b85788223022c08885b70b5e) (ReplayFast.packedGroup 6 0x1a340638772804301e400d8043062a0c3c388802101823e7406f8001003215fc4ee86290cd2031c1d186ad032d031e06080211f51030603c80df0036010c18a830f0002008400c857f13ba19a40ca887117e1010e01080790002037c021834d24aa03042f7801b04de03e417f8e0d0cbe031a07cc0190c4e188446f8871107a07041d68ad71351030600c80c08087000403c92550042037c00c80430183229c4ee4043800201e492a801b01be030417f865f0085031e70b826f1c2a17bc34f40c180421c44060851318f9030600080210e223e743148d5f1486144c6b640bb8aca154a010c0010d821aac35a86bf00f2037c00c80bb03423c9c0608307061e220c58586290b2a22048d680211cd647ec8ab40c180021b0435f80bb034201e400d85610d561ad406f8019062a122448b8acf0b1203045b58c73223a264a060c07905fe31cc32f89a8817701e400d80bb01820bfc1f08886818301e400d80bb062a00042b086ab0d6a037c00c86290c42199c47f80a5028102ee03c801b00020c3c4ff83e10ce2468a03dc7d1119d01e6000807b01be00640bf8111018e425c03c80bb030e05f401d91fb03aa1e24314814706120b7c1718c49151102ee03c8111018e05fc000807b01be02ec06092670b6a27046ae40c18c42073c11940bb80f204440639097000201ec36080df017618143538095005902ee2da85610d821aac35a8019138200b4485886b0e9101e605d8111018e425c0bf800100f61b0435f80df037a067403c803b0b6a16bc1ed88bf02e20304304805c8183158436086ab0d6a1afc00c80c103460e8c4388220817704440639097000201ec2b086c10d561ad435f80df00320f6c0b88135016e02ec0ce8aed01f216d42d781a31812088209ac111018e425c000807b0d821afc06f8019050e060c43181348223000403d86c10d7e3c940d381d90dea0a1c06f800100f61afc36081a11e4a07640d3817f022108fe119823b009629da088c5ff0dea158435586b50222051c31a91ad04661d2c53b41478b6a18a44e0814682230064334811083b3000403d86c10d7e069c84b86ab0d6a0e8c04a81d90c4218942018221898e065a0ecc00100f61aac35a83a3012a20bc36086bf0342069c84b91fb1e4e158406f80190aa215c4119823522ae0c2433891790c523cf40cb41a7800201ec36086bf0342158435586b501be00640d3417f800201ec2b086c10d561ad435f80df003205fc0d08697034f163c0d386051e5229fc2208571010e31240b341a780f6163c00086c10d561ad406f80192076308c12881a70746218c56741a78b1e158437a85ff0f6229fa0bfc00100f61aac35a80df02fe069c0c3817d03b217d42da872704661aac00c83090ee621c447a41d98002069c03d80df00760f6c0b880c7212e47ec00486c10d7e00642d78865013a266c54482050f3e24940cb41a783b2069c000807b0d8200242b080df003216bc220872711ea21ac105c60500590766000807b0d82031c84b800903af462401641a78b6a01ea0bfc0c7212e000403d86c10d7e037c0c180c7000201ec2b0803b05f205fa0c1c561003220dc0ce8287242a20f40ff809d014a180c3028b1882ff000406f871901f3158435586b5003216bc5b540c7800201ec2b086ab0d6a037c00c911f150a163c5b5903b0c0a29fc100808710c101ee0c1817f01f2144c03d81a70e4e0004312862d01be006447a809d03ae1bc406386ff1eaa10240ce834d140d075e3168a3506260654242859f0441069e0c180f900f6000431481a71e5e0b3c79981b7898a19640ca402980521d0a0d5c029036d069e79782cf12ca13141b781958d721abc1d14183830605fc00080f90c52037c933850113e227cc33989f48307000407c86290012499c0bf80df1ab2184c0fb89f113e61c3449a417f80f616820a3d2671ab903e603d85a10a2601ec00080df02fe060c0a381a7032a0d3435c83a301ee01640d580f9121608bc2608d6a8357499c7ab8d59104a27c446889f3126a108497e41958306051c933817f0a26037c0ce819514760c243c34195828e060c0bf851300f603e4016819d034200048588f210eba0a242b285a70ffa06520d3c0012162312c06f80190d5e1a3440d81a1033a159458189c1005a1fe40cac84f13d5051e0bf851300f6000406f80190e22189c3108c7d028e1abc344881b03421ec49368195060a210401641958032189c40d82330476081c50241478a261c4463e80010c4e01ec06f801907461dcc3a581a30c961934119823b1082012c10a8a0502fe144c03d800101be00640a3819510ee278c0de82871f9e0924223887c832b144c000800d001e00e48df919b1e7a1b4436d418382fe144c03d800101be060c0ca807d03421ae435783a31ee203da0cac09d1e61060e03d800101be06547988a350306063435c86af074604ec07b4195832a01ec00080df04a21a2485888a10d0208ec6558f2e832b144c03d80012076425c63e81ab05ea01f438890b1049e082c3ba86de82ff05fc8d6800100f6037c00c90b50f3e43fc0d386270cd21dcc11a845916ca08040ca41a7a5ee31aa0cbce51148638920cad26d1c7105fe06f91ad10b103e693381d881ef08ec11a877305c101ee00080f700f6144c85a83ee80f703dc000807b012a03e409b817f0d8600b20bfc00101be))))) (q (q (q (ReplayFast.packedGroup 6 0x18b42b083091e420c3c08c80bb05ba0b6c030806300ca1a5406b9227059e319436986b70d5a1d44670406580c6046400281f3016a276c42e8f51059e0a9c40686d3098632e46708d1d15fd00f602e806501821814346856912d20ad400e9083146a0ac48fd81f310361ab401e8001016225cc00280bb01ae031c2a68593081d030602e80df0e220c3c35b8065007a000400280c100c6035c00182cf096a03863be8c4e8183030406fc06500ba1b34070816d00ca00f402e80010c0a006c03180d700060b3c45680010c52037c3b940e182da1f6c06e40c18e2202ee7908a2680cb00f40dd81b900ba18140f986b50d56011407d833305ba0b6460391fb0ff223fc62280450d7e031c06b80e0807b0174002860503e6030401e86bf0d6a1aac02280bb02b20bac16e82d9180e23fc03281d5066647ec3fc8c45018e0354070c23524aa0f8494040c781ba1614262830c80cb01140e288cd018e038201ec60500ba00f444488cd05b61a340ea832500ca031e5c4801a80cb038401ec1c500ca00f4000805d0c0a031c07d8fd305b247ec07280f90c520c1436986fd067232e207cc605167618d2072c605038a01740638fd323f603ec16c80650162276c18740c7839600f430280c113a6052c4508309018e028430280e480cb00f430280c100ba28d44e9806506c62e9c45080e587b218d2032c907111100f630280c100ba019451a82cf007a0d8c0638888818325a40598a6880cb181403280c11d820c2415b89310e2219a413640c180ca030401e80c785b607cc0a88971120d030603282db12620b7400085e112e6241c136871101810196302805d01f600042f08005018e0f7c1ea8961051e02c431a848500c902c600086290ce20c1436980b119c1031e000805d12e6181407d82d90bc2030418286fd1351030602e86050c6a122c242871a817707cc43580b503b901962078dd080bb1abc36086b90d86017403282450c4e02ec3a580c70626000406040df812a2752063c60506362bbc00e81f08183025436983928177019431380010d861abc360824500ba181435c8f291d8246241598f8f15b20c6c00780170ace3d2418986d31a25019602e806506121fda032c05d00ca065416e82e704250196032805d012a1362032c0650d86181436081f30eee21ac1fe856507c9019632c819500ba36fc7b587f90d86181407f8065089a40f471d86350aca02548d1406580ba3dac30286b90d5e36fc4298659032a07cc360813715660c74316886310d63d441c5827f061d017635786b900ca030435c86c300ba001403286c10d5e18140f980bb10d620f406382450ce212fc1c581fb20aa1c8c34d8f9f2079031e26284c716ae214c7a8838b24ca289a060c74b036d019603286c30d82030424283ee8183131c8c491810c0a0acc03286c10636031c12f801d069a0c443618c5d1f1e3ca435782450d021b4c0608242818f1ae436186050566005c7c78ec10d821abc0f98f33048a189c340886b02ed0196302918906360d343618c5d1e521ae436086af066e07cc04680652302031c799806b0c4e1de411f40c7a302197c06382450d021b4c04a8cd4818f197c4b980050436041c6788cd519ee177c4f9405d8d82017205dc62d0c4e131a02ec05d00ca1b0c1f7405d80ba01be000834e80bb0174302856503e620c42d0405d80ba003c2b28f49063601942428f3103ee391494a89f280bb18142b280650d861ae40f983eb00ba20c44ca405d8d86019430282b307d6017418d8565063a00040f9806f012a21ac060811f1e62039423c80c680df1b0c032860505660fac18d85650d721abc0f9874b032a0c8429c82e7078212141bc88f5051649b4722405d8aca019430286c30d721abc0f9805d0d3601ba02ec31b0aca019435c86af0c0a07cc05d88530cae15e404a883110d63cc402e40bb8c0a159403286c303e601be2a883c907d501963028001125e0acc35c86af03e601bc032862711790196000892f00de02ec35c8f5d0c0a0acc8f0831d00ca3e3417280de81771b0c316813280cb01bc07c831b0ffe1ae40008f5d0c0a24bc15991e1063a1abc31a88b30aca04440b28065182d01be00080f9125e478418d86c300de3c4c05d81411f2240fc9368a59109e04d45d686fd137d04d605d86c3000203e4497831b02823e4409a85370c0a0acc8f081f305b2084411d807707c9050609a86270176000407c892f00de3c4c30282b306361b0c35c86af02820b6417385d52192302400d831504de26fc4278bb7182d0506313892f1e261814159831b0d861ae437e8141032a0a1418f865924da08cc7ed884f137d050649786f50c8a2f4c141803503960bba09ac0bb00de1814000892f0566478436186b90d5e07cc31a864f0e9621c460483e500ee23d460c40bb80de02ea063c6d311763372037c605000203e449782b306361ae435781f30c5a031c1ea803d090a01bc5fc8c0917e1031e3168605000203e449782b323c21b0c35c86af03e60f9403b813513ba031c190900f1c85031e1e080c6826b07cc03b862d0c0a0acc35c823505ce07f42988792822308cc16d80de81f30004302892f0569037e0f3883e818f05945ba40c18c0a07cc1f78bd90aca21aa03cc9ed13e227d446887e313e5010e002801910610086135829f1079000603c801b00860c5418780010042) (ReplayFast.packedGroup 6 0x85c70281d2842f084c1ee83e102960584243846d07a600e4002914103a6202c5bb88f300122f6a109c16122ea0f742b182130b8e13e2109c3d3051e2b14202416187ba0f4c1f08563042608840b090b509f2085a110c2131c0a3a5a10dc0411acd085e31f828f21fd084e10983e107ba0582109ce970b5a052c00283d30ac6052485a847b156e207425984130012314429341d3834219520b0c1611c4906962de84070c06181442a41779ea202d41678a3507aa026c0e9414b842645c44ef814b042600e48fe80051972052400d884700c2280449e8109100a25ca0a5c03922e2085c5628be300ce012c0a58213197247f442385ef0f4a00240bb83d5034206944b9417780121b3c5f181490b0e284c46c8a1102ee185c500414ba3fa05241e883df108e17bc2c382cf11b228440bb8a011d3a3a7c7498e9b1bee18540a54217842645c410b858500723d2429d8be305660c0a10bc21322e20b2a109c1190426028c05342138036085c0bc8039042e084c0a4886d03ca45c440f86e101e62f940c5421780724ac2109c14910da457a108ccb91b0e0aec6bb411f809a047a068c15b01a107ee302805d0c6d07c610b801b176905be2b2816e835706ac3af827483d33d54251829c810b16dc00c912524da07a404285bc83d3449493686f10d821afc31086251e7607a42f8822083d349b404241658e02073a0afc6ab02bd051e37e862f1769023e2db85af0d8a052404783d70a1a141c0b286bf028e2bcc4ec8755115241520a3c5b70b5e1ac436281490d76023c190844307c6143428385b502ca051c35f81f103f61d547ba900f055209340f441fb8d7e1b140a381650b6a0f8c0478149088616dc2d786b10d760c844328bb10ace07ec0f4c1e90d2e07da0fdc6f10e5107c661688f503d338841638e4a83a329bc57f408f8a260f8c28685b50b6e16bc0b281470d8a052435f8af3184e131c0478ca882cb1aec35f81650a1a26f20b2c6bf0cf216bc2db814700021b140a481d10dea045c0a8816483a30f743c28b2082cb198400284e50b3a251492382fb02ca00242df87fb0bce10540e841df82322cac65b41479b22051c36281490d7e2a6c14a41dd8c72035442641d985ee28ba0ebc63f17bd072600488d083830a3c5f241b98a1207241d941b79e8a077a07dc3570595036e38887de815f092c0d04097808212d200fcc6d003e0074562804d0072025c1e980451021025e56280af012e35bc6b38be507e20f0c6b283b91efd02be56280af0036038c117804d06563cc45898a9f059e2f941f583cd12ba4b644d18d5b058604b46b94097812e37cc8ba8de4812f2b140db8de5037235c408185111bba03a422e847f1bd6025c06d8be51bad036e2b785450a22006c026803907062a1c14783d5218605e407d8101079e131204bc5f90012030c026838f2336127425e9203085e036c3d0879d051e1cac3e983d5012d06e60db804d1bca14446ee845d1ae22b14002837b0a6e0e3c824920322a2256a0dbcccb047237920d8c5e31cb1069e157860d0565068e68c8e7305923be20ced0b30315065e16c8a08830707944f1417f96f60c3a0bbd0f715f505b61bf811882d30c9c128415f8d6a0e8a020c009008200144f9800913e200244d4841b003630120a3c50d098d01a60768290808327742f78299008233145b38068808301a44ee82990ed2025400485f30826051c89281b121ce3ef42048ca700ae0f4c1ed8139126e4a041de82a9094a21e4556879f00822a1c560848c80d327742f78299001205a41de809502da057c1318069100d05b673a80091842221c11483e1118d05a600489a922c23254602414f88364bea0a0c669032a1884313883c81a7075c59e40cd97fe2f745f540138002004c06680d305e6499c1a8814e81a705040b482f30bde4504119820503ea004c9338009000a23b455590790fca02a40aa85ad0a0224ac49b82a9066a08f44e9827315161d84398823b00b2034c20b84450602295a0a0c0131e65033617980131e6603340b48001046641dc0b685ef0a961b94548863315ee1384176850f038606ec0e588f720d6027413040cd802605a417980050032000437a8f330c662ec40668b2515d903362e482f300261f94799800511da05042e1816901b616ec37a80a9046608ec0fa805904ee1d8439880050bde138428082ed019a023447b414180260004853401382d20bcc00280190e2a17bc4ac816d0026150c2a3853b165e2d54302860102ee050428d4177a5061c54179823e8027001400c82f3002505b6179816d02d105c68e0823282db001411991c1047505a62f782f305fe1c54035864f1616147c2b0864f0a3e001400c9141002626e43028652825304a43544165a32a2892099c5b50b42186c09941598b6e16bc1164151808a40da0a5c58306ce155c2b581e90c3a3e0a0a3c00902be0a64892841281b304640f280d8828323dc92f880e827725b4486810f124d04de27b8498826b06543184027814a02742b983890872009a08fc0470819029e7b8803121fe011c0534111800a00643b1870307861d8c25b81cb078903fe0028019150d03ee00481a102d103e61ba84a1120a13ac48440e5806e43fc499811481bf00245fd40c7a0622812060c0351ee2498c3cb813a816301f4888406594b222aa01ec05d03e6000401e85370c4e)) (q (ReplayFast.packedGroup 6 0x13b2077c0990076064485988c0813f026401d90b30322000431988c0813b17bc002809907c2029c9404099813a12fc04c809d814613da04cc79f032205240c9817d030e00ec859809d0376027c04c819f03aa0324059883b037d02760c8803b216605f404e86830002131c07788bf068e357a077c9590bdd0276053803b216606440a4817d030e2c3c263809d102a075405f8c3b01de1f9c932823f22ae0c1a11fc305046a141413d87b4845b1bdc480422180321a944cb82930101083612b822083d30b046af41658d6a0592032c47500c903fe2e380fe8387070c10641bb837607a20b8c54502e1036e31480da84531cfc61e422382922922110c9c9119d07d6179892283d3072c15241dda39e22320b8c537173100de00d81710057006401b8c9521fe0054024804d008e029c61d802b126607a42d485ad0b6644746228697098a077484c41e981b202047de911d0d2e07dc6b341dd812a171c2098d668393121c4d041c7898a131c24c92c5094a1f0a0dcc2bd059232d20d8cccd1b0a0aec11240f981f2107c14641ad835a34bc68584531a4506b688b84611149065600c88f5077e17c40ad853706ee0f9c0ca86ef20e6136c8f090c4832b0efc79c8051038a10d20adc3bf02b61cec4358bf908960de427d90df07c905ee43581b503d104765dd86fc80fb01f416a406f80de0d42078c58f1406093206cc161008249b407881fd01b103c604a801110fe03cc61540d98b5e16dc000926d00820254008814901b2000c615820110d224941848f1681b316bc2db8009000225bc4b9926d008202540088103029204743ea8f5701e230ac7ee81f50402314c43492471ab2036436e4169962e0a52099c41d14e503de07b8194822735745d48d72802305a40208037007e08ec11a801100be03243cf847d177a30e2008c037008208d411d80950022044c1848929040a49b40b085350b41044e020803704760c1411a81f505e600240b4811312e600fc0818a8302661fc421882170c761dbc09382d6826700dc020823b046a05a4089803f090612f4863817b026601e603c926c82f71cd41ab853c82d304640008161834a01cc54141518f9e359a0a7c119000226620a1c8570361048639a8357018d042655e8be480d301a47a440cb8e2224fa05bc41b1acd02364f9800511a101ce00480b711a21b7403980cb09c613a4180891d001205ec4b987050d3210748ad895714f627ac081808d13da27bc95285e506a1032e00480730dba05ec4b980b706021c1419b88d122b6255c081810d011a4a944f540b7800a00244f9807306021864004816113e101ce619807300121b740f08709016e0724002805f13e627840a787bb0f46032c17982f713ca042454e918d021a13cc2338425209227a463b831713d9032e03986dd016e07243b4822300e61a640a8834702aa1b740f08009016e072400289f3029e1edc3c887bb0f461cdc20d805f153a463408684f323e211a40a1812107322524065415180e61b740f08009016e072400289f3029e1ee43ec87bb0ece106c02f8151153a4634086833d22620b344f389ef054606e20a8c0730dba02dc0e481098ed2088a05bc7090082025400480c321822794182864f219642649364073801225cc083834900821a6436e83570cfe32e417982f7005613544f2864f00e600dc11d4079816e017c02080791ab22a0c1828217024e1b74179800913e61c3c5c940b780be072203cc05f0dba0bcc00481dd00f2069400089731506041c8ad88d080f3196c34c871700be0bcc03c805f008202541848a3b03fa226c32c80b7050a0e8c2cb816880f3196c36e80090c3223440f1807881b313d42958ffb0f7606b44f2876b2285017e02f8a83012a088454b81f5000a00244f992b513e9017e541805f0082025454b8201206e16c406c810912060322084c0d90476010206cc221012a2a5c0a88c95001232b417b8e7e80bf02cc06c826b00be01041108095152e080481b80b30b620024114905712e604240e3822d04aa0322116c2f7196d08a6135805f0442049c04a80b302a2002402c822901c625ca114c009021232b44f88d350d09088604a80410686085e00489e484271fb440a81d483bb1c2c4f941a5801227da0bbd0ff0595058620d870c829707cc0ee40c7818e05840bb85ef029505de0638be51b41052e47a8da081a7269c03640c7829605240698177034a084c1bb803907aa0f7c435863f018e125c21f8437132e2e8a063c3d50c7e1bd401c847b1552031c0798bab0651084e0d2817701a6052c01c814908da0ddc1ea8aa90c7e006c03381dd81ae026c0ee41a581a600e41ea863f163905de0698161029600e40a49175216a43742b2848b07aa18fc0d281992336031c37a8176818f1c0c04d80c682ef05249548a870e0612043e4908f15ed034e0a5837702c205dc2f780d282ef00e410983d10296369424381a102c245d4367846d077e0f041e1814912ee2b141c1817716c5034e0a58da522ea11b4243803904260f4410b8da102c20efc1e18149044221ac2e98aa9045218e415582ad012a034a114d175098a2d6459e42218442102c55e8ade8443068436790c7059e08cc0fb82410969085e0a58da5090e084c1e88161012d084e01c8161029621241a583eb0c7e32e42458b1d012a235a0b0c3dd07c2052c0b084870426) (q (ReplayFast.packedGroup 6 0x13e00185ad008e274c545911d002a0e3c1694047800601b4941804721fa1ffa023c00300da4a0c2e4804721fa2a9a023c003028a005c03692830b66001418492f70f7e07f487f81cb089209e2015c3d31f22163c545400d8006171c84c806d001a30b4184400d8006001400b800d21fe00742e3909900da45040a28001061200ac26384c5254a059c14d89368057000c002800d002e43fc5ef806d0b8e426418485b30b5a08bc5558145000200ac1eb81a10eb204d41328c58805706d40c3881c803b163c59b400d800601b42e385f321320514000801d001a447418482352282175c16c86e3156a00aa00ec00300da08d42e385f32132450400b81450002175c07f801d223a0c2416c86a10dc600ae1a38697018a023200bc01500da00ac005823503fe4474103820300ae014c027801705a6000c0368937046a05142d9800500323d241ee80470c0a069c11682af1f1e062424b8f210b1602541b04047800645040a280011fce2ad41a3839c805700ac02380030e9a0c22023c00300da08bc2d681450b6600ac026800500320004182811724ea2a8c15481f900de0d1c262812a8057011c001806d045e16a40268049002a002c0a280010ac63d248a08aab0b5a2a8c88e898d0bee00ac034927505360aa41a380c68057000c036822f1556263400283d303ae0f742b1802b090a3aac84c80951ace104c6b1817507e63592034c0030ac616b4002801906121c54034417da5061c541828a76828b000c2da8003028a0d5c39a873d0e6a0d5c002800905a625cc7b18ab7087a24d20a2c3e10242051400180050e6a0d5c06288d0828b0484053c00906c100b681e904f069d000e01683d3014e000c036853f028a08d2001c02d07a6000c03c81d7010100b605380030032232c03c802d010214fc3608085110a2adc1054145800601e404080a7039e02143128603244e2fba053c00300f2029c6b3411583da35f2053c003014e15040fb40a78006006447a856307a604540be81c5017a029c037814500da075c11a4145881205142de857716860a820a2cf1b028905f600188f50032158c1e98f5510d617dc96680010b9e162408a80a707ba0fc40fb807900de416480881758fea268c6b287ef1a8a35a46b68f991e9e28a208ac00311ea0f4c2048563014e01e42c79205223a4b64000800d003a04543fa40a78006029c2b183e107a605d447a81f708120f7427c8697182a3d520bac00302e301e46b340a7800601e4040800300f201b46b381f7005a08bc7de8b3d21fe029c7b880ef0d2d00b600180791839000e036802d0192000c1f080450146042c29f86c11fa626047b1402d80060f6c0b88be5051e025437386f50146035c06a806d0a46052c3fa83bb005905c600180a300b20bcc6b3800913e61b7454181378e1e04da001c04501ba016486182f300062b546b389f30dba2a0c3879093020601cc3be91d30349000e35180030b6e0d5c39a81611abd000e03680dd045e430c0228be5208e1a8c904817902e20254966858902ea0c240018c57065a05240f481d110e238b2001c09500c607cc01e80030c7221ac59e82ad00dd05d637a82f103e618e4155886a82e3430c02280dd17ca411c351806d045e018c0bc81090ff60a3c1e9858d0b7205c41848649177200f4001888f038e0c320b8c06d0e2206cc563867502e22264447823107e905c619b81930d95059e2a1820502e105760d08b6e80db01040368d6681e320d46b6406d831601b41e980410ab101b608e818b037606bc37e88a901e216cc2d6914113721bf40c5806d061613c41048c8c81e3062c0dd81af0dfa04742d680f102ce4c5c126911d02ba079c0e181d482cf03c40c581bb082604742da816707c60d5c34b4167831606ec0d786fd1152104c0ba815587c20b4a078c1bb031606bc37e8413023a45040c0815500da05f416c80f102cd05560aa86fd031605d40c6898482eb1bf4020818b07ce299c601858117f5055637e88a90b5a0104129815500de1a5c0ba83e11b8d06060c58413023a16b41f1818104a6061434b41818a1e062c0d786fd023a450402081b902fa0b6416f8181031e00b20dcc6fd031606f41068715037106ee08e856d061d04760c588f50f9e04741e98041031615620dcc06d098e156a0d9c8cb0ee5064e4c0868d0e69059e5a783e102ce304a0c5cc5507c2010400d8c1c830f0e041c8417d8f661c54185416786da0e9c12d415191ea1e620a7c04117f504de3be9092825303a426588c509f9047e8ba823a81cb2f8c07240ef93a6059c08f40b392da087204fc13707cd02762628d90813306cc7b4408ba4d2363203dc225037206c201dc4ef0dae04a2011c0a30132008c045830f00f60c1c0c88187032642540a4817d0076088440b81d4811706440c38193004642540a4817d11f2061c0be8191004605240458c2e80f71c544ac8b510bd6188c3158042804702cc04c80230a6e006c2a99280804705f40c8819322be061c0be80b3013a008c14983410dfa0542011c0990046027c331818702fa02cc04e803b2166064403d80bf11ea062a03dc1d524b60a22011c18702fa02cc00d809f013200ec0a780010f5e19a433791ad060e008c03d8601076a4a02059c09f030e00ec3c48acf023603bc00087af01662f8c0778099216a4a02059c191029205f40c3819f0166) (ReplayFast.packedGroup 6 0xfe00c803f01e62fe447a4007800601fc03d80c304221b041f083dd00b6000c03f80070ac602e41bd809d0f3102e603f800300f6121400c800300fe01ec00380c304221b0445b83d30ac63274461817b02a101fe85a85631146000c78b807f0226012c072409d847609bc3e7407f800631a2003c373000601fc04e80070f3102760018f1e80ff000c04e807f216a3c5a03fc09d11222aac8a080050032000c85a81130c22010403f823b06ae00dc009c0131b21027600180c3042201ec04e80b881870ae465b82bf1ae902e6001807b15561b04319871521322ba442f8095023e0d7c0a7409d9556000c2428479232220043608a9106f204441ab8013013902963e780f901e1017e0d1822b0f9d012e02f804a80e72af433682d2805f45d4017404b8256037409a804b05e62a0c004800513e6016403981a500020292025c12b026a2a0c004800513e6037402c86dd0e1e078409b82d306fa0eac0cd80e9009604ac09a80dd18aa0254002813705a602e407081d300c21da403181831b621b740928a8300122b1c0618bcf111e12f486f919a81c3001404790df0ff63d42061c04506ca00144f9870f01ba01640618c6110a2048c668404b800a00244f986dd0e1e04ac06e8059026a2a0c0f0813705a60df44fc8179020621440938c33009616944f240b9801200144f986dd0e1e04ac06e8059026a2a0c0f08125026e0b4c1be83ab0bb214bc3db8791218605e41f783e9075e0fdc05c89491006002400280e0826f04ac09a812501ba0dcc8ba808b133904d6004800513e6106c36e4125a17e3644004800513e604ac06e81251ea20e2c2b992471646437c94a4125824a2a0c004812b218605e44a48973020e345a092ca83001200144f980950256037402c80c30206022c1b2837305a6127c05a8f550dba274c38788511c0632a4091c123024a07aa095c12b012a010409b823524ca02d47aa83db025604d409b8041046a499405a80951eaa0f549408757001200144f9884315ca0e9411d8041046a042c0648b430f3e157c3e0413782562a0c004800513e602540208abd05a62db405c83e10822210c0458d1d027a39fc94a8ca1019104d600288be82572a0c06a8769001200144f98095008201cc0a5809b01c606940cf877d1a3a000c119816500f501ae03586f5238a15c40fa411b866e064c12c405380a615f208ac229188503a64f889e10b7e29c41d88c32815f29c423b8a1880b702bc1ab402780b6009a045c0071b6200fc85a8dd1090e0672003cdb103e2001c6e8808b090e00fc8fe816d1ace17bc11d9203138d022e00192070116121c08c81910bde03740b8408b80063bd477980e91acd008e3e5842a800f36c400380231ace08cc0204023804642d477b40238f3e3762003cdb1011622440018613007e04ac08a8dd1090e4ae408c811b02c6008c2998d7d1056375469f8dcf1bae15546e9856b06d2115434e80071b9204dc2648135134a12c46a74135826a479209bc4ff0bf904d61ff86f0811736c4045812b993e3742045c6130115012e008804b03de02542bb90c71ea22a1c0798aa100be43fa094c0a311f9045e001823281d317bc0cd40cd94561e547dd40c78842359a062c5db193102f60548297112d02e600489e8814b04dc36e4091800631e203aca17163e291a017c0a5017207242b191e906f611441e980bd00ea00e41ee83e1000603146f68dd9199a377c4d9802f099603a40d888c502a61c9404880c303ae23ca062c07507a6158c1bd845123d207241ee80c5198e33046618cc90bf2132c066878d0e3e10b424e80c7073632f2066c1c907ba331c2b191e91986132c66083b723320fcc6588cbd008a2b12062c3dd000603141648d92818f2e0456240c5805e01d42b1837b08a247a41ee83d3000605ac1648d8d1b1e26d409480e9084623143ce87250f16024420b83b6817b0f840018c7118b60b2464340b983920f4c0018d8b197e0b246e640a5800603342b188a2813f000c11d4099832a03e2046c51914d6044a036c91305ee25fa034c87108b1014e086813e809f072c62284c4808f041c65b402783c61074938809910a1005e1f0856307ba45cc0d0400d817a2ce405c8aec800700341f08003028a00041ee8053009e450402385b3000a005c5ef802722e601a41114027800600140a2800d00020f741f0801717be013c8a0804700d20682006c14500064504029871d004e014c03680032282011c0a28001000a00642e3800d080a0f1401180a504f2265c0378fe7032e0ab411a8199126d009e029804f000601b455581450b6616b400280190612023401381dd05a5009e303813909723dac3f78a59004e2d02046c04f0612014c00181450b6600040368005098a131c287808d126e010c88782050a4a027a046c309098a04e426380190a9210dc1018429013d014e0a2800102c20f6c1e9800d00060f5c0279141008e051400080051ace104c02986db0d2e3dc4034c0bb1fcd014e001814507a6013c1eb914102ae137c9628b20809f000c84c856d012a014c328804e80a7000c84c80950ada263a027c04f00062564036800507ce08d400b8bde809f000c0369141002e05f2023c003008e44740368005009e171484c8bc71891013e023911d00da000c8a080150b5a274c5458005126e0e3c0278bdf189205f410a85490fd1)))) (q (q (ReplayFast.packedGroup 6 0x1ce002923880e3004c40d4067800a019a031c00511a10186009855080bf001446d404b800a2382022c00511c500f600288ea8073001446e402b800a22e200fc0051169007600288e4803700144744019800a239a009c019000b012c009801b00be0014064801f06ae1abc01e809b021608d42af8f2301ed004e009805f00360014064879f09220112009c01f00be006c00280c9000600ac1ef80390cde004c00e403980be006c05d802b00be007c00d8005046a042c3998149019205bc184810104061f72015c05f003e006c002823502161ccc04d80a101920b4c02289670ce200ac05d81008057017c00d8005019219dc02240138e6a064c366400580be0c3c020800500261cd46af40138026001400d810b00c204640158039197100ae02f8003130200ac01e8fdc8027001400d873300be0c1c404800300c61cd40c9802b00261dca031c0411abd004e43886c8800b017c1a783570d1a05fc183801b0216007c002809b0dfa3c8c4bd4005800a271c009841b13890076009801b003a3002030c05f00060454187405f80be006c11d405f80c2017c4e240618026017c002844e80bf006c137405b8b462a5403a810f0fd501564aa861911dd014600d8ac4809b013400d90fe809f262452980ab0e59012e00d9126807f07644a5403989ba004a00fc0dd0037012c01c80031ace007c01f8be5009e006c861817912920d5c25a812d2456011200dc04b1ace2f9405a803f003e006c030806300a21fcc86e83d50136028c2038ba300aa0d5c0a4870280a3012c01c8d6717ca02d406b803f003e000c00282d3164215041388671245227cc19881290285013e00f80390f3e42d4022c04b164100fe01f8039003e012c02286711641011601c803f003e00f400d822f00960c2452684c5164100fe00f804b0036018c3f98d6a803f012c01c8d67000600fc00f83df07aa011457c81c0808b00fc00f80a30241007e0258d67133e00fc02580391ace000c00281e5003e3cc44f98973008a35ac243847f1966050c0b580c5192d011600280390006007c79889f303ca012c6b381190da62d346b7401f8072006c117804b1ace2f947de81bd007e42dc00f86f0807f012c5c640398096359c5f280b5007e006c01c80052392038c02286f50dce224c43885cb0b9e217c076804e808b2f94084804518f20a3c1e18039158e02d4071801b007e018c002857702d21bac8b8804f986a2482022cbe5051e0f0c01c8109158e02d479c80e30036018c025829518f21bac27385151ad900fe01c801b00c6012c06b80d50136359c8e4863917ca04c4022803f233e31e2022c04b1ace2f940398038807f02d48738213071900e601f803900962b4a01cc039007f012c002892b016e484201cc04b000a00e41f08e171ace38542ed865f13e500e60258e15002600146c8802f1b2e176c4f98359008a2592015c11b0e6900761d38da8802f001c00b40138096359a007c35d035500362f78007801a001c40e83d305a500360068005103100360068007001e00bc169400f8006001400380e701a60036001823b0435002e355869a800f0074015801b002600340019265071603f48fe800b001e1e3c00340138026006c0068005000600e42439265043e06bc4ce402b801a004c001801d003600ac2428039a4ca03f2015c013003a006c2b0800d0b6a000c4fe87af0c660f2c1c7909900161fcc107401d801a000c1c3400d8026001400185c7003a00ac2bb90c7005e426449b8cab001a18147ba8f330072002456940399e6623446c68d5d1b2a0e84571400d8006004c00e8005005616d42e3914119562f8c7b88747218e00bc02690ff001a03ea017c059005d00ae048801d813e171c0028003003a410c07e86fd07c20f4c020909915560f146b381cb107224b436c88c8803b004c001833f071a3ef425583830e5e0bb487382a9126d004e002800315ce004c86381168027000c015838b185a007400980050032059c7b58f750432183c01c85510b1a0f140e29081056900e60018aab176200142b08177047500ae0018005022e15dc02b90c724ca467c1b880bf00560f149408019000643fc24a8f330f0d004e00980031059004e0018117218e004c1b88f6b17de0f4c6c880eb248d004e93285c7095e223c001801306ad0036287800500321f1c00680ff15da102c0e688f10936467424c401787a6158c001801706f608ec0a387ce802f005c49c83d30b5e00e400180190ac61214579803f158a005c49c83d3013e000c3e78bbb043d00fe23685630032013c2034039802e0de41e983dd127200642b180390b7a0214202858704d210fc4e64039958a158c00c80170b5e24e41e984090072000c11b40398aee2ef455c90c6802f23d41e981d7007223d400c856307ba056c00b80030476029201cc8f5000e0f7400b83e107a6158c96690bb240a07dc86c803901f207ec44a401787a6158c001803f23fe005c00381fb11ea1024038403f87ba0f841e988f50032158c00692cd1ea900e61e980190ac64b3446183dd07c200e401f837911ea2fe43b68f54807f0f4c2b183dd00720f8496688f51eaa47fc59c40398ac60f4c46183dd000e00fc86f92cd000600e41bc88f50132014428b838517be08ec02f403987ba158c85d92cd07a600e427390d9083100e68fe83dd000600e4115823b0f9d) (ReplayFast.packedGroup 6 0x3e00c800f01ea19f400d400f8a1a002c57c800f00022b7400f801b016e14640658010803f003403c8b8c8037002c59d4019801642e200bc00d00f1003e281800f00161b3a007c00b001a00640108079001e005c00d801e8043036c00c8001004200460048a8312e6499c0088046804301bc188801908a2003c00b801b08e202343a9401f80de0c44238845100e61d4a00cc5030031006e28188910033457403740178a06005c45880030d9d005e3458503005a003c28180890d2611c46b5400f8a061fd406883bf000f003404040058016005c0028671047609bc014800f0c42189c31480010e22001c366868100ba008409d806b196d001e00b80050ce208ec1378029004e18a400086af0d1a0ce40598cb8800b00a400780270c4e18a400580190d5e001402080970aa628e2002c627003201c434686af002e002c0148007001e009c3148001046a0804002801f0aa612d200cc0070032028c6b54019801e005c00587110d9a039c63440178032000400b866702be45d400780eb07dd005e377801922ea005c1694019801e006431086270086008401386290002046400d801f814628e200dc6270c520dea00cc6270c520dec00680010c52006408c8027001e1dcc0618227171e06b400584cf13ae177451c40198c4e18a47e2801706f60b4a00bc71110a63d44563802e801f003c36186290002046465c80010c522caa007c017003e000404d8027021a1884313800f0086008403d85bb0d86139431486130d32006419d8e05003614a43dd87b70e6e1e9c3d187910f5229b423384250056288c50b8a151432033458383af06fa10ec5258a1f00762872015c4250a521edc3c88119015200ac14b8005013a29541fd908b06fa0ebc525843b1fe500ae05481b70a51006e000800f0c4e188403d8021003e005c5108a4514a6141c032801b05e61bec0158c7714c900ae1d4802680370084021809100f63814027401981361f144c480d5021a14a43dd87b70f7a1e8c3c88f4308d2260c4c5897d015e2c0485483530fad005e00f86210c4e003c021802100f616ec27280270002184c015809b021a006c01e8e0501c2017c025870f0a520c6405687bb0f6e00e462087a30f220df423383f9084a0ebc21d8a4b002e006200fc01f0c42189c0078043004201ec2dd84e500021b5401889191236244448a81e30e1e02f42f480a9006d00c63108627001e010c4a881db06760d143108627001e010c03d86d500421b0c2728030806f0e7c6204031929e007c4a08823104e251c3878036805300043148118801f189c35687110746028432687730e961afc36180270c4218a400089810f9a08f42cc8247010603a4007834500da077a007c97313c20d6c03180e313ca27b44f780a9025e0534014800f0f5606a2013c0310e22009c314874b007e00c4013877301e1009e31486210c4e010c52f8a5d0e1e008404c8001008a2cac013894a806f033c29640078c42189c0034031800218a434686af0232016a009c3051599001e0038012805f189c0344015802a03ba00ec41f0836006a00bc4270039002e003800b0006005c01780550012010406b823324ca00c405180bf011d00c600180410466431c003823b006e00c433c8ad90f5a036202ac02f000e002c02a8561259a232c3408d670b36035a02ac003005e01fc33c402f802e015c003800b21be05cc05f802f00b2015403fc0611ace000c4098c1d006e234a02ac007001227cc03f80d70af6015477d402f80ae001c00590df002e05cc05f80a3005d015e00b800b000e000c07b823324ca015c0428561005e002404f80d70cb9015e02b80070116002406b8017000603dc1199265001600dc047c003010a15844ce408b802e000c07b823324ca002c042856101f1021600385b9259a134202cc0071415015e001823b01ed00be0308b20802f00bc0058007002e002406b82d306e60f842b183dd0116481459c80dc805f00bc00480179ace005c169402f82aa001c06b800b05a60dcc1ee808b06ae0572005c00301ee08ec00380570012035c00180f704660214005800100b20b4c017865d013d016602c800913e60df404f86dd01c627e202bc06100ae0b4a030c0171acd015e2d785b7000603dc11990c7017200040478085000e020402b888f000622c202bc003046615dc0308057218e001c27c80f31eea0aa41a740858b6e001c00186c1039e059430280950102174c0428c3f08e5002e07b80030e2208cc2db85af01ca002c06240f7808203da07cc23b006e146207bcd67000e0472079c5d3020903464a180d0802300443a040f18d023642076c1330079016e5958a411971004e00986f8800b001402d4055800a015200bc005002d034e00280d280d3004c0344025800a0092075c005166501e60028078806f001401b40d9800a0362040c005010103a60028b5880fb001403e4085800a0212058c0050161039e009814081cb004c0ac40c1800a0302018c0050061038e002896e81c3001433240dd800a270206bc00503ed035600285a28193001427b40c580262bca061c00517c502e600989ca816f001449740b5800a4782055c00521c9029600288ae814700149364077802601da050c01310e5027e0028d58813b00144c3409b800a2a3a04cc00515290246002894c80ff00144aa407b802621aa03ac0051ee1)) (q (ReplayFast.packedGroup 4 0xb3c32d80091ae247740108011003217ec34887f518da4ae47df8b1100461dfa010c0091ab5006634880191e56114422f802d004200a401280de805b167458840298b3a0e9463140218012324c133848f1c49006679589a308ca1a42008c0a7001201444e88c62801f002c797400380220004001800f0042029400480c700a5000e00080090052000c0308a3500fa0b3a001c009002200a400c80011aba357c6b0800314ce097448f80b1074a2fea014c009005a40a40008029016e02d4004802f00ee0d82017c05d001200446b7802d08a23584019877b0f36356c3618d6d1aca2d746b4846f0b3500b60008009002235bc360802d1ae100a60088009003235746b786c11ae20004014802d8042176c6b340298d821abc35c86c3000a18b4312802907da121479740299e622a7c7f780870611006615d82c51abe01746ad4011800200444d1802b003100464d18001002200a2015c0011ebe00a60078118801b00340494027801a03b2010c00d13ad007e00680d6803700340514011802e42d43cf8b20801f002c00081150036004400783790a1a002c7f880170fea02ec03380511ad60124755401b8022003c28c804101a608ea008c00f0002121c0088019905a02ac11d4011801a003c24380791ad5003e005800f0eca143424980c907dd) (q (ReplayFast.packedGroup 3 0x3404a800f150600240b080010dba007c4b9870f00160c6461982170026000a007c26b0035002e08383010015000e00189e08017364465b800b00560582005c361009a08e47214007808200166b3801d004d000e0058003000a28d405380350012019c00380150ba6098a002c003001203041b040038012000c01180190fe9000e0078003000a00240088691152635c401186330042114423787810ef61e6c6b492c122f5006616780110031008e79882cf0006477200cc0091ae2003c95c904c800b0064002800f0ce20b3c798896511f647743408023047608cc03a8f22804707d413e806a8033000c0078f2d1e62) (ReplayFast.packedGroup 0 0x1c0028017000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33576 : (runProg 6 (evenMask 217) (s33576,get4 s33576 0) p33576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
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
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h26 h32 h36 h44 h76 h82 h86 h88 h90 h96 h100 h102 h104 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33576 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R Z5400 u86 86),Z950,Z950⟩,⟨Z2019,(R (R Z6753 u18 18) u82 82),Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z7440,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4538 u32 32) u96 96) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,Z5820,Z1174,Z1174⟩,⟨Z2174,(R (R Z6913 u18 18) u82 82),Z2174,Z2174⟩,⟨(R u63 Z3127 63),Z7688,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R Z4894 u112 112),Z455,Z455⟩,⟨(R u26 Z1410 26),(R Z6159 u116 116),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2379 102),Z7126,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3263 127),(R Z7837 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z704,(R (R Z5127 u32 32) u96 96),Z704,Z704⟩,⟨(R u36 Z1772 36),Z6411,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2669,(R (R (R Z7224 u18 18) u82 82) u116 116),Z2669,Z2669⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4060 u76 76) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R (R (R Z5460 u32 32) u96 96) u112 112),Z979,Z979⟩,⟨Z2050,(R Z6822 u104 104),Z2050,Z2050⟩,⟨Z2992,(R (R Z7515 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u102 Z286 102),(R Z4680 u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1203 u32 32),Z5851,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u44 44),(R Z6987 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3198,(R Z7723 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z512,(R Z4924 u76 76),Z512,Z512⟩,⟨Z1481,(R (R Z6198 u18 18) u82 82),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7159,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3325⟩,⟨⟨Z722,(R Z5187 u112 112),Z722,Z722⟩,⟨(R u36 Z1830 36),(R Z6552 u44 44),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2774 u38 38),(R (R (R Z7241 u18 18) u82 82) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3706⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4212 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1046,(R (R Z5656 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2121,(R Z6849 u104 104),Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z7535 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z349,(R Z4764 u112 112),Z349,Z349⟩,⟨(R u26 Z1295 26),(R Z5976 u88 88),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R (R Z7046 u18 18) u82 82) u104 104),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3221,(R Z7753 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4955 u32 32) u76 76) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1509,(R (R Z6219 u18 18) u82 82),Z1509,Z1509⟩,⟨(R u113 Z2530 113),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R u79 Z746 79),(R (R Z5262 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1900 102),Z6608,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),(R (R (R Z7260 u18 18) u44 44) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩⟩,⟨⟨⟨Z173,(R Z4312 u86 86),Z173,Z173⟩,⟨Z1090,(R (R Z5736 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2154,(R Z6894 u104 104),Z2154,Z2154⟩,⟨(R Z3095 u44 44),Z7641,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4851 u32 32) u96 96),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1376,(R (R Z6036 u18 18) u82 82),Z1376,Z1376⟩,⟨Z2345,(R (R Z7090 u44 44) u88 88),Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R (R Z7777 u44 44) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5051 u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3542⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5316 u32 32) u86 86) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1969 102),(R Z6691 u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2877,(R (R (R Z7283 u18 18) u44 44) u82 82),Z2877,Z2877⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3980,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R (R Z5408 u86 86) u112 112),Z960,Z960⟩,⟨(R Z2027 u104 104),(R (R Z6760 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7502 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4543 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R Z5832 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2178,(R Z6943 u116 116),Z2178,Z2178⟩,⟨(R u127 Z3152 127),(R Z7694 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z472,(R Z4900 u112 112),Z472,Z472⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6174 u18 18) u82 82),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2383 102),Z7133,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),(R (R Z7843 u44 44) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z709,(R (R (R Z5144 u32 32) u96 96) u112 112),Z709,Z709⟩,⟨Z1811,Z6456,Z1811,Z1811⟩,⟨(R u113 Z2727 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩⟩,⟨⟨⟨Z35,(R (R (R Z4080 u32 32) u76 76) u96 96),Z35,Z35⟩,⟨Z989,Z5489,Z989,Z989⟩,⟨Z2089,Z6830,Z2089,Z2089⟩,⟨Z3003,(R (R Z7519 u88 88) u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z308 15),(R Z4718 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R Z5863 u112 112),Z1274,Z1274⟩,⟨Z2223,(R (R Z7017 u44 44) u104 104),Z2223,Z2223⟩,⟨Z3203,(R Z7730 u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z519 15),(R Z4931 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,(R (R Z6203 u18 18) u82 82),Z1492,Z1492⟩,⟨(R Z2476 u44 44),(R (R Z7164 u44 44) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3378⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5197 u32 32) u86 86) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6563,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R Z2779 u38 38),(R (R (R Z7245 u18 18) u82 82) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4264 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,(R (R Z5662 u32 32) u96 96),Z1065,Z1065⟩,⟨Z2131,(R (R Z6866 u104 104) u116 116),Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z369,(R (R Z4773 u32 32) u96 96),Z369,Z369⟩,⟨(R u26 Z1304 26),Z5999,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2295,(R (R (R Z7050 u18 18) u82 82) u116 116),Z2295,Z2295⟩,⟨Z3225,Z7757,Z3225,Z3225⟩⟩,⟨⟨Z618,(R (R (R Z5004 u32 32) u76 76) u96 96),Z618,Z618⟩,⟨(R u26 Z1519 26),(R (R (R Z6224 u18 18) u82 82) u116 116),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2535 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467⟩,⟨⟨(R u79 Z750 79),(R (R Z5266 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1907 102),(R Z6619 u116 116),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3771⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4426 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1101 u18 18),(R (R Z5741 u32 32) u96 96),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2162 u44 44),(R (R Z6901 u18 18) u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3101,(R Z7649 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4855 u32 32) u96 96) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,Z6079,Z1387,Z1387⟩,⟨Z2351,(R Z7094 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R (R Z7788 u44 44) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,Z5061,Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6364 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5365 u32 32) u86 86) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6720,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2884,(R (R (R Z7287 u18 18) u82 82) u116 116),Z2884,Z2884⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R Z5415 u86 86),Z966,Z966⟩,⟨(R u36 Z2036 36),(R Z6794 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2961,(R (R Z7507 u44 44) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4550 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1186,Z5836,Z1186,Z1186⟩,⟨Z2182,(R (R Z6952 u88 88) u104 104),Z2182,Z2182⟩,⟨(R u127 Z3163 127),(R Z7702 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z492,(R Z4906 u76 76),Z492,Z492⟩,⟨Z1447,(R (R Z6184 u18 18) u82 82),Z1447,Z1447⟩,⟨Z2393,(R Z7138 u104 104),Z2393,Z2393⟩,⟨(R u127 Z3291 127),(R Z7850 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z714,(R Z5168 u112 112),Z714,Z714⟩,⟨(R Z1815 u100 100),Z6535,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),(R (R (R Z7233 u18 18) u44 44) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4142,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5602 u32 32) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2108,(R Z6836 u116 116),Z2108,Z2108⟩,⟨(R Z3013 u90 90),(R (R Z7524 u88 88) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4734 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),(R Z5870 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,(R (R Z7038 u18 18) u82 82),Z2230,Z2230⟩,⟨Z3211,Z7737,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z550 79),(R Z4936 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R (R Z6208 u18 18) u82 82) u104 104),Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z7168,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3397⟩,⟨⟨(R u15 Z734 15),(R (R Z5204 u86 86) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1885,(R Z6576 u104 104),Z1885,Z1885⟩,⟨Z2790,(R (R (R Z7250 u18 18) u82 82) u104 104),Z2790,Z2790⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4271 u32 32) u86 86) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R Z5725 u32 32) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2136,Z6873,Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R (R Z7557 u44 44) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z377,(R (R (R Z4788 u32 32) u86 86) u96 96),Z377,Z377⟩,⟨Z1341,Z6008,Z1341,Z1341⟩,⟨Z2326,(R Z7075 u104 104),Z2326,Z2326⟩,⟨Z3229,(R Z7761 u44 44),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z6230 u18 18) u82 82),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R (R (R Z7197 u18 18) u44 44) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3510⟩,⟨⟨(R u79 Z754 79),Z5293,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1955 102),(R Z6656 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7273 u18 18) u44 44) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3810⟩⟩,⟨⟨⟨Z194,(R (R Z4472 u32 32) u96 96),Z194,Z194⟩,⟨Z1142,(R (R Z5746 u32 32) u96 96),Z1142,Z1142⟩,⟨Z2166,(R (R Z6905 u18 18) u82 82),Z2166,Z2166⟩,⟨Z3113,(R (R Z7668 u44 44) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z437 65),Z4876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R (R Z6104 u18 18) u82 82),Z1393,Z1393⟩,⟨Z2358,(R Z7111 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R Z7823 u44 44) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,Z5070,Z692,Z692⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6376 u88 88) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5369 u32 32) u86 86) u96 96) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7291 u18 18) u82 82) u116 116),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,(R (R Z5456 u32 32) u96 96),Z975,Z975⟩,⟨Z2040,(R (R Z6799 u88 88) u104 104),Z2040,Z2040⟩,⟨(R u26 Z2978 26),(R Z7511 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z275,Z4640,Z275,Z275⟩,⟨Z1194,Z5844,Z1194,Z1194⟩,⟨Z2187,(R Z6957 u88 88),Z2187,Z2187⟩,⟨Z3177,(R Z7714 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4917 u76 76) u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1473,(R (R Z6192 u18 18) u82 82),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7154 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨Z718,(R Z5183 u112 112),Z718,Z718⟩,⟨(R u36 Z1822 36),(R Z6544 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2745 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4174 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5640,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2113,(R Z6843 u44 44),Z2113,Z2113⟩,⟨(R Z3017 u90 90),(R (R Z7528 u88 88) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4757 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1289 26),Z5959,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2240,(R (R Z7042 u18 18) u82 82),Z2240,Z2240⟩,⟨Z3216,(R (R Z7749 u44 44) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4947 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1505 26),(R (R (R Z6214 u18 18) u44 44) u82 82),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2526 113),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨(R u79 Z742 79),(R (R Z5236 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1894 u38 38),Z6587,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2801 u86 86),(R (R (R Z7254 u18 18) u82 82) u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R Z4290 u86 86),Z141,Z141⟩,⟨Z1080,(R (R Z5731 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2144,(R Z6882 u116 116),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R (R Z7561 u88 88) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4796 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1369,(R Z6019 u116 116),Z1369,Z1369⟩,⟨Z2339,(R Z7085 u88 88),Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z7765,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5038 u76 76) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6311,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z7201 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3530⟩,⟨⟨(R u15 Z759 15),(R Z5307 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1959 102),(R Z6676 u44 44),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2866,(R (R (R Z7277 u18 18) u82 82) u104 104),Z2866,Z2866⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4528 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1155,(R (R Z5750 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2170,(R (R Z6909 u18 18) u82 82),Z2170,Z2170⟩,⟨(R Z3121 u116 116),Z7677,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1398 26),(R Z6144 u104 104),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2367,Z7117,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z7829 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,(R (R Z5084 u86 86) u112 112),Z696,Z696⟩,⟨(R u102 Z1756 102),(R Z6394 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2645 u116 116),(R (R Z7217 u18 18) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3620⟩,⟨⟨Z940,(R (R Z5393 u86 86) u112 112),Z940,Z940⟩,⟨Z2001,(R (R Z6749 u18 18) u82 82),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z7349,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z951,(R Z5401 u86 86),Z951,Z951⟩,⟨Z2022,(R (R Z6754 u18 18) u82 82),Z2022,Z2022⟩,⟨(R u113 Z2946 113),(R (R Z7469 u44 44) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4540 u32 32) u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z5824 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2175,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2175,Z2175⟩,⟨(R u63 Z3128 63),(R Z7690 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,Z4895,Z459,Z459⟩,⟨Z1414,Z6164,Z1414,Z1414⟩,⟨Z2380,(R Z7130 u104 104),Z2380,Z2380⟩,⟨Z3264,Z7838,Z3264,Z3264⟩⟩,⟨⟨Z705,(R (R Z5140 u32 32) u96 96),Z705,Z705⟩,⟨Z1808,(R Z6431 u44 44),Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R (R Z7225 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R (R Z5461 u32 32) u96 96),Z980,Z980⟩,⟨(R Z2054 u38 38),(R Z6824 u44 44),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2994,(R Z7516 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u102 Z288 102),(R Z4694 u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1235,(R Z5853 u112 112),Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z6990,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3199,(R (R Z7724 u44 44) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1482,(R (R Z6199 u18 18) u82 82),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7160 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3326⟩,⟨⟨Z723,Z5191,Z723,Z723⟩,⟨(R u36 Z1831 36),Z6553,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2776 u38 38),(R (R Z7242 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4254 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1048,(R (R Z5658 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2122,(R Z6851 u44 44),Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R (R Z7536 u88 88) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z353,Z4765,Z353,Z353⟩,⟨(R u26 Z1298 26),Z5984,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z7047 u18 18) u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3222,(R Z7754 u44 44),Z3222,Z3222⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4980 u32 32) u76 76) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R (R Z6220 u18 18) u82 82),Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R (R Z7186 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3462⟩,⟨⟨(R u79 Z747 79),(R (R Z5263 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),(R Z6611 u44 44),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩⟩,⟨⟨⟨Z179,(R (R Z4326 u32 32) u96 96),Z179,Z179⟩,⟨Z1091,(R (R Z5737 u32 32) u96 96),Z1091,Z1091⟩,⟨Z2155,(R Z6896 u44 44),Z2155,Z2155⟩,⟨(R Z3096 u44 44),Z7643,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4852 u32 32) u96 96),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1377,Z6043,Z1377,Z1377⟩,⟨Z2347,(R Z7091 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z7778 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R (R Z5053 u76 76) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6359 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3545⟩,⟨⟨(R u15 Z767 15),(R (R Z5323 u86 86) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1970 102),(R Z6703 u116 116),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2878,(R (R (R (R Z7284 u18 18) u44 44) u82 82) u116 116),Z2878,Z2878⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4000,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z5411 u86 86),Z961,Z961⟩,⟨(R Z2028 u104 104),(R (R (R Z6761 u18 18) u82 82) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7503 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,(R (R Z4544 u32 32) u96 96),Z244,Z244⟩,⟨Z1181,(R Z5833 u112 112),Z1181,Z1181⟩,⟨Z2179,(R Z6947 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3153 127),(R Z7698 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4902,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6176 u18 18) u82 82),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2384,(R Z7134 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z7845 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R (R Z5145 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1812 u100 100),Z6460,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4106 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,(R Z5495 u112 112),Z990,Z990⟩,⟨Z2095,(R Z6832 u104 104),Z2095,Z2095⟩,⟨Z3005,(R Z7520 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z309 15),(R Z4720 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,(R Z5864 u112 112),Z1277,Z1277⟩,⟨Z2224,(R Z7018 u104 104),Z2224,Z2224⟩,⟨Z3208,Z7732,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z524 15),(R Z4932 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1493,(R (R Z6204 u18 18) u82 82),Z1493,Z1493⟩,⟨(R Z2477 u44 44),(R Z7165 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3380⟩,⟨⟨(R u15 Z730 15),(R Z5200 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6564,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2781,(R (R Z7246 u18 18) u82 82),Z2781,Z2781⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4266 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),Z5688,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2133,(R Z6867 u104 104),Z2133,Z2133⟩,⟨(R u127 Z3049 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z372,Z4776,Z372,Z372⟩,⟨(R u26 Z1307 26),Z6000,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2300,(R (R Z7051 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3226,Z7758,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,(R (R Z6226 u18 18) u82 82),Z1520,Z1520⟩,⟨(R u113 Z2536 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3498⟩,⟨⟨(R u79 Z751 79),(R (R Z5267 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z6632 u104 104),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R (R Z7270 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4428 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1129,(R (R Z5742 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2163,(R (R Z6902 u18 18) u82 82),Z2163,Z2163⟩,⟨Z3107,Z7651,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4856 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,(R Z6083 u44 44),Z1389,Z1389⟩,⟨Z2352,Z7106,Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z7792,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,(R (R Z5062 u32 32) u96 96),Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6368 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7210 u18 18) u44 44) u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5366 u32 32) u86 86) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z6731 u18 18) u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7288 u18 18) u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R Z5416 u86 86),Z967,Z967⟩,⟨(R u36 Z2037 36),(R Z6795 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2965,(R Z7508 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4552 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1188,(R Z5839 u112 112),Z1188,Z1188⟩,⟨Z2183,(R (R Z6954 u44 44) u88 88),Z2183,Z2183⟩,⟨(R u127 Z3164 127),(R Z7705 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z503,(R (R (R Z4910 u32 32) u76 76) u96 96),Z503,Z503⟩,⟨Z1452,(R (R Z6186 u18 18) u82 82),Z1452,Z1452⟩,⟨(R u102 Z2394 102),(R Z7140 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3292 127)⟩,⟨⟨Z715,Z5169,Z715,Z715⟩,⟨Z1817,Z6536,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4146 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z5604 u32 32) u96 96) u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2109,Z6839,Z2109,Z2109⟩,⟨(R Z3014 u90 90),(R Z7525 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4735 u76 76) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),(R (R Z5886 u18 18) u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2236,(R (R (R Z7039 u18 18) u82 82) u88 88),Z2236,Z2236⟩,⟨Z3212,(R Z7738 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4937 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z6210 u18 18) u82 82),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z7169,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3432⟩,⟨⟨(R u15 Z735 15),(R Z5205 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1886,Z6579,Z1886,Z1886⟩,⟨(R u102 Z2791 102),(R (R Z7251 u18 18) u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4272 u32 32) u86 86) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R (R (R Z5728 u32 32) u96 96) u112 112),Z1075,Z1075⟩,⟨Z2141,(R (R Z6875 u44 44) u116 116),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z378,(R Z4791 u86 86),Z378,Z378⟩,⟨Z1356,(R Z6011 u44 44),Z1356,Z1356⟩,⟨Z2327,Z7078,Z2327,Z2327⟩,⟨(R u63 Z3233 63),(R Z7762 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6231 u18 18) u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2541,(R (R Z7198 u18 18) u82 82),Z2541,Z2541⟩,Z3517⟩,⟨⟨(R u79 Z755 79),Z5295,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1956 102),Z6659,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4498 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1150,(R (R (R Z5747 u32 32) u96 96) u112 112),Z1150,Z1150⟩,⟨Z2167,(R (R Z6906 u18 18) u82 82),Z2167,Z2167⟩,⟨Z3116,(R Z7669 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z440 65),Z4878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z6135,Z1394,Z1394⟩,⟨Z2360,Z7112,Z2360,Z2360⟩,⟨(R u127 Z3256 127),(R (R (R Z7824 u44 44) u104 104) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R (R (R Z5077 u32 32) u86 86) u96 96),Z693,Z693⟩,⟨Z1712,(R (R Z6383 u44 44) u88 88),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5370 u32 32) u86 86) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,Z6744,Z1978,Z1978⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7292 u18 18) u82 82),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R (R Z5457 u32 32) u96 96),Z976,Z976⟩,⟨(R u36 Z2047 36),(R (R Z6801 u44 44) u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u26 Z2981 26),(R Z7512 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4658 u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1195,(R Z5847 u112 112),Z1195,Z1195⟩,⟨Z2188,Z6972,Z2188,Z2188⟩,⟨Z3189,(R (R Z7715 u104 104) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4918 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R (R Z6194 u18 18) u82 82),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7155 u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3319⟩,⟨⟨Z719,Z5184,Z719,Z719⟩,⟨(R u36 Z1824 36),Z6547,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2750,(R (R Z7238 u18 18) u82 82),Z2750,Z2750⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4176 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z5643 u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2115,Z6844,Z2115,Z2115⟩,⟨Z3018,(R Z7530 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4760,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1291 26),Z5960,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2241,(R (R Z7043 u18 18) u82 82),Z2241,Z2241⟩,⟨Z3217,(R Z7750 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4948 u76 76) u86 86) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1506 26),(R (R (R Z6215 u18 18) u44 44) u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2527 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨(R u79 Z743 79),(R (R Z5247 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1896 u38 38),(R Z6591 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,(R (R Z7255 u18 18) u82 82),Z2806,Z2806⟩,Z3760⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4292 u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1084,(R (R Z5732 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2145,(R (R Z6884 u18 18) u82 82),Z2145,Z2145⟩,⟨Z3071,(R Z7562 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4802 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1370,Z6023,Z1370,Z1370⟩,⟨Z2342,(R Z7086 u88 88),Z2342,Z2342⟩,⟨(R u63 Z3239 63),(R Z7766 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5039 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6331 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3536⟩,⟨⟨(R u15 Z760 15),Z5310,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),(R (R Z6679 u44 44) u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2871,(R (R Z7279 u18 18) u82 82),Z2871,Z2871⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4532 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R (R Z5751 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2171,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2171,Z2171⟩,⟨(R Z3122 u116 116),(R (R Z7679 u44 44) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4885 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z6147,Z1404,Z1404⟩,⟨(R Z2369 u38 38),(R Z7121 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3260 127),(R (R Z7831 u104 104) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,(R Z5087 u86 86),Z697,Z697⟩,⟨(R Z1762 u100 100),(R Z6395 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2664 36),(R (R Z7218 u18 18) u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3632⟩,⟨⟨Z941,(R Z5394 u86 86),Z941,Z941⟩,⟨Z2002,(R (R (R Z6750 u18 18) u82 82) u88 88),Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R Z7399 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z952,(R Z5402 u86 86),Z952,Z952⟩,⟨(R Z2024 u104 104),(R (R (R Z6757 u18 18) u82 82) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R Z7482 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4541 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R Z5828 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2176,(R (R Z6915 u18 18) u82 82),Z2176,Z2176⟩,⟨(R u63 Z3140 63),(R Z7692 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4897,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1429,(R (R Z6170 u18 18) u82 82),Z1429,Z1429⟩,⟨Z2381,Z7131,Z2381,Z2381⟩,⟨(R u63 Z3265 63),Z7839,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z707,(R (R Z5141 u32 32) u96 96),Z707,Z707⟩,⟨Z1809,(R Z6432 u44 44),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R (R Z7226 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,(R (R Z5462 u32 32) u96 96),Z987,Z987⟩,⟨Z2083,(R Z6826 u116 116),Z2083,Z2083⟩,⟨Z2997,(R (R Z7517 u44 44) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u102 Z291 102),(R Z4696 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1236 26),(R Z5857 u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2217,Z6999,Z2217,Z2217⟩,⟨Z3200,(R Z7726 u44 44),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z517 15),(R Z4929 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1490,(R (R Z6200 u18 18) u82 82),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7162,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3372⟩,⟨⟨(R u15 Z726 15),(R Z5195 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1834 36),Z6555,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2777 u38 38),(R (R (R Z7243 u18 18) u44 44) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4256 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R (R (R Z5659 u32 32) u96 96) u112 112),Z1063,Z1063⟩,⟨Z2125,(R Z6853 u116 116),Z2125,Z2125⟩,⟨(R u63 Z3031 63),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z365,Z4767,Z365,Z365⟩,⟨(R u26 Z1300 26),Z5991,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z7048 u18 18) u44 44) u82 82),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3223,Z7755,Z3223,Z3223⟩⟩,⟨⟨(R Z590 u44 44),(R Z4988 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u26 Z1517 26),(R (R (R Z6222 u18 18) u82 82) u116 116),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2533 113),(R (R (R Z7188 u18 18) u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3463⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5264 u32 32) u96 96) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),(R Z6612 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),(R (R Z7263 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4328 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1092,(R (R (R Z5739 u32 32) u96 96) u112 112),Z1092,Z1092⟩,⟨Z2156,Z6897,Z2156,Z2156⟩,⟨(R Z3097 u44 44),(R Z7645 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z406,(R (R Z4853 u32 32) u96 96),Z406,Z406⟩,⟨Z1381,Z6063,Z1381,Z1381⟩,⟨Z2348,(R (R Z7092 u88 88) u116 116),Z2348,Z2348⟩,⟨(R u127 Z3249 127),(R (R Z7779 u104 104) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,(R Z5054 u76 76),Z676,Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6360 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3564⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5341 u32 32) u86 86) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6714 u18 18) u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2880,(R (R (R Z7285 u18 18) u44 44) u82 82),Z2880,Z2880⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4006 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,(R (R Z5412 u86 86) u112 112),Z964,Z964⟩,⟨Z2029,(R (R Z6762 u18 18) u82 82),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R (R Z7505 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,(R (R Z4546 u32 32) u96 96),Z247,Z247⟩,⟨Z1183,(R Z5834 u112 112),Z1183,Z1183⟩,⟨Z2180,(R Z6948 u88 88),Z2180,Z2180⟩,⟨(R u127 Z3154 127),(R Z7700 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4904 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z6178 u18 18) u82 82) u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u102 Z2391 102),Z7135,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3270 63),(R (R Z7847 u44 44) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z711,(R (R Z5146 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1813 u100 100),(R Z6474 u44 44),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2732 113),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4112 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u18 18),(R (R Z5600 u32 32) u96 96),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2104,(R Z6834 u44 44),Z2104,Z2104⟩,⟨Z3008,(R Z7521 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z320 15),Z4724,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,(R Z5865 u112 112),Z1280,Z1280⟩,⟨Z2225,(R Z7027 u44 44),Z2225,Z2225⟩,⟨Z3209,(R Z7734 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4933 u76 76) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1494,(R (R (R Z6206 u18 18) u82 82) u104 104),Z1494,Z1494⟩,⟨Z2478,(R Z7166 u44 44),Z2478,Z2478⟩,Z3394⟩,⟨⟨(R u15 Z731 15),(R Z5201 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6568,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u102 Z2782 102),(R (R Z7247 u18 18) u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4269 u32 32) u86 86) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R Z5689 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2134,(R Z6868 u104 104),Z2134,Z2134⟩,⟨(R u127 Z3050 127),(R Z7553 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z374,(R Z4780 u112 112),Z374,Z374⟩,⟨(R u26 Z1311 26),(R Z6004 u104 104),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2312,(R (R Z7052 u18 18) u82 82),Z2312,Z2312⟩,⟨Z3227,(R Z7759 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R (R Z6227 u18 18) u82 82),Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R (R Z7193 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3500⟩,⟨⟨(R u79 Z752 79),(R Z5288 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,(R (R Z6636 u44 44) u104 104),Z1913,Z1913⟩,⟨(R u127 Z2847 127),(R (R Z7271 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4460,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1130,(R (R (R Z5743 u32 32) u96 96) u112 112),Z1130,Z1130⟩,⟨Z2164,(R (R (R Z6903 u18 18) u82 82) u88 88),Z2164,Z2164⟩,⟨Z3109,(R Z7653 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4857 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R Z6091 u116 116),Z1390,Z1390⟩,⟨Z2354,Z7108,Z2354,Z2354⟩,⟨(R u127 Z3253 127),(R Z7812 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z5066,Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6372 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5367 u32 32) u86 86) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1975 102),Z6738,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7289 u18 18) u82 82),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4034 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5432 u32 32) u96 96),Z969,Z969⟩,⟨Z2038,(R Z6796 u88 88),Z2038,Z2038⟩,⟨Z2968,(R (R Z7509 u88 88) u116 116),Z2968,Z2968⟩⟩,⟨⟨(R Z272 u38 38),(R Z4634 u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1189,Z5840,Z1189,Z1189⟩,⟨Z2184,(R Z6955 u88 88),Z2184,Z2184⟩,⟨(R u127 Z3165 127),Z7708,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4913 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1470,(R (R Z6188 u18 18) u82 82),Z1470,Z1470⟩,⟨(R Z2397 u112 112),Z7141,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨Z716,(R Z5174 u112 112),Z716,Z716⟩,⟨(R u36 Z1819 36),Z6539,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4148 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5605 u32 32) u96 96),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2110,(R Z6841 u104 104),Z2110,Z2110⟩,⟨(R Z3015 u90 90),(R (R Z7526 u44 44) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),(R Z5943 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2237,(R (R Z7040 u18 18) u82 82),Z2237,Z2237⟩,⟨Z3214,Z7744,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z4941 u32 32) u76 76) u86 86) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z6211 u18 18) u82 82),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z7170 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3433⟩,⟨⟨(R u15 Z737 15),(R Z5206 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1892 u38 38),Z6580,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2793 102),(R (R (R Z7252 u18 18) u44 44) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4282 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1078,(R (R Z5729 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2142,Z6880,Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R (R Z7559 u44 44) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z380,(R Z4792 u86 86),Z380,Z380⟩,⟨Z1364,(R Z6012 u44 44),Z1364,Z1364⟩,⟨Z2328,(R Z7083 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3235 63),(R Z7763 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6232 u18 18) u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3521⟩,⟨⟨(R u79 Z757 79),Z5297,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1957 102),(R Z6663 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2855,(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),Z2855,Z2855⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1153,(R (R (R Z5748 u32 32) u96 96) u112 112),Z1153,Z1153⟩,⟨Z2168,(R (R Z6907 u18 18) u82 82),Z2168,Z2168⟩,⟨(R Z3118 u116 116),(R (R Z7670 u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4879 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1396 26),Z6136,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2361,Z7114,Z2361,Z2361⟩,⟨(R u127 Z3257 127),(R (R Z7825 u44 44) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z5081 u86 86),Z694,Z694⟩,⟨(R Z1737 u38 38),(R (R Z6384 u44 44) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨Z917,(R (R (R Z5371 u32 32) u86 86) u96 96),Z917,Z917⟩,⟨Z1990,(R Z6745 u116 116),Z1990,Z1990⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z7313 u88 88) u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4052 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,(R (R Z5458 u32 32) u96 96),Z977,Z977⟩,⟨(R u36 Z2048 36),(R (R Z6803 u88 88) u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u26 Z2984 26),(R Z7513 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4660 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1198,(R Z5849 u112 112),Z1198,Z1198⟩,⟨Z2189,(R Z6975 u104 104),Z2189,Z2189⟩,⟨Z3194,(R Z7716 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z510 u90 90),(R Z4920 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R (R Z6195 u18 18) u82 82),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7156 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3321⟩,⟨⟨Z720,Z5185,Z720,Z720⟩,⟨(R u36 Z1825 36),Z6548,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2753,(R (R Z7239 u18 18) u82 82),Z2753,Z2753⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4188,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5650,Z1023,Z1023⟩,⟨Z2116,(R Z6845 u116 116),Z2116,Z2116⟩,⟨(R u63 Z3019 63),(R (R Z7532 u88 88) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4761,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1292 26),(R (R Z5963 u18 18) u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2271,(R (R Z7044 u18 18) u82 82),Z2271,Z2271⟩,⟨Z3218,(R (R Z7751 u104 104) u116 116),Z3218,Z3218⟩⟩,⟨⟨Z579,(R (R Z4949 u76 76) u86 86),Z579,Z579⟩,⟨(R u26 Z1507 26),(R (R (R Z6216 u18 18) u44 44) u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2528 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩,⟨⟨(R u79 Z744 79),(R (R Z5260 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,Z6596,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R (R Z7256 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4298 u86 86) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1085,(R (R (R Z5734 u32 32) u96 96) u112 112),Z1085,Z1085⟩,⟨Z2146,(R Z6887 u88 88),Z2146,Z2146⟩,⟨Z3086,(R Z7563 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4827 u32 32) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1371,Z6031,Z1371,Z1371⟩,⟨Z2343,(R (R Z7088 u88 88) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3241 63),(R Z7767 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5047 u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6332 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R (R (R Z7203 u18 18) u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3538⟩,⟨⟨(R u15 Z762 15),Z5311,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1967 102),(R (R Z6680 u44 44) u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2872,(R (R Z7281 u18 18) u82 82),Z2872,Z2872⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4534 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R (R Z5752 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2172,(R (R Z6911 u18 18) u82 82),Z2172,Z2172⟩,⟨(R Z3123 u116 116),(R Z7681 u44 44),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1408 26),(R Z6151 u44 44),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2370 u38 38),(R Z7123 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3261 127),(R Z7833 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,(R (R Z5091 u32 32) u96 96),Z702,Z702⟩,⟨Z1765,(R Z6396 u88 88),Z1765,Z1765⟩,⟨(R u36 Z2666 36),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3635⟩,⟨⟨Z948,(R Z5398 u86 86),Z948,Z948⟩,⟨Z2015,(R (R Z6751 u18 18) u82 82),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R Z7400 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z953,(R (R Z5404 u86 86) u112 112),Z953,Z953⟩,⟨(R Z2025 u104 104),(R (R (R Z6759 u18 18) u44 44) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7501 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4542 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),Z5830,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2177,(R (R Z6916 u18 18) u82 82),Z2177,Z2177⟩,⟨(R u127 Z3151 127),Z7693,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4898 u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6172 u18 18) u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2382 102),(R Z7132 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),(R Z7841 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R (R Z5143 u32 32) u96 96),Z708,Z708⟩,⟨Z1810,(R Z6439 u116 116),Z1810,Z1810⟩,⟨(R u49 Z2719 49),(R (R Z7227 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R (R Z5463 u32 32) u96 96),Z988,Z988⟩,⟨Z2084,Z6829,Z2084,Z2084⟩,⟨Z3002,(R Z7518 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R Z294 u86 86),(R Z4710 u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1273,(R Z5859 u112 112),Z1273,Z1273⟩,⟨Z2219,Z7007,Z2219,Z2219⟩,⟨Z3201,Z7728,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z518 15),(R Z4930 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,(R (R Z6202 u18 18) u82 82),Z1491,Z1491⟩,⟨(R Z2475 u44 44),(R Z7163 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3375⟩,⟨⟨(R u15 Z727 15),(R Z5196 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1837 36),(R Z6559 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2778 u38 38),(R (R Z7244 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4262 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,(R (R Z5660 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2130,(R (R Z6864 u44 44) u104 104),Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z366,(R Z4768 u86 86),Z366,Z366⟩,⟨(R u26 Z1301 26),Z5995,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7049 u18 18) u82 82),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3224,(R Z7756 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4991 u32 32) u76 76) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1518 26),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2534 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3464⟩,⟨⟨(R u79 Z749 79),(R (R Z5265 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1906 102),Z6615,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),(R (R Z7264 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4354 u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1096,(R (R Z5740 u32 32) u96 96),Z1096,Z1096⟩,⟨(R Z2159 u44 44),Z6899,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3100,Z7646,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4854 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1382,Z6071,Z1382,Z1382⟩,⟨Z2349,(R Z7093 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3250 127),(R Z7787 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z680,(R Z5057 u86 86),Z680,Z680⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R (R Z7208 u18 18) u82 82) u88 88) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3566⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z5352 u32 32) u86 86) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6719,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2883,(R (R (R Z7286 u18 18) u44 44) u82 82),Z2883,Z2883⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4008 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z965,(R (R Z5414 u86 86) u112 112),Z965,Z965⟩,⟨(R u36 Z2035 36),(R (R Z6763 u18 18) u82 82),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2958 113),(R Z7506 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,(R (R Z4548 u32 32) u96 96),Z261,Z261⟩,⟨Z1185,Z5835,Z1185,Z1185⟩,⟨Z2181,(R Z6950 u88 88),Z2181,Z2181⟩,⟨(R u127 Z3162 127),Z7701,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4905 u76 76) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z6182 u18 18) u82 82),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2392 102),Z7136,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3272 63),(R Z7849 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z713,(R (R Z5147 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1814 u100 100),(R Z6476 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4126 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z5601 u32 32) u96 96),Z1004,Z1004⟩,⟨Z2107,Z6835,Z2107,Z2107⟩,⟨Z3012,(R Z7522 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z328 79),(R Z4733 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),Z5867,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,Z7032,Z2229,Z2229⟩,⟨Z3210,(R Z7736 u44 44),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z531 15),(R Z4934 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R (R (R Z6207 u18 18) u82 82) u104 104),Z1495,Z1495⟩,⟨(R Z2479 u44 44),(R Z7167 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3395⟩,⟨⟨(R u15 Z732 15),(R Z5202 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6572,Z1871,Z1871⟩,⟨(R u102 Z2787 102),(R (R Z7248 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4270 u32 32) u86 86) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R Z5694 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,Z6870,Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z7556 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z375,Z4781,Z375,Z375⟩,⟨(R u26 (R Z1314 u18 18) 26),Z6007,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2318,Z7070,Z2318,Z2318⟩,⟨Z3228,(R (R Z7760 u44 44) u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5008 u32 32) u76 76) u96 96) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z6228 u18 18) u82 82),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2538 113),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3501⟩,⟨⟨(R u79 Z753 79),Z5289,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,(R Z6655 u44 44),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4470 u32 32) u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1135,(R (R Z5744 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2165,(R (R Z6904 u18 18) u82 82),Z2165,Z2165⟩,⟨Z3110,(R Z7657 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4858 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R (R Z6102 u18 18) u82 82),Z1392,Z1392⟩,⟨Z2355,Z7110,Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z7819 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,Z5068,Z691,Z691⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6374 u88 88) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R (R (R Z7212 u18 18) u82 82) u88 88) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5368 u32 32) u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6741 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z7290 u18 18) u82 82) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R (R Z5443 u32 32) u96 96),Z970,Z970⟩,⟨Z2039,(R Z6797 u88 88),Z2039,Z2039⟩,⟨Z2977,(R Z7510 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z273 u38 38),Z4638,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1192,(R Z5843 u112 112),Z1192,Z1192⟩,⟨Z2185,(R (R Z6956 u88 88) u116 116),Z2185,Z2185⟩,⟨(R u127 Z3166 127),(R (R Z7713 u44 44) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4916 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1471,(R (R Z6190 u18 18) u82 82),Z1471,Z1471⟩,⟨Z2401,(R (R Z7153 u44 44) u104 104),Z2401,Z2401⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z717,Z5175,Z717,Z717⟩,⟨(R u36 Z1821 36),Z6540,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2744 113),(R (R Z7236 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4160,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z5606 u32 32) u96 96),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2112,Z6842,Z2112,Z2112⟩,⟨(R Z3016 u90 90),(R Z7527 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4744 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,Z5955,Z1287,Z1287⟩,⟨Z2238,(R (R Z7041 u18 18) u82 82),Z2238,Z2238⟩,⟨Z3215,(R Z7748 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4945 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z6212 u18 18) u82 82),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z7171 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3434⟩,⟨⟨(R u15 Z741 15),(R (R Z5211 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1893 u38 38),(R Z6584 u44 44),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z7253 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4284 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1079,(R (R Z5730 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2143,(R Z6881 u116 116),Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R (R Z7560 u44 44) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,(R (R Z4795 u86 86) u112 112),Z390,Z390⟩,⟨Z1366,Z6015,Z1366,Z1366⟩,⟨Z2338,(R Z7084 u88 88),Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z7764,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5035 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z6256,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2543 49),(R (R Z7200 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3524⟩,⟨⟨Z758,Z5304,Z758,Z758⟩,⟨(R u102 Z1958 102),(R Z6675 u44 44),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2859,(R (R (R Z7276 u18 18) u82 82) u104 104),Z2859,Z2859⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4524 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1154,(R (R (R Z5749 u32 32) u96 96) u112 112),Z1154,Z1154⟩,⟨Z2169,(R (R Z6908 u18 18) u82 82),Z2169,Z2169⟩,⟨(R Z3119 u116 116),(R Z7671 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1397 26),Z6139,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2364,Z7116,Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R (R Z7826 u44 44) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R Z5083 u86 86),Z695,Z695⟩,⟨(R u102 Z1755 102),(R Z6386 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2636 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨Z922,(R (R (R Z5372 u32 32) u86 86) u96 96),Z922,Z922⟩,⟨Z1998,(R (R Z6748 u18 18) u82 82),Z1998,Z1998⟩,⟨Z2912,(R Z7346 u104 104),Z2912,Z2912⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4058 u76 76) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,(R (R Z5459 u32 32) u96 96),Z978,Z978⟩,⟨(R u36 Z2049 36),Z6819,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2986,(R Z7514 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z284,(R Z4678 u112 112),Z284,Z284⟩,⟨Z1201,Z5850,Z1201,Z1201⟩,⟨(R Z2211 u44 44),(R Z6985 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3196,(R Z7717 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4921 u76 76) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1480,(R (R Z6196 u18 18) u82 82),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7158 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨Z721,Z5186,Z721,Z721⟩,⟨(R u36 Z1828 36),(R Z6551 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2768,(R (R Z7240 u18 18) u82 82),Z2768,Z2768⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4210 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5655 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2119,Z6847,Z2119,Z2119⟩,⟨(R u63 Z3023 63),(R (R Z7534 u44 44) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4763,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1294 26),(R (R Z5964 u18 18) u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7045 u18 18) u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3220,(R Z7752 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4950 u76 76) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1508,(R (R Z6218 u18 18) u82 82),Z1508,Z1508⟩,⟨(R u113 Z2529 113),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨(R u79 Z745 79),(R (R Z5261 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1899 102),Z6607,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4310 u86 86),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1086,(R (R Z5735 u32 32) u96 96),Z1086,Z1086⟩,⟨Z2153,Z6889,Z2153,Z2153⟩,⟨(R Z3094 u44 44),Z7584,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4838 u32 32) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1375,(R (R Z6034 u18 18) u82 82),Z1375,Z1375⟩,⟨Z2344,(R Z7089 u88 88),Z2344,Z2344⟩,⟨(R u63 Z3242 63),Z7772,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5050 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6339 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3540⟩,⟨⟨(R u15 Z763 15),(R Z5314 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1968 102),(R Z6684 u44 44),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2875,(R (R Z7282 u18 18) u82 82),Z2875,Z2875⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4536 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1171,(R Z5819 u112 112),Z1171,Z1171⟩,⟨Z2173,(R (R (R Z6912 u18 18) u44 44) u82 82),Z2173,Z2173⟩,⟨Z3124,(R Z7685 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4891,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1409 26),(R Z6152 u44 44),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2373 u38 38),(R Z7125 u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3262 127),(R Z7835 u44 44),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z703,(R (R Z5116 u32 32) u96 96),Z703,Z703⟩,⟨(R u36 Z1770 36),(R Z6398 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2667 36),(R (R (R Z7222 u18 18) u44 44) u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3637⟩,⟨⟨Z949,(R (R Z5399 u86 86) u112 112),Z949,Z949⟩,⟨Z2016,(R (R Z6752 u18 18) u82 82),Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R (R Z7406 u44 44) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33576 ok33576)
