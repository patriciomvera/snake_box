import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s22005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918839888039215168) (lf 57349) (lf 57349)) (node (lf 11289668611578937106450) (lf 136352327729216) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 104576584825608357357961242) (lf 1044957723861254236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 8560280149878373056580) (lf 2105535) (lf 2105535))) (node (node (lf 13624270987) (lf 1135039058432458864) (lf 13624270987) (lf 13624270987)) (node (lf 103916399648923) (lf 1080983764853276756) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 765693304271880212) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 14563860629) (lf 13825065000) (lf 14563860629) (lf 14563860629)) (node (lf 125357547602052) (lf 891817740720455718) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016824881924623630630956) (lf 9002812839971183280166) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244397)) (node (node (lf 127005875364007) (lf 136347495596076) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096273) (lf 127558314950712) (lf 7584096273) (lf 7584096273)) (node (lf 16712130775) (lf 9003001997752602951730) (lf 16712130775) (lf 16712130775)) (lf 1335340))) (node (node (node (lf 1597575) (lf 1597524) (lf 1597575) (lf 1597575)) (node (lf 3557187605) (lf 117661569302606) (lf 3557187605) (lf 3557187605)) (node (lf 68725718605909) (lf 6272640657369000624136) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034785) (lf 9003002015344788996178) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892722831) (lf 837748701165731856) (lf 13892722831) (lf 13892722831)) (node (lf 68723570860085) (lf 105012487716872) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 945837291111645204) (lf 16443547845) (lf 16443547845)) (lf 3440961)) (node (node (lf 12550627467) (lf 1135020364117164072) (lf 12550627467) (lf 12550627467)) (node (lf 58829174300683) (lf 860285396771553322) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 891803992932794406) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869)) (node (node (lf 57728185999369) (lf 819754093865517108) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933972369429) (lf 105015977803836) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554777) (lf 1098986069003108408) (lf 136905775554777) (lf 136905775554777)) (lf 918841538044854318))) (node (node (node (lf 1613957) (lf 1080976071694614604) (lf 1613957) (lf 1613957)) (node (lf 134152566751380) (lf 136354072559706) (lf 134152566751380) (lf 134152566751380)) (node (lf 794719) (lf 801715504221143048) (lf 794719) (lf 794719)) (lf 3195139)) (node (node (lf 10134659219) (lf 1008885487811330064) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 860280997248581652) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 7748515297854340235284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342667)) (node (node (lf 221199) (lf 981883680853491756) (lf 221199) (lf 221199)) (node (lf 7315497035) (lf 1099000916034355242) (lf 7315497035) (lf 7315497035)) (node (lf 16577880275) (lf 7453331375972059414570) (lf 16577880275) (lf 16577880275)) (lf 918841536031588368)) (node (node (lf 8633913991695749628042) (lf 9298077846437966217268) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 1099000917779185732) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 7453367414664683094076) (lf 16980599003) (lf 16980599003)) (lf 1008905283517022260))) (node (node (node (lf 13356032135) (lf 131954482479188) (lf 13356032135) (lf 13356032135)) (node (lf 31339772813353) (lf 9298276018015710412876) (lf 31339772813353) (lf 31339772813353)) (node (lf 942181) (lf 891787500258377736) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 1243039680132456452) (lf 864790088797028392) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 614467) (lf 990896931314827284) (lf 614467) (lf 614467)) (node (lf 136355549880548) (lf 9002983966861419020308) (lf 136355549880548) (lf 136355549880548)) (lf 3408225)) (node (node (lf 1400995) (lf 13690830892) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 122607492759602) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641320629) (lf 972870985248866346) (lf 136905641320629) (lf 136905641320629)) (lf 102265520603176)) (node (node (lf 131403384971407) (lf 131953610063926) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 972892981051457618) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 1044938474891575356) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 864793393975787578)))) (node (node (node (node (lf 90119) (lf 107215269298240) (lf 90119) (lf 90119)) (node (lf 100617462112403) (lf 1008911876090396736) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003542139083) (lf 127556167499880) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 9003056050843736145988) (lf 2056383) (lf 2056383))) (node (node (lf 1187979) (lf 79170474672144) (lf 1187979) (lf 1187979)) (node (lf 102816351084699) (lf 1135039055815114836) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 801722101290909716) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 14496743572) (lf 15033172008) (lf 14496743572) (lf 14496743572)) (node (lf 12027736546106338197510) (lf 945860936248999974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 1044926379994841126) (lf 7584211023) (lf 7584211023)) (lf 3539315)) (node (node (lf 1035927981531652258) (lf 1135026961187029036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63227757764691) (lf 134155384815672) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577650871) (lf 891816085010481208) (lf 16577650871) (lf 16577650871)) (lf 117660831105068))) (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 3825639445) (lf 136353267253326) (lf 3825639445) (lf 3825639445)) (node (lf 68725987057741) (lf 7305658325498614562824) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050873) (lf 1044956067077619804) (lf 17249050873) (lf 17249050873))) (node (node (lf 13892706439) (lf 113259361976336) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311917) (lf 1004411577682149384) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 1098959680723943444) (lf 7047274567) (lf 7047274567)) (lf 3178821)) (node (node (lf 12684845205) (lf 1008923970718318632) (lf 12684845205) (lf 12684845205)) (node (lf 120410416455883) (lf 860290894329774122) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194345) (lf 9003001991155533185062) (lf 16175194345) (lf 16175194345)) (lf 3359103)) (node (node (lf 58827026571307) (lf 864790090139303988) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327135158341) (lf 891820491177246788) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238745) (lf 111057922768952) (lf 136905641238745) (lf 136905641238745)) (lf 981891932828155950))) (node (node (node (lf 2617319431) (lf 113262784577614) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 136355548954736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 972852292208754696) (lf 1843423) (lf 1843423)) (lf 3293443)) (node (node (lf 12013723795) (lf 9298140877041540218896) (lf 12013723795) (lf 12013723795)) (node (lf 1564855) (lf 105013293023252) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820840) (lf 882786898073387028) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342673)) (node (node (lf 1269903) (lf 12214255660) (lf 1269903) (lf 1269903)) (node (lf 6241755205) (lf 1004406082942500914) (lf 6241755205) (lf 6241755205)) (node (lf 16309182643) (lf 846770195682263082) (lf 16309182643) (lf 16309182643)) (lf 963877532305375248)) (node (node (lf 7315365933) (lf 8265069185507607035956) (lf 7315365933) (lf 7315365933)) (node (lf 103367511432038939215151126) (lf 1004423676470984774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 891816087560699964) (lf 16846250203) (lf 16846250203)) (lf 1135014320561684532))) (node (node (node (lf 1188959098322862084) (lf 1008923977362178134) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 66524279136297) (lf 1135020364117213262) (lf 66524279136297) (lf 66524279136297)) (node (lf 13060808272824844976194) (lf 8560262102494514708488) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3195173)) (node (node (lf 1482901) (lf 864791188308672552) (lf 1482901) (lf 1482901)) (node (lf 1663171) (lf 105013293449236) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1044916484659019796) (lf 7181262891) (lf 7181262891)) (lf 3162467)) (node (node (lf 1315106070263595048) (lf 15033172012) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 1071978770998050958) (lf 122608163455032) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 9003056036550084984874) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 113260637044776)) (node (node (lf 16174817455) (lf 131953878499386) (lf 16174817455) (lf 16174817455)) (node (lf 66526963769431) (lf 1044957723190165586) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664395965) (lf 891820485607211076) (lf 139104664395965) (lf 139104664395965)) (lf 918841538850160698)))) (node (node (node (node (lf 1106053) (lf 1080969474624847936) (lf 1106053) (lf 1106053)) (node (lf 6863008549520194945170) (lf 13690896460) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675162) (lf 134153237332076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 1044943972449714246) (lf 1958111) (lf 1958111))) (node (node (lf 1679505) (lf 927820693310373904) (lf 1679505) (lf 1679505)) (node (lf 9224227824150620029082) (lf 8855446081551400173658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 860261) (lf 8117369114535909539860) (lf 860261) (lf 860261)) (lf 3277113)) (node (node (lf 3959644179) (lf 112155823800360) (lf 3959644179) (lf 3959644179)) (node (lf 963883583311200390) (lf 990896932522786854) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 8560136018197622521894) (lf 16175194343) (lf 16175194343)) (lf 3252619)) (node (node (lf 3825541159) (lf 6862999539014284247086) (lf 3825541159) (lf 3825541159)) (node (lf 1089990970954113218) (lf 1004413780195098684) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 1044938474622779448) (lf 66528306077753) (lf 66528306077753)) (lf 123158389325868))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (node (lf 7852171285) (lf 16107044948) (lf 7852171285) (lf 7852171285)) (node (lf 14832853197) (lf 747672312182259720) (lf 14832853197) (lf 14832853197)) (lf 17249018097)) (node (node (lf 1224996691971784712) (lf 131951059927056) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16980091067) (lf 1004423672310235144) (lf 16980091067) (lf 16980091067)) (node (lf 16577798375) (lf 7748479269057321205780) (lf 16577798375) (lf 16577798375)) (lf 3293509)) (node (node (lf 1548437) (lf 1117024657037197352) (lf 1548437) (lf 1548437)) (node (lf 120410416439435) (lf 1004411579963850794) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 846770192461004842) (lf 7852679251) (lf 7852679251)) (lf 3506559)) (node (node (lf 10994736881380184383498) (lf 12080283700) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 64327672078421) (lf 1004418178778546244) (lf 64327672078421) (lf 64327672078421)) (node (lf 1121531563521933528) (lf 1044953867785797688) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 878301994975412276))) (node (node (node (lf 9597689991) (lf 1008919579315667022) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418983) (lf 1008918473160163404) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 8560136001704948105224) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 14161436819) (lf 105557411594280) (lf 14161436819) (lf 14161436819)) (node (lf 96718788228421268288241696) (lf 882810540257738772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028456) (lf 7748542319452104507412) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3211609)) (node (node (lf 1564823) (lf 864793387331960876) (lf 1564823) (lf 1564823)) (node (lf 13758980293) (lf 1004413779524010034) (lf 13758980293) (lf 13758980293)) (node (lf 66528305913909) (lf 8560172049193664806954) (lf 66528305913909) (lf 66528305913909)) (lf 1080953530431176720)) (node (node (lf 11142328850567594819598) (lf 1135006070466052148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415303) (lf 1004418179181199434) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 8117513251714218213436) (lf 2072701) (lf 2072701)) (lf 927848737836482614))) (node (node (node (lf 1188972292932182020) (lf 1008926176385433690) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 66524816023593) (lf 8855419053356566134862) (lf 66524816023593) (lf 66524816023593)) (node (lf 1876163) (lf 1098953083654602760) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 1237139) (lf 12482723880) (lf 1237139) (lf 1237139)) (node (lf 46734412128261) (lf 860280998456541222) (lf 46734412128261) (lf 46734412128261)) (node (lf 16846250155) (lf 6936741474914936373286) (lf 16846250155) (lf 16846250155)) (lf 3309923)) (node (node (lf 1368103) (lf 112155823800364) (lf 1368103) (lf 1368103)) (node (lf 7583948877) (lf 111063492804664) (lf 7583948877) (lf 7583948877)) (node (lf 1135041812513980596) (lf 8117414167024857743410) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 131952334995496)) (node (node (lf 16107700398) (lf 927843783457488954) (lf 16107700398) (lf 16107700398)) (node (lf 15101272279) (lf 990910678095855704) (lf 15101272279) (lf 15101272279)) (node (lf 1139548161054572732) (lf 909834884116725828) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 107214866645050)))) (node (node (node (node (lf 1597573) (lf 13691543628) (lf 1597573) (lf 1597573)) (node (lf 8929061901273685835922) (lf 131955086458956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 7231790284410349322248) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067577) (lf 1044946171472969802) (lf 8658067577) (lf 8658067577))) (node (node (lf 5301985295) (lf 98965710602256) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026805) (lf 860278797419986952) (lf 35738222026805) (lf 35738222026805)) (node (lf 958565) (lf 846758097833099284) (lf 958565) (lf 958565)) (lf 3522875)) (node (node (lf 1269899) (lf 113255335444520) (lf 1269899) (lf 1269899)) (node (lf 1663051) (lf 105014501408806) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 7453367402570055188518) (lf 16040943791) (lf 16040943791)) (lf 3539321)) (node (node (lf 57727112241161) (lf 6863008549512073887796) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 1004421476776607804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 945863679390810168) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 878300895061114926))) (node (node (node (lf 1122437) (lf 963882483530252364) (lf 1122437) (lf 1122437)) (node (lf 134702322573461) (lf 131955757547606) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980386013) (lf 7305676339897124077576) (lf 16980386013) (lf 16980386013)) (lf 17248952513)) (node (node (lf 3422724115) (lf 9298077826646756917264) (lf 3422724115) (lf 3422724115)) (node (lf 16980091061) (lf 1098983321566609416) (lf 16980091061) (lf 16980091061)) (node (lf 16040911015) (lf 846758101054357524) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 120958896783508) (lf 837768490630152236) (lf 120958896783508) (lf 120958896783508)) (node (lf 8634058124478159274122) (lf 990896932791222314) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 93465736577066) (lf 16577896691) (lf 16577896691)) (lf 864780748316999696)) (node (node (lf 837765199679471754) (lf 138550545711156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327403610133) (lf 1044957722250641476) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615675) (lf 1098999263142838328) (lf 8389615675) (lf 8389615675)) (lf 918841538447507508))) (node (node (node (lf 11208351879) (lf 117660831105108) (lf 11208351879) (lf 11208351879)) (node (lf 1107989974220161174) (lf 8265123241897275113548) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1153045214564942040) (lf 7748515291257270468616) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178773)) (node (node (lf 1243039678052057092) (lf 138546786959400) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140750441922748) (lf 945860935041040404) (lf 140750441922748) (lf 140750441922748)) (node (lf 1117024664621465828) (lf 8560235087493820203028) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490139)) (node (node (lf 4362346513) (lf 1135009369000722476) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 1004423675128807474) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 891806191956049962) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 10939105320)) (node (node (lf 11745419407) (lf 9298167918430513791028) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571270) (lf 111063493083210) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68726792364093) (lf 9002983988851651575868) (lf 68726792364093) (lf 68726792364093)) (lf 1008913531129298998))) (node (node (node (lf 1269899) (lf 1080987068958376032) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550665770) (lf 9298239990318203011150) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892547) (lf 7231871355800711905300) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 12282159251) (lf 1008911876090232872) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 122606687027238) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 8560054953404329705510) (lf 68727060930605) (lf 68727060930605)) (lf 3309929)) (node (node (lf 10847144912193109426215) (lf 113255335444524) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7583948817) (lf 118760074313784) (lf 7583948817) (lf 7583948817)) (node (lf 8121147447) (lf 9002902918560800620594) (lf 8121147447) (lf 8121147447)) (lf 107214463729708)) (node (node (lf 16107700368) (lf 113262583201856) (lf 16107700368) (lf 16107700368)) (node (lf 1794139) (lf 122610042896472) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 8560235113882099269700) (lf 2105595) (lf 2105595)) (lf 1080966176089964602))))) (node (node (node (node (node (lf 90117) (lf 918841539252813888) (lf 90117) (lf 90117)) (node (lf 11289920813158069854226) (lf 138551351017536) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 104576584825608357357895706) (lf 122610311331932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 990899677409542212) (lf 2056439) (lf 2056439))) (node (node (lf 11476885643) (lf 1135039060579942512) (lf 11476885643) (lf 11476885643)) (node (lf 138001394393267) (lf 1135026961187029076) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 6936741465019331723284) (lf 1990851) (lf 1990851)) (lf 3277107)) (node (node (lf 14563860617) (lf 688168) (lf 14563860617) (lf 14563860617)) (node (lf 1026932878448541828) (lf 1004411579695415334) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110016382146554406048989228) (lf 846767993437749286) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260781)) (node (node (lf 127005338427527) (lf 138546787287084) (lf 127005338427527) (lf 127005338427527)) (node (lf 1513271052682756112) (lf 12818677816) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16712130743) (lf 9003056040948131495986) (lf 16712130743) (lf 16712130743)) (lf 1597484))) (node (node (node (lf 1204363) (lf 14362894422) (lf 1204363) (lf 1204363)) (node (lf 7852171315) (lf 119860592590926) (lf 7852171315) (lf 7852171315)) (node (lf 68725718605901) (lf 747672308692598792) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034753) (lf 9003056058540317540434) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745222795) (lf 105562780467216) (lf 11745222795) (lf 11745222795)) (node (lf 68723570860077) (lf 122604673761288) (lf 68723570860077) (lf 68723570860077)) (node (lf 134155989721284) (lf 990873288056438804) (lf 134155989721284) (lf 134155989721284)) (lf 3506497)) (node (node (lf 14698111115) (lf 119852807913512) (lf 14698111115) (lf 14698111115)) (node (lf 99740291179273090748661770) (lf 1004400584847409194) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 909818391442309158) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 10920940896786378440712) (lf 837768492375031860) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 51132995625029) (lf 122608163848252) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456473) (lf 972886377069330488) (lf 136905775456473) (lf 136905775456473)) (lf 927848737299611694))) (node (node (node (lf 13221666949) (lf 1080976073842098252) (lf 13221666949) (lf 13221666949)) (node (lf 1098981675319574676) (lf 131956428636256) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778331) (lf 9002812823478508863496) (lf 778331) (lf 778331)) (lf 3219847)) (node (node (lf 10403094675) (lf 1080943082922999824) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 1004396185324437524) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 7969876226739257507860) (lf 1908841) (lf 1908841)) (lf 3178833)) (node (node (lf 778267) (lf 1008905279020367916) (lf 778267) (lf 778267)) (node (lf 51132458688581) (lf 105015306289202) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880243) (lf 7969840210036866383914) (lf 16577880243) (lf 16577880243)) (lf 927831143100301328)) (node (node (lf 4094009387) (lf 927840484922605620) (lf 4094009387) (lf 4094009387)) (node (lf 48934106587207) (lf 1004413780866187334) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 8117450201319434911804) (lf 16980598971) (lf 16980598971)) (lf 1080962877555081268))) (node (node (node (lf 7305658333200028598407) (lf 136352529055828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279136309) (lf 981897974504915022) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 7969903241739952013320) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 1220755) (lf 12080021544) (lf 1220755) (lf 1220755)) (node (lf 680003) (lf 1004423673115541524) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 8560280123490093989908) (lf 1925227) (lf 1925227)) (lf 3440993)) (node (node (lf 1466531) (lf 13825065004) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 1098983324385181746) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028069) (lf 990885383758381098) (lf 139104933028069) (lf 139104933028069)) (lf 1335336)) (node (node (lf 131403384938639) (lf 136351656640566) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 1004421478253002834) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 9003056046445689634876) (lf 139105067245789) (lf 139105067245789)) (lf 12483584058)))) (node (node (node (node (lf 155655) (lf 981890282822516800) (lf 155655) (lf 155655)) (node (lf 133602945179827) (lf 1135012667535818816) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 127558314983528) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023663) (lf 1098986069003436100) (lf 2023663) (lf 2023663))) (node (node (lf 1679499) (lf 981863889644093456) (lf 1679499) (lf 1679499)) (node (lf 138001260109979) (lf 8265123247394833252438) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 6936777493816350752788) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 14496743560) (lf 16107044904) (lf 14496743560) (lf 14496743560)) (node (lf 12027736550504384708614) (lf 1004418176765280294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 91266713321510) (lf 7584210991) (lf 7584210991)) (lf 3277173)) (node (node (lf 1035923583015338118) (lf 1080987063388209196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026200147) (lf 882810542942093372) (lf 63228026200147) (lf 63228026200147)) (node (lf 9150697582724241866934) (lf 909830483788398648) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 119859854393388))) (node (node (node (lf 7158066364012550996100) (lf 16107462768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852204085) (lf 138552290541646) (lf 7852204085) (lf 7852204085)) (node (lf 68725718556749) (lf 7453232278088559411208) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050865) (lf 1098999263142969436) (lf 17249050865) (lf 17249050865))) (node (node (lf 13892968591) (lf 9664364560) (lf 13892968591) (lf 13892968591)) (node (lf 68723570810925) (lf 1004413776705437704) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274535) (lf 7231970434992514236436) (lf 7047274535) (lf 7047274535)) (lf 3195205)) (node (node (lf 1548443) (lf 1117010363385823272) (lf 1548443) (lf 1548443)) (node (lf 113813212455051) (lf 882810541734133802) (lf 113813212455051) (lf 113813212455051)) (node (lf 17248952553) (lf 1044926380263669798) (lf 17248952553) (lf 17248952553)) (lf 3383707)) (node (node (lf 58827831877675) (lf 8265006135112823734324) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734814781461) (lf 1004411581708681284) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185305) (lf 990907372917112888) (lf 141303956185305) (lf 141303956185305)) (lf 1008913530592428078))) (node (node (node (lf 4764803079) (lf 963883583041880142) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1044909887320424456) (lf 1827035) (lf 1827035)) (lf 3326211)) (node (node (lf 14161207443) (lf 9298167898639304491024) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 122605479067668) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 9002893894868871446548) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408215)) (node (node (lf 1564827) (lf 100061195714604) (lf 1564827) (lf 1564827)) (node (lf 7315497029) (lf 882810542271004722) (lf 7315497029) (lf 7315497029)) (node (lf 9224480056519836713138) (lf 9002857878166480322602) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 981891930814890000)) (node (node (lf 1351139265865949226) (lf 963869282075836468) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 103367511432038939215052822) (lf 1044957722384859206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 8117477222917199183932) (lf 16846250171) (lf 16846250171)) (lf 837769597188259894))) (node (node (node (lf 9740061023700435124228) (lf 1080981571400237142) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953542185) (lf 8043744299713359953998) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892581) (lf 972852293551194120) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 12147925125) (lf 12214255656) (lf 12147925125) (lf 12147925125)) (node (lf 1728707) (lf 122605479493652) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 9003056024455457079316) (lf 16040943819) (lf 16040943819)) (lf 3195235)) (node (node (lf 1315106069726691332) (lf 16107044908) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1071978770998018190) (lf 107764957872184) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298276040563618513076) (lf 846774590507515954) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 13086916648)) (node (node (lf 16174669969) (lf 136351925076026) (lf 16174669969) (lf 16174669969)) (node (lf 66526963769429) (lf 122609640243282) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060609606975708) (lf 9002902928456405270596) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 927843788759089210)))) (node (node (node (node (lf 1138821) (lf 1080969471201927232) (lf 1138821) (lf 1138821)) (node (lf 8929061901273753084066) (lf 117661435084876) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029609626) (lf 134155384815724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 8117513259410799607882) (lf 1958079) (lf 1958079))) (node (node (lf 1679493) (lf 79170474704912) (lf 1679493) (lf 1679493)) (node (lf 9224227824150619963546) (lf 9298167939321234718810) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 8560090972305744085012) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 3959644171) (lf 981896874993221672) (lf 3959644171) (lf 3959644171)) (node (lf 1035941177349128326) (lf 1004423674323501094) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 846767996659007526) (lf 16175194319) (lf 16175194319)) (lf 3375481)) (node (node (lf 2751782921) (lf 810743596075876398) (lf 2751782921) (lf 2751782921)) (node (lf 981902380672499858) (lf 945860937725395004) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305946681) (lf 103361341259832) (lf 66528305946681) (lf 66528305946681)) (lf 131952334995500))) (node (node (node (lf 172037) (lf 927853684363739212) (lf 172037) (lf 172037)) (node (lf 93091568025198314593337364) (lf 16643981396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353243) (lf 765686707202113544) (lf 16980353243) (lf 16980353243)) (lf 17249018081)) (node (node (lf 1187983) (lf 136349106503696) (lf 1187983) (lf 1187983)) (node (lf 12953559221) (lf 1044957718224109576) (lf 12953559221) (lf 12953559221)) (node (lf 15638257863) (lf 7969840197942238478356) (lf 15638257863) (lf 15638257863)) (lf 3342661)) (node (node (lf 1810581) (lf 11677319212) (lf 1810581) (lf 1810581)) (node (lf 8043708269824413548682) (lf 909832139498405930) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 882798990016839722) (lf 7852679219) (lf 7852679219)) (lf 3539327)) (node (node (lf 102816082649227) (lf 123157382692916) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076821) (lf 972885284470063172) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315186392) (lf 1098997064119550008) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 837768497676632116))) (node (node (node (lf 10134560903) (lf 1080977171206242382) (lf 10134560903) (lf 10134560903)) (node (lf 135801968320663) (lf 1080976068271833164) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321753) (lf 846751503984590856) (lf 6510321753) (lf 6510321753)) (lf 3293449)) (node (node (lf 1220629) (lf 360488) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705601568) (lf 1004410478975811604) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 9002920916466635718676) (lf 136905372803303) (lf 136905372803303)) (lf 3359067)) (node (node (lf 1826967) (lf 918836583665713196) (lf 1826967) (lf 1826967)) (node (lf 14832738507) (lf 1004418177570586674) (lf 14832738507) (lf 14832738507)) (node (lf 68727329169461) (lf 882798992701292586) (lf 68727329169461) (lf 68727329169461)) (lf 1080971122617221136)) (node (node (lf 11745452199) (lf 8043744285419708792884) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 1004421477716131914) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889492573) (lf 9002956967253887303740) (lf 70926889492573) (lf 70926889492573)) (lf 107214598209590))) (node (node (node (lf 79174032212100) (lf 1080983770423492698) (lf 79174032212100) (lf 79174032212100)) (node (lf 11511308765289750364200) (lf 9298140911126400680014) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1876131) (lf 6567788569145960087572) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 1237127) (lf 12885426216) (lf 1237127) (lf 1237127)) (node (lf 11953940565911115702338) (lf 860285396503117862) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15772246187) (lf 7231889380094826070054) (lf 15772246187) (lf 15772246187)) (lf 3178857)) (node (node (lf 30239724216359) (lf 981896874993221676) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302231057) (lf 122609103093816) (lf 5302231057) (lf 5302231057)) (node (lf 1135043461982748852) (lf 846774593728774194) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 131954482479144)) (node (node (lf 16107552912) (lf 8265069188806141919290) (lf 16107552912) (lf 16107552912)) (node (lf 16711885015) (lf 1004423677678944344) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609204125884) (lf 9002920942854914785348) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 981886984287633466)))) (node (node (node (node (lf 1138823) (lf 13691805772) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 136353133035596) (lf 1482805) (lf 1482805)) (node (lf 53332555817037) (lf 7748299118475156291592) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067553) (lf 1098989367538319434) (lf 8658067553) (lf 8658067553))) (node (node (lf 9731956875) (lf 810727103401459728) (lf 9731956875) (lf 9731956875)) (node (lf 35738222026797) (lf 1004393985495842824) (lf 35738222026797) (lf 35738222026797)) (node (lf 827461) (lf 882786895388934164) (lf 827461) (lf 827461)) (lf 3350935)) (node (node (lf 1532059) (lf 981897974504865832) (lf 1532059) (lf 1532059)) (node (lf 50033081294923) (lf 122606687453222) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 7748515307749944885286) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 3825541129) (lf 7084369478396991160372) (lf 3825541129) (lf 3825541129)) (node (lf 51133264076883) (lf 1004423675799896124) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950812216) (lf 990899676335603768) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878301994572759086))) (node (node (node (lf 10000343173) (lf 981896882039767116) (lf 10000343173) (lf 10000343173)) (node (lf 134702859460757) (lf 136353804124246) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980353229) (lf 7453250292487068925960) (lf 16980353229) (lf 16980353229)) (lf 17248821441)) (node (node (lf 5570207763) (lf 927820693713305616) (lf 5570207763) (lf 5570207763)) (node (lf 1135012671898730676) (lf 1099000913752653832) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16577781959) (lf 9002857866071852417044) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 270363) (lf 864790088797028396) (lf 270363) (lf 270363)) (node (lf 1679437) (lf 1004423674591936554) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 1098971775351849002) (lf 16846332147) (lf 16846332147)) (lf 878307490117713936)) (node (node (lf 1053944579064422562) (lf 918833285667848244) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045637) (lf 107764958199876) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 127550597431352) (lf 8255135803) (lf 8255135803)) (lf 927848737702264884))) (node (node (node (lf 13355835527) (lf 119857706909780) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220062870) (lf 9298140910026889052236) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 140752589668572) (lf 882780301003620360) (lf 140752589668572) (lf 140752589668572)) (lf 3195157)) (node (node (lf 1243039680132456466) (lf 11677319208) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1597507) (lf 1004418175557320724) (lf 1597507) (lf 1597507)) (node (lf 131957033582820) (lf 945837292856688660) (lf 131957033582820) (lf 131957033582820)) (lf 3539291)) (node (node (lf 6509830161) (lf 12885426220) (lf 6509830161) (lf 6509830161)) (node (lf 5302214727) (lf 1044940128856637490) (lf 5302214727) (lf 5302214727)) (node (lf 112434676543674628493180980) (lf 8560199070791429079082) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 98966985670696)) (node (node (lf 16040452263) (lf 105565330604086) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 122609103372362) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 8560280145480326545468) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1080963977066709046))) (node (node (node (lf 1400971) (lf 1117015865977405536) (lf 1400971) (lf 1400971)) (node (lf 94905178124558541550665754) (lf 981902372551442516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 7748380189865518874644) (lf 1892515) (lf 1892515)) (lf 3375405)) (node (node (lf 12282159239) (lf 1116998268757737512) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 860290894061338662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129722466349) (lf 765703203366191142) (lf 62129722466349) (lf 62129722466349)) (lf 3342697)) (node (node (lf 10847144907794660253702) (lf 1008919572671741996) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7584096333) (lf 122610042732600) (lf 7584096333) (lf 7584096333)) (node (lf 7986667575) (lf 9002920932959310135346) (lf 7986667575) (lf 7986667575)) (lf 100066497314860)) (node (node (lf 1466419) (lf 12885590080) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 1098997069152944216) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 9002956971651933814852) (lf 2105591) (lf 2105591)) (lf 1135009371618508858))))) (node (node (node (node (node (lf 155653) (lf 927847087293972544) (lf 155653) (lf 155653)) (node (lf 11289920815357093109778) (lf 918839882737614912) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 121510733439179) (lf 1098999268176199772) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 9003002007648207601732) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 1135043458626453624) (lf 13624369291) (lf 13624369291)) (node (lf 103916399583387) (lf 1080987063388209236) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 7231889370199221420052) (lf 1990819) (lf 1990819)) (lf 3375413)) (node (node (lf 14563844233) (lf 14362001448) (lf 14563844233) (lf 14563844233)) (node (lf 1630279) (lf 909832139229970470) (lf 1630279) (lf 1630279)) (node (lf 110016824868412175078228012) (lf 882796790993584166) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3285391)) (node (node (lf 127005875298439) (lf 1008923970718318636) (lf 127005875298439) (lf 127005875298439)) (node (lf 1513271053890715664) (lf 14966161464) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 16577880247) (lf 1098976173398786098) (lf 16577880247) (lf 16577880247)) (lf 113262784528428))) (node (node (node (lf 1335435) (lf 14631329882) (lf 1335435) (lf 1335435)) (node (lf 64324987412501) (lf 123159127523406) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555767885) (lf 6936723444023752441864) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657969249) (lf 1098993765584830546) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892706443) (lf 864770298930003984) (lf 13892706443) (lf 13892706443)) (node (lf 35738221977645) (lf 882810539452432392) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 1044916484390191124) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 14698373275) (lf 123151745450024) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233316286277107722) (lf 105014769418282) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856946281) (lf 9002956955159259398182) (lf 62129856946281) (lf 62129856946281)) (lf 3441021)) (node (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 1098983325056270396) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283625) (lf 972888576092618808) (lf 141303956283625) (lf 141303956283625)) (lf 107214061338670))) (node (node (node (lf 1105927) (lf 1135019269370642508) (lf 1105927) (lf 1105927)) (node (lf 134153036538004) (lf 136354475212896) (lf 134153036538004) (lf 134153036538004)) (node (lf 778327) (lf 846751500763332616) (lf 778327) (lf 778327)) (lf 3252619)) (node (node (lf 12013707411) (lf 1134986279256752144) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 860285395295158292) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 8117450179329202356244) (lf 66528037642281) (lf 66528037642281)) (lf 3211601)) (node (node (lf 86441664369572614215221262) (lf 1135006070465789996) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710789) (lf 122607492333618) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 8117414162626811232298) (lf 16846315731) (lf 16846315731)) (lf 927848735286345744)) (node (node (lf 7315234859) (lf 7896134304032744914996) (lf 7315234859) (lf 7315234859)) (node (lf 103367511432038939215151174) (lf 1004418178912763974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315739) (lf 882808888305942588) (lf 16846315739) (lf 16846315739)) (lf 1080971125033140276))) (node (node (node (lf 1122313) (lf 138551552344148) (lf 1122313) (lf 1122313)) (node (lf 35737953558569) (lf 1008919572671791182) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 909801898767892488) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 12147925139) (lf 1135006070465789992) (lf 12147925139) (lf 12147925139)) (node (lf 1614019) (lf 1044940126843371540) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 990873289130475540) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 3557138473) (lf 14362001452) (lf 3557138473) (lf 3557138473)) (node (lf 1071978770998051014) (lf 1099000916571226162) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028021) (lf 9003001993354556440618) (lf 139104933028021) (lf 139104933028021)) (lf 1597480)) (node (node (lf 8781505959233624260750) (lf 105565599039546) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 990907379560972370) (lf 53332287348821) (lf 53332287348821)) (node (lf 139105067245757) (lf 1098981670956924988) (lf 139105067245757) (lf 139105067245757)) (lf 13087752250)))) (node (node (node (node (lf 155659) (lf 1008911880586788928) (lf 155659) (lf 155659)) (node (lf 102816619585683) (lf 8265123235300205346880) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 1099005865245966440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 9002956972751445442630) (lf 2023647) (lf 2023647))) (node (node (lf 1187973) (lf 1008885487810969616) (lf 1187973) (lf 1187973)) (node (lf 7010609527555859234970) (lf 8855419057754612645974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 7231925398996240449556) (lf 7852597349) (lf 7852597349)) (lf 3473719)) (node (node (lf 14496727176) (lf 16643981352) (lf 14496727176) (lf 14496727176)) (node (lf 118211393151111) (lf 972882534013272102) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 1098969576328593446) (lf 7449731119) (lf 7449731119)) (lf 3309941)) (node (node (lf 1035927981061849222) (lf 1135030259721961516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026216531) (lf 1004410481660166204) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 972880879511109688) (lf 2039929) (lf 2039929)) (lf 123156241842220))) (node (node (node (lf 1409359877) (lf 16107724912) (lf 1409359877) (lf 1409359877)) (node (lf 4094074901) (lf 14362001492) (lf 4094074901) (lf 4094074901)) (node (lf 15101305051) (lf 7969741112153366380552) (lf 15101305051) (lf 15101305051)) (node (lf 17249050849) (lf 1099005860212736104) (lf 17249050849) (lf 17249050849))) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953559227) (lf 945860934235734024) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 7305757411287486660628) (lf 6912794663) (lf 6912794663)) (lf 3227973)) (node (node (lf 1810587) (lf 1008926169741606952) (lf 1810587) (lf 1810587)) (node (lf 120410282221707) (lf 1004410480452206634) (lf 120410282221707) (lf 120410282221707)) (node (lf 140753663541480) (lf 6936777505910978658346) (lf 140753663541480) (lf 140753663541480)) (lf 3408255)) (node (node (lf 58827831894059) (lf 112162266251316) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158293) (lf 1004413780731969604) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284712) (lf 115455969345592) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1080971124630487086))) (node (node (node (lf 4765048839) (lf 981897981551394894) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407757334) (lf 138555109113976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 74774038904840) (lf 1827031) (lf 1827031)) (lf 3457287)) (node (node (lf 12013756563) (lf 9298239956233342550032) (lf 12013756563) (lf 12013756563)) (node (lf 11806208975238779568160) (lf 860290892853379092) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004648) (lf 7748524305053594992660) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599)) (node (node (lf 1826971) (lf 1008906378532012076) (lf 1826971) (lf 1826971)) (node (lf 7315628109) (lf 1004410480989077554) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867093) (lf 7969876238833885413418) (lf 68727597867093) (lf 68727597867093)) (lf 1008895936393117712)) (node (node (lf 1433647) (lf 981883680853753908) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 122608834936902) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 909830486070214716) (lf 16846119099) (lf 16846119099)) (lf 13087719478))) (node (node (node (lf 1188972292462395396) (lf 1135024766928781398) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 66524816023605) (lf 8855401038958056620110) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 990866692060708872) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 1237015) (lf 100061195714600) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1098983322371915796) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 1098959680724369428) (lf 16040943787) (lf 16040943787)) (lf 3228003)) (node (node (lf 1315106070263562244) (lf 16643981356) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8781650092016033906830) (lf 122608700391480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863540) (lf 97863783088178) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 123156241842216)) (node (node (lf 16174817425) (lf 138550948364346) (lf 16174817425) (lf 16174817425)) (node (lf 1549291054346977364) (lf 1098993770618060882) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153060609606975676) (lf 7748542345840383574084) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 927848738104918074)))) (node (node (node (node (lf 1204357) (lf 1080971125838446656) (lf 1204357) (lf 1204357)) (node (lf 8929043885775664726162) (lf 119860458373196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 666607515399782408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 9002956974950468698186) (lf 1827007) (lf 1827007))) (node (node (lf 112159850840196) (lf 1008885487811002384) (lf 112159850840196) (lf 112159850840196)) (node (lf 9224227823600260169882) (lf 9298240000213807661152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 893029) (lf 801722104780570644) (lf 893029) (lf 893029)) (lf 3391803)) (node (node (lf 6107389979) (lf 1008918473160097832) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575395639430) (lf 1044940128051331110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 9002857875967457067046) (lf 16175194287) (lf 16175194287)) (lf 3424633)) (node (node (lf 7046766631) (lf 837765193840148526) (lf 7046766631) (lf 7046766631)) (node (lf 1089988771729391762) (lf 1004418178241675324) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66527500640313) (lf 1098981670956531768) (lf 66527500640313) (lf 66527500640313)) (lf 131954482479148))) (node (node (node (lf 4630683653) (lf 927853686511222860) (lf 4630683653) (lf 4630683653)) (node (lf 103915996995733) (lf 16912449620) (lf 103915996995733) (lf 103915996995733)) (node (lf 139103322218701) (lf 6936741458422261956616) (lf 139103322218701) (lf 139103322218701)) (lf 17249018049)) (node (node (lf 1187977) (lf 138548129792016) (lf 1187977) (lf 1187977)) (node (lf 139101174472885) (lf 105012488142856) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638257831) (lf 8117414150532183326740) (lf 15638257831) (lf 15638257831)) (lf 3162439)) (node (node (lf 14832607381) (lf 1008901980485435436) (lf 14832607381) (lf 14832607381)) (node (lf 8634004080183119200394) (lf 1004413778987139114) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7718199347) (lf 990885382684344362) (lf 7718199347) (lf 7718199347)) (lf 123156241842243)) (node (node (lf 129205167055019) (lf 131953475846196) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610181) (lf 1004421477313478724) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410180968664) (lf 1044956066809086008) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 13087703092))) (node (node (node (lf 11208302727) (lf 1080977173353726030) (lf 11208302727) (lf 11208302727)) (node (lf 855784546461073558) (lf 1117004865827668044) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106390194929471084095537184) (lf 7305793433487435923464) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3326217)) (node (node (lf 46732801122323) (lf 112155286667304) (lf 46732801122323) (lf 46732801122323)) (node (lf 11806492703664705568800) (lf 1004411578487455764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803301) (lf 7969939277134040809492) (lf 136905372803301) (lf 136905372803301)) (lf 3391835)) (node (node (lf 1564815) (lf 102260219002924) (lf 1564815) (lf 1564815)) (node (lf 14832738501) (lf 972882534818578482) (lf 14832738501) (lf 14832738501)) (node (lf 112434676557187077582389332) (lf 9002893906963499352106) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1134996725959720976)) (node (node (lf 11745452175) (lf 8265123228703135580212) (lf 11745452175) (lf 11745452175)) (node (lf 118211661586583) (lf 1004423676739420234) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 8560262131081817030716) (lf 68727329366109) (lf 68727329366109)) (lf 963877534855512118))) (node (node (node (lf 5033517067) (lf 1135026965952036954) (lf 5033517067) (lf 5033517067)) (node (lf 1531963) (lf 8855446074954330406990) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 747678905762365460) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 1499287) (lf 918839882200645672) (lf 1499287) (lf 1499287)) (node (lf 11953868503918561476612) (lf 1004400584578973734) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 68726792478765) (lf 7305676356389798494246) (lf 68726792478765) (lf 68726792478765)) (lf 3211625)) (node (node (lf 30239724199943) (lf 1008918473160097836) (lf 30239724199943) (lf 30239724199943)) (node (lf 7584096335) (lf 115461539381304) (lf 7584096335) (lf 7584096335)) (node (lf 2023543) (lf 9002857882564526833714) (lf 2023543) (lf 2023543)) (lf 138549404860456)) (node (node (lf 131954281660560) (lf 1008908577555513402) (lf 131954281660560) (lf 131954281660560)) (node (lf 16711950553) (lf 1044953873624399960) (lf 16711950553) (lf 16711950553)) (node (lf 1007735) (lf 7969939303522319876164) (lf 1007735) (lf 1007735)) (lf 981891933633462330)))) (node (node (node (node (lf 1204359) (lf 13825761358) (lf 1204359) (lf 1204359)) (node (lf 3825639475) (lf 138552156323916) (lf 3825639475) (lf 3825639475)) (node (lf 68725987057755) (lf 666607518889443336) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 9002984000946279481426) (lf 8658067521) (lf 8658067521))) (node (node (lf 9731956871) (lf 8043591143241168617488) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311931) (lf 860280996443275272) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 891794094777892884) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 1794203) (lf 1008919572671741992) (lf 1794203) (lf 1794203)) (node (lf 58829979639883) (lf 1098983323579875366) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 882796793678037030) (lf 16040911023) (lf 16040911023)) (lf 3219847)) (node (node (lf 7046897705) (lf 100067638165556) (lf 7046897705) (lf 7046897705)) (node (lf 48933972369477) (lf 1044940129527726140) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445145505848) (lf 1044942872669356088) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 11678277678))) (node (node (node (lf 13221568645) (lf 1008918477656555596) (lf 13221568645) (lf 13221568645)) (node (lf 103366241173652) (lf 123159932829786) (lf 103366241173652) (lf 103366241173652)) (node (lf 1135030266232520908) (lf 8560054936911655288840) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3162371)) (node (node (lf 3422773267) (lf 9298086833846011674640) (lf 3422773267) (lf 3422773267)) (node (lf 532543) (lf 860278798225293332) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 7305793440084505690132) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 270359) (lf 12080021548) (lf 270359) (lf 270359)) (node (lf 5167996997) (lf 1044957720505810986) (lf 5167996997) (lf 5167996997)) (node (lf 16443662547) (lf 7231970447087142141994) (lf 16443662547) (lf 16443662547)) (lf 10939924496)) (node (node (lf 1053937981793255562) (lf 8043699249423435006004) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995510293) (lf 122608700719172) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 1099005860212703288) (lf 16980599027) (lf 16980599027)) (lf 107214463991860))) (node (node (node (lf 11208417415) (lf 119859854393428) (lf 11208417415) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 9298167931624653324364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668568) (lf 9002893888271801679880) (lf 140752589668568) (lf 140752589668568)) (lf 3227925)) (node (node (lf 10182981059645083369476) (lf 819754091852234792) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 565315) (lf 972882532805312532) (lf 565315) (lf 565315)) (node (lf 136355080093924) (lf 9002956945263654748180) (lf 136355080093924) (lf 136355080093924)) (lf 3318163)) (node (node (lf 6510092321) (lf 1116998268757737516) (lf 6510092321) (lf 6510092321)) (node (lf 7449731147) (lf 1044957721042681906) (lf 7449731147) (lf 7449731147)) (node (lf 112434676557187076642734132) (lf 909820590465564714) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 107214463729704)) (node (node (lf 16040452239) (lf 9150449851752004452406) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061571222) (lf 1098989372571549770) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 990895279363031100) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1080971125167358006))) (node (node (node (lf 1663115) (lf 1135030264486920288) (lf 1663115) (lf 1663115)) (node (lf 94905178124558541550600218) (lf 1080981565829988436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 9002758786880050085908) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 14429905047) (lf 1135012667535654952) (lf 14429905047) (lf 14429905047)) (node (lf 125358017388738) (lf 882810541465698342) (lf 125358017388738) (lf 125358017388738)) (node (lf 68726792233005) (lf 801731996895559718) (lf 68726792233005) (lf 68726792233005)) (lf 3178861)) (node (node (lf 10847144912192706764806) (lf 1080977167783411756) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510190609) (lf 122610311200824) (lf 6510190609) (lf 6510190609)) (node (lf 16712130803) (lf 9002956961756329164850) (lf 16712130803) (lf 16712130803)) (lf 102265520603180)) (node (node (lf 32439284441139) (lf 123158187999296) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626206978123) (lf 1099000919121363032) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 8117540277710028996676) (lf 2105583) (lf 2105583)) (lf 1135014320964337722))))) (node (node (node (node (node (lf 548869) (lf 927848738507571264) (lf 548869) (lf 548869)) (node (lf 102816619602099) (lf 927847081992372288) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139091) (lf 1099000919389798492) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 1044942872938086468) (lf 2056415) (lf 2056415))) (node (node (lf 13624500363) (lf 9664004112) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 1135030259721961556) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 9002776801278559600660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 10067542152) (lf 14630469672) (lf 10067542152) (lf 10067542152)) (node (lf 56630687948871) (lf 1004413778718703654) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 972868784883171366) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 819750800901554310) (lf 1008926169741606956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618231379) (lf 134153237332024) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 882808885621522488) (lf 16577781943) (lf 16577781943)) (lf 13086916652))) (node (node (node (lf 1597579) (lf 15033720928) (lf 1597579) (lf 1597579)) (node (lf 4094107701) (lf 131955220676686) (lf 4094107701) (lf 4094107701)) (node (lf 68725987057749) (lf 7231871349203642138632) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 9003002018643323879512) (lf 8657838145) (lf 8657838145))) (node (node (lf 11745222791) (lf 112159850332176) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311925) (lf 1004410478170505224) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449944167) (lf 81371108671508) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 1269909) (lf 136347495596072) (lf 1269909) (lf 1269909)) (node (lf 99740291233317385788735498) (lf 122606955462698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194665) (lf 8560262118987189125158) (lf 7584194665) (lf 7584194665)) (lf 3506557)) (node (node (lf 32438747504683) (lf 7527136372163099492404) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995624981) (lf 1099000917242314812) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283609) (lf 990902974870536248) (lf 141303956283609) (lf 141303956283609)) (lf 963877534318641198))) (node (node (node (lf 1543577607) (lf 113260637093966) (lf 1543577607) (lf 1543577607)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 882780298319167496) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 14161191059) (lf 8265123208911926280208) (lf 14161191059) (lf 14161191059)) (node (lf 1564859) (lf 1004400583371014164) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 8560172037099036901396) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244369)) (node (node (lf 1269911) (lf 864791188308672556) (lf 1269911) (lf 1269911)) (node (lf 59929625469003) (lf 860290894866645042) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315699) (lf 8560136020396645777450) (lf 16846315699) (lf 16846315699)) (lf 107212048072720)) (node (node (lf 59927477723179) (lf 8043708256622689763380) (lf 59927477723179) (lf 59927477723179)) (node (lf 103366625961301253300994070) (lf 1004421477447696454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315707) (lf 9002893916859104002108) (lf 16846315707) (lf 16846315707)) (lf 1135006073083625524))) (node (node (node (lf 9740061023700435124228) (lf 981902379597906006) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524816023607) (lf 1080977167783460942) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 9002956938666584981512) (lf 942187) (lf 942187)) (lf 3178789)) (node (node (lf 1220741) (lf 837769590141796392) (lf 1220741) (lf 1220741)) (node (lf 1630403) (lf 1044957719029415956) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 9003001981259928535060) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 6778363945) (lf 14630469676) (lf 6778363945) (lf 6778363945)) (node (lf 999912930287337614) (lf 105015977410616) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641205941) (lf 1044928579286925354) (lf 136905641205941) (lf 136905641205941)) (lf 112161125400616)) (node (node (lf 12953444497) (lf 112162668904506) (lf 12953444497) (lf 12953444497)) (node (lf 66526426882133) (lf 1004423677276291154) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719037) (lf 7748524331441874059332) (lf 141304224719037) (lf 141304224719037)) (lf 918836589504331834)))) (node (node (node (node (lf 9518817189505810874372) (lf 1008913531800387648) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 133602945163411) (lf 113263388508236) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 1099005867393450088) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 9003002008747719229510) (lf 2023615) (lf 2023615))) (node (node (lf 13758505093) (lf 9664036880) (lf 13758505093) (lf 13758505093)) (node (lf 9224227824150620029098) (lf 9298167937122211463254) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 7748434233061047418900) (lf 7047258181) (lf 7047258181)) (lf 3522871)) (node (node (lf 1269787) (lf 16912449576) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442498) (lf 1004421475300212774) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 8117414160427787976742) (lf 16175194347) (lf 16175194347)) (lf 3342709)) (node (node (lf 8486322024707295297670) (lf 6715425586424339398702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 1004411581171810364) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077785) (lf 990895278289027128) (lf 66528306077785) (lf 66528306077785)) (lf 123151745310764))) (node (node (node (lf 73733) (lf 16644595832) (lf 73733) (lf 73733)) (node (lf 7852236853) (lf 15033172052) (lf 7852236853) (lf 7852236853)) (node (lf 139103053766861) (lf 8560036922513145774088) (lf 139103053766861) (lf 139103053766861)) (lf 17249050817)) (node (node (lf 1187857) (lf 123154966773776) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 1004418174752014344) (lf 12685107381) (lf 12685107381)) (node (lf 16040927463) (lf 7453331363877431509012) (lf 16040927463) (lf 16040927463)) (lf 3260741)) (node (node (lf 14832607387) (lf 1135030259721961512) (lf 14832607387) (lf 14832607387)) (node (lf 129207314800843) (lf 891817740988891178) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990771) (lf 9002812842170206535722) (lf 1990771) (lf 1990771)) (lf 3441023)) (node (node (lf 10994736874783114616842) (lf 113261777895476) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 51133264076869) (lf 945863686705791044) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284696) (lf 1098993765584617528) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 819754099167117364))) (node (node (node (lf 79187223900077411688054791) (lf 1008919577168183374) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 100617327796375) (lf 981896874993287244) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 1098953083654176776) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 14161240211) (lf 98959536521256) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601592) (lf 1004406080929234964) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044840) (lf 9002902902068126203924) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3490135)) (node (node (lf 1237135) (lf 1116992771199516716) (lf 1237135) (lf 1237135)) (node (lf 59929625468997) (lf 1004411580500721714) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867061) (lf 8117450191423830261802) (lf 68727597867061) (lf 68727597867061)) (lf 1008913528579162128)) (node (node (lf 11142328850567594852366) (lf 1008905279020630068) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748119) (lf 1099000917913403462) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 9002920938456868274236) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 918841538581725238))) (node (node (node (lf 1188972292932182022) (lf 1008926174237950042) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 66524279119913) (lf 8265123242996786741326) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990885) (lf 1044909887589253128) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 5838921751) (lf 1116992771199516712) (lf 5838921751) (lf 5838921751)) (node (lf 55531042086981) (lf 1099000914557960212) (lf 55531042086981) (lf 55531042086981)) (node (lf 16846250187) (lf 765703199876530214) (lf 16846250187) (lf 16846250187)) (lf 3260771)) (node (node (lf 1315106070263595012) (lf 16912449580) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 6510207053) (lf 122608834625592) (lf 6510207053) (lf 6510207053)) (node (lf 1117027414004498612) (lf 1098976173398360114) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 123158389325864)) (node (node (lf 12886327440) (lf 9298077849736501100602) (lf 12886327440) (lf 12886327440)) (node (lf 136904298930391) (lf 1099000918718709842) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153060609606779068) (lf 8117477227315245695044) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 102265520816186)))) (node (node (node (node (lf 1335429) (lf 1135012670153392192) (lf 1335429) (lf 1335429)) (node (lf 8929061900174174208146) (lf 123158993305676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810525) (lf 6936642379230459625480) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 9003002010946742485066) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301739535) (lf 1080943082922672144) (lf 5301739535) (lf 5301739535)) (node (lf 1548349) (lf 860268901815189512) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 9002812830075578630164) (lf 7852564549) (lf 7852564549)) (lf 3440955)) (node (node (lf 1269907) (lf 1135019264605519912) (lf 1269907) (lf 1269907)) (node (lf 8486466157489704943750) (lf 1044957720237375526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 7305793449980110340134) (lf 16040943823) (lf 16040943823)) (lf 3449251)) (node (node (lf 57728185999399) (lf 105564793733166) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970752647314) (lf 972882535489667132) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950943320) (lf 909834881834975288) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 138549404860460))) (node (node (node (lf 565253) (lf 112163272949836) (lf 565253) (lf 565253)) (node (lf 134702859460787) (lf 123159664394326) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101305037) (lf 7231889363602151653384) (lf 15101305037) (lf 15101305037)) (lf 17248952545)) (node (node (lf 1204243) (lf 918813494458548240) (lf 1204243) (lf 1204243)) (node (lf 16980123837) (lf 122604674187272) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 8560136008302017871892) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 1810621) (lf 819754091852234796) (lf 1810621) (lf 1810621)) (node (lf 8634058123378647646346) (lf 1004418177033715754) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 111830139851395719213236274) (lf 1044928579018096682) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 89619861667856)) (node (node (lf 129204361715851) (lf 136351522422836) (lf 129204361715851) (lf 129204361715851)) (node (lf 48933972254741) (lf 1004423676336767044) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615707) (lf 120953527566392) (lf 8389615707) (lf 8389615707)) (lf 918833290969448500))) (node (node (node (lf 13355786375) (lf 1135020368882270286) (lf 13355786375) (lf 13355786375)) (node (lf 1107989974220161190) (lf 1135019264605585484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 141302345474265) (lf 7453367386077380771848) (lf 141302345474265) (lf 141302345474265)) (lf 3490065)) (node (node (lf 1243022085866012676) (lf 131948911886376) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 17248559293) (lf 1004413777510744084) (lf 17248559293) (lf 17248559293)) (node (lf 1117024664621465828) (lf 8117513229723985657876) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440987)) (node (node (lf 999903581216882830) (lf 1008908577555300396) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 120960038027460) (lf 990896933328093234) (lf 120960038027460) (lf 120960038027460)) (node (lf 112434676557187077582258228) (lf 8560181056392919564330) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 1135014318145765392)) (node (node (lf 16040452267) (lf 9298140896832749518900) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 1044957722653294666) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 972880880853516348) (lf 68727329366077) (lf 68727329366077)) (lf 981891933365026870))) (node (node (node (lf 1171595) (lf 1080987066810892384) (lf 1171595) (lf 1171595)) (node (lf 33539064487979) (lf 9298167932724164952142) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 6936723450620822208532) (lf 1990887) (lf 1990887)) (lf 3424553)) (node (node (lf 1761431) (lf 105558753935400) (lf 1761431) (lf 1761431)) (node (lf 11953940561512599404548) (lf 105014500982822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930637) (lf 7453250308979743342630) (lf 68727060930637) (lf 68727060930637)) (lf 3228009)) (node (node (lf 56628540203047) (lf 1135019264605519916) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510206993) (lf 122609640030264) (lf 6510206993) (lf 6510206993)) (node (lf 8121147479) (lf 9002893911361545863218) (lf 8121147479) (lf 8121147479)) (lf 98966985670700)) (node (node (lf 131954281660560) (lf 112163071557696) (lf 131954281660560) (lf 131954281660560)) (node (lf 136354476007638) (lf 1044957723592818776) (lf 136354476007638) (lf 136354476007638)) (node (lf 115457138689183988937637950) (lf 8117513256112264724548) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1008908582051905594)))) (node (node (node (node (lf 1335431) (lf 13826023502) (lf 1335431) (lf 1335431)) (node (lf 4094074931) (lf 13825114190) (lf 4094074931) (lf 4094074931)) (node (lf 51133398294605) (lf 9002677715489687502856) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034801) (lf 8560280157574954451026) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745239183) (lf 8264952072126085890064) (lf 11745239183) (lf 11745239183)) (node (lf 33539064504365) (lf 1004400582565707784) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638241477) (lf 909808493555810324) (lf 15638241477) (lf 15638241477)) (lf 3408193)) (node (node (lf 14698111123) (lf 1080977167783411752) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 1099000915765919782) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 9002893904764476096550) (lf 16040714415) (lf 16040714415)) (lf 3375485)) (node (node (lf 7046766601) (lf 7527091336166825705524) (lf 7046766601) (lf 7046766601)) (node (lf 64327403610195) (lf 1044957721713770556) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554793) (lf 107759387836472) (lf 136905775554793) (lf 136905775554793)) (lf 13087653934))) (node (node (node (lf 1220741) (lf 1008918479804039244) (lf 1220741) (lf 1220741)) (node (lf 134153036538034) (lf 131956025983066) (lf 134153036538034) (lf 134153036538034)) (node (lf 1826911) (lf 765686710691774472) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 5570453523) (lf 981863889644453904) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 1004393986301149204) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 7453367392674450538516) (lf 15503777959) (lf 15503777959)) (lf 3195211)) (node (node (lf 221207) (lf 98961684070444) (lf 221207) (lf 221207)) (node (lf 6241755211) (lf 1098983323848310826) (lf 6241755211) (lf 6241755211)) (node (lf 16443662515) (lf 7305757423382114566186) (lf 16443662515) (lf 16443662515)) (lf 13087408144)) (node (node (lf 1053944578863022218) (lf 8265060178308352278580) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045589) (lf 1098986074036666436) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 134148204101688) (lf 16980599019) (lf 16980599019)) (lf 963877534721294388))) (node (node (node (lf 13355901063) (lf 123158389325908) (lf 13355901063) (lf 13355901063)) (node (lf 35737953558581) (lf 9298239989218691383372) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 7969885227341442498568) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 10182981059645083369476) (lf 837768490630152232) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 581699) (lf 1004421474092253204) (lf 581699) (lf 581699)) (node (lf 136355549880550) (lf 8117540251321749930004) (lf 136355549880550) (lf 136355549880550)) (lf 3375457)) (node (node (lf 1368227) (lf 1135012667535654956) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 105015306715186) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028083) (lf 9002956957358282653738) (lf 139104933028083) (lf 139104933028083)) (lf 100066497314856)) (node (node (lf 96218744414351) (lf 112162400469046) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061472918) (lf 1099000918181838922) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 9003002003250161090620) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1135007172595253302))) (node (node (node (lf 11476787339) (lf 1117024662070427760) (lf 11476787339) (lf 11476787339)) (node (lf 103916399648939) (lf 1008926169741606996) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 6567806583544469602324) (lf 1925315) (lf 1925315)) (lf 3440943)) (node (node (lf 10134659209) (lf 13690830888) (lf 10134659209) (lf 10134659209)) (node (lf 112163408068740) (lf 1004410480183771174) (lf 112163408068740) (lf 112163408068740)) (node (lf 110016824881924623630630988) (lf 6936777503711955402790) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3195245)) (node (node (lf 100617059360903) (lf 123151745450028) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583932433) (lf 127556167467064) (lf 7583932433) (lf 7583932433)) (node (lf 16712130791) (lf 9002983983354093436978) (lf 16712130791) (lf 16712130791)) (lf 105564055535660)) (node (node (lf 63225878470707) (lf 131954281152576) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398212635) (lf 1044956072647655516) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 9002983993249698086980) (lf 2105567) (lf 2105567)) (lf 13087801408))))))
set_option maxRecDepth 524288 in
private def p22005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba41994eb38a923aca751c2e91d4539ae16e8e6a9ccf058c7334e9b857e3a6a753c2e91d4d39a60208e689e53127c72549dd886627720f2c2cb03c90db6227836c837305840dc41bd82c206f20ddc161037538c61748e30881b112c20642fd85ca0bf219cc2e906710d9e227836686cb113c1b2436b889e0daa12bc2c904ad096e164825a84bb0b2412e439185d60e4214ac2c705290a3e163828e851b0b1c146418d82be06320c4c15f0311063e0af818e837f05840df41df80fe077a108c163042108560b1821487330bac1cc439385d60e4a0c3c15f030d0c56173831487c311341f043df889a0f7a1eec44d07b90956164825484b30b2412c421982c60862109c1630425085e0b18216838305840e0431785ce0c5a189c2e706250c3e173830e86230b9c188433585d20cd219bc2e9066d0e5e175839687b311341ec43db889a0f6a16cc2c505b11166224845891df144c477441588961052208c44b0821103e225840e8827112c2094e3b85d238ea22dc44908b53c5e1738f169de30bac7784edb82c23b6a74ac1631d2939c61648e709e4f010c7234f2588ee15aa33bc7170ced1b3e37386ce8d171c5c3454f219e421562791c55905f23c86358870c9a3f02e46924c7998f2347a78fc1d500fe06f278ec6610e193c6e02c8f1503153c6625e84b50b59078e30b81e302ad3c5e03084bf062d3c5605380a300550be616e82f89beb11e4010818a9a370b242c180f504b13356220862708a931ee63d839f07720ed46604c7b98f60eb41d48cc298f733541e08df4872b0bac1ca4c7998f231ec1e08d1a98f30eb41d48c789bef0eb46fb4f138c42111478883870da61b5439587230dbe1b2c763813d07913c060ae8f009e2304542dd838708013c3e2e1828e92530fac1f38928860300f41804f0d889a11241fb4f0b896a1372784c5110a1e121a783c2c901ea0952782c6e30e2b1c5c38a4f03896a1362765cce71c0a0eac7104d2585ba00d406e8ecb05f10e562a483949a3f31f469283ab1a3d374e5778bef07562f026e3ccbb1ba60eac6e3439581a20e52780c4410c4e11547508572860701041814291858e0a4277fc147020d3bf60a981069df7041c77cc14702713bde06383969deb17f42f74ef380aa0632778c44b089a0e42777c4bd0972185a776c2eb018e0e52775c5c305213a5e3158e969dd318bc16c4ee785d60e52772c6f90ca71b743294ee381ea096a770c2e709660c4a6f5cdeb06b637ca76fc15f096a062215ac2c5056a0b62149c2c705253b7616385c305253b6e2798087037d147624784cc8a33147428c848685eb0b7417a445d8c6e117276cc48f05f13b5e30185f90b653b5607b83dc9da7124c17d46b18dba1ac2768c14702153b3e73080dc8cc31b743304ecd8a5614a430b4ecb8d66198e34d86629d9311d423b85ce91f712fc47d41838c1218140c181e49d8f0fac22a4ec5858a18ec16c4ec38c76116a760c62f0bdd0b4e30d82bd02ba0aa416942d18c3a0b4275fc2dd0696124c17b4ebd8b7a18a430b4ebb85ce113c22683169d7318ec72e46818e361a0275bc19b0326341275ac499092a382a759c0d10731092e160824a9d6300c417b80691d5f19443554e9d857a3a72756c03105ed0cce03e83329d571a7433ec72b0cf93aa607b810a8b7b16fc2de84868317057c0c54ea780fa0cd247dc15f11f53a962e084330bdd0da622780ab06d13a8e03e83369d431a8c372c6e70dc93a7e16082651d3b057416a4e9b8b76045413d4e99858e172c74bc50f0c2d3a562a480d104293a4e29c84870afe15ba748c49102d93a3e0c9816b00d63a3633486518e3a1942745c04b00d916d62e186168b6316d42fd85b09d1318ac2f54e879cf219aa380c19f02d5191635685270c8a1c042814e858c7e1aa2741c4e50a053a0601c80b5012939fe09381569cfb0bdc2828e7b8d5a39e638887009cef08bc2eb855a9ceb12a4739c527099539c62c480fd04b11af635e871b0d5139be00d801300e539b607f81569cd7125c01a83c105f539a6241846f06070d541814e678a8e173410b4e65875a398e05d80de9cc319b432fc7050cbd397e2cf85a50c2d16762ce86870e561c4a72ec44908b9001e1a080069cb7168c2d586168ce70ba43394e4f89ca0d1c282467389e6021c19a40c380f6074c0de40c1818603040ab45f39c9e19ca1b4c51f06d10bfe17282fe8be317c42fc85f29c9b017c0154e3f82c608e471f4007800e000c7264e598a66080a72bc0f5020d395622783688d771b7435d4e5383a607ca728c71b0d791ad617283028c7f18fc35a4e4f8e361bca723c2e51c8d19e638d86788d6f1adc35f46f581ee055a341c007000212a418446438c861bd2323c6470d051ade32186b69c9b13941914e4b85ca0c02724c6bd0e361bf233ac71d0ce9391e25083029c8b1c6c3394e4381f603e40154e4181e603c401549dd8b82047420848fb80c20632477c44b06520da22b9c2bd05a515b62b9846f0ad923a6474826d04be09ac47748e991d2277413088fa91d3098c13788e883bf057c0ef81b89c7f031429f82149c7b03d40854e3b8232047419b4e399c7638e4115821d1ae938ee1138e3a9c7338e471dc22f043e35ba71ccd6b0446365271bca170702229a71aca4306fa22c2719c05900ba055a718c04106a20c0a717c15d05a1) (ReplayFast.packedGroup 6 0x2af44c785d50bb22bea7e4c2cb058a07ba58ecfcd16223f547e44afb95f608ec58e4fcd95e604cc55e4fc99f9e263c10d8fc5893600dc0b78af78cde1ac417b4af395e62bdc58e83c115fa3f1458c8fb708da0efc5888fcf1f9a3f0c58a866b1cf20eb458484990a4e140c19d8341160a10147514fc595e62bdc58e83c115fa0efc7e44af795e6034c0a88af716220ef457e84a10602041a57bcaf709422bf458c8fcd0cde1ac40198ebe961b0f34580c05706292bde57b8b0d1f9a19a43218af301a6263c7e98afd09360eac584853d1f7e08f42f48fc50ad22c542c6819d1f4e2c041e68ee7003a0c5425284cc9faf01d42748324961b2bcc58683b71fa62bf2579caf30066263c10d8ecf1f9b3f3c019898f04363f340b74fd5869e2c627e9c4a106053ec616582c51f613f460a881069f9f3eec57881c516313f3624a8b189f970d2c2824fc986062c427e3c0411c953f1624e83b707562c3458485a90a7a15a27e1c49f06052bce05d80b916123efc5794fc1806603727dfc2c7059203442a4821885fb127c17e4fb789ce3edc5784fbd816a07ba7ddc2c705963ed27dcc53f04253ede16382cb09c613940e080871609398606e8e6102d93e9e254851c9ddb0f347764fa5879a3e8e2598314931f3e945798fa3131d3e967d2898f85920b2c7d3898f058e266449b81a715e23ed603d81b89f6712841804fb18a5a07c27d7c49f1f5b010c7254f5b815e3d6a7d5c49f06013e9e57b8fa7058a3eac13289a49f573e9c4714fa984ce09a44704fa79f462bcc7d2c21d15ed3e8e16382c904263dec29f8abd04622c727d0c055030d3e7e15382d09f3b0afc2dc86ea9f333e647cdcf9b144a0de44574f9b87020dd44544f999162289c1bb8a429e833d040b54f538a8e3d4a2f0c5b90bc13e5e0368f959d1a05b2726c157019639327bcc1250b9a104230dc61b1ef115ee04d809d005509362bd80ef04993e4e721802b04120962514ca4906ea28a27c8c0fd07c1033e2bb859a8197033c06581569f1f0b1c08d81569f1b046c1494f67837a145c7b34f8b8a3e02ac1b54f358536069c79a4f898702291234fc6950d3d3e1e75581ce9dbb0ac476e4ead82ba3ab276cc5bb1e6510be2178ed89f0b2914459837714513cde1b7837d11513bae08d8eea89c314fc2b7432d865a049479b829289bf137c23584e09f0713c40df4f818b6e1782733c2171cce15242084f7f8c06399c12c4f7d84aa161410b4f7b818a08427bcc4550dc2177a7bbc2eb05d2103a7bac11b02710cb6196812308253dce20981491ca93dc632186649edf190c3554f6d893a392a7b5c03b00a600aa7b4c03d05fd3d9e2798e549ecb12ec18a4f6388da11f42b74f37837a06e42798f369ec312742b74f5f9db60d5a7aec4371e953d6e29181f69d633d0417c462d8c5a3ac27acc0f707c1045e08b811900553d5e0ab824f03c93b7608d8edc9eab17ec30185ee9ea7150c30b4f518a1a073a7a7c4cd1e9b190c3344f4b8c6e116a7a4c4a11c951bd622686f48e1315cc2f087090d3d3cc60738f309e8f069c13e4ed98b82047476c4f458c861bfa7a1c04105fd10d6316843508b53d0633886b29e7f053c08344038b760c6c2014f3d9c86096a79dc5cd08293ce607a82589e6f04942094f35822a16ec13e4f33822a100a798c0e300553cbe25a8f2d80aa062a795c14f02113c8e28a852c9e3712d40c54f13823a104a788c4bf06293b8e2db84029db30ca42094ed39d0e1412763c43708b53b0e216845a9d6310e422d4ead8c4e15ca74fc49d09b93a5e02980729d1f12d47794e7d893e12cc26e4e77829e042a370c7090dc1014e028805302ad1926324864a9c5f144c1b54733892e3c8a398c70508d11cbe289852c8e5b03442a4821683c70b2c0f1472b85ba39f2394c5771e251c8e1648ee28e430b74758471d805e3a3a38dc15f1e351c5e3108ec68e23126473b470b88863c42383c0311db11b9e2df8e968dbb112476142d1857a0b4236cc2dd1da50c9e16e8eac85ab189c74f40c382c2030a161c2bd05a9073e16181ce86170b8419342c185be0c2a126c2c10499074616181d086470b841914279857e09e2353c2bd1c5d0b3e15e82ce859b0af416642f785ba0bda179c2dd05e50bee16e82fa86130b7c18444038886100a352c6a70d491a6635386988d1f1a9c34741458dce051234dc6e70db1195e3738656801f1a6c00746718d3619c232ac69b0ca9192636e8648809f1c1c02746cd8e2e1b32384c7230e411b5639186d48d2b1c8c34a46eb8e561baa369c72b0da51a4e39586928d0f1cac34347058e0a1c2a348c7050d211b1e38886c68da31c7436846c58e3a1b12326c71b0c9918f638d863c8bef1ccc2fb46f18e5a17da377c7310bed1bb639785f68dd71ca42fb45378e1214da234c6ef08d11ba637684688ccb1bac234464d8dd211a2325c6f108d105163328144809f1934027400f8c96003a324c649001d1906320800e8c7b18f4007427b857e09ea13ec2bf04f910062218400878b11141e243c9888a0f221e3c445078d0f2e22283ca864b0b8419244558882115278fc1611e3d33560ae8cd49e1f0b1c787430185ca0c0222ec44908b93ba61628ee89deb181477a4ef382be3bca181c2e506053b562268ed49dd70b1c7754ef785d63bda74ec6271d39060e05381828667)) (q (ReplayFast.packedGroup 6 0x14f401b849b044226443368691000615c42b6849d0b1a2e745b38195155905de00182c705920b2c4d089a3132607fc0bb48df82d224ec4cc81691696087c00182c705920b2c7dd88df16552ab6124827293332b440198b4b043e2eec24a89910cde198405c8998927708f449d49998436035a4c8c2cb058a147249dc2c712762644562821f134609dc4cc4991858e0b1411689a313520a6c49f493b92762d0c56283c116c60edc5aa822d093600dc001819102da19ac3348e790c8626440e18aad0ba22d7c2738fca955b000c2b6858d0b522d6c5af8a978956149c26449919f762c8249dc003058e0b24162821f132224ec1248a969277126c01b82c7058a2ab45c181c909ca0d140b7866b1cf2141449c829d12752ab65928af316e126667dd8ac09323087c00182c705920b2c46f47198d4a1c6246fc277132226640b988de95431acc33180d8952f26644cd829b126d2656359866301b91c76358834b05f505a60b4849b0e2312545dd416982d23f22387c0150a03008c04a41fb89ce140a0d6c01b012906ae23b846f09b906a617d8e7b0a0505a60d481691f7e000c0d6819103562b6428082c7059214fc1098237159a02bc0018ae9039202d454b80490e3906ae00181ad032202bc0d480371f7e08a40b6866f0cc2194c0d581fb0e1e0eac05a8aac8e1f1c3c0018037032208a4730470f816e3a320fdcfbf078202d47318aac835b06a40b481fb159200dc7df82c705922dd41d581ad170e14fc109821b02da19bc35882fb06962e0a0d6c231035a05b2280caed075202bc00180b5152e012472741fb8006064c05a8aa0835305a456881a91f9106b61d680bb1d9d06a605781fb035200cc0018b6b032205b43378653035602d455241ab8092019a0d4c21b04622bf20b4c1a900060b1c1648e3f16f23dec23e821b046a06ac5b58b8b1572064459581c302d219bc33586531cf23e9c552802f035a2e2c0e18bbf05960b140fa85230a022eea0d6c003009202bc033417782ee06b432645018bae139c28041ab85920b1c7bd821b05960b1401b81ab0e1e19c428ec16d1f7a17620d5c2c9058e3dec11a8b7908de11dc71f8fbf0a3a26540d5858d15f61c445b38593020a2e5a388c52f0b1a1c44237847709ba302257dc4dd18192ae616382cb037506ae7df82c91c7e265401b82c71ef6086c5bc847d0a5e000c304814b035606440b6866f0d620bec2ac833b026610446028ea306862f724cac99517da0e740828bfa932b0ed41d4810517c1147616482c71ef6086c71f8fbf0006265428e8049006e17647cb4995806e176458241ab85920b1c7bd821b16f214bc0fd8eb1035615622ecc0030322064c550451d955a0ea455c41ab9f7e07ec75883a916e906a67df8003058e0b240ca8afb006e06a471f8b791ef614bc10d8e910cde19b433486530e0a190c28e81ab009201b228ec0030956130c28e81050bb106ae5568ab916320ea42ac41a995f600dc00181951f7e0b1c16481a915b206ac1d48aed0a7e084c10d8e910cd2190c4ca8b3f152d26560a88065020d06ae01b82dd000606540d58a9700922fd438341ab806e000c255819505f21aac321899483532bec0d48037000606547488fbf03562dd45bf8aad00922c525bfc6690c862cfe00184ab132b3d6c26541ab8cde1ac41d582f883532bec01b82dd000612ac0ca8fbf058e0b24165821b0462084410980230a5e11f429f81c1167e2fb41d58b7f02d60be4354864d035206ac4ca4b7f85ba199c32684e718212bee0fd82c705922bec10d8f7b15fa08c45684afb9f7e2ebc17180030956065416382c905962bec1088f7b0426008c568852f08fa00cc0e08e911656199c32684e717752bee001819515f63a440b4803315a23eec11a8b7e95f72bec5528fa785960b147de4f5b8a460b2c16280b503e92bee33486430cde194c00184ab032a0b2c1628049005e2bea743ce870a05000e309860100063ec27a7c06b0d6f3b9426546838c7e0c22003c35b000e1adc3414f458952132a79bc48b0952149c2658f450a053c9e35b83229def0044725472b8baa1caa758c2c9170e38fc5a14af795ee05b2746c0bb058e0b247df82190a7e2fb2727c03105f23abc0354d1f80622fd6359865500d9010e0dd804303712dfe59581c317152de616382c9018a086258ec3c11a3d2c2601b8b0902d92c6655c859115412c56019819b1f2d2c4623e856a961319a43218fa6960b3ac40b64afd858e0b245df8fb9169528960188a2495f701ac7ad84ca944b012c5124af3858e0b2c279808703812bc601782231d21104e1a085028007104c0014abd89d20c8a54cc66702d9297e2488f4f1d212896746806c931f3cdc5128373115d1bf625f8061031d17662ec86fd17f616445fa46fd8b2a164c60645d996f22dfc2c78b8688270b241658ede808711d400d818e80073f345888003069a2c62001caf3157a2c7457e800300861ad45798abd163a2bf40018f271f9a18243098601093e2c542968b190bd6149c2ec8a5e80070cec58c84951f6e17640018e510dfa2bc42824003963a2bf44c78b191f6e052c7e6860906a2104c582802f1532000c19d8b1115e62af419283fb16123bdc2378300931f2c6458e8afd1f9a2c444c7821b06a22c142ec8afb15e33eec0e28af095f712540b78e871c9d17667e68b1115e6) (q (ReplayFast.packedGroup 6 0x8ac57cc44d089e2dbc78b8af8960b00dc5824b9780f606f25c1cad116ee089c0988b9494e729cc10e8227169129ce5b4821f16891cae531842714e51ba619e8bd48ccb01247cb464b95d60c94248844b089e2e745c18aef0c962b5c5908333173e2b0c19d835315a6071457180370e55192e5c1832509222e745b38aef172e0b843748e790cca190c1a08527098e13fc32585d515a62d1c5714b83973a2e0a5d2c44b089e01f419c4b9d89ca139c56b8b2115852e0e5c183250c2217fc2258b9d15a63f4c5718b9f15ae0fec2968527147d2e7e225844f06a20cca5cec4910896113c01b8b9d15ae2c841998ac306760714322c64505ed2e762488b67006e0d1417b86ab0c86149c265819d1595192e374864b1cf21ac427f854d05e52e5e226844b0a6214cc56d8acd158d2e4e1ad8a26970f2f6c1fd8bea97072b6456d4b819cf60bda5bfc35b150105ee2558049033205ea380c4910e012de624782f696eb15e43754b7182ba189c1618ea119a92d9e226844f095612a455f8f1715a92d762ff860d167d2d6e2c68f0c96af0d6c5314b55820a2aba58bc44d089e12ac2548b0f95fe3c5c5d54afb889a113c5878f17178d2b9e226844f163e3c5c5e74ae5818a085a559c44d089e12ac2548b131e2e2f22545c53f018a08e410b420189360802376c5970e2a1bb2541c35306652a0602684ad061128862988afb1cc90e3e226844b07263bc400e84771d750e3602b8eba864b302c5418bb909261134225832515022a2c1c68be905d63acc56c8ad107262d746078ae7016e0894692438d98162a0c5dc849315ca2f5c1a28a21071e0e3458b8ab316aa1aa41794b5598162a0c5dc849315ca2f5c1a284e505c23944191835b1796015c75d84a50c992c5e6058a831772124c5728bd7068a1394170844d089e00c419386a91ca20c8c1ad8bcb1e2e2c5c024863c95170c945728bd7089e0c7c50f432598162a0c5dc849315ca2f5c1a284e514422a2c5c08ae715a22fa41c3839d17ee04145598031064e066c35486b31ca21954192800900d92a0e59e8a83168f181c2ff844908960d5421e8b43826e17b259fc5ad1e192a06227844b14c6112453f86110bfe14b45404a83967e2fa459e8c0f18162b945eb86070bfe112c60085eb074a0fec2ea8a82967f2b445738ae517ae113422583931de2007423b846f1d762f2c1ad8b3d181e302c30385ff089e0c0c60085eb077e17545344b3d89420c0477e8b3989423eb2384c44d089e1c22540c37515012ca623b8214964b073405781ee95cb11342258ae517d2113c592833900460e4a592cae517d211f47784ae58896113c1998c0b06760d4c1a88c011772124c1d18ae515ce02ec01a82fb0d66198c06e822917012b96510844f08960ccc1a8807d067211d45728bb91816124c23e846d16422cf4273833b020a2acc0188ebf0d5a39e459285d1038a1412572c44d089e2fdc1878ae4964b302c07481310ae22e7c0e38b9f1816181c2ff8c0f0bda08bc2eb89449643112c227808709e60ce258cc53f042d28a65148a4495fb11342258acc95f73c742ad4ae98a7e15c2572c3c317952b8604c8f5094432a345104add813214347c34a8d8c2217fc2964a8b87820eac6078ad917d12886224844d146e11342278a8b06ea2882545c44d147129ae224844d0896113c5458a8d06ea29aa568c44d08962b4256cc53d1de12b460638392959b0bac7594ac9846205b2384c0570621187630e85b70e1106a624981a8958b01847884ac18882109c2a687171e0a166a2dac62b0b692ae67b784ca955b032c7734aa584ea06fa4d1c04d02f51a5634a827a934309fc76d49998cc203624c9c60b0a59264623a818a927713cc19b48ed891639d446fcf4d02d51c760e9818a8e23047421e4675823a1052209c4e50a4e104a28ec4a900960c22280c4f71461138607b83da85bb16247c84201806e05ba0bcc23909c105de0b6817d0cea19a20aac16902ee2d2c5688033044202e40bc8bb303fe08040aa86670e2205b20aac00302aa0b2c1628e450d02080c232852f0a6a05f45d78045009201345528ba9007202d41e681f507223b9c18888ef0a010806001819116d507fe0b48b4b000609245b5417987c60544084417783fe05a40bb8179158a0ef409b8b5682f305dc24d803700060b740bc8201077a0eec1d183af15ca2bb456c8add093a14f42d4856f0ad2086c2e88ac915d206440e284e7069e3b4c0b6420182ee0b740bc871d07560edc1e08137180a2ffc5f28bf1093a14f42d4856f057215a20bcc51d000612ac0ca849b006e0b245648249043a05b43338e450d0205e40be800b0402069c4a4451d8006065424d8037044202e406bc16d0cde198406b42dd9f762b041de8137167105de0bb8fbb16422c9400182c904920644476417782ee2ba45af849b006e0b2c16282210a3a02e47674177893600dc0e28177158a0b7433786b105f60d3c38ec13715c10b7624d803702de08745644177838a126c01b82dd0e3a04dc46f822102de05dc33348df893600dc5ab834f05f61acc338816f04522d0a38ec1c5093600dc10d816f0e3a19ba0ffc16911be2d1c5c58acd006e126c11089910cde1ac45d081ff06961b620ffc1ff1f762ca20ffcacd174200dc24d8b47044226443358e79038a139c7e585d1047a0f045d283ab1726) (ReplayFast.packedGroup 6 0xf0c2938a388d7700b4069846982a604221cfc0bb01722d4a11cc23906072b645d84239847209cc0168bb507860b8c2268a2c847300b45da82730986192c5688bb107862ed42ff844d0c1a130c2d98b6d0b2a0674495402d847200b41818bbc873308a44674303847200b41cc82730896113c26183030c962db41cf8007175a2c845d28333165a138c19d81c51e6d0e7e2488e750df619c44768e91038a072410e8b2d171a0e7c5a64303847200b42488273073239d437d86710066191c5b6402d873209cc30885ff0892113c261846900961aec171802d0606122c2968e750a4e1be45338a850ca60ddc03543038d76128456c82e304e6112c2278303173e300c5ed8b8716ad1aee2618b390c9511a62508fb315b209cc225844f09862abc1818b9f151a2adc5588aab0a4e0d6c1fd8a70873306741cc8b84873f09fc545423984e6123c11c839f05c600d417c86b30ce211a40ce8647845205b2234c23915b22dda1cfc48f0986192c5688b77006e2e0c0ce816d144a2d5211cc273098608e4234864b170a06741cf822702622e8a234c23908d206745c24469891e00d417182f90d6619c40b6822917090e7e24784c30c9600dc0b6866f0ca604147458ab6847308e40ce83998c2217fc224844f0986067c55180b5020a14b4325852705c60e265338a8506ee230a11cc27304720e221c5c1d303710e2601b848f05f20b0635586431ce908e613984c305c60e8c3258037047204cc5be822702622e6a11cc48f05be06841cc8a990c7e19340d0844d08960e241c585350582274c0258239020a2a7a1ccc48f09c613945d2816d144a0414555438d889a112c778839308de0054725432188a6149c1ad8a7485c70b8c190838d04522db456c83ab16ed0e361908ad9092209cc224844d071a0edc1d58be316ee0674584858d07ed0e361908ad9006612441718bb107422ed45b6819d02da2d6c334864309220684266432180661244171827305be0684226844b089e0e3457f8bc104620eb45d882eb1d660e4c7788b4d016e008c00e84770a5e11f419c8bad06422a9c77982470316080c323846903a613a4596438d89220b8c069827305be0684226844b089e0f046e98b1f05d63acc1c98ef116ca02dc011801d08ee14bc23e822106722f7c1c68203048e0632190c49105be012c49386670c7e18f432683210a390e36323846909ca304a171c2e308de3bc42508b4707310b8e180827306060e3417183a7155e12440cf802f009601b432a86fb1cea2faa171cab10922067c17186550df639d460143998732301c1d68be687330efc1d38bee871b0b94226844b089e3acc56c83931de2008c23e833907320efc55d8b6517be12440cf802f04420d6c1c6816c8733301c5588bd516b2067c1ad8af1071b147435d866e85c72ac40168e8a84e7130c1cc864b05c62b4413942e3871a2a6c017849103420b8c1cf8ae70a621c1c5818a6b0c9a199c5b7892694d7138c5d28b6717851c1e226844f1e2e0e7c573853105c612440d08b1b0e0e19343798aa88e0f138c2728ba5160d0e7e17183990986192c01f839f1e9229aa1cfc399073e0e3454d819f09220684226844f0e0e1aac3218aa91e2e39cc5e64aa9871a2a6c0cf8491034239cc58d4a6b889a113c587439f8986192c226844f15a209cc1cf8f1714d62eac1d18133179129ae261864b15a209cc227844d09220e7c78b8aa905c60e3454d819f03420bb45cf8af5179a2f0c54683fb09ca29ac73983891ee12aa657383a507522f245a38baa873f130c3258ad104e62aa4573839f16ba2bea554c4c30c962b44139803f1e922bfc1d1813316250e66226844f07322aa413983ad07560e9c5738af51e2e2bfc2508ef706212bd65d58fd317912aa6226844b15b20e4c7788ae7003a11dc1df83c11d762f247348baa87330e641c68a9b005e067c2488af51cc10e6605d80b9073209cc2a48aa8871b1c24581838d08ea030c5988b9d0c2217fc2618bcd0a5a07144b54b9d8e12149c5e64399889a112c05b80bb073209ca5b3c4e901862cc259fc3ad0ab12a96340864d040a138c552438d871a2c0c58bc05515f300e4559c0b500e5068625284ab09522acc54d838d03422c5c57c41a1895612a40d08af584522be2554c44d089e2aa2559c4a9095606840a9844d0c1a113c2618af915662b9c59f864b043a2c5c78b825b1c7e2bd259fc06516cd2c5e0d084a90986192c1138131171d2ace11581a0924f067c0b646918d5a0e7673c84fe834312a425581a115f61a44139892707360e741cf8ab3162e3f4c5734927895612a457c84c3033a068457d85950c1a17fc2d989268d23130c3488ad10c952aa65a78f1715e91a460a981a101a604220d0cb3f16ce0682139c44d089e2c2c78b8bc483432e7425584a915f22cfc54d81a11552117c30385ff0986192c71f8239005e091c0b68131026619b434882730b1a17bc2b64b9d89862d725b3c0d31df92cfe5548afd09521c245e2810516ce2e7401980bb08be130c06e865f0d5e2cfc17c8b16967f17fc3068fb3167d2e7625484ab07560eb458b8fb315cd2aa655481530c1a096425484ab094a3bf43848ef316052aa60a9860d04b212ac2548af908be12940ce8105153600bc0b6866f0ca62aa4581806d008a0632554c44d089e0c3a54dc44d089e2aa478b8a9a96df)))) (q (q (ReplayFast.packedGroup 6 0xb941ab4eaf8a7a0e425e1cbc311c53a86039805100ae0daa5e1c905121a221c5e188f29d1b3d7404884370dba07e2745c31500b639525e6c05700e51a8615982d88d1304f409d868884971a8434e868b0d262f341254e7b898614b272ec4d509a616f2070cadd1d5900b6016832481b70fd43198e5c800b038400280da85831264160472988321ca2105c585041503f62c480fc958312fc5604e4d85623baa717c2e71c9928b61658f5687d30fa45168a4507ca28ea4f1ce2f13c609a413889da93c7278c1328a009a4f06740c88d269ceb0d046cb4a37838a355a516c3e907d628da1f4ca2f14660fa45164e7386f60dc442746778cee1a82734c86b10e60e1c4304e63921624241bd88fe9cc301546774af7893600dc57b4e239c460eac6754b4d816a2d3225cc4b9031138be479890d04ce23aa6ebc1c51a6d374e6e9819b032230c26e9cc4d0326342a6e5cdcb1a56064c6374dcb833e06546184abd80ea2af26e1c19b032634326e0c19318f1328664d8ca9075232824a3c27104d2251a684c0bb07563492625c0310e6530be2f68fd30bdd308e6848c23033a06446174c239846312a684c19b033e064c6844daf867a0d2c6324d6b8922125424d8e0699f30cf46914cef8972062a611c1951845335e0ca8a5e98bb31741e083ab1b5d31766d083ad1b31192602680750c91316668581c519dd306e02587209833316460c8c1b0752307a62ccc5907820eac6334c5998ba0eb462c4c0983263022608c34b1739303e6078c51032a3092607c193033e344235ec6bd064530160c98c04946f0f9c51b4c0d9892064c6834c0b9eb20fda5abc0e9021924a6486892912052d365ab80e917ca15945a64c098092019a602c04918031254033c02f00cd2ffe720810a97f7070c6eb45498096012469040d18a9203425fcc1c519f12fde0e28c3297e707146994bf18cfa2b825f4c3f71da12f96083810d01ee0fda5abc6050bfa2d5a5f0ccd7075233125eec35b103d2f5e24d8b088d331a641a4833f1b811a666e5833d1b85186e2a9861a8d131a2451245f7857e15e413181fd0bee1a3c34c8bd3944a2f3609f827a979715341f584270c3527e61bb89f88d2b01340be46898d2a1a225e3c42d1e251bc620f86f09787153c30c815904da3e7c38cc719019d2efe64c82211ad5034606883969777263c4534bb981d2041a5d1c8291746207a5d9c4b7062d2ebe0508366975312dc1874ba386de206a5cec49312a12e36275833480f301e403b815697070334140821096f713b40de4b6f8106055a5b3c01b06252d7627681ba96b70fd422e47838f061e0424344af895e136a59cc42716712d5e21c82b90bdd148623b847d0a411bc622384030b761bc212bc25904ae03ec0c54b5582be058c12b4b5389da2e5a5a6c6050bfa0ae42f646f18daa1bc22cdc6190a9a166a3c8c55f0bd50f6617582e707b11e363c68791090d082e1058f38968f0a742dc854d0bbd29860568156884b10942138976949b01fc0de49b9949a28d42a889b8938329842a889c09683154c4db4b39854e2a8a598c96912c60dbc4b04b2d8046007405643c9840e39c2077c0ef079122461c08375112109760a3825c8c83194432047318e62156a033cf9500cd25f6025897d1e892c6e144815681fb03f412d4b15806e05b2584c03716112c3e0178037186d268e25689a28b3b16741264ab9819a2ae2584cf410e012c1e02e818c96070d5417f4aff826e0d5a57dc35701292bd6156832094a7294c27c8a5695e313e427d8a1c95cf049414a4ac180c2062a2f9c04912a105ee255817b0be6132a514c57914512aee02f83d306292ae61408216956f18642a7859a955f09fc1904aad8ada128a555c345064d2aa62a88e4e954f031410a4aa399aa3a84313497d9dca01aa4a8c03112a1257e02b8ee092b30ddc4be495180d63abc193429992a20a9c14c895892a32544150895e953f01ec04a47338a661cca54dcab905ed2a6600d81bc951b2b645564a7d891639ca514c619145129ee1148b14865b1734196472987d21ca2323c0330c8d16d616385b494e3122c73a44138916104a201c11508051c5e22087168e03126c53846a7805e1c02313c6270d4d29d60508e2e856b18bc15a49dd88962772538c03705ed29b615d811b052929ae247832685830eb41604a67893a16a47854a3d895e12c430b471d896a1c72514c3eb158128962bc824a944710b47a54a21947a22b41bb8a228a97182c302854b1e11274e23c847109ad24ae02f8310924f016c0ab48c3813a055a383ceef1c66063235dcf53042d116622780a102ad08ce0fe8232874318ec22c439b8a7e15a2190c07b037d0c0e1d083b9076e0c0c5e042c1806608c4510423997be2c845a0402d84722b6401682731fa62e7c30885ff089a113c261852d05822f9c5ea8c030a4e0d6c1e18a6c858318442ff84c30a5a112422782c1170e0e6c1908bd0873711341e1839b0a4e29f2160c2c10c2217fc261852d0892112c5f5852708a62a42160c44d08960f0c1cd8a7a805b08e47e98b9f15b200b4139844b089e130c5e98bf317c60fec5468bf90a4e0d6c538423984e600b411c84c30d76192c568860d098617fc2d9848f0e0e2fe45bd8037033a0b0475f47078c2217fc224844f098614b4383859514511c1e30885ff098614b42268b77170a) (q (ReplayFast.packedGroup 6 0x4e257dc7d305ba2162571c78702ca1daa55bc69f1d352ac66578cb507f632c22a2c54507212aae14e8bca8a7714ec1c14aa5897616245804a9991e2013c4874a8987e23ae22f0c29d0bc1298603c8a6094ab08ac1138dd8849f093c58d49598c5216ca44bc89712b2262a512c46d162127be3148570938314f41cb499b8c1617f42d949998abe158c243499199960ec4662439b873608f204dc0a101360cd24bbc48f09562a6a4a9c49b160923b62898bb291cf02847d3481381ee16041f983dc8f1f09a44cd471381ea2c1a385c40501a11ba62e582948db313bc20483368da313542be46bd810e13cc0de46978a820e5a347c223045e08c4645468d8d1a08841168d748d1b32ec10f8c968d13160c391430d8a260c341b5468788da11f42b846859c8e090a32ecf530431196e71c89b68cb307640c540c78076031a31ec1d31322030a2fbc46b08ee15c22eec189030e11d454c404f8542013a2ccc63505b114de0dc807f16dd14ce65383ab1b3d149662e8ca08a0b29545a089c089af182c730825a894f3efc11f44a5894a25dc14e8952894b0aa414d89ee87db124c24784971c590e8627d84fd151104461ad8110871711d423684d685a3058475d42798b060962119c20904a907fe0ff8169169605547dd8b2b04ee04c45c541ff83fe0b24163800316d60644473416d8956132a0a1c5a91d3d03b62738504800f08cc19280ed02da2edc0038bc90e122ac4353866b1cf22e7c5ea84131805001e1198143064a05b45db8b9f17aa03b4601800711d9092e226844f024508ce0b68eeb176d05b6119816d1562126c07682d1161108ce225844f046505b624d803701da112c227816d028605ac33786b105ee08ce19d83330dd105b605a844f093600dc0768449089605b45ea8b2106662cec19d8c0305ee1ab473c8f9b03f508161bc897a82db113c4af824b179103b60768233156205b413c820505a3066c5be4279808a0124016871d162508161028bb704f22f54601849b04662ac468f8aaa84f32c840b642338466300a125c33d06b61c04354863f1ca22a0458984b500aa062c55e81d3167508ce01c8205038a2cec590807b016a2bea102c0ed00823d22076c0ed02db08cc59d4111867a1af438040ed980e09e411880ed04962c845ea82e10222126403d82d107da2d640b68681154a081425283a104ea0e2c589416d846200cc24c866702da149425380c31625149624c82310066199c0b683ed02a6183423a84a71626074c12c8188894f06540c983251f562ac21f6c07b046200cc5908bd505c2044424c8afd04fe2f9c0df81b909c611d40e98b130742193432c8e648743113422784ad061e2f22168cc0704f208c401980ed16422f545db83c118060d1436c86b30cc63f0213cc24b02622b8a125cb9b0392300a119c1c5180503b605d80b901d9050e192819d16f90446299853101db2d6457e8be681b3036464b83a9191d03661e083ab1af9013e13181fd0af216e430c854f04961a1c34486850e261c7c1688233156e16642ef85dd00660f8c1d9848b082e03b434b827b04f2050409f81430222044c27381c5144a17dc346868f0a4a129c385819f032a036432c865d0cb639e4368850308520fb41d0864d0c7a14dc1e1804e87431e3c1d0845d10251c2e019816b133219ba076c54f0b7207f413186870af21c4c3428233156e0f8c069868b144a03b4084468984c607f434446878d0e1a4c5e946d588421c2a365c6d50d9508ee11d8108824712cc187411f8246047a7adc0391eb53f3638a859a9f9704942e682909f9312742964fbf88e612142b44a35893a15a2280ca350a02284208fc11f00553ef60a4836108293ede26e852c96872d0c2434fb186ca0d9c305814f07c13eb60a484149e77049479d45c58b8a17242434fa78a263952363c1d315811ae636386b89f3f0d447a146bf8d8a1afa7cbc5131f2b18c42964f9180fa3a027c3c5131d412c0e0208b029f0718dc2964f7b807a2f327b8c07d01293dbe0e681f29eb701f40154f57816a2f327a8c07700fa3952364c06b0caa1b227a6c03d00e53d060ce8646818f031c0154f3789362fd60188bbb97ea0bda038c3f300e1263e5dd898f142e0ddc507493b8592160c30b44bf810e24ea030c061097d3ca626a84d3090d3c7600b8025012938ce719818e897f12fc18949b9850e3e0a4d8c47508da1372442cf530425218e4dc8b411362153c51947c990c6219444285510f91218e5a088630a9e1ef25a0c54d168115062a285410c2d295652b89bb0a9e295238cc4b5031914ee36386ac8a7314ec29c861685870564311871905853c4675185cb09e60a4a2b9c159053615ca4e2c44d0896113c4e289c7070e270a2bec57f0afa121a782c6350d413bde31485ea9687009419b43d58142144c72a8a75089e02441ea844f0a263c14315852d0c560bf477b43d58c1e12ec5a18e3b1d46055c1ea89dc9687180c315846d0a5a13742cf8b430bd53c1631586e70c2e17047514ef78c12055409981310bdd0f561ea805f062901c62c083de80df01c4000806e9de70abc7c64eeb80823ca2772c95b04e225b2769c30f17523b3e25d86168233039c07182cb1e2a055c08c8f309d77057c0f24bc39786243a02dc05b06213ace0ac85729c0310841c38e2081af00cc06b4df99c020e9c6fc4eb185d2) (ReplayFast.packedGroup 6 0x153430c85b9057e0f9c17382e905d61bac376871f0bbe176c14b82a30a4e3ec416c86390122225a1aec45503ce0b9c17482eb06ba3ec42848b7d0f450d7608a84550ffe105c2dc8625088a0d7415082a30ef10d762a686191796177c0ad87270d363b8c1ae81ed0e8911562dc815d155511163ff86390d410f2e14e8267154504f61af8641105e0f9c09e83cb10d2212c43887d901df03bc36586d487971904417835f027a15342dc848308e2100c2b482e505d61b6c3c487d50546013c5e587bf02ba03a43ff82b31b8d04f6222882f0c8218642dc82bf07ce111c42f885d10b21f4c2708115109204f435186ef0a1a1e940f3829d0c410d7e41786410c3216e415f83e705ce0bac16e844506be111c42f885d10b204542708849027a1bbc28687a503ce0a74780413d8dca1b3c34d84551dc604f41ad83ca89c31cec3128747070221821afc2e705d60b74222882f0c8218642dc848308e2100c2b482bf05d215343788869109621c436a83870d36385470686ef06be1384428862510f11bc6320882f0a9a0b9c17582dd048e18642dc86db10ce04543c482a31796177c0ae871f03ce1a4c7a3879a8db71114320882f0e521b6c151878a8db71ca42bb854d0c3216e45e585df02b6057438f874b03ce3e7439d87a90a1a2132352ceb11089190620188308c43099c313440388060bac4ee461f8c8201b22b9c7990f6205cc3ae4447905e0b9c1758710883f21245d7837f0e8d105630f82e705d61e1437785770af221ec41c44038c5a10542018871083e20ec312884d06ee02443a5441f883e0df43a5441f85ce29d41b7884c8807105462e841f08061ffc0f68c5d1029100e2b983e719aa1b7c36986210806189422346218ae620bc1f382e705d620dc394883905ba1d3c3e745738832106c41b4447905e0f9c424872915f5107e62e8415107e111c417862310be107c241847108fe11e4312885108061bc436d850d0d4a1eac3c685731765111e41f87ff10062e2a20ac82f05ce0ba41758621082a111c430887910e61ca420c886b05ba1f7438b875303ce1eb42868fb110a91d4e1f3826715460a6c3ca471785ce0bac394886b05ba1f742bc85bb0882106415f86eb0dbe1c5c0ad80910ea5111e20a844710e20dd4426873b07021d2a223c447105103be1c380ee95f71e9c3a7c26716e1111e1c08091088d1c462bb857915f5111e41782e705d20bac3a387290e920dd47d88744882b111c20a883f10860e043a04415905e0b9c17482eb0e2210543a7886110f221cc3948fb110d51d3e1bd837f0e9d1c461b88710888f1cec20a8b75088e317c284c5090a1a1eb262fc6210de20dbc4384bb785ce0bac2bb8579176d2dd641f83751085111e39d8415088e188415f882f05ce0bac0f38c5f106e20fc421878510761ca40ae84190b7620e438b82dd0dbe2dd43e74c5f8e7610543108c5f0de221c41bd88728de30dbc15f882f10961bc442f4c5f8a121c461b78878882b214442a837b1069103617482eb082a1c442064c5d88763ac2603c35b05ca0b9c66783a91979300e17382e905d633441ad8ccc97cf0f040998cd097bb308c3b24bd58e7e0ddc1c0881f0c4a20b243fc2ad0d81200e312880290970b9c17585770af221fa3e8c2af1ee91116222844310cd1e9e17382eb0fa20b74425479b85ce0bac3cd82dd0f4d0c2e1f3830a976f219c16e87d6971707b43a743e79716208c5db83e697a70b9c1748375175e207a1f3c3e710512f260a38108976f0f9441044e18a12142c4288b410f550f9e270882107ce036c41744e187c613844114bb383d61d3a5cdc2a90f0d2e2e1f184e096fb142c42a44e185ce0bac2704b6f83d601ca5b5c14d0c2d2d6610d856e962b126c58a46c182360a32185c7bb00420064559400f801e1b04185482580e61eea403c1eb1be91f1601784951d0e05aa3ddc7650f8a31243dd819d18d11eee1748c6305ce317c23884790f751f163e2876505ce0ba46d28da3181a37d45a08bdc8f8b066c3b247bb89b618945ee47a1893605aa3c2c50b0a121e845a088348d2b12b434a477385ca0bac63d8dff19c20eac70e473b85ce0ba45d7468f886e3ac21edc0f707b5189617382e91611079e31281e70ffd18965a0873b0c4a201c5ac81e90d1e1eec1bc87c48d1f1a3c3c288070ee60e043b74785804e006421b80948d1f201c5a081650f091a36347868c8f0b20943c24b59856a0acc782848308e204cc2b4824496970adc2cc43db85ce0bac1f883da904b0de43ca47e585d20bac3f28f3b104921fe3ec82dd10d121ee16e87ce900f2d043a288070e9e07a43a9843706e21d02403cb410e8a07a41ba87528c4b201c39d46218c4221ec312887e8c43187c3108878901f0adc774480783d22d0436e8f9890070df41b988508e772d04403873b101e200a40ac02700320252401c3731005203e5a088070e7620547ae8377101d0fbe2168b1287b316041f783d8902b1cec40a8b4106f2201a5a0c51f05ce0ba4055836c9677387c1d58ce29657070c0e48d6296370d5c41f4b13823a3dda588c2a30f0d2c26289836490132b8c0a4880910be0b9417382e906ce21241b78357106d2026571811b0fe22c2404888370f0e202417282e905361a62584cae302921d1c17382e91e960d9c43083791091202636e880895c72b8c3de8b0581d2))) (q (ReplayFast.packedGroup 6 0xba458d802701a61a9405f8b1301de120c238856905ce0ba417584271c1e38841ad881f0c4a2ebc7d88e6907023ac43a040bf81a602fc417854d057e1ff2069c1c1105e0bc421b80d30a9a1f241d483c110fa03a4601885701220d72069c1c101de120c2388569004e04f416d803501a60bac1f38e1d05de319c08182e705d638341ad8bed17de11fc0968e2502ae3afc3548e511e3e2af46af42ef85ce0bac706835b00420b947128ebf0d5218fc728851d15022af47118c790e3a357a16dc48308e215a4175813d0266337209ec13d05e210dc0e080ef090611c42b483ab06360bbc1c382da86370b9c1ad8133199d0bc6013881a827b009c05f82e905d604f20e0c027017e0ba417581c1027a0704077848308e215a4013882f05ca0b9c17582f10a9a1f244228875086e21f418d8de706b6215c39d835d8c4a1d5c1c088828637153417382e905d60eb41c3886d1f6203a4603885685e3070424184710ad2009c17282e705d20bac6f58dfb05de0e1c17888351f6220e2178c48308e215a417282eb1bf6070417482e71bd60bbc1c3843705b70b6c312881e85b7207c17382e905d61cec7d8874905b621a2177c02705ce0ba4175883b109a10dc39d86251f6221c43a582db870239a20e0c0ef090611c42b4802705ca0bac58981c1057e38146fd83fb1d6220ea15fc11b0f920abc58241c1890611c42b480bf105e0b943fe87f50a9a108470240ef890611c42b482e505d20bac0778ded1be61f241d680e9197d04f62188f3b0fd103be24184710ad20ba407782eb1c2a0e8c0e0813c81df0ba417587c907520f040748cd0819f208c1c387e4804f02fc01383f90fc9009e0678027090611c416d8569057e3d2c41782e905d603bc17782f103823852178c2e905d60ea45f342ef85ca0ba46f9854d106103be16d80cf004e120c23885690c4a20bc172833d068203bc2a68e0a85b718b415fc0270c4a0cec5d141c1875604cc669413d85ca0ba41758def1c260ea470b40ef90ea0c6c42b4027905a0cec0138019012a03bc05f847f05ce0ba405a8baf027a3b7406189d317b904f61b887ec81df033c417848308e20b94174856901de153427b8e1b067a382a077c33b004e006417382e906e2215c5d78094819f03bc43080cf10ca02fc3f882b1101210e41bd885e81df20bc07780cf10ca02fc3f883e702360ac457184170872217c3b5827116e103be3ff81ed0e8e18941b98848819f0cec0138019019e03bc3ff81ed012903be05f87f1088e20bc30c813d019e189442480ef06e61d1a077c2bd0c4a212417582e91e76217421185b7088607ac3d2850d0dd61c7c5cd8f80819f218417382e906e2107a05fc64101de02fc09e80ef0c8202fc067882f0c320fbc42e842303820afc09b82e50f0e0a8c6e242bf85ca380a0e0c3ef10ba108c2dc833d1e661b4c38f8b111f01033e05f80ef067620bc3208619090611c4201856907ce217c21480cf0f9204f40e087ff0566202421e840d0bf21a820e0c5e10dc23352067c2e5019e04f470540cf867a033c09ec4fd0f0d033e1748e1a817f03bc320848308e2100c2b48275105e00a4010802708fe0b6c172847905ce0ba4175854d0856033c10c813d05de079c0e0818f017e20bc32080ef0856033c09e82ef0ffe079c13a80290906086423884030ad20bc415f42ef88aa212c17742f1856604cc12142ef8c320f9c22a8b470fb21c941338fcc857f100c0678641105e153424184710ad20d7a09ec82f0806190407780cf07de09d40148483043210ac2a684710ad20084013847f05b60b9423c82e705d20bac15f813d06ba079c0e0818f06be02fe70b8e211c0a383c6c08d651a5214d405f82ef05e212b4274864886bf008423c818f05ca0bac09b81331b8e31e41508572857f10ac2a686190b720b9417382e905d615dc2bc8bb70faa045415f8deb1f621e9a1aec3ef027a1ffc13bc63b0d4104f6215854d0c320f9c5a387250e2a166c13387d707b604f43ea40cf84ee0fbc13b82e705d60b740778641085620bc2a6833b0c32100c1f38029081a0d743ff8455168e21a43928715019e09c43b7435d8bf2110215fc33d1dc61b4c38f834b0bb509de0778641085620bc2a6848308e2100c2b482e505d209dc70b8e05068a38aa13bc2eb0c8220bc2a680ef0676120c23884030ad20f9c172843d026e04cc3b98dc708ae0a7416c87fe827b10ac2dc82e505d20bac1c386d51bf6385436983450e3e176a077c82f0c8218642dc848308e2100c2b482bf07ce0b9c175813d07de09dc41b883b0a9a110c07782dd107215dc70083870daa387436b869b08ae1c5420a86ef0b2e210c2838e7a81df09dc41b8641027a20bc1f383ef10761f3c2bc80ef07b620e213bc68f027b20a409e8b130c8220bc1f382771012217420e835f0fa6013c1e587bd05661ffa13bcb13105e19042418471080615a413a8029004e11fc17282eb0a9a109c22a8ecb06be079c10c81c11b02359413b81311bbd04f617482eb080604f421e86750bf220bc3208837107e11543ff802906ba110607a86a11efd0d7617482eb080604f421e86750bf220bc3208837107e11543ff87cf009e1a843dc413d9042105c218813d105e190417382eb10520d742ba8f5886bb11540f38431082e11041ae87a90a1a142c426862510e5110622a87ff0882) (q (ReplayFast.packedGroup 6 0x28412e827c85d7003c0b181611e1e1f8a146c7f70fd60dbc3f3427d801e18bc3c0816302c23c3c3fc829f0d421f0a12ece73107a0dd441940a1814239520e8c7f90fce0dec3fb41418f861f041bd87b682272044400837b1019043e16882eb001e044c3158141021e1d6414f81cf8d421d6a087c00f022618ac0a082d102be05842cc810f02e6073c0d3841e839f0b440b9848502c611cc0af86a10eee07f4117856f1a01043e087829f02bb1a841e587ae82830eb400781130c56058c0b08f0f0d421df41af876082773ab475581d082273dbc168410f87961dea05ec161081900960ca8d470b321362007c2f1051a0b440e6816105420c6c048815d034e07d47ae8025082e0974242800f101a1ce420e845306ee202c6a18805023a144c1d4400f85a20a840ae81a702c20c6c178828d039a02446a481f51eba097401285d309ea058c69685b907ce105c24283e10d461a7432b867d0d262b8479a827d028204ec08780bd0226073c283800f084e114c6a1884710b60ea61948365081e3bb409c400f82c221bc39a874d109e02c4194802f0092003c6a042f185a20a840ae81a7063605846a482f11e39057601283ef04ba05743f3842b0fdd0576168828d07de097401281cd012207d47ae87f7084e1fba012c3ef04ba0a8414682d1039a0ea401284fd0fce02440f7402587de0ea418d8163004a057c00b815d1ae6344c6ee81331e3a3a0465c80af18a6088416d87b30d0a37120aec28d07de0ea43f0831b04ba377421b84310fee1fcc0ae861c87530c6c15082d102c2069c6a482d1051a07340f782f185420c6c16881a704ba13f405a809105e20ea43b343ef82c60584360431b84ba0a84146816302c20aa4360831a84bb0a84146816302c2205c12e829b0d821fea12ec4030eaa0a8416881610eea0fbc0b987df04ba1fec0d3840d875202d461a43ef8542057c0b083ee88070b441468b2487c33ab4759874c875b0b44175c1cd03dd0a862428473090211ec3c1428f85a207340f8428d82c60584146828f0bf20b62146c28d05a20eb43ac817302c6057c3be82b505421ddc0fe8cfe851b0eb414683e105a2057c0b08415084613e420182eb02e61032211c415075a0b440af81610eea1fec0b981a719e2107e0e48cfa882b058c0b0887e881b070c67d43ad82c6058443f828d07c20f2c3ef877b075a13e4201c2d102be05846898d49016a069c62981930ec10a361f081ed05a21dc44408793080605cc3ed825d0ff2069c15183a9032202d4622425d82c6057c0b0828f051a180c12e440382c605841f3887f0ff10fbe67881c51a250f9e168815f02c2069c1518cf087c30b440e683db83e60f6631c82d88797058c0af8f06875b1f7c15187ca8753057c0b0819319e10d7e0b287b2856b166415a42f185a2058415181a718690bae0b181610eb20a8c43f8760856b058c15a84a685430a843bb87b305461f1a150c2eb05420aac3be42eb8f2e0a7c3fd407181ee01c2168c79d05e207ac168873c85730ae458242d18f3a0b44175882706ee20721aec62b0a590bc617882d10f3a0bac1ae883d10660dd4420435d85a21e74175835d10a60dbc43b435d85a21e741758e7285e302441ae82d10f3a0bac1af82f10e990d7e168879d05d60e041bc884e86bb1e7404882d105d61d44429837710ed0bc61ba874285df342c0ca8dba85a31e7417782f1013e0b442fe8ec686371dfc40b82a30fc10bc63ce82f105dd0c2e75c81f885e30bac7ae881d0e7a0de441542ef8f3a206478e82eb03d602d431682ef05e20c2c3c984fd11010c2e27d84f70f2d0bc60af8dd285df1dc41b8876885d702ac28f82d085d300640448f3085cf0064046811685cb147c5c642dd856e3b0216dc49b18110a46148828d09e22e5a16ac5a10b4e185a130c4630d2109365628aa50e45079e1de83ab1b5507062558491032a133209ec57f098100a601a80bb15420be2013c0190b8e172c7944019804e036c00c882917a62f52010cdc11831006641680190eca00a4010813d004e0b9c3e6873f14ea07ac40f879f013214340b981d10cfe19f4345869d049a0b5441183d9105100863ff81ed0e7d00661f38019004202bc03987bb004e0fd40e040cf97ee3132014c02707ce008400c8689105a00a43dd880700e500a601385831a361a240f382e705d60b7409e83e7090600a41fa8df50a2a20a44108261057e085c3da82751672033c4188b770b69098601386891bea008400c8b6e83cf079c6fa413d827a009c010801900e61d9416d81e70ffe37d431a86890f9a098435087b485b709ac13287b50f9a0afe07a8bb8827b0afc09e876510521f3413287ff03da2f4c41642bf804211e409e818d004e0f9c238876516b60fd426d8d26827b009c23884790b0604f43198b5b07ea136c2d9413d804e20a43448df51682207c0f58375105903be31a863103e9034e15682d8804f04f406980271059034e0698bd31051009e06982e705d6009c3058c0b0615009e013862b01dd07065ea8828827b034c1f38021003204f41fb8824827b04f406988290e7e0e04416413d85ce0bac07b83e10c1617ec077c47108f23eda069c62d004d02fe2138b70804f20840e080ef090611c42b482e705d20bac06980bf027a116c2fe8365004e0d6c70683a31c1d009e0138eb1106904f601380d305ca) (ReplayFast.packedGroup 6 0xae4048813b038e11241cf8047012e27640b2892e812f112415b89ab02ca23e2023c2970892112c22783fb02b2011c5378a7713920ac4114822113e62adc16640478892112c2278a21012e0b84224843f07fe0c7c4d98159057a00cc114816501aa0b343518657028a02c4023861e87f7112444f816511190e7e12580050572024409d844b08320e7c44e816511150e7e20c80050276112c2278377138e059448d424b85720244224844b04960c1c53f424b8496035c00282b9012204ec0e38449089e0ff41ff827b063a0e7c15b84cc873f26a40b288f6863b0c741c7c9c306ee226a18ec29704520884313869d0d263a6c18e8377118a0ac4450431d94d20ac44f8427b852e23044e78a870452088415882b713ea282413d81590d3e0b32125c0050276112411d824b139d08ee002813b089610741c740d7800a13d409d844b01ae08ec56d831d15ae0fec1c7c9cd02ca248a18ecb211586071457543078896113c2608a628477035c00284f508921134225844f15fa3abc1c8838f15de14bc23e8ad5174a0b7c56b84a71396273c4e689c309321074183831d0e61035e15c84f50126113422580d715b63abc28440d78c960e941d18aef1eda2b4a002c005038e054c11d84f5038e001411b821b08d20c94325802d073e12440ca80d689a300cc66b44698b523c32002c21b09ea0ae419d8153089211342258469071a00143258aef07ee16340838241159a2b6c29884d11f562b4a268c4971e420bca002c50708d20e3410d84f505720cec0a985ff08921134306844b07ee163400281070b5a197c7d586af048213447358acd0a622ec2283c469071a13d415c833b02a617fc224844d0c1a142c32f86af00660fdc08385ad1f56141a285c38d043600121c6c4f50a120efc1d383bd17de0e345e0450995de0e941dd8adb071a2b4a283c2f517811346330870d093215621cfc44d089602dc1c9839e88d313d423444c186ee22fa125c165124904ee27a84c109a2108409d82b9082e184430385ff0892113c0498091112a25ec4c6824b06f2262c2f58ad915b60ef45d88f6d06b913d609881c689a304ec224844b130d04ee26084190896259a04cc0990a1a04ea260c44912fe0ae4227897901220ddc4494485884e10644c4424b889211342258985130e0e1c4bf41c7890a105c0a6813915a20ae404885ff089213042688b950496071c4bf8a8705560aa44e786a11411092e2ff84490896261c54982ab055227543508a0c838f1124227842114ee26344658379152a071c5e8835b178a18442ff824b0a59071e5908b37038e2faa268c485057202442608449145e130426884490896113c2108a2089a31124226844b151e2a4c1c38a868983113c2608419083a1336534837711891306225844f096e0ddc39544b7917e109c4644485882e181c2ff85ee857312dc2248485098226fc20b814d05721332260c449090a12dc2608974899f2e445a8813104422b5a25bc485082e053422584b70572112c24284d1099e10644b981651225133e267897089c302d40d6c039035a01ca268c9bd083226ea266c4850892112c25b84cd14b1133e0b28910899b29742108a50896f12dc213841914b513060b28914896f295c20e8a4e894f129c5778223158d129e118822116c9121e00881ac890b12141a6833f17b51216225844f0665120e2c186890b6612d47968e3c89030ddc1bc8a8488ff159c2b0823288f708c464444798b0216ba239c1d10ec511c60768e491fad118e31d8ec688ab12742b8444780be249a222c5f90c0a009c296444382e23bbc25a802c888302a4015443982b62f2a218c089011a0972030cac106d2018206ec49f1c610006000800b01b910ae30585fd0b59108e268845f099d107e25b8ece803300644cc441580321b42063c019018d103600c8f5a880700642e2411f8032047a08bc019022d0fbe00c8e5c87cf00642be4119803204621f0c0191e790f2e00c8bfe875b00642a543a9803215ea1afc0191f250c6e00c8f30861b006428c42f180323daa175c0190e350ad600c8f08853f006475e428f80323a4a146c0190b7909f600c8e4284bb0064720402b803200aa119c019090d074600b8780803f06546524017802e02d40e84017803e005c03981d182be05846e981c503a2064c0cd8c5883a3057c0b08c33032230820e7c6c50705052e0a58b6a82bb11cc23d84dc828300dc3d0411381520c32087c4911e8103e607c8232817b01ec4dc40a1803207341688f14804b14f4546400f85a207340af8161001e028417580250c560a840d38cf1021e02f40b9816502ba07ba087c00f0c5a1db4087811301221cda089c10f0ece0dbc39b8025001e0f543b4410f86fa1d9c16882eb0542069c0b080a106fa003c012862b090a11cc00b843b1a8a17c42f784530c0a350c1ae8f6d0b5234f45ac8af6804b0a3c17580a1001e0b440b1815f02c218bc012810f034e33c4696817303fa073a087c02505d60284168816302be1d640b98cff03fa0ad43bb402587960bac05082d108e6057c23d81610ef61d7c0d3802519e102860b18161001e3c3c087862d0f020244050829b03a20f5414640a18142043c048800f0c5a044c406880107aa0dbc40240a18032043c0488781001e18b40b181611e1e1214239848108f607b431781d11d4a0a7c5a18141169a))))) (q (q (q (ReplayFast.packedGroup 6 0x2482181c8e911ba26dc13388e08003000422342f58002107a16ac00105a90bc6000888485c7000453042e180021a5a127c001049d0b360008e5a8583000429b42bd8002197215cc0010d750466000811880f3000403c429f8002150213dc0010a7109ce0008ed284770004719423980023a5a112c0011275087e0008e6c8407000438341e38002230a0e3c001147906860008ecc82f300042da415780023d4a0a9c0011f1d032e00080ca829b00041784145800228b2029c00100a504d600081e2824b000473f40d780021b9a06ac0011ddd0306000829e8177000472f40b980023a62058c0010181026e0008616808f00040ab402d86b6012c3648382801b00042238312800f000476d86bd09e6021c0b0804106a23a8c54f867301363de40928e2f1f1500162598b0c800300040a98239089e0894002895f05722b5c56a833d06b61c04354863f1ca22dfc55e8abf1586015431e40058002001400381330c950006112815300020d2c19e8bda800302c40a98035000202ec1d5899505e90006016844f047200044af8153006a0bb4058804701aa124c75f86a90c7e394411280b915b22f145e8835b16fe13941918b0b001a299c15e83031a4902e61128153006a035475f86a9005a011c5ef8bef017204d206ac02d01ae304a05cc0b9005a113c11c800112be2f3c1ad80b10c7e1a047288b7f00122c7c06a820281af2b645f5400988ce119400440d5848e3a3a023c15306960cf41128c1315b22f42016c153005a011c19e82250342035a023c04703420352023c153092e00d41e082f90d52394422782390002257c016814d03420894226844b01ae2af4023835b028905360a98179005a054c24b803507820be435787050d52394431f844f047200044af80b1029a2c8406b84e5043e156c23281c706b6002619180090611087e0168005000e175c09b821e834305e40a9402d82a6125c016414d829a2cda000c225000100b60588d088003054c01a832504762de43558643091e06840008bdb0a4e131c139802d17be16445b94273864a065413d4001864a09ec000819504e500060a98035064a08ec5bc86b30cc61aa431f81a101622dfc171835b00020c2211dc153069608ea15ecbfd15b22f8a0e3c1530d66198c0e38bc515fa05e45a7427b8162054c58a866f0d6200d475f8af704770cf41128bda838f054c01a80b11cc9054e0a98005000e0d540a98f690471054e11c823b176a071c0a98005000e041409b8244838f08e43848bab0162113c13d89af06b6071a13dc27b04721c245d5835b044a2eb213dc32502a62f0413d859116d909ee058844f064a06844e189c517622b4456984d105c5092e23b846f09b508ee0a983e30bfe1124226860d0b5e0fa20a9c2390162054c2278ad9167a2ec41128bad0476257c5d5824b07c604241ad80e91389092e11d8b3d08d22ed211dcb3d04722db4192802d032e1c245d58bbd044a2eb430885ff089e14b41ad8527123d08e615c8efc844b0014003844b089e2a0a10fcb9515fa2d220e3c005000e112c2278fc315062eb20dac02f032619920bcc4970449056623b856e829b2bf4591406d805e01240c9806c826b2bf45b240b182b202c45c48005000e08c40998aca8163056409a8b450436001400381530c1a112c227853f01620c94016817104b638fc10982150046071c2f4827f032a2c9c574846d09420ce45b68b8516e60d140e28bd6816305340a980b0826b087c110815902f22b2c0028135000d05e65b481598476092c0ac8325032e00b20acc24b02f211a413d815882f3092c0a6c49d000a001c30a860702a617fc0a6860d047204d45aa825904b614fc5458179088608cc14985a9036a120a13dc3e30496054c30682bd02e2096c13d42bd8496054c016849d0212092c00280070c2a181c0a985ff029a183411c813516aa096412d853f02f22a2c2218233090606d4149423b8476092e12582b9800a04cc003423b847600b4234844d089e18340a982bd04b63c5c12c853f0436089c15c8005000e2b6422685e917322e3c5ca83c312090af60a9827b8472042211dc23b04f50ae62ff860d0ada11542d9427b838e001409b8006849708a41158aee847718340a9817104b608e400280070456089c09a8ba6847300140038e3f026a29ca112c225163903b60e280ec838f071c5658227159d071e114822d16d105661148ade828b2b345e2413b856e07e208ac4751e59037e4a08943083a251206bc44d08962d445668bd081ab11342258b61159a2faa058c4690211025e2408a64808f2d441ad8b4e800b0ae4224844f0122001404b838d008e0e3c4e74047808e025c0588bdf0462035a058c097071a011c06b82b902760cec5908ba5173e11f477880b101aa02ec59b81c517d5035601a849b05e61acc33180df046208e40e28c1281632f045d88bbd0baa0b0204bc04701ae2b6404b83a7077a2f445cf8bb0812f071c56c804701ae001415c80910276113c04b80b1060e0c7408a8b87174a03543434115889e071406a868714162e9457a8b3481ab0adc4528377140d02c606b8005057202440e38449089629fc54382b113ea16ec08a827a812f071c023800502760a5c22485d10d0e2e945ed823b038a273c59a8aaf099d011e002813b0892112c1258047084e10844ea81651259011e06b824b000a) (q (ReplayFast.packedGroup 6 0x17842ef84f68bc330ec1ad8c388bbf16347da80bd04fe02ec6278c0d18820ed439943038606086c57b45518aa2316a2edc5db0386164c2eb8dc48bb7354c67d85d78936064c2f945d397f635822e5c69903862cac1a48d528b8b33e468e45b59b5e316a2a4c35b07061afc55e4111822237120e7cc6118b6171463241678b6a00bc2a4816700d6195435987011bd237c40e78d1c82cf059c0c98d1d1a42348c1ad84d08b6b30c463081cf18c916ce0af80af059e30d469e8d3f0b66350226dc341039d129e05a8c20839f2dfc1ad84a682ef309c6148c2b006e073c75f40639dd6018a070c1c5180a064c0704175867a13a403a835b1e4e2dfa031c5b503d60574031817702ea12d47858f1b09121274022801b00ba01640f684da822304440e18d591aba0cf42e2c35b0aa314ec38041119a9237240888dcc89b702bc26d8d9f1c16066c115806689b702bc16784db0336137669c81c31b25136e48688f300ce393c15285511bc905d626d84b309ba1224057806302ee07b40328dd3121a23cc0ba8d1d1b3e09b4604417583d601946e988db0966137424e8489136202bc2e288e702ea0b2407e83150ab201144a8833b1c7505d648689e311d6342c6df817515520b6a2e2c90d0966137424e84891dc20c3c02280fd00ce393c4f185511b7d136e057806302ee07b44d88a7509b5164e67d81c31a25072e67d81cb032619ec46d8bf11201136e2a4802f00ca374c486806b11e6193c32a86511c8a1acc33484db1bd234746cf82670d29136e24d8327162a0cec19e826d1d4e36a20bbc0630b6a07ac0ae8069038605dc0b884b51e5e3c6c0018c530036017402c81e282ef018c05a8c5b0b6a01a40e18c5303da05dc25984dd093a31c455a8c4d1ba624342c985c518d505de24d803718c230c4256804d189a374c4f1890d11e6091c136817680d302d461f40638b6a07ac05781c5039202d4587806300d23c2c78d849d008a136c6aa8d330b93066c1158c0089b701a42da81eb1e36071405a81c9161e018c0228495015e0d2c39042cf82e2000c0f14069838a072429185b5016a2c3c03180af059e12cc26e849d00d233cc6aa8c05045634ca034c0af09b63afc1ac86b31dc219540228068859f07140e485b503d602d45878063015e29d40f685c919e630140c9890d11e6236c480862304da2b7416745c9892a0714057834b0672306c67a433980920ce22e3c1c519ea3164025819b18210ce60c98c1080c716d40f5815d0a4602bc61b8a9d186a02cc0f68ebf06961aa4355863f0d8a0e0c1ac8063096a3b7c78d808f81f6006c0f1406382ba26c403184b3061e2fdc07e89e280c730840598a9d18722dfc61d8ea700fa0ce4047825d078a018c08f45c589662aec2dec12b078916ee0e28c368b6f071461c45b5936207ac5cb4017802e1d8a0abc161044a13c40ab41bb82c2134c0dd830f0b02009a1d2c6230749055e16482330a5e055c12b45b386b6136a2d3c5a30c6205847dd8027059a13c4190430391c6038647989091202236c15280e085470c0c4db82710f1d06ee0dd81b908ea2d9a14dc29b14060a8c4f2429b85520a6c4f6459d8752054a121c27b02ae090a088c07509d20442037c6b700dd096629782588b37053c053810b021200ec039459784fe1616109847d064115de77f8e570aed15fe1628e3d1da215da2bec083037d13d62d1802683c704ac04681e309e915ee01f810c8ad7127413d856a8af30ecc6734577896a08ea2bac60b0bfa16ba284c509058115ce78c85ad0b06063a143c4f1050d111e06484468ae31734573456f85060892143c2870375158614f8ee68ab70cac72a436187860d84023431d8c6a0c722acc0010629153619181868507180c1418258831b01640c6450b8a16329a2a5c0d5031912de1de831e87830c7c1e08eca883b12dc20c841d1189150645d83751181032e0658ee68a7314e41de83bf1b4114e66cd83c11b7114de1dd8ca28a6b0f041df8dfc87670edc1dc83b31c0914be2c38585046514760e28c3c8a3306fc23e82188a1b13bc04d450b844235b2284c285008d0f0e02f83c289fb13f42848de30b263752284c5910b2a37621cec39d0ded0f9e1f385ac8a0f040402344fd9b2a36442c78d8c89ef362c5bf8d8889eb063408b827d008d136e249834b09a314ec19344cf829204e2266c6030bf216b2263c12d008d13061c186c3001318fc72880090c99129e35c8382892f36541188c98839f1aac1ad81ce890709740a94481891e2a6a234c04909563d3a200c103008d01e603c8094878f045c02343c58166011a09fc6e30dbe1b3436983c5078e17d409f840088cf0a342f5444f880610fa226c25d0211112e447896306ee25a2224c49900662b221d2c5790749111e0ab821488871c8c34484b109b910fe2778338883f0ddc48041a384ca05cc0d143ff93f2228a013c2c7004e026a1fec6350b5d0486090802a87f70b1431c81c687af26d44d7837513650f0e1eb8f64871f03fc1c7812700a50e960b982690b390e7e16480f5008d068e0d186771d390db619785c91f5a0db21c7c47300f20c6a179c49b05e50e3605081e4864b074c35e432380ba0164023431f863e0c8c66e83bb19810c8e1d183a519950c7e5f08ce6863b160c2d64313862625ac4b084f712dd0c4e5788a1909fa292a183c91b083a) (ReplayFast.packedGroup 6 0x29d429180af00c6095c03480fb031238640e18549067e378409b8e2881f731940e18549067e314c09b8c6c80d302bc03481891acd018e00680b500d6019c29681eb016614442878a750a4602bc00b80fb03122d4c6b580630c2602bc70381c31bc205d4047c4b9011e33ba0bac04b1b9634ac4a8817506760b3a07dc0af039e02447534063815e01a40318d6680d70034033852d03d62d4c309806b01f633bc19181c5039204ac69f40fb801a019c29681eb16a601ac51b80b50b6e148c057848b038a00bc0b28cf480d7003405a80670a5a07ac5a980b30a22143c53a8523015e01ac25c8cef01f6006c0bb818902be184c0f181ca82ef148c00681eb14ea019c296850f016a01ac3098cef003612e407d815f16a602cc28880af0a3a078c0fe406b96a602bc0bb848b095201ac12b8189015e07140ff406b82ee12a403580af031101ae5a985bb06960b4c01b806a85a70714253417796a602bc5fc817704ae071426d8d5a84af0d44753417796a62fe428e80af02cf071419c8d50813300dc255806b832a1202033ca75001a07b40f585230bf6180431586310c6e02d40bb806718c23844057802f0922067c0b280dd1202236c479890903860262033c0af02ce095c0338189009636ec6b3802f0336070c0358de10c9e18fc169845f09120c241ad8e311c310b4e53d813119d1019e0578066859f3a9c70c40679ad6012c0318dbb0336019c486826d11e5095e0b38c3f18de070c62980cf092206747a286fb0ce2043c0988c1c82cf02cc5cb84751f6a06940b38dcb01b90626248806282ef003405a86370c5618042fd8a7503da07ac0c48176849f00c40b2417782ee16dc0e280dd033e355a0c4c523001a07ac0f68a750bf6180431586310c6e02d40c441ff85be30ec2f084e5068213020fec1c5092a07240318d46839707140e48c3483770d042a4418982ee02bc0c441a782360a6a0c4c1c5092a062402580631a6e066c2e480671ad2086c2b64189838a033c61e819d01b905de059817680c700bc0314177972e11d47da81a502ce308c06e4169805e059206ec90111b623cc48480dd121d059e0c4824f04ad05960cc8468822311ac23b856881bb2b8475582d280c7067c4be404581061002016c57b07950036294800d00fa011406e806303d62b0401684d509a6148c05780b5002e04441ac816502ce0b24163800303fe05a40c982db16be23ac0fe88f082cf018c26984d5008a003405a801702ce13bc20180911d45059e0d082cd0786042a0b2c1670aa213bc201833b066d044600b86bd00fa037456084d509a60c3c227858102ca06840e1817681c3070c629400d808a018c26a88e71dc20044725806303d6011447380e1158200b40578111001a000c5ec81ff067a175a006c4d3001a04b409585cb0bb5044603181eb008a239c070895f005a134c55a8069001a070c0958c5281c33b8400d863116f606ea022c02d00c607ac26a84d30c6202bc53a80e1016a14a4088807d01ba005c22782251dbe05940e1804502ef2e840988154808b018c01680b50a520444269807d14ea135400b844f03d618c41128edf059a1174022416798b62ad416680bb18d631c46e98c4d076a08ac4a941659aa630fc67d81cb05b6089c69c411182ee018c00b80b3005a038405a81eb09a6148c05781650386059c78d801b00ba0b3c08841678a4600b407080b5015e073c0b28063002e14a453a81eb0c62059c2e281931202236c1b781a7121223c427a845c839f16d40e741659ab2354c61f8d5d09360d6c19e84d081c329d4016806303d618c403d8b7b172e169c05a84f108ba089476f80459ba62404484836f012223fa016c06303d602bc0e2802d008a037435e80b5060603740e286bd016a2c3c56081c90a4602bc0708359070633cc69e85bb0326059422e8d4d1212114c09b8d4e87070d2c29d8ebe82cb134c55d812b08b1011601681c500c607ac26a8631015e239c4af8ee10022011429481bb01c2000c5998a9d03260d045ce8e4b03fd03863188529037607b4770895f158207240e280af000204b40958f4b186a0384678402d80c607ac26a84d314ea00b40b2807d02be05c476f844f0006160c0d04165805a03740e280b5015e07ac35e81650607000c54e833903fd0596057806314ea02d401680dd03d61af403e84d509a605940f68529002e113c16680bb08ba0e1407085c682cb07ac35e80dd00fa071426a84d3186e129c0f68529002e0d2c22782cd08ba2fdc0c88302805b071405a81c900c6135426986310a4602bc05981eb0a520594016815f1dbe3c6c2c18011003601740138fb501221ad42d9416580063eec59784db166500b629480b500c602bc0b2802d0b52169c1c18177070b12540e28cf317e635541158c088707071461b817781220bf2016c16503da07ac05a8a7500c6135429180af08ba05dc01780e11f8e345c68c83411d6e00b20bbc0af1f8e315c61384db18a9059629481ed03d6071405a8a7500c6148c057803702ca169c1a58ebf0d561b141c183850bc2177c22880e082cb14a40f681eb016a29d40318523015e11741a581c9038a1c0435586c507060c0c0b281770336064c2ef84f71a05177e67a835b19ed13de0c9819b0b1a3ed405e827f0176370c6838cfd076a312a0bbc2ed0e021aac36283830d5218fc01b81770322))) (q (ReplayFast.packedGroup 6 0x5dc0f7859b03ca039c03d83ca82ef3aa40f482a107d205da0dbc1b703c90f561b580a91e3505de0bb8c0c8787242c443838112110f0628f83b4875323fc443837d121106960d2819d07510ee62e981c9038a350a1dac0ab03c90a1e443841f1211094e0e985dc813f07bc0fc809f03c9077e01880351829010e16b828700862d740ef809b04a614221d9c18b04310ebe2ae84610aad0eae31c80d28753066c63443a580f60e160eb8b7a87070c8c78d436f8b4a167c1b74375801a22621b7c0c104f611520f8c2c503e10db631a863103f108be6c6822f1b650b2e0c5821683e30b2c0f7c1f103dd03362c180cc841b08340f540cd861a03321afca1716e227da0f6c1ed06be232c1bc8a7686bf0dd41c088bc819b033406042a7940a295c15389ba867f07bc79181f883e300340f84339897e0da2196c12f008d0c7e2f281c6862f04ac023430988d63c920f6c8cd152a0ddc53c418b8192062a0c0c8eb1532243206ec0dd063e0efc0f6413d88d611dc4f740cd830204f2031c0cd0192018c10943038c5216b217ac4eb0a1907060e0849111bd0b9e112854a85a70b4c35e42db8db2026a169cf8b0ce50b3e7428a80856b14bc0e742a3845e3f12150cf2f0afd009e3188026800f2bcc0034029875600a214cc3b90a6909ae0a8844681db12540764265801e10c212cc51706d903560b880d482f706640bd425796aa0d7a127c22d045e32a2121c34b067a36a2106c3af041907ae0f583b3132107ae6fe8dff077e330a0d3c1eb034d08361da857883ff09640af825483db0e9c25b8dfa83d70d241a68d9e839f2d541f041bb868a369a0d3cdb70696366a0c5c0cd008d062600783a882e718c42d64165935a286c4f38a1d009e277a0aac1550485055e479899702e6276a06ececb078237dc18f40bf854e2362059c32303150246203843c801b073c0488f4b001a0b2409680be801b024400681eb08ba2d6c1f183f103da02cc26181fe816702447a5800d0542037405940bf81ea0f12048c1ed001a02444ad409d84f63d82048c165031206ec04e81ed03d6003404880bf015f09ac13889b6812306ec04e800d054207b40f580b501d210c472b81a7012224d44c680af053a255c08d83c481232dc420b81570fa20244252418987c602740068188837706ec0b2c3d5001a05920ddc09d001a0a840f681eb016a06ec12780bf04d609944a28937053a346c72b80f512720834073859c849f10c45dc40bf852e02fc4c68983128a2dc42128299082e0cb424240bf854e250c05f893e83770f8c0c4c18912de0a9c49e4189816a2d5a0b2c0911661055e214896e823f157c2b180b9856a14b2059c089011a04b412e83c4815f0b2400181731299027600688d3016607b40f5800d015e02d40b285d9023e069c0ab8e5701ea3c6c085809d0171047e05a81650bb202cc0f5800d0a4631146c9811f0326340c7d7857682cb02d4127411f988a361c018849306963afc3568e7903f63a0c69886bd1b1502be059800d054207ac318811f0a5206242ec80af02ae3b7c78d85770b06346c00e802701d20ae20abc19b04ad02be0c4811f09a6135429486310166003415081eb0a4602bc6228d930326340c76f8ac1044a055c53a8d8902ca34c40dd8d8a84af06446124189801a07ac0f68065023e130c5ad8f2f09aa110c0c4411f823e093e059824e823f18c405981eb023e3984296424f849e06740cd8c50849f36440cf8c44823f047c0ce81911a2107fe4b6895b126625241d2896483fb03ac072802a83c7019c39141cf801a234a059c00d11a602d42ec800d054202ca0e5c39f15723c1a0d3c94712ba09944a741a59b62067c62441a38862041a0c4c95b11a624cc4b481a3129105de0cd8191185905d6318852d0a1e144423f842a81ab000c06a416985ea15620b3c409087905960c5801b089d047e68181951b2103ee08f840e81c3003c1738138819f3d4401640b9824e141a059c12b08620f12047c2071e7101ae28a8e6080c70b1c023405f91d20a8a00bc00f003217b2006c00d002e18c4296872f00c6266c1f98ba8802f003406e80b503d6018c56081ed0a4602bc00b800f00be0104037808f00d6022412e81a7078901ae6e58c531bc2344c248806a811f005c00680b503d6018c5608523015e02e407d81cb011e122c0b4408f839207146a3406f8c5614b43028c2e80bf005c007800d016602d40f580631582148c0578d6b0112023412e81531f6a017c07d81cb02d2059a035c4ab00dd017e6e5808f0b2612ac037806a802f00340f580630166037402f8ac1016a005c03381ed0a4602bc39189e301c1017e03d8b970a123d9c23a8164802f003406e85bd02ea02e400680b503d6018c56081ed0a46017c47680cf0082005c4958f5104b9033e07a80af13c635ac0678c5917e6093c6eb4175801a0374059812b0de9037630086130a5902e600680b3016a019c0f58063158207b40d28fbb00f62e5c7da8f6708ea035c05c863702ca14241e280dd034e303a0b2c05f01ee0c5a07dc1c5039233c2070c0cf18b236ec017849102c9023e6b381c31bc101ae0708c3e80d334c40e28d9280cf17ec4c94063801a07ac29180670a5a144405a80b300d6018c7088c6116a6356430980af005e12440e181651b9234840af808e80c7003405a806b00ce14b40f58b530a1e) (q (ReplayFast.packedGroup 6 0x6f40508152831f1bf40dd818e86c328644538379141d0d7e4b5888f070225a2039c015003a01ca056c05101590cde1aa85f086370e8452940cb879e032a0bec4ab02f906260f8818883470c6c0844189816a02340d180e30311068e23981a2836f39341dc4189836e04940988188829715f40f24085810a0cdc0a542c18916149c1ce8a708477126c75a41719a6a07146db41219b36079c65140b182020584058850702420b02001c1710006395c77f823a868716a426f433788160cda19ac0fd0d120fda144c47d0669056623581588107020c0c582890a31072e78387230bf6150c0e582d883ff2b140f283c117510456783811503fd0cfe246858f0aa90ce61a08abc809f252c4c08983127e013c4aa4257874e36620c2c18504ad0cce60b819f196d0bc61cd824485b73cbc16d420d87c608320f0c4ed03c10b6e7e88576802f18a400b404580fe0112162c60f06c1025e1c480970a81081644882051129025e1c0809685870e1404d42ab818a2a9c0bb821085430ce41e0417f82fe30620f0c1e1149907760ee81f4853f2b9455380f502a5093e14f824f092d0a7e1148227045632ea145c18b042109ae72a83670a360c520d3c1a71369099e02a8f4c83bf0da456081de84c71074131426583a20daa015c02b03a2156a131c8c11196108446341b5836a38d41bf837b115d084e22b82da83bf0d9c1b280a919dd07460528440837701641b541b59c6e28620d3c899070226ca0bfc1b518f105de2a38f8c82df011c14582ca82cb0fb424c84911c110576109852105e1018e031821482a33e2c47d83c0825305fc07a8119020d03c60b88003025a0c8c09682e2817f2e0428140a382523bfa012c0a3004a18c406783f5001a1cbc13340a789ca05ba051c02501e2033c23981ef017e3cfc05180a7063503c601280cf0b52168c1fa83f309aa134c0068473058a16640d085290806151409b813101ba07440bb40bf8a5207bc2d381e4804f14a4013402581e20094407826a804b03c405f802501d2019c391815c804b02fc074856d01ce0094078800d02ca0cec431815082cb05947b881ba82cb15b42828151866636fc6d08dbd1a1a313c245803100922eea05fc0f11cae02fc0ae8025017e3bec72b82b313c502fe012815108e6041c2038e57034e02fc1d5816482a3009477d82b3017f003423981071dfe101c7e88f3f0dea04341f180f10a463d2c0d38a13114e28744fb8a1b06be0b0c2ea826503bd00961da81331cae278c1da815102663f4479f812d0dea04dc06783e3082e03c40068523067e07bc31b81cd0556308c6b580bf048a0d0c131802506960a7c1504151826e03c4239852302a202fa0aecc2302b90ed609b83d882ab05544f1431f8c563c8a0bdc1cd02f50a360f8850684d718ac1ff426798460a1a101c31f0285069614685ec82ab14bc3914151880e2ee2078c52b034a116c09981a50c5a069472b852b0a520554083826b01e23f4404e83b508b604dc7618ec51c7226dc101840902a1080e4db8203134e099c4cf41558a520694295845b026e18b40748155146a09120e8ceff1e7e07421dacf5d034b0694006852917ca039c04a8f51131d06960d2800d08e62f94045802d06360fdc089844a834b11cc5f2840f076a04c40458133005a0d5c1fb80fd034a017c03441a5834a075435e440f81d22f92204cfa91339101e049808b04b90ed61ec813117c90b8606282b8854f15c435e8f3a84870d2c65c4151867618dc7618151048612fc28983b503dd080e10182e1048a149428282a71b290ffe006833e87d33a8c0dd42a58bca0b5205fcc2303de02fc0e682aa817f0a9446780bf11a1047e3188473023d0f8651588b506ee291a1dccfcb087905d62398174872318c4239802705710dbe2d480ce869f14e464d853719510d1e10883ac8353139c0d4408181020cda174c3ff13f90aae6c88d87091e0ba2152c2ab11fa0a94472434391aa23d41548916866736f46868199189d098e6ce8c4702f634120ddc33304c60d3c0dd41df9b76367c68581df12ed0cce6cf8db7068636a2174cd91188a05ec68142ab85560aa4470426185ee098424042a191ee2dc4492429f8a6636b2136cbf31b3d01a626e81c900d109966268d0b033236ea131cd9b068e365a0b7c4951d0e05ba121c33302a108be14f8390840709ec51a40af815e23cc471826d121905de4558a2f06ee287a091ce8b024505461218e751b3d02ce06a80b2819f0a8400780cf1d8a3b440a88e77008e10c422e81f8827b07bc085c6371e45033e0868131027a042c079810d019e003c174413d821a04c4407810d01d239dc0a88ed10dea04f42cc856d125205dc4678a55045d05de1dc8e77034a0432067c47302ee144c06741d184de0daa0dbc13104c905460a8810a834b058401f807b1f7609740924177827a0034143415d921a23ac13188e2827b05740f881770b623b5c611810d1da238f4074810b040604f4583417782ee04341f081ef03a205740f881a503aa075c07380e90216097407981b706de0ba617481f886df18c426a84d3082a0dbc2d741a587d200340d2809e87d307bc0fc859b0a5207921f0c15d0b320a86098810c84df12cc2ac41a58aea127425740af815e280413789a482bb057475483e9034905760ae8177896a1c4c085415d89be0434294800d02ba) (ReplayFast.packedGroup 6 0x2677581890342307c00481a1183e33ac0ca826718f906860d0821f19d5068667581a103fe0aac67641a199d6018c0cf88d68247087413f800480c708fc60f8063199600c46768ebf0d6619c41a58493058e05ac15582b080c700341678c8700822a7c1aa807b19da0cec163835119a6139411f8c1f0a461f140e48cbb13723a24789812b19ce3d741c28aed055607fc675852b0342048c66781e106b6018a091c1c71cfa048c1ce8478859f0b1c67681c511a50b1e11f82af983e0a560cd8ca8847f00340f28ceb047e015c02a8ccf18fa0a540ca8008847f08fc66782af052908fe006823e852b332c01b81e519d6003429184a9052a120419d81ac852b0794675819505290ac62498c1f064e1acc32a806d18f90aae57681c50392321c02e8cba85230aac0f28ceb03120a4410f8a18855f00f455942ab867633b414a81e519d6149c0ca8099199602d4004c1e519d612447b4833b1ef6333c16f84a906a233b466984e514e20d6c00486f2854f093c10e8c87134200120f2cfab199606240f2829186760cf412c8cd283cb0be40f283591f56332c24d8037199e3e2c79782f7059e31f20f2cfab199607946768fab1996257c6678291052b2c5c63e4291995200dc24d82f70d5239140c88bd715ee1a540e2821b049e08741238c870b2e001212cc0391ee1087e2938cec83ff31f40cc84ab19da29f437c865300d907961a58cec83bb0c541b541d18b5215aa0e0c53d0195016e56283c100b607fa0dbc6310b5d05a67aa8ef50181053606882d907b217f41c640d183f207bc28a81e481230fe4068407f81220422025c59903f1009e025802702360b1c0c4807f02190246086818908e600e42038a9e80ff00e411c4063860e2472025c2c70236018c10f802701c6039c03b804a80c7009c067404b88e605341e5402780fe0fd40c48473004e038c08d82c70a0e039c0e8898e804f01fc1f983f502360b1c0c480270522024402580631c9a06dc21e82ad0b9a3cec153833105ca3e2c16a82c501df05cc0fc406383120a440b48f8b01de01fc1fa804b052205a40e0843d0b9a06241f9809104b23e2c01381dd00c603d472b84d704490776239846f0a7e0f9a031c2c700fe0fd4025829102d2070421e85cd03120fcc0488f3b05a63bcc12c802708e6018c10a8363002a0b5417f84a307cd070608d82b108663b7478881e082d3012c03f83f307ea046c16381c1087a18a42e1816883830a441f9811b058e156428d8477158a1a240c483f500fe02442e68fbd05aa018c1578244809706241fa83f300fe0a44048811b058e1f4409c8f430e1e3de415682b1052a012c56285590d122ca2025c189090e1c3c1f984731f160774751840d08ea13ac72b804b03810776243826b06ca2c240ee42959ef20a5415584bf03c10aae53686e90c0a3a8c1b242959ef20b1c2398ac50ab20a8423a8b9714da11140f9409182360b1c1ca8e4d01221c3c1c98ee70b9a15c478984770ab20b4a048c395058e024421e8405052a0da40f08559000211d4526826a83c30d940f08366852301fc1fa81c38312263a013c1890b56034c01341c183120e9a03fc47300fe101c0a9402788e607e42d1802680ff062403f811b01260b1c0e0407f81ce046c163850701c602840c4847303a204c4074810105c60a4402c868905562a9c23e807e815b39bc05641c184723cfa0c7c1890d12346c72b805505b615cc29f8073042d057e0ca81c0827f0f941c38419027e3352092c531167d036676b899b05cd01760e9863d00b20174284404d915628441b98a1e80972b147c5818e8077137c7858024800b00146c1804b1a020654255803b188601b432a86fb14fa361201dc03b0066325c5b1838e8077012c68080051b0612ac0ca84911b0a149c26586fb0ce204947484005809634040028383188500161da804b1a0200140c88d6e800b001402687010d52391431f803b009634045eb8f571af22dfc4d18d7b039a1af40af8d2e809b0d240998d80800b012c6808c9703860e6462181891f5635dc24d83b701b235fc0028d6f048235e40c882290c8e12b402688990cce2bdc1b986828733012c6808383832601241c1833b1dd63cdc6bb43838706012c680804903263cdc1a58d8487070bf46bb42f9831208fe01c8bcc8387070c6bb823f192e35bc120822911c508fe0258d0103263eac62141c3992e00cc0258d0109360be435986711ade064432341259ade38e408781248097012c0e98d2f162e310c6c28d6f0336070c0e28131192e09041cc41c39aea08fc71c81c3119d057e0e28d84822b160c181404b8096037e0c483db03dd012e6b780df1b0604546218491158235e40258a7b024b04c464b41159e5a3e8423580f50229037e5b18f1b00ba016406f81250481037e06f80f1831207ca06fcd851e36016402e801d00222b040af8b63001a0f3c09280f1062e3d2c34683831b0217c46ba811d0392037a1e7c52904c90ee6249834b017d0ed67d58d76875700e4095823886470c8c38c428f81360b547b1828e874f00940fb43a18e1e085a1cec3d102d10e361c681f28737032c023414b8292046c0a5411981fe04621c4c18903f1006600c8ef68587290c5b889fe837b26e416141b189ce06c20ddc80f03dd02c60b0825d037501fe08080e701c605840dd801b00fe046405841bb837e)))) (q (q (ReplayFast.packedGroup 6 0x2940d1400180020c42016c039005907c60f880058012088400241f1844611ea0c8c191033a34aa064c1f10191091e0f883b2838307c40e0416983e205a2121c1f1051d08e60f8839c81b307c406c404383e2010a11bc1f1064506f60f881bc810707c404140cb83e2032a11ac1f10515084e0f88212845f07c411741e183e20782112c1f1098d01e60f8807883cb07c42b041d183e20b2a0e3c1f104dd062e0f8818a836f07c4196419b83e20c5a0cac1f105e901160f88044831f07c42ac418583e210020b9c1f10a9905be0f886f482af07c41e2400183e2000209ac1f105a904a60f882bc822b07c415c40fb83e209ea077c1f104e5035e0f8823880a707c402940c183e2030205dc1f10175026e0f8809a808f07c402340d583b63982066c1f1073503160f8862b0b82071a05cc1ab146902ce0c483c281470ef414f404b84560022024c30303e206244ac804908e6158c2af830d01e10126152804a803301242c180a30606158c68d853f08e61a244ac83f3158a033400c859903dd028e0f88473009200643448583096a02cc1f780d7002d01260518d1b004e012458c8015003a03d434484730bee07fc07d40b3803216641c440a3803216642c1818901de012400c8599004e1a2468d818908e6028c2d580b3025207ba059c1f100e6085c15c806b0495028e00c85990b0606240db81f88033012400c80b9014618d407a86891a36151c0b781d90229028e0f886350d12089406a81db1e5a028c05940b983e2006431a80f50d12346c1408283008e03540ff40198172009c0f8804901ea1a2468d8189057618a421d80c50292016400c860502e60ae40398e56803307c4314858308e6089406a81350032145c17140c583e218a4165816f0f2102e606280b8822b346c572818e818b346c29f80490312009c1d040b98092160c08a80b907fa16bc31480c4822b012408a831d018b009c15d40b98d12012407a8d1b0b0606242d580b9018a05cc0ab81db03e505ce0f8856f05c102e62d580490d1212d407a8d1b05b607fc0ed816f044901260f880f51a3606240248599046a0eac083404981d21a240248b1702190126024838901d209142d4863108e6082c2b380b88093346c11b8583031207e40b98049057d05ee25e818482af07c4294839081f707c41e340999ed22ab2030c1f10755012626a8b17088501062898f8b07a9001e0248cab000e3bac65b4007813232d40308c17197212540248cab0a4e0d3402081570d4e07146418007195e139407d86f71cf213fc2ea8f49001103ee0308c1702ae1a9c2618333197207146418527092a29c40b680fa82af130c03083331972026465a834d0a4e125433586691cf2190c0fd8a7102da0a6207dccad0d8e31da04cc09901f632bc0248cab031201047b840fb9972149c26180610666305c0248cab031213941a087c5038a320c0208a9e813301241aa8caa80c30124655806106aa012465581890132018419d8cb9092a01246558cb506a232bc272852702ae00242ea84ff0dfe190c38187050be200f400782c1195a015c0bd8cb3047e2ac407d824f048a275a0bdc3b104c1055e0248fb3195502660ca826718ed01860248f69195501260248c17162e0182036c34b00d9018663b8061195a026435486b30c7e39143388a8106b2062464c819113461a5458a8287039a091c12f8ec502ad026601b8ebf197101b6293809880c3012417c8c16809301b465b817b14d61aac321806506662bdc10d8cb900c2071464180310312012463b81d3018607cc29181e5084617442c6854f144a00220bdccb900c20714641806d196e124c1a284fb195e0c9435e817b18ed0186036806506660182036c06d00ca033a036c06500da066c0e841fb838a07ea0e8c2ed048632e457b8bd7038a0744641409d83e202720e8c1f1043614ac2948c99004a093c10e825301860744645825101ad01b665c824300623afc0cd8bd7038a320c35986550312394c0368c768337066c64c429f87760022030c06119710a6663b8cad0d8e320a14ac1891ca501760f8805c8523043c3368705045216441df85d5075d049633687050249098e27380be803f007c63a415d83d60a6410683bd1c4d0326006821117060574064845884c3163c19f8465099108fe180846b1619087e11b8b18840703a414f416f8c1205ba0ffc0590cb107962458260819b0b2406641e18bce080a05fc493017d05be2a3816e834b003c0d241a186fe0dcc5134199936626bc1eb837706e906060c088e282473ba40f740bd8a4e1f1204bc1c51a75018e04b81ed084e10841318a6f06f22a42004c00900c60794067406380123384676806319d632a42d8819d0b2a149c498406186962f5a004cced017a33ac293819919a60024665834b00c60a4460f804918fa01840ef8b93199d02f65768009199633b40f28c1f03420a540e28c8700f60e140e48cbb017a0b341a58af700c60e2c654812306410686676819919a613940048ccb069607842498645034233aa0f0c009006e332a0d0cced0012332c1a581e503c2307a0cccced0012332c1a581a119d606645eb8ca919da0024665834b15ee071415341a199da0024665834b03fe068460f41ff8012332c031829083c30a545eb419983ca0aba024c049092606645fa41a199da0024665819f03fe2f5c0e28325190d) (q (ReplayFast.packedGroup 6 0x67452f400b9606002a00bc23f10262c02005c089000e3ecc12782451f560234266803d1c9611b4235801709121634048802d1bb6002c6c7402d8baa0efc4e8400b8112001c0198fab1f6600f47258489011a16340488245049e06747488291005a199c6e882671a1e021c0058d70812337946ca8de3021e0674334864304ce2a5c68a408d81123ecc1278007007a0bfc19d8e4b08da3eac1a88355099e3be40488de5011a07146a58153064102467d9803d05fe0224122833710c502366f28de31b9e149c01980a681133ecc01e8e4b08de3eac5598051020a03a410184fd0b62196a016c1250891006e04e834280171a047228249032e3964005817c8027001c1148bbe801f0b642fe83d91d8a003c009801b15f20b6400780130bfa0f64762818907963d447cc4013802600b200dc18900360f2c7508f9880f306241af407781ee028c1ef4075821a003c01c844c80db16a40a180b91382031426f405d8b520bf40a184b30962044421a8c0a80633e2452440298242079c12b401f842205dc10a40098052326c7758ca701123294653848b0a4e00a464d803108da1284004805d06a20d5464f8ca309ca175427f86ff0c86007c0618c81011a305405a8266803f3294653848b0a4e31d400f816c80bb00a47a18c9a806300a47e38c9a8053329c1a5806d00ba149c65285230926305419386b30ce20bb40188c9903920a8c014800918ea127403c80ce80db01741a58523031207cc0fc87010d5218fc72880391eae32747c5806d193e2dfc1ad8c750672074c640406d8a4609641a986dd101e081427c81ec80bb329c03a8c8100ba0d2c01b806d182a0ee45eb84e30326030c63a406d80ea320401b834b00ba01ec0b08039017e138c036405d85da329c02e8ca5039232640188c1500c302d40304075815a00dc653834b04c5017602e8ca680db3c7c241832080bb326c1a58527091601b43808c750d5a39e40fd8c81064a327c20981c900ba3262032c18906d900c603b8c8100ca326c0188ca701220714359867104020d2c03a407780ca326c018805d18ea064c6538c9b01221acc338834b00ed019603280cf007712742d4803a815b071465340779936050457b81c500ee3202048c49305ee022619d8f430696326a03ac1c5001212640f880750a4a0d3c048870b193d01d60048c9b038a0bcc3568e7901da1754651808900ea327a044c35312e101d60048c9b00ee320427381c5006e12640f88163049e086c03a809103520bcc29186a90d5a19e473c81b1035e03b413a81cd0baa07bc0f98ca305ae022406440918aa61494048847080ef093c0f8821b04fe0c8403d847d00ee0742046c4e9033e07141a080bc809b03740268fa5079a00740f285ab07ed0226096808d011209f40ab4041958a0102043c39501fa3a5202dc36900b6021c0de8edb050a0b12051c18908e603dc7548ed50212015c73780c6813f01841ec402b88e600aa025c22900950276533800d0b5212740828143035601cc05c85110962056422181e102f2086411e405380a604540118077031502061e7843e80f316a4781407783aa06e2024c55f0ac601dc02482b70bca0204314856500f2019c1c4407783760734168830c80a7075c5ae4049804e003c03b81331eaa049c407804900a604640f74049819e16a4024407780ee2c5c40780a3013a003c2af85630c52048c067830d0b42026c06085e30306038203bc09d101e003c2af856300ee028c0068123061a027a051c36f023e07e203bc09d016a203c03b843b099e034203bc0b500723a04387807702990276007855f0ac615943148fb5064201ec18684750b7e090c0b480cf08763a02024c11f0091026607f8101019d02062f385e5013501e605d809c80d736dc2938db4809b08340f5815d0146337a017c2a905d100a6017819302d5008608d82ad0271000e1d18cda8003000c0d183f509be000c00081a307e23a340c48021085a047476186dd0bf22f1c208807d0e1e07d47738f8b051100860d183f11d1a0624010870f072500860d1862d07ea00842b6827700060e22010ce8d0c5a068c1fa81f700063d0c0c48313004209dc0fc402182ca218c0778e250052382a001c003027a3d2c0c4802104423a3417e8025096a1c4c112402194463a340d183f5000218dc03583f10a5208bc31680b905fa000c0fb81890102076403c81ad0042013203cc3f501720fc41f1818900f206b40c4823b1786086c0bf408183de000e31b8a230002068c1fa8e8d000601ae2898b090e5e0dac4d880808007068c31683f50c6e1a842b681e9144607dc1f88e8d031211cc06980cb0a52000c056806b00e602641c9834680d7068c0fb81e90c6e1a8431683f507e2288c06980cb000602b42948c230301000e288806b0005032e0f4852d136206ac2e7809b07f6162c72b8f2d015b062472b80ad039501e648c891106e62222000c1a307e218b403c842d08ae000406581c7031e146c7c181a31d1a0fc403c84570c5a10b45628001054203c2077c8630011032e09680788003000418780ef02363b2203cc1a31d1a06240658103007201e2065c45b0bf207dc0d183f11d1a041c79f8eff01e62aec495847508ee09ac06584111d4507de09381330312068c07180e7051a028436e8f4b03ed088601c812d01ad068e0c4845d06150296239814f00a2) (ReplayFast.packedGroup 6 0x180c208804f09122a8417d404f8116024c0e78587101e009404380ab08c6018c035403388ee11f4237820f05d6019a016c09f0002161403d804e8057203c04c85990161008604c8025055a00ac08d8021005a00cc28f80ab1f160da47a882250146084c1e9807480670084019802d805a0d4c037407b8462025a015c11b0056034c2fc807b052502c62b680af849e0914000406f86d2002a016c11b055a02640164001800201ba056c3f51d7102a60a781ff04b500f60118f4306aa1b7400583510079010602084f9003901060208001148d029654480c2808300741c08040807b0da40124007800e00f2039c00700e50076003801c8063001c01840a1800e28c204fc00701a1016600380588137001c0654095800e1402048c00712d501e600380788067001c0194063800e018a047c007063501be003806e811b001c14a400b800e002a043c00709b1020600384de804b001c0784023800e0e2200bc0b3000f001c0118081019201b47a18025002e070a040c08103de042c7a58eeb025a08dc012408183d20f640958023019205cc03680ac807b25ac4b18379007901fe053890c80f7026403f407780ee1a1a03ac59907ed00ce019801c80e70544005401791f6005a019c07500e60dc4019407780923d8a018c189006101d60c480c680b3062402c407383120d82031c18900c501c60c483a080df06240d3406d88e6101a033c4730569017e239811680a70624387405188e609f2026c189012901060c488b4807b06244474033831222a2017c2311b41009e036850a804703d400380c8803b007406d8a43003a28c40c48027013202f44f48a4b084e008c4ff829d1f323c041f183e5014a2f240b78a38804728c400e8189017a292c213802713d216e4458815b0b323c1401182970c3626d200fc3f3003d008e00e8a3107c60f9451c801f8b0201da00eca491462062400080991162290c5f2815b07d60ddc513801f0046203c00e8a4b14522782011ca4314620b0c2138419007a292c2178a3e803f292400f89e104d2242a00fc09900022f9400ec001013203d40848b170669005604c8efa801b059c09a4007801a010400680070002112a008c27f00a5001e0088061000e003402883d9007200040378f87005d0046008805103c60184011801d013201440268001002a007c009805f1f2e066200fc01f031600cc7ca805e802b0134011805102ea005200ec00d013200e40088051009a01ec54f8023003a0e9423684f300ce0d5c7ca835d0e4604dc178805e8023013402880d50a5a3e5431c801080a300340398e6f1f560134239803901322c5c03084e115f20be412e83d900ea01440a98225017e006c0c280a1023a017c05c863100e213542d1839306ae0eb4040809a809b003401c84731cde01842708af904ba01a40288153044a00742368fc71ebe01a200ec00d0039010628980391d4100ae03080ce8047003404f401d80e602c200ac389002302bc23989e30022005405d81ef00021454235849f093a003445180f508e627f4174837d1f1602ac1b489f7010e0cac08981fd048a06dc02689fa802b003400888a31402278c0578067011e27940f7810b063e00544fe829b140616e421c89fa802b3b94469401193c600040c48473015e037c0708091148a3e141be851314360054008801d022602a41328a3b11de0c14520813f146500560c48f850a2600ac00a802300e6039407c820902f63cfc73881dc805706247c28513148a00ac0758041011a0dac1fb8f2a811b2b1418a84bb0e45010602089eb041603d407e8589011a077c520831914660e5c20c83dd1db20f8c36986df19a90246000818901c2278c05780f504e2242414380c5012239c40898209005600e40644091920a02441268ac5004a1c8c73e8066812301044788b090652241c3948902808303d404783c90122010403340e1806209c41e140df910e09c4459402f87c200bc22540138026089c116800881a3062406840179f16005a06bc1b3037901b6114821d1929017609b8133047900ee0c4801b013204345e4803901ad00a601480088037017400d803a80bb3d2402e801500d9034606d8a2f14620e0445540cb831204ea064c099020d031e0d08360818b0ea40068e62817b02f45a581f8817b11cc06280490c52134c26a80bc818b3e5428a81ba80b3240444383791215005e0c38059002d00c601888b2812f025c6df400583e208ac00240c39d8a18ec02dc05b1f15030604c8138817f006c0308244817b069409b8466817726c478581548173054c11a40b58a7e091a056cf4300490266098809881433df439140998132038c0738127008e028406f402b8a2600aa052c0a51ced028e30180a28087074c0214085832a0212041c149010500ce0068032814f064417740a38bf608e204ec14f038102461038254811b0ca40ef40898112338c66383a319b102266fc83bd167500f60c4803d08a2070c20b8473036a144c04485c10c563dcc1978e8901f63f2411980c506b90226044837d143a109c5084089811210a445a40899172109c45b408796022b14012403d807a285420c8a10807b0df41bd841b115a003451f40338a2a144c596402d886e04e200bcac109720daa005c1891f31001e0c48089000e00f4725846b1f663eac127808d0b1a16c400b800b1b9237846c984a90066))) (q (ReplayFast.packedGroup 4 0x2d402e40198046009404680990042076c0ec80af05ae00640c581290256051200cc241000a0002006c00d0032015401c802500da017c0ec804680330034011802506a61b7419280991cae01ca001c2b300050036006801b004a07640118019064a01a47c880990042000c11e82bf01690036006802503b2008c00c819b0566026c184871280373e44067400d803200ec032800d019e015406c400d804602b40328019009200940ec81db0b4200340428047013a166402480531f3e0264010821f1e0a000400180270052023a00cc02300fa013401f80af056600b2001c02d0056203c04c80210ada027c03b83210ada16342fb801b0256000401e80030e5a14f404e80cd004e09e4114818d043a324c63f8c8d18e6071401b815e800715b42d085f7026e0004114821d0006324410f8fb90152062a001c03d026e000c00d808900ee0c8400c8c85038a149c04840198ada0e8c64780191f71000e6728003199100b604c8001009600f401581370132008400080050e5a0374095802d00a601c45088e6708fa0fa2016c02b0116024c010880f000202640028137007a1cb406e8009005a01440cd802f03b20092017c00101320014010880f005604dc01e872d01ba00240168093011601440cd8033042e02dc19d802f006a028404f812b039e) (q (ReplayFast.packedGroup 3 0x3b145f440058046075404c8021002602d4057400183aa04140c281470002000c009808304b617ec16c8022800301140ea800d0b1a00540df8099030a04bc004802305ae0acc0008011144a001200ac2ad004500360068023015a18b40208003010201fa006c031001a2d2c011400d8082009400580171f1600340018dd2801b000c02b801f1f46029a004c0030046009404d82dd01823bd42df814a8007006401e8015003604c40118021008600340298137043e203c1598003000200241368171004e0ef404a400d802a00f40068afe80372c5c0674013847a004c00040158046006458b809900423cfc00a8e570056) (ReplayFast.packedGroup 2 0x2000c0118007014a0092001c0790003009400080230006016400b83c106d23e2c75c863b1d8a3b6c02d83d101ad000600e800d098a1634040800300020f04005862d008206446dd400180460014000800e800b0184006858d0102000c611400180020754006858d0006008c00280fd073e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22005 : (runProg 6 (evenMask 217) (s22005,get4 s22005 0) p22005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h70 h76 h78 h82 h84 h86 h88 h92 h100 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s22005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4518,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1256 u17 17),(R (R Z5715 u36 36) u100 100),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2318,Z6692,Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z7763,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4726,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1479,(R Z5844 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2536 113),(R Z7070 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3553⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6258,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2775,Z7331,Z2775,Z2775⟩,Z3813⟩,⟨⟨Z961,(R (R Z5401 u86 86) u106 106),Z961,Z961⟩,⟨(R u40 Z2050 40),(R Z6484 u92 92),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3050 127),Z7629,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R (R Z4274 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1296 18),(R (R Z5762 u36 36) u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2354,Z6764,Z2354,Z2354⟩,⟨(R u63 Z3270 63),Z7839,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4842 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1507,(R Z5982 u92 92),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R Z7112 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3616⟩,⟨⟨(R u79 Z658 79),(R Z5291 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1887,Z6298,Z1887,Z1887⟩,⟨Z2855,(R Z7368 u118 118),Z2855,Z2855⟩,Z3874⟩,⟨⟨Z990,(R Z5514 u106 106),Z990,Z990⟩,⟨Z2140,(R Z6526 u118 118),Z2140,Z2140⟩,⟨Z3100,(R Z7651 u92 92),Z3100,Z3100⟩,Z4336⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4610,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5781 u36 36) u100 100),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6806 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3319⟩,⟨⟨(R u65 Z434 65),(R Z4885 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6110,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z7131,Z2645,Z2645⟩,Z3670⟩,⟨⟨(R u15 Z732 15),(R Z5335 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1927 40),Z6348,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2952 113),Z7436,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4016⟩,⟨⟨Z1075,Z5558,Z1075,Z1075⟩,⟨Z2156,Z6568,Z2156,Z2156⟩,⟨(R u127 Z3153 127),Z7689,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4406⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4664 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1396,Z5816,Z1396,Z1396⟩,⟨(R u49 Z2511 49),(R Z6854 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z5224 u84 84),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6154,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),Z7166,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5373 u36 36) u86 86) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R Z6444 u118 118),Z2016,Z2016⟩,⟨Z2995,(R Z7481 u118 118),Z2995,Z2995⟩,(R Z4206 u84 84)⟩,⟨⟨Z1171,(R (R Z5614 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2241,Z6654,Z2241,Z2241⟩,⟨Z3201,(R Z7730 u118 118),Z3201,Z3201⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4528 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1264,(R Z5734 u106 106),Z1264,Z1264⟩,⟨Z2329,(R Z6702 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3256 127),Z7767,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z4777 u84 84) u106 106),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1490,(R Z5851 u106 106),Z1490,Z1490⟩,⟨Z2541,(R Z7095 u92 92),Z2541,Z2541⟩,Z3574⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨(R Z1788 u36 36),Z6270,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),(R Z7340 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3841⟩,⟨⟨(R Z965 u84 84),(R Z5411 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2086,(R Z6492 u92 92),Z2086,Z2086⟩,⟨(R u127 Z3063 127),(R Z7634 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4292 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4576 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1302 18),(R (R Z5766 u36 36) u100 100),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2362,Z6770,Z2362,Z2362⟩,⟨(R u127 Z3291 127),(R Z7849 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4860 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1515,Z5996,Z1515,Z1515⟩,⟨(R u49 Z2597 49),(R Z7117 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3632⟩,⟨⟨(R u78 Z703 78),(R Z5299 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1899,Z6306,Z1899,Z1899⟩,⟨(R u88 Z2892 88),Z7394,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3880⟩,⟨⟨Z1027,(R Z5535 u106 106),Z1027,Z1027⟩,⟨Z2144,Z6534,Z2144,Z2144⟩,⟨Z3111,(R (R Z7665 u92 92) u118 118),Z3111,Z3111⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4624 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,(R (R Z5786 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6824 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3325⟩,⟨⟨(R u65 Z446 65),Z4897,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6122 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2669,(R Z7135 u118 118),Z2669,Z2669⟩,Z3696⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1935 40),Z6408,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2958 113),(R Z7442 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4028⟩,⟨⟨(R u18 Z1094 18),Z5562,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2212,Z6588,Z2212,Z2212⟩,⟨(R u127 Z3164 127),(R Z7703 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4420⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4680,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1403,(R Z5822 u106 106),Z1403,Z1403⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6875,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3489⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z5236 u84 84),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6162 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7170 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3765⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R Z2027 u104 104),(R Z6452 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3012 u106 106),Z7487,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4222 u84 84)⟩,⟨⟨(R u88 Z1217 88),(R (R Z5669 u36 36) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2248,Z6664,Z2248,Z2248⟩,⟨Z3222,(R Z7739 u118 118),Z3222,Z3222⟩,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4542,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1282,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1282,Z1282⟩,⟨Z2344,(R Z6710 u118 118),Z2344,Z2344⟩,⟨(R u127 Z3260 127),(R Z7794 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(R Z4791 u86 86),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1496,Z5863,Z1496,Z1496⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7103,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3585⟩,⟨⟨(R u15 Z630 15),(R (R Z5278 u84 84) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1813 u100 100),Z6278,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),Z7350,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3854⟩,⟨⟨(R u18 Z972 18),Z5419,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2130 u106 106),Z6504,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,(R Z7640 u92 92),Z3086,Z3086⟩,(R Z4300 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4588 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z1308 18),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u78 Z2383 78),(R Z6777 u118 118),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z4865 u36 36) u100 100),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u78 Z1536 78),Z6016,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u113 Z2622 113),Z7122,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3639⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z5310 u84 84),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1912,Z6316,Z1912,Z1912⟩,⟨(R u49 Z2920 49),(R Z7423 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3885⟩,⟨⟨(R Z1048 u17 17),(R (R (R Z5544 u36 36) u100 100) u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2148,Z6548,Z2148,Z2148⟩,⟨(R Z3121 u92 92),(R Z7679 u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4636,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1382,(R Z5798 u106 106),Z1382,Z1382⟩,⟨Z2454,Z6836,Z2454,Z2454⟩,Z3352⟩,⟨⟨(R u65 Z452 65),(R (R Z5197 u84 84) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1629,Z6130,Z1629,Z1629⟩,⟨(R Z2673 u36 36),Z7146,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3726⟩,⟨⟨(R u79 Z752 79),(R Z5352 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u70 Z1957 70),Z6420,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2981,Z7450,Z2981,Z2981⟩,Z4038⟩,⟨⟨(R Z1154 u24 24),(R Z5571 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2223,Z6608,Z2223,Z2223⟩,⟨Z3177,Z7719,Z3177,Z3177⟩,Z4440⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4696,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1412,Z5829,Z1412,Z1412⟩,⟨(R u113 Z2528 113),(R Z6883 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3496⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1730,Z6234,Z1730,Z1730⟩,⟨(R u113 Z2744 113),Z7296,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3773⟩,⟨⟨Z917,(R (R Z5383 u86 86) u106 106),Z917,Z917⟩,⟨(R u40 Z2033 40),(R Z6462 u92 92),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z3016 u106 106),Z7584,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4242 u84 84)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5680 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u76 Z2275 76),Z6674,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3228 u118 118),(R Z7746 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R Z4488 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4554 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1287,(R (R Z5758 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2349,Z6738,Z2349,Z2349⟩,⟨(R u63 Z3265 63),(R Z7815 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4816 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1501,Z5966,Z1501,Z1501⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7107 u92 92),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3596⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z5285 u84 84) u106 106),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1871,(R Z6286 u118 118),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z7354,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3864⟩,⟨⟨Z980,Z5509,Z980,Z980⟩,⟨Z2135,Z6516,Z2135,Z2135⟩,⟨Z3093,(R Z7646 u92 92),Z3093,Z3093⟩,Z4316⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4600,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1324,(R (R Z5776 u36 36) u100 100),Z1324,Z1324⟩,⟨(R u78 Z2390 78),Z6784,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z414 1),Z4875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u78 Z1545 78),Z6026,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u113 Z2633 113),(R Z7126 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3645⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5328 u86 86),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1923,Z6334,Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R (R Z7432 u92 92) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4006⟩,⟨⟨(R Z1070 u86 86),(R (R Z5550 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2152,Z6560,Z2152,Z2152⟩,⟨(R u63 Z3128 63),(R Z7684 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4388⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4652 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1390 u92 92),Z5807,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2503 u80 80),Z6842,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3412⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5207 u84 84) u86 86),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6146,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2695 u84 84),Z7160,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3739⟩,⟨⟨(R u15 Z766 15),(R Z5362 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z6436,Z1977,Z1977⟩,⟨Z2989,(R Z7459 u118 118),Z2989,Z2989⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u88 Z1161 88),Z5583,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2236,(R Z6622 u118 118),Z2236,Z2236⟩,⟨Z3197,Z7726,Z3197,Z3197⟩,Z4456⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4712,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1469,Z5836,Z1469,Z1469⟩,⟨(R u113 Z2532 113),Z7058,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517⟩,⟨⟨(R u79 Z550 79),(R Z5264 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u36 36),(R Z6248 u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2768,Z7304,Z2768,Z2768⟩,Z3799⟩,⟨⟨(R Z939 u17 17),(R (R Z5390 u86 86) u106 106),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u40 Z2040 40),(R Z6474 u92 92),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3025 63),Z7604,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4260 u86 86)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5709 u36 36) u100 100),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2295,(R Z6684 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3248 127),Z7756,(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4520,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1259 u17 17),(R (R Z5716 u36 36) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2319,(R Z6696 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z7764 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4728,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1480,(R Z5846 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2537 113),Z7071,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3559⟩,⟨⟨(R u76 Z600 76),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1763 u106 106),Z6260,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2776,(R Z7332 u92 92),Z2776,Z2776⟩,Z3814⟩,⟨⟨Z962,(R (R Z5402 u86 86) u106 106),Z962,Z962⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z6486 u92 92) u118 118),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u127 Z3051 127),Z7631,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4276 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4568 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1297 18),(R (R Z5763 u36 36) u100 100),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2356,(R Z6767 u92 92),Z2356,Z2356⟩,⟨(R u63 Z3271 63),Z7841,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4849 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1509,(R Z5984 u92 92),Z1509,Z1509⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7114 u92 92),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3618⟩,⟨⟨(R u79 Z659 79),(R (R Z5293 u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1894,Z6300,Z1894,Z1894⟩,⟨Z2859,(R Z7375 u118 118),Z2859,Z2859⟩,Z3875⟩,⟨⟨(R Z995 u24 24),(R Z5525 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2141,(R Z6528 u118 118),Z2141,Z2141⟩,⟨Z3105,(R Z7655 u92 92),Z3105,Z3105⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4612,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1339 u82 82),(R (R Z5783 u36 36) u100 100),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6817,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3320⟩,⟨⟨(R u65 Z437 65),(R Z4886 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6112,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z7132,Z2647,Z2647⟩,Z3689⟩,⟨⟨(R u15 Z734 15),(R Z5336 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1929,(R Z6402 u92 92),Z1929,Z1929⟩,⟨(R u113 Z2953 113),Z7439,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4018⟩,⟨⟨(R u18 Z1081 18),(R Z5559 u106 106),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2191,Z6572,Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z7693,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4410⟩⟩,⟨⟨⟨Z139,(R Z4668 u106 106),Z139,Z139⟩,⟨Z1398,(R Z5818 u106 106),Z1398,Z1398⟩,⟨(R u49 Z2514 49),Z6858,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z7167,Z2700,Z2700⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,Z6446,Z2019,Z2019⟩,⟨Z3002,(R Z7484 u118 118),Z3002,Z3002⟩,(R (R (R Z4214 u36 36) u84 84) u100 100)⟩,⟨⟨Z1174,(R (R Z5615 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2242,Z6656,Z2242,Z2242⟩,⟨Z3209,Z7731,Z3209,Z3209⟩,(R (R Z4474 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4534,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1265,(R Z5737 u106 106),Z1265,Z1265⟩,⟨Z2341,(R Z6704 u118 118),Z2341,Z2341⟩,⟨(R u127 Z3257 127),(R Z7768 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4779 u84 84),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1492,Z5853,Z1492,Z1492⟩,⟨(R u49 Z2542 49),Z7096,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3575⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R Z5274 u36 36) u84 84) u100 100),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R Z1789 u36 36),Z6272,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),(R (R Z7341 u92 92) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3847⟩,⟨⟨(R Z966 u84 84),(R Z5412 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2089,Z6494,Z2089,Z2089⟩,⟨Z3068,(R Z7635 u92 92),Z3068,Z3068⟩,(R Z4296 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4578 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1303 18),(R (R Z5767 u36 36) u100 100),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2365,Z6771,Z2365,Z2365⟩,⟨(R u127 Z3292 127),(R Z7851 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1518,Z6000,Z1518,Z1518⟩,⟨(R u49 Z2598 49),Z7118,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3633⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5301 u84 84),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1901,Z6310,Z1901,Z1901⟩,⟨(R u88 Z2903 88),(R Z7395 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3881⟩,⟨⟨Z1032,Z5538,Z1032,Z1032⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨Z3114,(R Z7674 u92 92),Z3114,Z3114⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4628,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1364,(R (R Z5787 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6826 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3327⟩,⟨⟨(R u65 Z447 65),Z4900,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6124 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),Z7136,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3718⟩,⟨⟨(R u79 Z749 79),(R (R Z5345 u86 86) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1936 40),Z6410,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2961,Z7443,Z2961,Z2961⟩,Z4032⟩,⟨⟨(R (R Z1100 u6 6) u24 24),(R Z5566 u106 106),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2214,Z6592,Z2214,Z2214⟩,⟨(R u127 Z3165 127),Z7708,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4422⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4684,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1405,Z5823,Z1405,Z1405⟩,⟨(R u113 Z2525 113),(R Z6876 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3491⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6164 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z7171,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3767⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z2028 u104 104),(R Z6454 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3013,(R Z7567 u92 92),Z3013,Z3013⟩,(R (R Z4228 u84 84) u106 106)⟩,⟨⟨(R u88 Z1218 88),(R (R Z5670 u36 36) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2254,(R Z6668 u118 118),Z2254,Z2254⟩,⟨(R Z3224 u118 118),Z7740,(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4543,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1283,(R (R Z5755 u36 36) u100 100),Z1283,Z1283⟩,⟨Z2345,(R Z6712 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z7804,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4792 u86 86) u106 106),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1497,Z5865,Z1497,Z1497⟩,⟨(R u49 Z2547 49),Z7104,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3589⟩,⟨⟨(R u15 Z632 15),(R Z5280 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1814 u100 100),Z6280,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),(R Z7351 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3858⟩,⟨⟨(R u18 Z973 18),(R Z5424 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2131 u106 106),Z6510,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3087,(R (R Z7641 u92 92) u118 118),Z3087,Z3087⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4590,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1311,(R (R (R Z5772 u36 36) u100 100) u106 106),Z1311,Z1311⟩,⟨(R u78 Z2384 78),(R Z6781 u92 92),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4866 u36 36) u100 100),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u78 Z1538 78),Z6020,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u113 Z2623 113),Z7123,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3641⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1919,Z6318,Z1919,Z1919⟩,⟨(R u49 Z2921 49),(R Z7424 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3886⟩,⟨⟨Z1063,(R (R Z5547 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2149,Z6550,Z2149,Z2149⟩,⟨(R Z3122 u92 92),(R Z7681 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4638,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1387,(R Z5799 u106 106),Z1387,Z1387⟩,⟨(R u40 Z2465 40),(R Z6837 u118 118),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3357⟩,⟨⟨Z459,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z459,Z459⟩,⟨(R Z1630 u24 24),Z6132,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2678,Z7151,Z2678,Z2678⟩,Z3733⟩,⟨⟨(R u79 Z753 79),(R Z5354 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u70 Z1959 70),Z6428,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2984,(R Z7451 u118 118),Z2984,Z2984⟩,Z4040⟩,⟨⟨(R u88 Z1156 88),Z5572,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2224,Z6612,Z2224,Z2224⟩,⟨Z3191,Z7722,Z3191,Z3191⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4700,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1418 u12 12),Z5831,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2529 113),Z7055,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1733 u36 36),Z6242,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2745 113),Z7297,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3793⟩,⟨⟨Z922,(R Z5385 u86 86),Z922,Z922⟩,⟨(R u40 Z2034 40),(R Z6464 u92 92),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z3017 u106 106),(R Z7586 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4244 u84 84)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5683,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u76 Z2278 76),Z6676,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3229 u118 118),Z7747,(R Z3229 u118 118),(R Z3229 u118 118)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4556 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1288,(R (R Z5759 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2350,Z6742,Z2350,Z2350⟩,⟨(R u63 Z3267 63),(R Z7817 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4819 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1502,Z5968,Z1502,Z1502⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7108 u92 92),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3613⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z5287 u84 84),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1873,(R Z6288 u118 118),Z1873,Z1873⟩,⟨(R u127 Z2849 127),Z7356,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩,⟨⟨(R u18 Z984 18),Z5510,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2137,Z6520,Z2137,Z2137⟩,⟨Z3094,(R Z7648 u92 92),Z3094,Z3094⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4604,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1333,(R (R Z5777 u36 36) u100 100),Z1333,Z1333⟩,⟨(R u78 Z2394 78),Z6785,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z415 1),(R Z4876 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1548 u86 86),Z6028,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2634 113),Z7127,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩,⟨⟨(R u15 Z726 15),(R Z5329 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1924,Z6336,Z1924,Z1924⟩,⟨(R u113 Z2943 113),(R Z7433 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4008⟩,⟨⟨(R Z1071 u86 86),(R Z5552 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2153,(R Z6562 u118 118),Z2153,Z2153⟩,⟨(R u63 Z3140 63),(R (R Z7685 u92 92) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4654 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1392 u92 92),Z5810,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6846 u118 118),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3413⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R (R Z5212 u36 36) u84 84) u100 100),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1659,Z6148,Z1659,Z1659⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7161 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3741⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1978 40),Z6438,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2990,Z7465,Z2990,Z2990⟩,(R Z4198 u84 84)⟩,⟨⟨(R u88 Z1162 88),(R (R Z5598 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2237,(R Z6624 u118 118),Z2237,Z2237⟩,⟨Z3198,Z7727,Z3198,Z3198⟩,Z4458⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4716,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1470,(R Z5838 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z7062,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3527⟩,⟨⟨(R u79 Z555 79),(R Z5266 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1737,Z6250,Z1737,Z1737⟩,⟨Z2769,(R Z7305 u118 118),Z2769,Z2769⟩,Z3800⟩,⟨⟨(R Z940 u17 17),(R Z5393 u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u40 Z2044 40),(R Z6476 u92 92),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 Z3037 63),Z7611,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4262 u86 86)⟩,⟨⟨Z1235,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1235,Z1235⟩,⟨Z2300,Z6686,Z2300,Z2300⟩,⟨(R u127 Z3249 127),Z7758,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1260 u17 17),(R Z5718 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2326,Z6698,Z2326,Z2326⟩,⟨(R u127 Z3254 127),Z7765,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4732,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1481,(R Z5847 u106 106),Z1481,Z1481⟩,⟨(R u113 Z2538 113),Z7072,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3563⟩,⟨⟨(R u76 Z606 76),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1765,Z6262,Z1765,Z1765⟩,⟨Z2778,(R Z7333 u92 92),Z2778,Z2778⟩,Z3823⟩,⟨⟨Z963,(R Z5404 u86 86),Z963,Z963⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z6488 u92 92) u118 118),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u127 Z3057 127),(R Z7632 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4284 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4572 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1298,(R (R Z5764 u36 36) u100 100),Z1298,Z1298⟩,⟨Z2359,Z6768,Z2359,Z2359⟩,⟨(R u63 Z3272 63),(R Z7842 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4852 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1511,Z5990,Z1511,Z1511⟩,⟨Z2594,(R Z7115 u92 92),Z2594,Z2594⟩,Z3619⟩,⟨⟨(R u79 Z660 79),(R (R Z5294 u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1896,(R Z6302 u92 92),Z1896,Z1896⟩,⟨Z2860,Z7387,Z2860,Z2860⟩,Z3876⟩,⟨⟨Z1023,(R (R Z5532 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2142,Z6530,Z2142,Z2142⟩,⟨Z3108,(R Z7662 u92 92),Z3108,Z3108⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨Z88,Z4620,Z88,Z88⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5784 u36 36) u100 100),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6818 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3322⟩,⟨⟨(R u65 Z440 65),(R Z4888 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6118,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,Z7133,Z2665,Z2665⟩,Z3690⟩,⟨⟨(R u15 Z741 15),(R Z5339 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1930,(R Z6404 u92 92),Z1930,Z1930⟩,⟨(R u113 Z2955 113),Z7440,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4020⟩,⟨⟨(R u18 Z1083 18),Z5560,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2210,Z6580,Z2210,Z2210⟩,⟨(R u127 Z3162 127),(R Z7695 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4412⟩⟩,⟨⟨⟨Z141,(R Z4672 u106 106),Z141,Z141⟩,⟨Z1399,(R Z5819 u106 106),Z1399,Z1399⟩,⟨(R u49 Z2515 49),(R Z6861 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3465⟩,⟨⟨(R u76 Z488 76),(R Z5234 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6158,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7168 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩,⟨⟨(R u18 Z875 18),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R Z2024 u104 104),Z6448,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3004,Z7485,Z3004,Z3004⟩,(R (R (R Z4216 u36 36) u84 84) u100 100)⟩,⟨⟨Z1181,(R (R Z5653 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2243,Z6658,Z2243,Z2243⟩,⟨Z3210,(R Z7732 u118 118),Z3210,Z3210⟩,(R (R Z4476 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4538,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1273,Z5743,Z1273,Z1273⟩,⟨Z2342,Z6706,Z2342,Z2342⟩,⟨(R u127 Z3258 127),Z7786,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4780 u84 84),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1494,Z5854,Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z7097,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3577⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R Z5275 u36 36) u84 84) u100 100),(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1809,Z6274,Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R Z7342 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3848⟩,⟨⟨(R Z967 u84 84),(R Z5414 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2095,Z6496,Z2095,Z2095⟩,⟨Z3071,(R Z7638 u92 92),Z3071,Z3071⟩,(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4580 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1305 18),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u78 Z2378 78),Z6774,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3293 127),(R Z7852 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z349,(R (R Z4863 u36 36) u100 100),Z349,Z349⟩,⟨(R u78 Z1529 78),Z6006,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u49 Z2610 49),Z7119,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3635⟩,⟨⟨(R u78 (R u70 Z706 70) 78),(R Z5303 u84 84),(R u78 (R u70 Z706 70) 78),(R u78 (R u70 Z706 70) 78)⟩,⟨Z1906,Z6312,Z1906,Z1906⟩,⟨(R (R Z2906 u104 104) u118 118),Z7412,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3882⟩,⟨⟨Z1038,(R (R Z5542 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2146,Z6540,Z2146,Z2146⟩,⟨(R Z3119 u92 92),(R (R Z7676 u92 92) u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4632,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1366,(R (R Z5788 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6827 u92 92) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3345⟩,⟨⟨(R u65 Z449 65),Z4902,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1627 u24 24),Z6126,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u36 36),Z7139,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3719⟩,⟨⟨(R u79 Z750 79),(R Z5348 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1938 40),Z6412,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2977,Z7448,Z2977,Z2977⟩,Z4034⟩,⟨⟨Z1129,(R Z5567 u106 106),Z1129,Z1129⟩,⟨Z2217,(R Z6596 u118 118),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z7710 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4692,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1407,Z5825,Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R Z6879 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3493⟩,⟨⟨Z512,(R (R Z5240 u84 84) u106 106),Z512,Z512⟩,⟨Z1712,Z6166,Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R Z7172 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3769⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2029,(R Z6456 u92 92),Z2029,Z2029⟩,⟨(R Z3014 u106 106),(R (R Z7576 u92 92) u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z4238 u84 84)⟩,⟨⟨(R u88 Z1228 88),(R (R Z5671 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6670,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3225 u118 118),Z7742,(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4544,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1285,(R (R Z5756 u36 36) u100 100),Z1285,Z1285⟩,⟨Z2347,(R Z6736 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3262 127),Z7807,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4795 u86 86),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1499,Z5870,Z1499,Z1499⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7105 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3591⟩,⟨⟨(R u15 Z634 15),(R Z5281 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1815 u100 100),Z6282,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),Z7352,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3860⟩,⟨⟨(R u18 Z974 18),(R Z5447 u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2133 u106 106),Z6512,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3091,(R Z7642 u92 92),Z3091,Z3091⟩,(R Z4304 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4592,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1320,(R (R (R Z5773 u36 36) u100 100) u106 106),Z1320,Z1320⟩,⟨Z2388,Z6782,Z2388,Z2388⟩,(R u127 Z3297 127)⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R Z4867 u36 36) u100 100),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1539,(R Z6022 u118 118),Z1539,Z1539⟩,⟨(R u113 Z2624 113),Z7124,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3642⟩,⟨⟨(R u78 Z716 78),(R Z5323 u86 86),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1920,Z6320,Z1920,Z1920⟩,⟨(R u49 Z2932 49),(R Z7430 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3959⟩,⟨⟨Z1064,(R (R Z5548 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2150,Z6552,Z2150,Z2150⟩,⟨(R Z3123 u92 92),(R Z7682 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩,(R (R Z4384 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4640,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1388 u92 92),(R Z5800 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2477,Z6839,Z2477,Z2477⟩,Z3359⟩,⟨⟨Z469,(R (R Z5199 u84 84) u86 86),Z469,Z469⟩,⟨(R Z1631 u24 24),Z6136,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2684,Z7158,Z2684,Z2684⟩,Z3735⟩,⟨⟨(R u79 Z754 79),(R (R Z5356 u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u70 Z1968 70),Z6430,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2986,Z7452,Z2986,Z2986⟩,Z4046⟩,⟨⟨(R u88 Z1158 88),Z5577,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2230,Z6616,Z2230,Z2230⟩,⟨Z3194,Z7724,Z3194,Z3194⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4708,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1447,Z5832,Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z7056 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3500⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5259 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1734 u36 36),Z6244,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2762,Z7298,Z2762,Z2762⟩,Z3794⟩,⟨⟨Z934,(R Z5386 u86 86),Z934,Z934⟩,⟨(R u40 Z2038 40),(R Z6470 u92 92),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3018,Z7587,Z3018,Z3018⟩,(R Z4250 u84 84)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R Z5689 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u76 Z2287 76),Z6678,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3237 63),Z7754,(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4558 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1290 18),(R (R Z5760 u36 36) u100 100),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2351,(R Z6746 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3268 63),Z7836,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4821,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1504,Z5970,Z1504,Z1504⟩,⟨(R u113 Z2569 113),(R Z7109 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3614⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z5288 u84 84),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1885,Z6290,Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R Z7360 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3868⟩,⟨⟨(R u18 Z985 18),(R (R Z5511 u36 36) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2138,Z6522,Z2138,Z2138⟩,⟨Z3096,(R Z7649 u92 92),Z3096,Z3096⟩,(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4606,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5779 u36 36) u100 100),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2395 u106 106),Z6790,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3317⟩,⟨⟨(R u1 Z423 1),Z4882,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6106,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z7128,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5330 u36 36) u86 86) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1925 40),Z6340,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2946 113),Z7434,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R Z1072 u86 86),Z5554,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2154,(R Z6564 u118 118),Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R Z7686 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4656 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1393,Z5813,Z1393,Z1393⟩,⟨(R (R Z2505 u80 80) u104 104),Z6847,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3415⟩,⟨⟨(R Z483 u12 12),(R Z5222 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6150,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),Z7162,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3756⟩,⟨⟨(R u15 Z768 15),(R Z5371 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z1980 40),Z6440,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2991,(R Z7466 u118 118),Z2991,Z2991⟩,(R Z4200 u84 84)⟩,⟨⟨(R u88 Z1165 88),Z5606,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2238,Z6626,Z2238,Z2238⟩,⟨Z3199,(R Z7728 u118 118),Z3199,Z3199⟩,Z4460⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4720,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1471,(R Z5840 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z7067,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u79 Z557 79),(R Z5267 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6254,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2773,(R Z7320 u92 92),Z2773,Z2773⟩,Z3810⟩,⟨⟨(R Z941 u17 17),(R Z5394 u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u40 Z2045 40),(R Z6480 u92 92),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u127 Z3045 127),Z7622,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4266 u86 86)⟩,⟨⟨Z1236,(R (R Z5713 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2303,Z6688,Z2303,Z2303⟩,⟨(R u127 Z3250 127),Z7759,(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4524,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1262,(R Z5725 u106 106),Z1262,Z1262⟩,⟨Z2327,Z6700,Z2327,Z2327⟩,⟨(R u127 Z3255 127),(R Z7766 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1482,(R Z5849 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2540 113),Z7081,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3572⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R Z5272 u36 36) u84 84) u100 100),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1782,Z6264,Z1782,Z1782⟩,⟨Z2806,(R Z7338 u92 92),Z2806,Z2806⟩,Z3830⟩,⟨⟨(R Z964 u84 84),(R Z5408 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2084,(R Z6490 u92 92),Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z7633 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4574 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z1299 18),(R (R Z5765 u36 36) u100 100),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2360,Z6769,Z2360,Z2360⟩,⟨(R u63 Z3274 63),Z7845,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4859 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1513,Z5992,Z1513,Z1513⟩,⟨(R u49 Z2595 49),(R (R Z7116 u92 92) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3620⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z5296 u84 84) u106 106),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1897,(R Z6304 u92 92),Z1897,Z1897⟩,⟨(R u40 Z2871 40),Z7389,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3878⟩,⟨⟨Z1025,Z5533,Z1025,Z1025⟩,⟨Z2143,Z6532,Z2143,Z2143⟩,⟨Z3109,(R Z7663 u92 92),Z3109,Z3109⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4622 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,(R (R Z5785 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6819 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3324⟩,⟨⟨(R u65 Z441 65),Z4894,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6120,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),Z7134,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3691⟩,⟨⟨(R u79 Z747 79),(R Z5341 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1932,Z6406,Z1932,Z1932⟩,⟨(R u113 Z2956 113),Z7441,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4024 u106 106)⟩,⟨⟨Z1085,Z5561,Z1085,Z1085⟩,⟨Z2211,Z6584,Z2211,Z2211⟩,⟨(R u127 Z3163 127),Z7696,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4418⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4676,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1401,(R Z5820 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6873,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3488⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z5235 u84 84),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6160,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z7169,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩,⟨⟨(R u18 Z877 18),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R Z2025 u104 104),(R Z6450 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3006,(R Z7486 u118 118),Z3006,Z3006⟩,(R Z4218 u84 84)⟩,⟨⟨(R u88 Z1216 88),(R (R Z5663 u36 36) u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2245,Z6660,Z2245,Z2245⟩,⟨Z3216,Z7735,Z3216,Z3216⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4540,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1277,(R (R Z5753 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2343,Z6708,Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z7793,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u70 Z286 70),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1495,Z5859,Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z7101,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3579⟩,⟨⟨Z618,(R (R (R Z5276 u36 36) u84 84) u100 100),Z618,Z618⟩,⟨(R Z1812 u100 100),Z6276,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),Z7349,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3849⟩,⟨⟨Z969,Z5418,Z969,Z969⟩,⟨Z2096,Z6500,Z2096,Z2096⟩,⟨Z3085,(R Z7639 u92 92),Z3085,Z3085⟩,(R Z4299 u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4584 u36 36) u100 100),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1306 18),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2382,Z6776,Z2382,Z2382⟩,(R u127 Z3294 127)⟩,⟨⟨Z353,(R (R Z4864 u36 36) u100 100),Z353,Z353⟩,⟨(R u78 Z1532 78),Z6008,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u113 Z2621 113),Z7120,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3637⟩,⟨⟨(R u78 Z707 78),(R Z5309 u84 84),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1911,Z6314,Z1911,Z1911⟩,⟨Z2912,Z7422,Z2912,Z2912⟩,Z3883⟩,⟨⟨(R Z1046 u17 17),(R (R Z5543 u36 36) u100 100),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2147,Z6546,Z2147,Z2147⟩,⟨(R Z3120 u92 92),(R Z7677 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4370⟩⟩,⟨⟨⟨Z113,Z4634,Z113,Z113⟩,⟨Z1381,(R Z5797 u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6828 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3351⟩,⟨⟨(R u65 Z450 65),(R (R Z5194 u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1628 u24 24),Z6128,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2672 u36 36),Z7144,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3722⟩,⟨⟨(R u79 Z751 79),(R Z5350 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1941,Z6416,Z1941,Z1941⟩,⟨Z2978,Z7449,Z2978,Z2978⟩,Z4036⟩,⟨⟨(R Z1153 u24 24),(R Z5568 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2219,Z6600,Z2219,Z2219⟩,⟨Z3175,Z7711,Z3175,Z3175⟩,Z4436⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4694,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1409,Z5828,Z1409,Z1409⟩,⟨(R u113 Z2527 113),(R Z6881 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨(R u15 Z531 15),(R Z5245 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1729,Z6168,Z1729,Z1729⟩,⟨(R u113 Z2743 113),(R Z7295 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3771⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u40 Z2032 40),(R Z6460 u92 92),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z3015 u106 106),(R Z7577 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4240 u84 84)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5679,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2274,Z6672,Z2274,Z2274⟩,⟨(R Z3227 u118 118),Z7744,(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R Z4486 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1286,(R (R Z5757 u36 36) u100 100),Z1286,Z1286⟩,⟨Z2348,Z6737,Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z7814,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4796 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z7106,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3593⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z5284 u84 84),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1817,Z6284,Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z7353,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3861⟩,⟨⟨Z979,(R (R Z5454 u36 36) u100 100),Z979,Z979⟩,⟨(R Z2134 u106 106),Z6514,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3092,(R Z7644 u92 92),Z3092,Z3092⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4596 u106 106),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1321,(R (R Z5775 u36 36) u100 100),Z1321,Z1321⟩,⟨(R u78 Z2389 78),Z6783,(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u127 Z3298 127)⟩,⟨⟨Z406,(R Z4869 u106 106),Z406,Z406⟩,⟨(R u78 Z1542 78),(R Z6024 u118 118),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u113 Z2632 113),Z7125,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3644⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z5327 u86 86),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1922,Z6328,Z1922,Z1922⟩,⟨Z2935,(R Z7431 u92 92),Z2935,Z2935⟩,(R Z3982 u84 84)⟩,⟨⟨Z1065,(R (R Z5549 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2151,Z6556,Z2151,Z2151⟩,⟨(R u63 Z3127 63),(R (R Z7683 u92 92) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4386⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4648,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1389 u92 92),(R Z5801 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2492,Z6840,Z2492,Z2492⟩,Z3397⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z5205 u84 84) u86 86),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u88 Z1647 88),Z6140,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2694 u100 100),Z7159,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3737⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z5359 u86 86),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6434,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2988,Z7458,Z2988,Z2988⟩,Z4048⟩,⟨⟨(R u88 Z1159 88),Z5580,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2235,Z6620,Z2235,Z2235⟩,⟨Z3195,(R Z7725 u118 118),Z3195,Z3195⟩,Z4452⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4710,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1452,Z5834,Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z7057,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3510⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5261 u84 84) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1735 u36 36),(R Z6246 u92 92),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2767,Z7299,Z2767,Z2767⟩,Z3795⟩,⟨⟨Z935,(R Z5389 u86 86),Z935,Z935⟩,⟨(R u40 Z2039 40),(R Z6472 u92 92),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z3024 63),Z7596,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4258 u86 86)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5708 u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6680,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u63 Z3247 63),Z7755,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4560 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1293 18),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2353,Z6747,Z2353,Z2353⟩,⟨(R u63 Z3269 63),Z7837,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4822,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1505,Z5980,Z1505,Z1505⟩,⟨(R u113 Z2570 113),(R Z7110 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3615⟩,⟨⟨(R u79 Z657 79),(R Z5289 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,Z6292,Z1886,Z1886⟩,⟨(R u127 Z2852 127),Z7361,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3873⟩,⟨⟨(R u18 Z986 18),Z5512,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2139,Z6524,Z2139,Z2139⟩,⟨Z3099,(R (R Z7650 u92 92) u118 118),Z3099,Z3099⟩,(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4608,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5780 u36 36) u100 100),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2401,(R Z6791 u118 118),Z2401,Z2401⟩,Z3318⟩,⟨⟨(R u1 Z426 1),(R Z4884 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6108,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z7129,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩,⟨⟨(R u15 Z731 15),(R (R Z5333 u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1926 40),Z6346,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2947 113),Z7435,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R Z1074 u86 86),Z5555,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2155,Z6566,Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R (R Z7687 u92 92) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4660 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1395,Z5815,Z1395,Z1395⟩,⟨(R u49 Z2509 49),Z6851,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨(R Z484 u14 14),(R Z5223 u84 84),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6152,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),Z7163,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5372 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,(R Z6442 u118 118),Z1989,Z1989⟩,⟨Z2992,Z7478,Z2992,Z2992⟩,(R Z4202 u84 84)⟩,⟨⟨Z1167,(R (R Z5608 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2240,Z6628,Z2240,Z2240⟩,⟨Z3200,Z7729,Z3200,Z3200⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4724,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1478,(R Z5843 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2535 113),Z7069,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3539⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6256,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2774,Z7321,Z2774,Z2774⟩,Z3811⟩,⟨⟨Z960,(R (R Z5399 u86 86) u106 106),Z960,Z960⟩,⟨(R u40 Z2046 40),(R Z6482 u92 92),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3049 127),Z7626,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4270 u86 86)⟩,⟨⟨Z1248,(R (R Z5714 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2304,Z6690,Z2304,Z2304⟩,⟨(R u127 Z3251 127),Z7762,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4516 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22005 ok22005)
