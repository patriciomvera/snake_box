import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s27630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 86441664369572614215221262) (lf 131948911951896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503843527) (lf 1135039055815114848) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 801734195516096548) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731907719) (lf 819744752043212816) (lf 9731907719) (lf 9731907719)) (node (lf 12550791339) (lf 116558702215196) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020455122562727954) (lf 107759119401023) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 129749620686884) (lf 8255135803) (lf 8255135803))) (node (node (lf 44533509529617) (lf 1080963977066709046) (lf 44533509529617) (lf 44533509529617)) (node (lf 64325255864357) (lf 95663954493486) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626206978123) (lf 990866691792273416) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248952513) (lf 891816085010481200) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429905047) (lf 6715398548333900709904) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 8855401025763917086774) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 6567806583544469602324) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 7453376419664914595896) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 4362346521) (lf 786456) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 76972794044428) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303419347153) (lf 120952453464100) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403029131) (lf 286744) (lf 10403029131) (lf 10403029131)) (node (lf 15839232140) (lf 963865989043896366) (lf 15839232140) (lf 15839232140)) (node (lf 5704933445) (lf 114356189388880) (lf 5704933445) (lf 5704933445)) (node (lf 68727329235005) (lf 7674728331454972461094) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 936836693155233928) (lf 13825761358) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93694038668630720082395158) (lf 11677728814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 945832893064970252) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195149) (lf 909835981346619440) (lf 3195149) (lf 3195149))) (node (node (lf 3959644171) (lf 8855256889685120040976) (lf 3959644171) (lf 3959644171)) (node (lf 16980123837) (lf 1080966172667281466) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 1062930883168043028) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 8707800054874742849596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 11275567132) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 115455096930340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 882808885621522468) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720907) (lf 11274715171) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446959) (lf 864793394311331898) (lf 62126769446959) (lf 62126769446959)) (node (lf 51132995510293) (lf 666607514862911496) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056887) (lf 93465468076074) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 1135026963804553306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 954868679756480564) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944732) (lf 801717707270930444) (lf 138553297944732) (lf 138553297944732)) (node (lf 3391773) (lf 990907372917112880) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569877) (lf 9298113855443775946768) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288176160) (lf 9298122889031309770816) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846266603) (lf 8707709960891962720276) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 8707773038774536716358) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 1080949679992504348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 53331750412305) (lf 129749620613168) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023639) (lf 1062958370958917668) (lf 2023639) (lf 2023639))) (node (node (lf 11745239183) (lf 102265520603188) (lf 11745239183) (lf 11745239183)) (node (lf 837769598262853778) (lf 16107503728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038389123694614) (lf 936823494652854280) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023615) (lf 882803388063301680) (lf 2023615) (lf 2023615))) (node (node (lf 954848892909928580) (lf 7084252365015470014480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94902964506261946789871642) (lf 1080981565829988404) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942187) (lf 891794094777729044) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 882803390479368242) (lf 3211559) (lf 3211559))) (node (node (lf 121508719763613) (lf 1376280) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 131956025983066) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 936830094138802196) (lf 16175177963) (lf 16175177963)) (lf 3260753)))) (node (node (node (node (lf 90119) (lf 3277149) (lf 90119) (lf 90119)) (node (lf 1564833) (lf 12482723864) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 882780300131205128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 990885382684229668) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11342520453) (lf 927831143100301328) (lf 11342520453) (lf 11342520453)) (node (lf 15772115115) (lf 131951865233436) (lf 15772115115) (lf 15772115115)) (node (lf 118211795902611) (lf 909835982755938374) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980598971) (lf 846767993437683750) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907429036952849055752) (lf 102265520914490) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64325524299797) (lf 8855256906177794457646) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 666609713080860684) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 990895278289027120) (lf 3227907) (lf 3227907))) (node (node (lf 1677910025) (lf 783705506442493968) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860061) (lf 7896071256936496496698) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 7674611227969055965204) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 936849884542795832) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 6510092321) (lf 116554675683352) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 891794096455729172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663525072) (lf 828760191729549348) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 13624270987) (lf 131952334995480) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 100066832859188) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045651) (lf 1062964968028889170) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672121417788) (lf 7453376409769309945894) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5570207763) (lf 14631067738) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 8855401021365870575662) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 76973598867468) (lf 68725987057749) (lf 68725987057749)) (node (lf 3375377) (lf 1062958370958917680) (lf 3375377) (lf 3375377))) (node (node (lf 12550643867) (lf 7822284257551779889168) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 117660629778496) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 7305712375291212873748) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506497) (lf 1062952873401057340) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 1080956280015552540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912858300559) (lf 7785406500) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329300533) (lf 990895278289027108) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731940485) (lf 105564391891008) (lf 9731940485) (lf 9731940485)) (node (lf 1369155863667154960) (lf 12886278208) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 121510330785941) (lf 666607519426314248) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007727) (lf 801734199945347114) (lf 1007727) (lf 1007727))) (node (node (lf 15944596496389) (lf 92368640606224) (lf 15944596496389) (lf 15944596496389)) (node (lf 1405154423445291032) (lf 13825065012) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778331) (lf 7674728317161321299980) (lf 778331) (lf 778331)) (node (lf 3359007) (lf 120953259130928) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 1134986279256850448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151800) (lf 116562057658446) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 8117450179329202356244) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 1062958371496099910) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 8855256896282189807644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513262256791076880) (lf 936846585403932722) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577781975) (lf 111058459639844) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 119857706909748) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 1080980470076670036) (lf 33538930286643) (lf 33538930286643)) (node (lf 999917328870719638) (lf 74774575710216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105473) (lf 990889780730806320) (lf 2105473) (lf 2105473))) (node (node (lf 116558702747780) (lf 783718703803252752) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399648939) (lf 138546787385396) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 990873288056274964) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 8707755013380910923826) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730829) (lf 131952670539800) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910645915652) (lf 138554572243056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484325) (lf 1062930883168501780) (lf 16980484325) (lf 16980484325)) (lf 3195219)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1564815) (lf 963875879145439256) (lf 1564815) (lf 1564815)) (node (lf 14027366537) (lf 990866691188293640) (lf 14027366537) (lf 14027366537)) (node (lf 62129722695761) (lf 97859890708516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1006739467) (lf 89619862126608) (lf 1006739467) (lf 1006739467)) (node (lf 15906349227) (lf 8855401011470265925660) (lf 15906349227) (lf 15906349227)) (node (lf 120410953375891) (lf 1062958370959122502) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250171) (lf 91266444820518) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520417976457) (lf 12885450816) (lf 88520417976457) (lf 88520417976457)) (node (lf 93091568025198314593222676) (lf 7822284274044454305838) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956933029675210) (lf 7674512144379207122956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 891820483057057840) (lf 3318163) (lf 3318163))) (node (node (lf 84626873552489231146975240) (lf 9664102416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570810909) (lf 9298023806540972556346) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449944167) (lf 828743699055116308) (lf 7449944167) (lf 7449944167)) (node (lf 3178809) (lf 7674728343549600366652) (lf 3178809) (lf 3178809)))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 105563922071696) (lf 1080981565829988376) (lf 105563922071696) (lf 105563922071696)) (node (lf 120410416439435) (lf 990873288258060308) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896979) (lf 909824986230177828) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155085) (lf 837759151358033948) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 116559507521588) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 7785480287) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104127525053) (lf 8707773021182350671910) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 12214255668) (lf 135802102669479) (lf 135802102669479)) (node (lf 105181121531399715726983196) (lf 846753699786522636) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3522833) (lf 111057654333488) (lf 3522833) (lf 3522833))) (node (node (lf 12550627467) (lf 113259361976336) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 138551351017536) (lf 1581247) (lf 1581247)) (node (lf 197919610052710) (lf 801722105317441556) (lf 197919610052710) (lf 197919610052710)) (node (lf 3195205) (lf 8117513256112264724548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 882786900221427845) (lf 3277173) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10847144907794593103878) (lf 783712103512260636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 1062942977796333610) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676543674628493180980) (lf 909834881834975268) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1171471) (lf 117659019796566) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 105564391342144) (lf 63225878470707) (lf 63225878470707)) (node (lf 990909030104334484) (lf 882780298319003656) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105591) (lf 882798992432857130) (lf 2105591) (lf 2105591))) (node (node (lf 29139004465157) (lf 864770297587499024) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526441) (lf 786484) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 8117504218126684389388) (lf 1827031) (lf 1827031)) (node (lf 3522847) (lf 7785480240) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186389) (lf 864776894657298456) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 117661971955796) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 7453376399873705295892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359055) (lf 990906275016179792) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122313) (lf 10939293748) (lf 1122313) (lf 1122313)) (node (lf 11342758024) (lf 8855274910680699322396) (lf 11342758024) (lf 11342758024)) (node (lf 16174948559) (lf 990895278490615868) (lf 16174948559) (lf 16174948559)) (node (lf 17181884600) (lf 1062963868517138468) (lf 17181884600) (lf 17181884600))) (node (node (lf 1187857) (lf 138549404860468) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 131952670539872) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839167513) (lf 8707664918298619166728) (lf 5839167513) (lf 5839167513)) (node (lf 8657969249) (lf 846777889042399280) (lf 8657969249) (lf 8657969249))) (node (node (lf 3691192343) (lf 11275468816) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 8855301946572114755638) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 747678905225494548) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 936846586813218866) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939724) (lf 11677319192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276495052932) (lf 8855401042256591503444) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584211047) (lf 801731996492808228) (lf 7584211047) (lf 7584211047)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 2214830097) (lf 13825064984) (lf 2214830097) (lf 2214830097)) (node (lf 13289160840) (lf 76972189581324) (lf 13289160840) (lf 13289160840)) (node (lf 111225344864161882050265136) (lf 108856349163556) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2885804043) (lf 11275624472) (lf 2885804043) (lf 2885804043)) (node (lf 15839232170) (lf 837765199477293102) (lf 15839232170) (lf 15839232170)) (node (lf 8929206032956583854226) (lf 111057654505546) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727732019293) (lf 7231925408891845099558) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 720655664502898824) (lf 981890282822516800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424767508503) (lf 113261375242286) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956382669815962) (lf 846753699786424332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 990899676335603760) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 1080943082922737680) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 138550948364346) (lf 12685107357) (lf 12685107357)) (node (lf 7986798663) (lf 909808493555744788) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 8117459208518689669180) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 783718704608559132) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 107758515421220) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 1062947375842476068) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206973497100812292) (lf 981874339434151964) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 138549740404788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433477) (lf 7231754255613330292744) (lf 7852433477) (lf 7852433477)) (node (lf 9445872513899808129212) (lf 882798990016774186) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161207443) (lf 1135020366734786638) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 102261024309300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 76972793659404) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375385) (lf 990906273405468720) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 9664462864) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8855392024062220468288) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 7453331363877431509012) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 1062957271447568452) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 127005338443943) (lf 10469408796) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 107758515421232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798647) (lf 107759119400996) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301739535) (lf 95661001654307) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 14228455508) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 765686706665242632) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 8707773023381373927466) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371454885892) (lf 1080943082922508304) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064422427) (lf 116554675683380) (lf 33539064422427) (lf 33539064422427)) (node (lf 843877) (lf 81367081975828) (lf 843877) (lf 843877)) (node (lf 3260709) (lf 7231970451485188653106) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 95668786282520) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 138552693194836) (lf 1614019) (lf 1614019)) (node (lf 1639371844329750628) (lf 909808496374530068) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3539279) (lf 1062970465587101788) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188963496369373188) (lf 89619861536784) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 32438747488267) (lf 7896071240443822080028) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728595) (lf 909834883244310596) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 115456506216484) (lf 2056315) (lf 2056315))) (node (node (lf 26939175837705) (lf 12215148598) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412501) (lf 837765192095268910) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549291054145634328) (lf 891787500795248648) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17249050865) (lf 101162049536048) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282159251) (lf 92368641196048) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 12214599734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 7674593213570546450452) (lf 7315726437) (lf 7315726437)) (node (lf 3506479) (lf 1062947376379822130) (lf 3506479) (lf 3506479))) (node (node (lf 270351) (lf 105557411659800) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 1080981565830070358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 945847186716147748) (lf 7449731119) (lf 7449731119)) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 1319067) (lf 138546787024920) (lf 1319067) (lf 1319067)) (node (lf 13893165191) (lf 630578720997998600) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 846770192460890148) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342520455) (lf 837759150552727568) (lf 11342520455) (lf 11342520455)) (node (lf 11745452171) (lf 117658213859356) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222074355730) (lf 107759119622212) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 7785480228) (lf 16980599027) (lf 16980599027))) (node (node (lf 82209907429028706310520840) (lf 864793393975787578) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325255864341) (lf 1080959575597154350) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398212635) (lf 8707854069482969071624) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 909830483788398640) (lf 3162371) (lf 3162371))) (node (node (lf 963870385950048390) (lf 95667175669776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 1080963973644025910) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 6936741465019331723284) (lf 7315693637) (lf 7315693637)) (node (lf 3277107) (lf 8707755016679445807160) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1204363) (lf 3228003) (lf 1204363) (lf 1204363)) (node (lf 6509830169) (lf 16107044888) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 1062926485121916940) (lf 50033081278475) (lf 50033081278475)) (node (lf 140753663541484) (lf 6979715108) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 1335320) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 95668786692142) (lf 1433647) (lf 1433647)) (node (lf 7852433491) (lf 1062963868517261392) (lf 7852433491) (lf 7852433491)) (node (lf 68726792364093) (lf 882796793409601574) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 936836693155217544) (lf 14227767331) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 990868890009763852) (lf 68725718605909) (lf 68725718605909)) (node (lf 3244301) (lf 936857579513495600) (lf 3244301) (lf 3244301))) (node (node (lf 6107389979) (lf 7084387473004291375120) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 1135009369001033786) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781959) (lf 81371645476884) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 936852084371357756) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 1315079680977813508) (lf 954855490448949276) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 100949364644900102929432590) (lf 120952655151140) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1126035163082014898) (lf 891816085010481188) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9731940491) (lf 11275624500) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688721) (lf 12483625018) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045589) (lf 6567707497755597504520) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056879) (lf 1062942977795948586) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 131952334995552) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 963875879145439284) (lf 31339772813337) (lf 31339772813337)) (node (lf 138553297895580) (lf 7231970430594467725324) (lf 138553297895580) (lf 138553297895580)) (node (lf 3440925) (lf 115455700910128) (lf 3440925) (lf 3440925))) (node (node (lf 51131384569869) (lf 8855401004873196158992) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268019740704) (lf 1080969471202164800) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726091) (lf 846758101591228436) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 8707800060372300988486) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 1134992876326256668) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 62127843434513) (lf 7785406512) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023607) (lf 108859436351524) (lf 2023607) (lf 2023607))) (node (node (lf 13892722831) (lf 105564055535668) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376620322978) (lf 16912810108) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116164807) (lf 990866690986606600) (lf 135804116164807) (lf 135804116164807)) (node (lf 1958111) (lf 891810587452260400) (lf 1958111) (lf 1958111))) (node (node (lf 116558702747794) (lf 85771570872336) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550665770) (lf 1135024762163740724) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 909808493555646484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 8707746006181656166450) (lf 3227943) (lf 3227943))) (node (node (lf 103914386137229) (lf 116559507521560) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221260487139394) (lf 138553095848026) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16980484331) (lf 8117513229723985657876) (lf 16980484331) (lf 16980484331)) (lf 3293521)))) (node (node (node (node (lf 155655) (lf 3293533) (lf 155655) (lf 155655)) (node (lf 1269911) (lf 1080966172666970136) (lf 1269911) (lf 1269911)) (node (lf 14027382981) (lf 891787499385962504) (lf 14027382981) (lf 14027382981)) (node (lf 1974385) (lf 93465468026916) (lf 1974385) (lf 1974385))) (node (node (lf 11342585993) (lf 954852740864573456) (lf 11342585993) (lf 11342585993)) (node (lf 15771984011) (lf 138548935098396) (lf 15771984011) (lf 15771984011)) (node (lf 133605361361107) (lf 945864779774967878) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315739) (lf 882796790993518630) (lf 16846315739) (lf 16846315739))) (node (node (lf 79724190736521) (lf 1080966176089964602) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 7084387489496965791790) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439131) (lf 666609713886167052) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 103361072824368) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 819734300642934800) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738221977629) (lf 8043645209526441345082) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 8707628896098669903892) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 8707800052675719594040) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 1080980466318344216) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 909808494965243924) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986913395) (lf 846774590507466788) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476885643) (lf 92369916755996) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 102265856147508) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 120953259155548) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067180221) (lf 7674737338654227218470) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5570256915) (lf 1335392) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957911) (lf 1080959575597514798) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 7231871351402665394188) (lf 53332555767837) (lf 53332555767837)) (node (lf 3408145) (lf 108859436351536) (lf 3408145) (lf 3408145))) (node (node (lf 14698127515) (lf 7896071233846752313360) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 119859653066816) (lf 516155) (lf 516155)) (node (lf 1621357445551800420) (lf 7674647256766074994708) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522881) (lf 909834883848290372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1134999475544096796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131405666967751) (lf 882796792805621798) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 103361072824356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537279629) (lf 1376291) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 927847087629516864) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 74770012209160) (lf 117112149942421) (lf 117112149942421)) (node (lf 974959) (lf 7453313361573549899818) (lf 974959) (lf 974959))) (node (node (lf 29139004497941) (lf 783705503086870544) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719529) (lf 14227767348) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 882782499758440460) (lf 778327) (lf 778327)) (node (lf 3440927) (lf 1062970465587003440) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663780156267462668) (lf 92369445945368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9445602264933595545760) (lf 119860592590926) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250187) (lf 882786897804951572) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 8117513262709334491216) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 7084387479601361141788) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271052884099088) (lf 105015306780722) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577781943) (lf 945870276460675108) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 10939531316) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579237) (lf 117659019247702) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553951382) (lf 7305712368694143107080) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658067569) (lf 97863514603568) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237015) (lf 92368640835600) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 1135039055815114804) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 81370840072212) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 891810590539431986) (lf 3195179) (lf 3195179))) (node (node (lf 6936696433977169445004) (lf 138549740404760) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 954876377143345230) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 81371645935636) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227987)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 8191210140627507527822) (lf 105559559241752) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13960265924) (lf 74773770788872) (lf 13960265924) (lf 13960265924)) (node (lf 62129722695729) (lf 101158828245028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1812045835) (lf 1080953530431176720) (lf 1812045835) (lf 1812045835)) (node (lf 15906201741) (lf 1080949679992864796) (lf 15906201741) (lf 15906201741)) (node (lf 133605092909203) (lf 108859436556358) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846119099) (lf 1062940778772693030) (lf 16846119099) (lf 16846119099))) (node (node (lf 114908697043081) (lf 13087801408) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 7896071250339426730030) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 666609718449569804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326211) (lf 909834881834975280) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 954842291477315600) (lf 1269787) (lf 1269787)) (node (lf 11658900734477227950108) (lf 116560715481146) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7986815079) (lf 846758097833033748) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 8117450201319434911804) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 119853210615832) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 81370840555540) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986896947) (lf 936846584397053988) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944059559947) (lf 864780749122306076) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971431) (lf 117659019165748) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820741) (lf 5460866824533992112136) (lf 6241820741) (lf 6241820741)) (node (lf 1153060609606910172) (lf 8707800042780114944038) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013707411) (lf 981897979403911246) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 100062001020980) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 882782497342357516) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3178773) (lf 1062960569982206000) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 116557896908816) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 8855365002464456196160) (lf 1564859) (lf 1564859)) (node (lf 197919610052708) (lf 828743703081713684) (lf 197919610052708) (lf 197919610052708)) (node (lf 3227973) (lf 8707809066472044118084) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 819740897712701468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125297862) (lf 105015708942384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 936856480001851428) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 11275624544) (lf 1140973579) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 1080969474960392256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120960574963860) (lf 891787497707962376) (lf 120960574963860) (lf 120960574963860)) (node (lf 2105583) (lf 8707746001783609655338) (lf 2105583) (lf 2105583))) (node (node (lf 46732801187861) (lf 9663873040) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532897448) (lf 16107044916) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827023) (lf 8707800028486463782924) (lf 1827023) (lf 1827023)) (node (lf 3178789) (lf 129750157590576) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186381) (lf 10469212184) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 119860995244116) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 8707754996888236507156) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 1062963869054238800) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13745036271623) (lf 105564055560256) (lf 13745036271623) (lf 13745036271623)) (node (lf 101166412513416) (lf 9297996768450533867548) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027448465) (lf 103361073111100) (lf 14027448465) (lf 14027448465)) (node (lf 2015416) (lf 114356994572324) (lf 2015416) (lf 2015416))) (node (node (lf 26939175854093) (lf 138546787147828) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325524299827) (lf 138549740404832) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510272537) (lf 801715508247674888) (lf 6510272537) (lf 6510272537)) (node (lf 8657969217) (lf 882806686598234160) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838675991) (lf 954855489643642896) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 9298023804341949300790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 6936723450620822208532) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 990889781536456754) (lf 3326251) (lf 3326251))) (node (node (lf 8117414155484147122316) (lf 963865983540641816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 9298122900026426048596) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 846767993437601828) (lf 7584211023) (lf 7584211023)) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 4362346525) (lf 14227767320) (lf 4362346525) (lf 4362346525)) (node (lf 13960265864) (lf 882782499154460684) (lf 13960265864) (lf 13960265864)) (node (lf 111225898279995991998988336) (lf 111055640854564) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2885902347) (lf 10939170840) (lf 2885902347) (lf 2885902347)) (node (lf 15839084684) (lf 864786797241565230) (lf 15839084684) (lf 15839084684)) (node (lf 8929206034056095482002) (lf 1062960569982378058) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889558109) (lf 7674647266661679644710) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 7674566190327676371080) (lf 105564055797824) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 30239992635415) (lf 116559910174766) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 882782497342259212) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 107759119401008) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 1134986279256490000) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 9298113878533520130106) (lf 16980091067) (lf 16980091067)) (node (lf 7986798631) (lf 936830091722620948) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 891816088097570876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3260781) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 92369446141980) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 108858027065380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 97864319909924) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094371930122) (lf 89620667432988) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 864791195288076342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704818709) (lf 8117197971152999383048) (lf 5704818709) (lf 5704818709)) (node (lf 1139548160517701820) (lf 891806189405732906) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013756563) (lf 116559172075604) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1080966172666970164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053717661) (lf 1062926485121531916) (lf 139103053717661) (lf 139103053717661)) (node (lf 3424537) (lf 114356189265968) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069837) (lf 131951059927056) (lf 51129237069837) (lf 51129237069837)) (node (lf 70922862534705) (lf 9298113881832055013440) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315742763) (lf 7674692292762348781588) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 107759925002308) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 954848888547082268) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 114354578513968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 1062957271447273508) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 95662008336430) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 14362673238) (lf 133603213631667) (lf 133603213631667)) (node (lf 5839151175) (lf 801715503818473480) (lf 5839151175) (lf 5839151175)) (node (lf 2056431) (lf 8707800044979138199594) (lf 2056431) (lf 2056431))) (node (node (lf 117108525670547) (lf 756690508969115664) (lf 117108525670547) (lf 117108525670547)) (node (lf 67624059232299) (lf 1080980466318344244) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 801722100888141844) (lf 876645) (lf 876645)) (node (lf 3309861) (lf 7674692309255023198258) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638229) (lf 11274715160) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 14362083414) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868458) (lf 8117504222524730900500) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178833) (lf 120954064535644) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188963496839159814) (lf 734172510832263184) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 58827831894059) (lf 864776896805077020) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757748243) (lf 936856481008582724) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615707) (lf 120953259130916) (lf 8389615707) (lf 8389615707))) (node (node (lf 44531361882121) (lf 927841589735833654) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286629) (lf 864786790262145070) (lf 33538930286629) (lf 33538930286629)) (node (lf 189122443132952) (lf 909801899304763400) (lf 189122443132952) (lf 189122443132952)) (node (lf 17249050817) (lf 1062950674377408560) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642899) (lf 1080956279210246160) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 131953610063926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 8707610881700160389140) (lf 7852597349) (lf 7852597349)) (node (lf 3522863) (lf 8117414170323392626744) (lf 3522863) (lf 3522863))) (node (node (lf 778273) (lf 426008) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 1135024762163822678) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 990883183660941348) (lf 16175194319) (lf 16175194319)) (lf 3293529))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 286725) (lf 286725)) (node (lf 1319063) (lf 12214255640) (lf 1319063) (lf 1319063)) (node (lf 15503909063) (lf 666607518017028104) (lf 15503909063) (lf 15503909063)) (node (lf 16040911023) (lf 882798990016725028) (lf 16040911023) (lf 16040911023))) (node (node (lf 92918464454789) (lf 864780748316999696) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772016811) (lf 119857237147676) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 1062957271447494724) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599019) (lf 129750157590564) (lf 16980599019) (lf 16980599019))) (node (node (lf 82209907429036952849072140) (lf 12483584058) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33538661720085) (lf 1135002771930906670) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 990866692597579784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 936852081955274800) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 7822203192758487072784) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064504349) (lf 105565599039546) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 7231889370199221420052) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 7674755362948341383224) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 4362346513) (lf 16912449560) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 81370236092436) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132507124990160) (lf 129749620228132) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13624254603) (lf 548888) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 1080959579355742254) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704933397) (lf 990907373118521426) (lf 5704933397) (lf 5704933397)) (node (lf 114852675792889672658419772) (lf 8707745999584586399782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 138550143057966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 76972793561100) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293453) (lf 990900775847247920) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 102264245534736) (lf 10537361555) (lf 10537361555)) (node (lf 16980091037) (lf 113262583201856) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 6936777493816350752788) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 990895279094595644) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 1315106070263537698) (lf 981877088213221404) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 100949364644899552838074382) (lf 6980100132) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329415221) (lf 936852081955274788) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537246859) (lf 11274838068) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446929) (lf 1080966176425508922) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 6936642379230459625480) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056863) (lf 93466273382442) (lf 1056863) (lf 1056863))) (node (node (lf 15944596496403) (lf 138549404860512) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 105559559241780) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 7748479264659274694668) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1062964968028782640) (lf 3490077) (lf 3490077))) (node (node (lf 85835946946058649289785356) (lf 9298122862643030704144) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 141300197728441) (lf 1135012667535917120) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726059) (lf 7674728321559367811092) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 8707854103567829532742) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 7084369465202851627036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192721) (lf 846774592856358962) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880279) (lf 990902974870536228) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 1335348) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177395601554) (lf 963886879764824148) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 118211661586583) (lf 74773770403848) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958079) (lf 909824986230177840) (lf 1958079) (lf 1958079))) (node (node (lf 116558232961156) (lf 7822122127965194256400) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558541550665754) (lf 119853210615860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 936830091722522644) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 882803391284674610) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 117659019165720) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459212463387459588) (lf 16107044960) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16175177957) (lf 945837293393559572) (lf 16175177957) (lf 16175177957)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3342685) (lf 155659) (lf 155659)) (node (lf 1269903) (lf 1135009369000722456) (lf 1269903) (lf 1269903)) (node (lf 13356277897) (lf 909801897895477256) (lf 13356277897) (lf 13356277897)) (node (lf 62129856946281) (lf 1062942977795899428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 756683911430455428) (lf 963859940119330832) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 9298113862040845713436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410819158163) (lf 990900776048754758) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315707) (lf 936839987327270950) (lf 16846315707) (lf 16846315707))) (node (node (lf 114908697059469) (lf 12885426211) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 102266258800686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003542139035) (lf 6567707499954620760076) (lf 138003542139035) (lf 138003542139035)) (node (lf 3285391) (lf 1062952873400696880) (lf 3285391) (lf 3285391))) (node (node (lf 1677893641) (lf 837748699420852240) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311925) (lf 864793389479493690) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676933) (lf 765693308298412052) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 1062950674377801784) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 1135023662652096536) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 936830092729516052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 882803388063301668) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 89620667072540) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 105564391079988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 1062970465587028060) (lf 64327135158341) (lf 64327135158341)) (node (lf 141304224653533) (lf 8707755006783841157158) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570453523) (lf 1597536) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669491) (lf 9298239972726016966702) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 7231889365801174908940) (lf 68725987057693) (lf 68725987057693)) (node (lf 3457297) (lf 936859778536783920) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 864770299735310352) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 12885688384) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 801722104512135188) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3547567) (lf 936856481612562500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3178869) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 783712100559470620) (lf 1368103) (lf 1368103)) (node (lf 114912858267791) (lf 882798991828877354) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724936101522781798484) (lf 1062952873400696868) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537246853) (lf 1376419) (lf 10537246853) (lf 10537246853)) (node (lf 32439284441139) (lf 954868685393788992) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330671253) (lf 801715503818375176) (lf 121510330671253) (lf 121510330671253)) (node (lf 115457138689183988937637950) (lf 7453367404769078444074) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46731190542357) (lf 79168327057424) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526455) (lf 14362001460) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 8707745985290935238668) (lf 778319) (lf 778319)) (node (lf 3473695) (lf 120954064437296) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736230924) (lf 85765396856856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231151776) (lf 13825212494) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 8707745989688981749780) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 945870278742392912) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 101166412513416) (lf 102265050841116) (lf 101166412513416) (lf 101166412513416)) (node (lf 12396716473473078771728) (lf 882808887433527356) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577650871) (lf 990906273405468708) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 131952334995508) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864371) (lf 1080981569588297814) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 7748434226463977652232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658067553) (lf 1062947375842476080) (lf 8658067553) (lf 8658067553))) (node (node (lf 1677910035) (lf 837761899331797008) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393267) (lf 102266795671606) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 1062930883167944724) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 909824989048946738) (lf 3244331) (lf 3244331))) (node (node (lf 8117288054694580748428) (lf 95661001654296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369674949) (lf 8855401038958056620110) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 1062930883705405460) (lf 1957999) (lf 1957999)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 1080969471201902616) (lf 1318945) (lf 1318945)) (node (lf 114362498449544) (lf 1062924286098661384) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129722499121) (lf 103358119936036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 2885787659) (lf 2885787659)) (node (lf 15906349197) (lf 95668786331694) (lf 15906349197) (lf 15906349197)) (node (lf 133605361344659) (lf 936859779543466058) (lf 133605361344659) (lf 133605361344659)) (node (lf 2072701) (lf 91267250126886) (lf 2072701) (lf 2072701))) (node (node (lf 114909770817677) (lf 927847087293972544) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772698647) (lf 864786792409727022) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 76969035464716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 936856480001851440) (lf 3350935) (lf 3350935))) (node (node (lf 1946378259) (lf 963849490866274320) (lf 1946378259) (lf 1946378259)) (node (lf 12953559227) (lf 12483035194) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 882786895388868628) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 882808888037507132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 131948912312344) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 1062930883168428052) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255332403) (lf 990889780730806308) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559941) (lf 10940022812) (lf 15944059559941) (lf 15944059559941)) (node (lf 855780147877691534) (lf 11275075636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852499029) (lf 630578717038575624) (lf 7852499029) (lf 7852499029)) (node (lf 1153060609606910140) (lf 1062940779310055462) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14161191059) (lf 113260637192270) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 1135007169977434164) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766869) (lf 936825693676109836) (lf 139103053766869) (lf 139103053766869)) (node (lf 3277077) (lf 111058459639856) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 117657408552976) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 7896161332227578953792) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 7231970434992514236436) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 945863681672626244) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 837755296490618908) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 103360468844592) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896983) (lf 945863679390810148) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140973575) (lf 131952670957680) (lf 1140973575) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 1135012670488936512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 117112082825364) (lf 990866690986508296) (lf 117112082825364) (lf 117112082825364)) (node (lf 2105567) (lf 7453376411968333201450) (lf 2105567) (lf 2105567))) (node (node (lf 83418980732527781374738436) (lf 954842291477086224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 16912449588) (lf 1531963) (lf 1531963)) (node (lf 6510321745) (lf 747678904554389524) (lf 6510321745) (lf 6510321745)) (node (lf 3195173) (lf 6936804531906789441586) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230797) (lf 85768349646872) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 14227865684) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 891794097865015316) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457359) (lf 990907374527807570) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271621) (lf 113260637044803) (lf 13745036271621) (lf 13745036271621)) (node (lf 12349415560) (lf 105563585773596) (lf 12349415560) (lf 12349415560)) (node (lf 16174948497) (lf 1062952873400983612) (lf 16174948497) (lf 16174948497)) (node (lf 17181884600) (lf 990907372917112868) (lf 17181884600) (lf 17181884600))) (node (node (lf 26939175854089) (lf 837769597188259894) (lf 26939175854089) (lf 26939175854089)) (node (lf 29140480991253) (lf 1135039058768003184) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510256153) (lf 7231970428395444469768) (lf 6510256153) (lf 6510256153)) (node (lf 8657838145) (lf 891813885987192880) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691175955) (lf 963862688898400272) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 116560447045686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 7231871355800711905300) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 990889782341763122) (lf 3359023) (lf 3359023))) (node (node (lf 8117414157133615890572) (lf 1080959575597105176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504854511682) (lf 1080980466318442580) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 882796790993436708) (lf 7584210991) (lf 7584210991)) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 6509830173) (lf 14362001432) (lf 6509830173) (lf 6509830173)) (node (lf 13960249480) (lf 891789698409218060) (lf 13960249480) (lf 13960249480)) (node (lf 111225898279995991730552880) (lf 114354578391076) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5033517067) (lf 100066497314840) (lf 5033517067) (lf 5033517067)) (node (lf 129754989936780) (lf 11678318638) (lf 129754989936780) (lf 129754989936780)) (node (lf 1744981) (lf 945870277333106768) (lf 1744981) (lf 1744981)) (node (lf 68727329366109) (lf 801732000922091558) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 936828446616682632) (lf 1080969474624847936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633258023) (lf 117659421818926) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 891789696731217932) (lf 53332555817045) (lf 53332555817045)) (node (lf 3326217) (lf 1062957271447273520) (lf 3326217) (lf 3326217))) (node (node (lf 3959644179) (lf 7084369458605781860368) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021021) (lf 963872581281824826) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 990873288056373268) (lf 6912794663) (lf 6912794663)) (node (lf 3178813) (lf 8117504244514963456060) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 837761900137103388) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 111057050353700) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 846777889042399268) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094170578948) (lf 1134996726765027356) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 12215189558) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433429) (lf 630578722407284744) (lf 7852433429) (lf 7852433429)) (node (lf 1153060608667254972) (lf 909820588183650346) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14161240211) (lf 117658683703382) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1135009369000722484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944788) (lf 76973598965772) (lf 138553297944788) (lf 138553297944788)) (node (lf 3490073) (lf 1062963868517138480) (lf 3490073) (lf 3490073))) (node (node (lf 33537050976269) (lf 138548129792016) (lf 33537050976269) (lf 33537050976269)) (node (lf 96716463925156082222497824) (lf 963875879816708160) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181262891) (lf 8117414150532183326740) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 1062957271984472132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 981870486713958428) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 114355585286192) (lf 1712209) (lf 1712209)) (node (lf 2023667) (lf 107759924707364) (lf 2023667) (lf 2023667))) (node (node (lf 9731956875) (lf 11678277678) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 14631108698) (lf 133602945163411) (lf 133602945163411)) (node (lf 7986667591) (lf 846751500763267080) (lf 7986667591) (lf 7986667591)) (node (lf 2023663) (lf 828760191729549360) (lf 2023663) (lf 2023663))) (node (node (lf 117108525670533) (lf 702640710196887568) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 1135023662652096564) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 846758097832935444) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 8117414167024857743410) (lf 3326245) (lf 3326245))) (node (node (lf 103914654638221) (lf 102265856147480) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 131955757547606) (lf 1663171) (lf 1663171)) (node (lf 1639378441399517284) (lf 936830093333495828) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211601) (lf 1062970466124005468) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188963496839159812) (lf 92369916657680) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 10994736874783047434250) (lf 8855301932278463594524) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 945863680263340100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615675) (lf 1062970465587003428) (lf 8389615675) (lf 8389615675))) (node (node (lf 44533509398541) (lf 963870386754863158) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325524332597) (lf 11677368366) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 8117504215927661133832) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 101162854842416) (lf 2105585) (lf 2105585))) (node (node (lf 12282159239) (lf 1134999474738790416) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 138550679928886) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 747678909788897300) (lf 7047258181) (lf 7047258181)) (node (lf 3244337) (lf 846777892800528440) (lf 3244337) (lf 3244337))) (node (node (lf 221207) (lf 116553870114840) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 9298239994716249522262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194287) (lf 1062940778772611108) (lf 16175194287) (lf 16175194287)) (lf 3342681))))) (node (node (node (node (node (lf 548869) (lf 3244381) (lf 548869) (lf 548869)) (node (lf 1319055) (lf 864793387331960856) (lf 1319055) (lf 1319055)) (node (lf 14430036103) (lf 74773166424072) (lf 14430036103) (lf 14430036103)) (node (lf 16040714415) (lf 936842186350477348) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731907717) (lf 10939924496) (lf 9731907717) (lf 9731907717)) (node (lf 12550758539) (lf 10469769244) (lf 12550758539) (lf 12550758539)) (node (lf 133605092925651) (lf 107759924928580) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980599003) (lf 801731996492890150) (lf 16980599003) (lf 16980599003))) (node (node (lf 82209907429036952849072136) (lf 927843788759089210) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64325524299813) (lf 7084369475098456277038) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 1062924286635638792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 945859281344233520) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301641) (lf 7895990169053459496976) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723570860085) (lf 7822284280641524072506) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 7453250299084138692628) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 8707773031077955321912) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 6509830161) (lf 1080977167783411736) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 882786897200971796) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541456) (lf 7785021476) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476787339) (lf 1597464) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 1135002774884286510) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995625029) (lf 115455701016658) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672658288700) (lf 882796794214907942) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3422724115) (lf 14362894422) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 8855392014166615818286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1062926485121433612) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326221) (lf 108858631045168) (lf 3326221) (lf 3326221))) (node (node (lf 10537361547) (lf 105562780467216) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 116561118134336) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 7231925398996240449556) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 990895279899902012) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069256880132) (lf 92369446502428) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912858300615) (lf 129749620613156) (lf 114912858300615) (lf 114912858300615)) (node (lf 64329148440629) (lf 945859281344233508) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86321394720901) (lf 102265857007674) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369155862660497424) (lf 1135009371954053178) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 121510330785989) (lf 7231790284410349322248) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007735) (lf 6936777505910978658346) (lf 1007735) (lf 1007735))) (node (node (lf 29139004465171) (lf 702640708586242064) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 1080969471201902644) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 7453367388276404027404) (lf 794719) (lf 794719)) (node (lf 3522845) (lf 115456506216496) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 1080943082923098128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 869299194305118368) (lf 9298239982621621616704) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943819) (lf 7748515297854340235284) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 990900777458040902) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 100066027552796) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1513271053890756686) (lf 882803389875388466) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880247) (lf 111057654333476) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 113260637044788) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376418857106) (lf 116559507619924) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553951430) (lf 1062924286098276360) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445859000902036996286) (lf 936846584397054000) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 954848892909928580) (lf 9297861653864642740240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550600218) (lf 131948912312372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 945837291111481364) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 8117459203021131530290) (lf 3326247) (lf 3326247))) (node (node (lf 121508719730837) (lf 11275075608) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 16912449632) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980517101) (lf 990873289667346452) (lf 16980517101) (lf 16980517101)) (lf 3162451)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 12885426200) (lf 1237135) (lf 1237135)) (node (lf 14027382921) (lf 945830694914506760) (lf 14027382921) (lf 14027382921)) (node (lf 62129856946257) (lf 93466273333284) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1138699) (lf 981874338628845584) (lf 1138699) (lf 1138699)) (node (lf 12684976269) (lf 963856088607408156) (lf 12684976269) (lf 12684976269)) (node (lf 133605361377491) (lf 108858631249990) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 990883183661023270) (lf 16846250203) (lf 16846250203))) (node (node (lf 114908697059465) (lf 12886237248) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 105564793733166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120410684874907) (lf 7231790286609372577804) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 103361878130736) (lf 3293443) (lf 3293443))) (node (node (lf 3825410057) (lf 864770297587728400) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311901) (lf 8855301948771138011194) (lf 68723839311901) (lf 68723839311901)) (node (lf 15839568068) (lf 801722100888240148) (lf 15839568068) (lf 15839568068)) (node (lf 3522871) (lf 1062950674914705464) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3260777) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 117654187327512) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 945837291984273428) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 891810587452260388) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 819744752848519196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1376308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 129749620686943) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224653501) (lf 7674755353052736733222) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 837769590141796404) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861204) (lf 801717702841729036) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3490065) (lf 990902974870536240) (lf 3490065) (lf 3490065))) (node (node (lf 14698111123) (lf 9298023783451228373008) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 131954281152576) (lf 516143) (lf 516143)) (node (lf 197919140266084) (lf 8707664924895688933396) (lf 197919140266084) (lf 197919140266084)) (node (lf 3178821) (lf 8707800059272789360708) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3195253) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 95667980976156) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967695) (lf 936842187357421610) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724904574675183108148) (lf 103361878130724) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 702640716170477700) (lf 1376323) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439150206995) (lf 963875884648546368) (lf 32439150206995) (lf 32439150206995)) (node (lf 120960574963908) (lf 846751500763168776) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105595) (lf 7674728333653995716650) (lf 2105595) (lf 2105595))) (node (node (lf 46732801155093) (lf 819734300642705424) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 14630469684) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 882782500563746828) (lf 1827035) (lf 1827035)) (node (lf 3490079) (lf 129749620686896) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 819740897712504856) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 131955220676686) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 882786898610257940) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 8707854109065387671632) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 11275624515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12349415590) (lf 7822257242551085383708) (lf 12349415590) (lf 12349415590)) (node (lf 1513271053890756624) (lf 936852082962071612) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2097398) (lf 114356189265956) (lf 2097398) (lf 2097398))) (node (node (lf 7600842263877932630150) (lf 138546787024931) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834789) (lf 1135024765116842070) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510272597) (lf 8117369107938839773192) (lf 6510272597) (lf 6510272597)) (node (lf 8658067521) (lf 97864319909936) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677910023) (lf 864783497096069136) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393259) (lf 105565330604086) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 81371645378580) (lf 1990887) (lf 1990887)) (node (lf 3260715) (lf 936846586007912498) (lf 3260715) (lf 3260715))) (node (node (lf 8117414157133615939732) (lf 864786790262095896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295801989) (lf 963886874932985940) (lf 14295801989) (lf 14295801989)) (node (lf 7584211051) (lf 91262686642212) (lf 7584211051) (lf 7584211051)) (lf 3342675)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 2214830105) (lf 1135012667535654936) (lf 2214830105) (lf 2214830105)) (node (lf 114362498449544) (lf 74774576095240) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129454063665) (lf 107756703318052) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033271307) (lf 89620666875928) (lf 5033271307) (lf 5033271307)) (node (lf 12617859212) (lf 819750800967778350) (lf 12617859212) (lf 12617859212)) (node (lf 8929188018558074372242) (lf 990902975072010314) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727732084829) (lf 6936777503711955402790) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 114909770817673) (lf 963875884313002048) (lf 114909770817673) (lf 114909770817673)) (node (lf 65424767508519) (lf 9298023799943902789678) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 801717702841630732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 945863679390810160) (lf 3178761) (lf 3178761))) (node (node (lf 1946378251) (lf 79171280076816) (lf 1946378251) (lf 1946378251)) (node (lf 106115557187741) (lf 131953878499386) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 891794094777827348) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 882808888842813500) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 1135039055815114776) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 105013293514772) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 97863514603556) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 927831143905607708) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 131952670539828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820693) (lf 6567671468958578475016) (lf 6241820693) (lf 6241820693)) (node (lf 1153060609606779068) (lf 846770192460939306) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 1080977171206242382) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 12482723892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733455517) (lf 990868890009862156) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293461) (lf 945870276460675120) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 119856431841296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 954868680561950784) (lf 1564847) (lf 1564847)) (node (lf 8255283307) (lf 7305757411287486660628) (lf 8255283307) (lf 8255283307)) (node (lf 3293509) (lf 990899677946413124) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 864776894657495068) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 107756703440944) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896951) (lf 990899676335603748) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154255887) (lf 138549740724348) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319406406267060242) (lf 13825802318) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 120960574849172) (lf 74774575611912) (lf 120960574849172) (lf 120960574849172)) (node (lf 2105535) (lf 7674755355251759988778) (lf 2105535) (lf 2105535))) (node (node (lf 83418980840614172431630340) (lf 79171279847440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064487979) (lf 963886874261880884) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 765693303332306964) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227941) (lf 828760195756130354) (lf 3227941) (lf 3227941))) (node (node (lf 121508719730843) (lf 1080949679992307736) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 131955623329876) (lf 680003) (lf 680003)) (node (lf 68727060930661) (lf 8707773011286746021908) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490127) (lf 1062964968565866578) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188959098322862084) (lf 10939531331) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 7822284264148849655836) (lf 1400875) (lf 1400875)) (node (lf 131955422773392) (lf 891820484734795844) (lf 131955422773392) (lf 131955422773392)) (node (lf 2097336) (lf 1062964968028782628) (lf 2097336) (lf 2097336))) (node (node (lf 44531361898505) (lf 864791194952532022) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 819750793317351470) (lf 64324987412517) (lf 64324987412517)) (node (lf 189122443133012) (lf 8117414143935113560072) (lf 189122443133012) (lf 189122443133012)) (node (lf 2105597) (lf 936849882931986480) (lf 2105597) (lf 2105597))) (node (node (lf 5838921751) (lf 981877087407915024) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 117659958689846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 7453232284685629177876) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 97864320352306) (lf 3408175) (lf 3408175))) (node (node (lf 270363) (lf 102258474123288) (lf 270363) (lf 270363)) (node (lf 12027664488512300269574) (lf 1135023662652194900) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927727) (lf 936839987327189028) (lf 7449927727) (lf 7449927727)) (lf 3227993)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 2214797329) (lf 14630469656) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 990868890211549196) (lf 1663051) (lf 1663051)) (node (lf 111225898279994892218925104) (lf 115454224236580) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9597722763) (lf 105564055535640) (lf 9597722763) (lf 9597722763)) (node (lf 129754989936780) (lf 954858789789138990) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241820755) (lf 990906273606893648) (lf 6241820755) (lf 6241820755)) (node (lf 68727329366077) (lf 7231970444888118886438) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 936836693155233932) (lf 1135012670153392192) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 65424633159703) (lf 119858445107246) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057755) (lf 936825693676011532) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178765) (lf 107759924707376) (lf 3178765) (lf 3178765))) (node (node (lf 6107127827) (lf 100065222246416) (lf 6107127827) (lf 6107127827)) (node (lf 12953559197) (lf 8855401027962940342330) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 81370840170516) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 936852083566051388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 864783497901375516) (lf 1400995) (lf 1400995)) (node (lf 44535523139655) (lf 114355585286180) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 101162854842404) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094371930116) (lf 95668787241006) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737416622097) (lf 1080963977402253366) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045637) (lf 666607514057605128) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056891) (lf 936842186350526506) (lf 1056891) (lf 1056891))) (node (node (lf 14161436819) (lf 119857706958938) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 12885426228) (lf 1515577) (lf 1515577)) (node (lf 1135028616763703452) (lf 7231925394598193938444) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375389) (lf 114356994572336) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 8855391997673941401616) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 8855401031261475225664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 846758100785922068) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 7674755370644922777670) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 85768349843484) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192783) (lf 6980100144) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023655) (lf 990900775847247908) (lf 2023655) (lf 2023655))) (node (node (lf 9731956871) (lf 100066497314868) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 1376352) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839052823) (lf 882780298319101960) (lf 5839052823) (lf 5839052823)) (node (lf 2023647) (lf 846774590507466800) (lf 2023647) (lf 2023647))) (node (node (lf 85771907383428) (lf 6862891436130552741904) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 117654187327540) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 882786895388770324) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 846774594265645106) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682637) (lf 105564391079960) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 14630518874) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868452) (lf 8707800032884510294036) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244369) (lf 129750157590632) (lf 3244369) (lf 3244369)))) (node (node (node (lf 92918464454791) (lf 89619861766160) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380117200906) (lf 9298023790048298139676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 990899676537126980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332443) (lf 120954064437284) (lf 8255332443) (lf 8255332443))) (node (node (lf 44533509398537) (lf 100066497658934) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 954858784151732270) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 945830696323792904) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105537) (lf 882808885621522480) (lf 2105537) (lf 2105537))) (node (node (lf 14429642887) (lf 783705503489703952) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 8855364996966898057270) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 765693303735009300) (lf 7047258149) (lf 7047258149)) (node (lf 3326257) (lf 882806689819557944) (lf 3326257) (lf 3326257))) (node (node (lf 221199) (lf 6442876952) (lf 221199) (lf 221199)) (node (lf 14430101703) (lf 1080983764853325914) (lf 14430101703) (lf 14430101703)) (node (lf 16040943823) (lf 93461709930532) (lf 16040943823) (lf 16040943823)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p27630 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x435607480e500590fa61e883e8837b367478481bd1a6d0bee0d882faa1a7128c25e84b91b8d125e1ef8496a1a3086c1c090cf8332071a866c4b11f61432e0d980dd0425432610e881d038e1d1e3d68746a18f1a241ba50c580c2011c04650c39b9e12947da44af9bce3edc2578fd4a1831b4436c86b2892f190424b50bf9e3e368c2578f46892f04fc24b50bd883210742238408a1770f742e7857486ef0ecc1bb50b98b7602542b1827d104e1dce3cf8772a16f04d424c50b5803a0232859c49f09663952858c06104cd42be2d285a10dcd42b6140837485a708ec16950ab87be04d424b50a98d120dda853c3df092d42962ca80570b5e01e480cc8310e37203c38d4775a0321dd2851c0d7055d18ce2cd8633063a158c1298715104d0de61d98378a1430ecc3448378a13f08ac065811e85770edc15d43c7876208b41e3509d8afa16ba84dc2b70c0b1814300857487cb0f441f250998472025413f50978db242563678674a1271bac3534f57807a0faa411c239013a09fa1f5c58307d51ede40787b68edb1cd40ab4737901e1cda3b1c5a71ead1cb60a981c68d731bec35c417588ca089c37885470bea0ebc06b83551022205c43488470e921dd4433872d108a42441578105020e186c30e82770b2e015404a80310b7615e413f87710eda203c42b870f10461d8c007856304a605d432b82010d9a064c33c8378a12317d41d782c301ae0ab2847c0e1023d0e8e1d1908d8df60f32845c6ef077d42262a386f108ca155a843c22f07991af606580c50d7a0194016508587a2160c1f350838b0200d48155081a01e1d4a83fc62f097a049c0ab82d302461cca341c6830dee1b9a83ec3db0aa61544204507b831a12f40ab4781813a09f2091c85b0f0104760918207023941e60c68d94a0ef396c2c08e5ca0eb04fc24d4325875a0c92839c4ef20e313cc50d504987524122837c03707cd41b61ed806701da1022835c3291ead28b627784f3145941a60528434a0cf06ac0d384349363119422f89b0a0cb1e84831c8690ee9418643187408d071a143418574a0bf08bc070812084cb08f4132505d814a10da7abc23d1ead0f3e1d886ff069a0f3a82dc3b1079d41660ff81048a731a1c29c86b8a0af0f6c117812100ce038c20450558336141a22bc55301da115a829c0a508714146345848b0a29413e2a382292092155c826c7a91033206c40c504b845e0482824c2290785411e34081a306c94116320813f05c9410e07081f5845e04620f9c1f3040607d2818c56320621772124c57f049141062ce805b07f540fe123903d80ee1d5438cc85d0e3140ee025815ea073012c33bc1e302bd19ce33b86d10ce540de41c8756a06b1a742ee50338e0a1eba818c83510b6207a817c2350076092a816c5b90bb140ae11a9029860e092a813c5bb0bb140961f385dd20471ecc41cc8571071407e183869f0ca11da680f8768a04319b40c083388f8f1f1c80fc85b0f5d05860f28160a03b12c40948158a02b1624185824aa02319b40c084ea8e6b1d6442087349fff02f42efc7c710b61c7a0b4c207040a0aec36e833a82c705a400a81628bb70f747ff455b8bbe156c2ed46298f76057a312c6250da618a2801c5b90bb93ffe2e780ad086d3fee34883748fdb15742d647bb826204bc10940f7806a00cc01780d901ee03d47ff87bb20060f647118ffb07e2127480882951c2a356470e84cd0816389c71087ed1c31404601a8e249ff700d42c68e248fdb1fb48044d1d8f02216c426475fa0221d7a3ddc037006a00c47fd8d1b1a3e102c6948d1d0af61eea7ffc0f501ee03647ff9003006a405222bc60708ad405670e8579081638643ddc595201240543dd5005876e0ae27f3c5530c0e116a35ec1cf03b20314109812f1fcd1aee35d86cf0d793f9e11e80cf005a073c0ec8fe6800f001c00190048ecf154c22b47158e2a1d9a3e1c80f0f85406e366861d10ce40664348842a02f216c3e347058e0a1eea80ac705105216ba002c0050002165c12850138f76404642d8828a01f216c3b4500d8f7a1f223f6c6a10af61fb43dd50018b764002805c005000616ec13e47ed8e0a20a442690068e1b1c343f65009800e00042ca83f8905716bc383c7071055401e2d7855f0c991e0e38687828f7b1c1c3de4ebb9d7e102c75d50058b7210a2801c037006a385a800c8350bb93ffe01a8e229ffb1c443b84ffb806a00c469247cd8bba1f1c42d8834856b0edc15a47118e221f323b0c76110ba1daa7fcc85b0ebd1e463af885b0f213fde42b876c9feb165c2d74ff382123fc640b8fef908e1cb27f6c17b02fe00b27f5c17d02f200b27c6c54f01c6037c016848d0a2a144c2e58436879b0ec41e64f7d81ae0afc0834f5780da099a42fc79310d2217a1e0c3a907813d5609982e480ff01fc042802c9c7b185c30a8f8c9c53069c0d5843885fb081c10681f0848f08d412342db847a15bc16d826885d30ba471e8f551c9e0bac7af42fb8dae1b3c143837885d338a417e82e905f638ea7aac2ed060238aa71fce1505ee3b7a71ece3d1c5338fc17983071c5138fe71f82ef1ead38f671e8f5505ee3df27d4cfa90c2a18447854fa99e1a185c7d44fe980ca3f9e03482129fcb01341f84fe38096059a659cfe3196600c401a8d0899673f8c65f803b19653f8e0198039007e32d27f0c229077d) (q (ReplayFast.packedGroup 6 0x1c8605e85af0e0e1c82870c6f121c242228a2c707106d450e3ae87b8a283418c39445d1850a1742042c0850192047289fcfeb067544f606d8442a2771a4c28c5139832a071a89bc5e50ae944d606480c3005944ce28c8517090a150a2fbc67d03320eac29686ed043a151c40888130f264184420836706ca071c0e486a90d4e413c04a85bb0c5e049c2ec8835201e048c40f827d05a619642fb8820a263119416290fca1f717cc87d512f857e035c895512d8096033a895c3c122060412894c68d035a0b7c1bd51218bea0b04890512781c244961409004a24741141bd5121a20e212c30d47478e8e219288fc08b0239447607181208347068c3408366a2370a3414d511981c2427a88bc06104c944568708556a0b341640e451138356145a888c4850a21443e2f98440a21b066c293867b0a0d442e2c2902f206e1772884c8490c391b0e0da86930a2d187e1ff84590dba13b230cc61f0d861862883c21b220b1bcc1e051038e5e1ea2880c0e1200943fe37a83c0a1fb1bd41e0904da09a155a87dc0d90881212e3d5884aa1f31cf43d450f78aae43d640c8848a1e7181c80250f18bf20aba85fd0d3217d43be38687b4a1cb19ec28250e18d52437642088128ee742247f881068ea31dcc3a850cb80ba017c10950c38e1e1d3a7f9c4651fe6422285ec201104942e6082861b0e62212a856c01b0119428e2c390e0a1370ffc276508b81b2041a83fce170b0e389a83dc5fd056d1e6e3cd881ca0df04fc32082e6a0ab1174058811ca09f1a9c2c086a882eb0ecc0ba46bd80961af27c6c0dd1f190f761ee90bca07f08e485c502587a24092803c57b200d0ae611e82b88c6708dc3195035876e426a815c23b20fd407e01a903ea02b08f486e4fe1a1a6430a7bec03320f521b62c4901e90d7160481a48698752413a433c3b321c9218e2a790ca90c30ebc851485d876e42b242dc3a921150fae1e883ea90b30f4483747818b7a1e0242bc54920a905a6104816890a300fc80a48478b1240aa124c2350491206e32f866e901f15fc1234243846a090a1e1c3a907850ab61d782ac84ff08e413f427d847209f2216c3d50859200e1128f7c8aaf151c2ab43f587a60fd21fdc3d307f50c9e1d6832684a708dc1294251846e0942157c3af055d10a61ea842886470eb41914321875a0c821b1c3ab06c5091611a8244849708d412542d784760b5a16ac23b05a91eb61d48fe0877f0ea41df43bd87520ef21f3c3d107cd0f8e1e883e288ff0f5c23f43f787a60fda1fcc3d307f10ff61e983fc88fb0f5c23e448387ae120a283c5490a0d11062a684408e971eb43a547ab8f5a1eaa3cdc7ad0f351e3e3d6878e8ef71eb43bd47318f5a1cc2100c81b04011d1640d87448faf206c3eb479f9036200a397c81b0e5d1cf640d873c801f1e7c007477f8f3e1dfa3aec79f0eb91c9e3cf87268e3b1e7c38e470f901e1c3a405c80f10151fee40787fa8fc7203c3f14725901e1c92422c84710891f5642387d48f0b21643c247f190b21fc2420c86310c1200643188008f2b218c3ca482190d22082389c8690e251ffe43487fe8fa321a43e8479390d21e4a3c3c8690f0d209e42088509013210440447f990821fe2403c857100d1f7e42b87de8f97215c3e5477d90ae1df2391c8570e451fd642e87f48fbb21743ee481f90b6207a381c85b0e051f9e42d87e68d9b21b4366482590d61b32410c8670d99158e4108562903f207c2b14751904e158a3a7c8250ac508063a782008e9b1d34100474b8ea208023a4c74b04011c4e3a48200801f1c4c007470f8e1e003a385c70b001d1c26384800e8e071c0c0074741843a151c2ab881310c61d040cc81c710c219f4353881110d21e4c17c8364a05308d42c09028a1b7013c26683f086c30eac1b0436587560d921b3c3ab06cd14162a4850489c3152c27044458a9a1112221c54d0885109e1ea842688570f54215442587aa1092240c3d70901431e1ec90daa1770ecc86350b1847a42c27f2c3d91fc942de11f90baa1530ecc854508f87be42da835c5a720d542261139088a0931bd482448238b7a208a83ac22f211d419e1ee9066a0d30f74834505d8c8241d2829c3dd20a540be2c2902ea08f0eac823505187ba4172820c3d320813fee2a790509eab0ecc7fd42b7876e0ada15ec3b70579116e2a9845a8a23153c28843f187b20fc221dc3dd087510d61ee843488670f74219455184823d5222ac55308a9114e2a9845288b3154c22c4337876a0cda19dc3b506750cf61da833c86f70ecc1bd437587660dd21b9c3b306e5099e11e826684c708f41314269847a09a2170c24105c10b9612082e489370f7c24d4261847a0982276c55109d913ae2a884ea86730ed419c42e384820b8a173c24105cd0a3611f828c88130f6c204443787ba10da21cc3dd087112661ef849889cf154427344e98aa213a21e4c3b107910f2e1d883ca8a33153c28c45158a9e1452289c54f0a25145e2a785169c530f7471450d787b6435a1d1c22d074540462a89010a08b09048225021876a4082876c5fd0c4d43ae0c68d688e77216439d42b984c2099c2d082b8a1d304d40b3478b90b21e2a68ecd1d05a5439e2fe8622a1cb0a041b950e3835207aa870c64f07d21edc42950df8e6e214a86ec06521aa099286dc58d07e14366030806d0831435e03685a70811) (ReplayFast.packedGroup 6 0x1e7238ac7150f714aee7fc8250a573005401180cea0470fa481185d8a56f008c17052b58eba203a959c57105c521ae2dd886aa56313fc21552afa06e1762956c595255718442d652a98b2a4a9e30b85ac800f10fc003900d20114a962ca85aca54702f48bb9002a28b15e42ca86110b5a45142ec52a1a01a10a294fc7710e4a490a94ec2c30bb127be16182c513dd4556021915490470a8414b85c505191d3e3e1874e8ea316f43a888228ed31da41f3529b8ada17aa2d5c7070b551dd616191cd0eea2182588c2c505862c4294cc7b50c5e4a5e413864ea52b015c03c529387d2468492152918086092c3aa928f8e0e48c2946c2e305c215bc00e8268a51707a414c528980864a2291cc0432472092a944d14307cd4a1e2ca9281806a4a02942c5cf015a0a32941c6130b594a068b68246a4ff00d417b8248a4fb46a42d7527ba2d616b293cc2c505862c3a93bc01507e149d64d38983058226ea7bec12705f2498c86f8f7ca4e711fc2d787070fd1498e2bd82f924c549c623f926f8e1a1f02936c57f0b5e20cc3ae8244a4d715ec85252698a9a036c100526780f21c6638c8755048d49960c68078a4c718bc9255261876a0edc92fc5a700da09a292ec585049640dc801525b8036033a92cc7530eb61d5c80b8725107210a405c84630bb1495e8c481c6a4ab025c3ad87250179494e22385daa2ab455412543f58b2a0fd2928c50920a5493e04e85bd0855493604b80bca49712f432752498b8617aa923c6950bd52c0e5a382bf160549162bc86130bb12cf61c08b3ca487025405e524183ca058a91fc02302c948f62dd9098a4771c8c3ab52398eb61edc1f3522783ca3f8a531c58d244d295652b8a550706298a91bc7550e0e1d5c41c857f0c2648d63f685d8a467165439ac05707f5055e01f81570e6a092a36bc6d70dc219d2918c595213948be31b812d08fd48b609a8164a457092c914c64f104e1d62913c04907e14896317864ea4470ed41d88352a4431b5c370866ea43f0ed41db921d80c209828e6c5f52399486e1c6885aa4330eac33e8820a42f1bcc11282c52255485602183e32287450c1234d85808600fc6c25213847e08f415b52118dfa188a31dc63f0c75483e33e86a8a35f00b486a91ae848700fc121520da00a0aec14282590ae946d630991b5083145d606d9174a41711dc20e50dd8a3e19ec376821d22ae0e4486e5209836a1a4c28a52078dee19c2902c0dd01be00b2881d1030785480e0cc92018cfa0d92335c66b067947fe376851f0aad47f63ec87ab031e41228fdc39f0799461e1138461230d05de32d8177064d47e611791f586a247d28fbc58b07d147d637f905aa3e73fb4276514f8cf6445209cc13d0272084a562cac515ea453c52451f1890a139a8f7ca250a5a274a8f6cae31586453c52051eb82e205cc5bb51e984420e343778347077d479e0d48378a2fb0b6c8be51e58c0e03b422c51e3881a09c28ddc177237547860ed87baa3bf0d9c8ed83c0a3bb0d9c8edc7950f45466e8cd83e6a1ff08a487f50a9835242a28bdc22521221bcc83187a1078542e6410917aa0b30864397874520b142867f881048e9b06a485047498de2089c85c474381d2097415d473f8e9a041207ac48509d503ce0cc83ab043203d40e280f301f21d2439d819081eb1d0c39f873b0e2603d40c84817902e06bc17051d980aa094a8dec6072379475e15a820f0679205e822881705c5475633e90e0a3a707f40c851d18296085c0e351cf8cf61aa28e6c2c30c3546c68d881c6a3970bdc67448178c7e14523eac7d5102d47260d2815b03d9471e1669046a38b0b341b2478f82ee1e3a8e1c13305c147060c084eca1bb4374353478f8a960eac32d82cd064a1e3c36651158dda44528dfd0d5057546f607682baa377196c19251b9803a057a8dbc1af042546d60388106a3670d2c82d91ab8da21b4c8d551b18e8a1e623a0c52d0e8146be1419004a35b083428b51a98e0e158a388c255056e0ad436e91a88883110c22085950e2210aa8d5c255057646a6107833aa34f12148085151872a45428d2c28121e703b487951a38172468639387b8a33f09fc02a919d8e1e1dc289cc1472271466e2d791998e0e1ec217ec1f305fa07c408d8047010246028cbc04d218d465602390cb0059464e865808ca323083409050fd845243f28c7c13302c946364008812a3170f040e491898e8a1ea28c3c0d9020945568a183e8a17317cc06c90b8a2a3455414083cd0406081c8a851858db644928c1c701210d069e0d281a700fd1e0e11580cb0f05428614090a08f07022c08c42d382de05b416987830e1545360cc914ca30306940d3802ca2ff174c150514d87124532846c22f211945f619982e48e9b3fbc3a647d390021f4a8bdc8430c3545e60d2815b03dd45de393883e8df31be42f38622a2eb17e4220463b8c761b9a8b9c701079945c62fc82aca2df15fc121916d8b5e45ae3838754a2a706a48a947118e221d3a8b4c5cd0519459e3488378a2cb035c2fa90b8a2c70a04892820d214145861c786ef0781457e10c91570bef0e242fb515d8df2179c873515b81ae0afc082515987da163a8abc52d0dda155a8aac2810d9e1b4c1bc820d224905d61618174a2a70a048a8d1250db60de28a7c199229b19f41b3514b8dde45261e086a910821e8a8a3c0e3213d))) (q (q (ReplayFast.packedGroup 6 0x466a864d0c90aad4e5e12a826e9c6f088c10f89789c5f36ac30b8dad9b5a38bc71b8e829b5736ac7398d6505f238ca661ccc3272d38de17c830b1c6d4ede1158552a09b1bd482687ac9c5f36b46b54da99b5238ba9dac59522dd2fc62798bf0a7674e0495253b18f76060a38cc0350e314ebe09d821287fb16741fe53ad836a06b424c5385a70a091a9d5c0352406015c81e53a983020cea95dd2bb0ea520fe2dd85d9106a20fc807875d2016091a9c2d3850ea54ac62ce92b0a74f086c1c7885a900320043d1523b8076000c91d8246a74b052c0c84cc39986332417a8cf28397072c0fb81cca74700fc12353a18e7605c40c847418dda1d027c4d0d720da0ad203fc1ad00fd38f671e8f8b0c263e22731c2f91aad38be7318d6105f238ba9cfd06f06794e764f48ae909ea2bc29cdc1b506f54e660368264a71f01a49c7538981ca4e223afc75f0b594e5e6618cd697672ecc2308bc2a72b2f0c50a84f3177d2e060b9817117014e4e3098fae9bd34e4c30b86151bd14e4e6ef86131bb94e4636986dd0ce937c617c8df08ec31c6c3b842518ec209423e1c7650f8641029c7c32f04cd4e369c7861527194e3e74086171ce14e363098e6ea1c319f487043fb8e0a0fea668c03319a14e2e0f38162a713028c15a53878b2e16b29c2d00f0f014e0e1078118a703406403b537f845e416a9bec60708ed4dee2398120a5f704e424d40bf8da602ee36e866e800702fc00180ba87a300f497d83d0a6f3038415a53778406083408c4717806e0154986871700ed4dd611581eaa6e7157492253718e0e16ca9b7c5970b5a20a44188ff90f6e00141f342d58c5e049c16a536d801a02f29b5c22b02314da616185ac8d7b08f435e4f8d841a3e32385c23b0e151d461ea8750a35f484c8d7520d8c0a48328b2c2c322c944ae112912aa04b160c812533f844a4cfa326c5810c994aae2bc92aaa6cf00f41f352838af24a0a8a7c51f229d1dd62fa8774a52315f4948517d80d245f23a4c4630e9144863799120a25f08948974741870e1d02815c2f920554d9625c9352a143089c85053638076091a68ec2f91a394ab62bc92aca5a715e49695269875e49a28bdc2c522f5454e1cc9152a2b708948ad5131844e44c29b0c58b26c14d060be9340a40700d44074cb9808632e28b0c38924051d361cd874ca2af086c8b04f57843a455a1e8c3d11ead1e0611c87808f5b1bd43d6536180860f9a9afc203041a047a9aec5950b2e3aaa386c4b10e194d6e56b846115bd4d6604a93578b7609f29aac4bb07d14d4e2c383e8a6a3142421c42fd84560bf28e0c66d2381438629690e0a3f708b48fd53498a6e4d229a7c39905024bca9a6c0a3013e40129a5c5570faa110a9a4c48526894d1e0118015022a077c0675345835614529a1c20b040a07b2033c06704254d0612d833a888b036c2fc8444a67f0afc1de906510c14cf611580df04254cee2cb82509b5736ac17a830b1ee136ae6f082f71b5536a66d482f705ea37526d4cda906163daa6d6d33b1eee0c2c6d6533b85ee0bd46f553398c760b9a2a9c55301c6084a99bc8070fd54cd6166830ea667376c736830b1fa14cc61d0908ca65f17fc2ba50a18586035c23290a1211121a637a8868a5d7036423185f3088546de37b866e8a9f153c8db43cb845a0f2a947c5f325f9466e10e81c68e1b00fc185870c999b0fa494787b089ff13fc9758ccca10315f48cd4d1d824e18bc68e926290a308d442890810f014cb60c690a4a6571f0c3ad52b5a56a20ca994c4b10c9d2d5e5ac84f316ad42c613590b08e2f3fe438b532783c63f8a992c32905c54a9e2bf92a6a64715fc9445321972e0dfc5a9531f8e0a41027f9c2271fe54c76172837a8c9b1a743265199a3320f9a98dc02302bd4c6602a901ea62f49ec1235315812e06e405e53138266057a988c03b101d4afe2ca92bea61f10fc80e530d8b2e015412852bf8b5620da385c3d5257e04b4385530b809e431a95fc4ff257d4b1e09982e6a1bf162c963501d80b616741fc470d8c5a437c80e470b8e1a1c2a984c7cb08514c1e7ff842aa4ef15a493b530596a229642908b4ea607163486d53018ae2126a21dc0ad0b9e10ea36fc45f14451b5636a86df0cdd437e86f8650a5cf04cc973517181b645c287ad0f50aad4bfe3fa87b0a5fb1bc4232908921eb43d430e52fba3424b62391c7230e111c6638c807ca5f30a9412852f7904e20ba97ac32906a541761ef905ca5e71a4c0da8378a2931bbc33d9148a04716e42c19022a5e308f413752ef8dfa19d2976d1990b590b6e19482db05c9492e2bd924aa563016c12852478c16491a666c0972561330e66182f705f232fa661ccc306163332975c5610901496604b85b924b14ba61b4832905c14b9e1cc82e6a4530c2c11a84b10c5a48a442852e58b8610da971c23510a14b862b68264a5bf173c21c52dd8af24ab48b58246a5b7158421652d9812e02e296bc53d0a864b560d58518a5a716e430885d88853025c2dc8428a5a3165402b83f8a59f0ca413351d98b2e4762966c5950b5d4b2e19482e4a5931024031841ca58f010c12547cd812e16e43e68428997300ec01a8cb8a473162c91c52c58a12423a8fbc04323ed462e10d918aa2ab162c8aa52bf825a4afa961c58b0086091a960c58b24294afe31b8480a57b209c41d479d8246) (ReplayFast.packedGroup 6 0x25f44b6895f241d517656a945715821bac9074a49947229241608a3ea8b7515c1c18a3c838706fc0e18d92a8b316342f55457947e2b541c48ac0a8ab1bc43768bc697ff2ffc600852715254d5601993548e1b1624386517d826e45f2a19c58b286550a60f294289627087c589513d8bf244f29b2c03726c9514e01a8248a75316149b153458d164d129ccc66d275142a62d39398873b0e7485451b58c2246d2169c17105a550ae1608a9ca1a750ac25c84bb1b45171e2e384329fc338748aa8f1497eb3f8486984bb09423792515ca2b17e951467a48f4d1dd234746ce50f9a1f20ef2a27c20b0a29513640387b2a63f4c7c3d746098c122b82a25d44b1b4612fc6ca544b8986130478f544981c204625f8ca0f09e62ea2515cbf1145628c62778a3097e313d45f850f78de243dc30d5425a84a2b4255fc9e91577277c16089d8952f2aec54b82c1157d212e425941ea88f27a4a22c4f315d92bae2788aea9d9716e42dd8ecaa88715fc02b903ca88327845648345157950fe564886915bd182656f845f15ad112e2cf844b0c11430e882884b90965062574c05b21851c5e1528716953f2a7c56682c115d11d862508e7880ef1d8403b543d8b0e3a0aa1dcadb09e62782468c89911a213cc46954398b123d4aa1bc033031a49aaa1ac57f1fbd50ce2c1857d1d0150c62bf85850b163ee22d0c5a104c950be7a984c51b4150b601b90a2a0ff41fc2c4858b1e3d33b6316862f19d919463178650a8573c7c25e8d94a853012c26490e8a84f18b4328542595e20b04551518b8702462a87ac6f121e9508e2c2903d806a40f41254fb3a8463ef42518fb2a847128425c8fd6a7ff010426290a2942b190450a4cc7807e331a92ec03f24b93aae02b80551d5527564ea93fea8431f548ba540b8a422f4a8c5c19923154ffea0593fe9bc7378c2568dc8a83f1bcc1e1541d8b164a22a0cc6f30c355056102820f02354f5614180c305352756a058221043627529ddc28103520e641bc533585020e6c14c47478cf6066c29385048d531d1c354478381c21e0a3cdcf570f3645325e1c0f50a812e3e0d78b8e977f1e1499a4539874a14e2585c7a10f262c2c9dd46e38dca1b8c2e4828d282a029c1094b0b83fa0d924facb0b058a27d25dcc5350d652dc61c38b84965b21049074b2b82e24f52594c23f052d2c9e4d78391131d268e02d825292bf257c4b08389134526661618afc90bf217c8a649819332260253fc385070e29fa58bc045019d07360a581cc962b09d4197827092bf0e0c1c7895e96230c146f049bf962226fc5dc4b138442085c4b04b0b93ea0afc59649bf857e2c9a4d4c217029650624c2c9a9137e0b044c24b098b7e17aa57dcb1715f60e1c58549ef8bd215d24ccc9ef058a2662583d2b920752c0e1ff91c0942b04fc24c49ef93de2dc24facbc705862c5a4d0c465175d0ff602d83fc930326744c089a093df0b0c58349c78dda4d2a35cc3a10d71259e4b3838d071e25724b3c9670716266a4e1c893058222124ccc2bf16112606160898092ff26644bf49ab96060b141618afa93332664160898e93132c8c15f8bae930f270c4d5898692b325644c449c393860b0c15f8bbe92b3256416289f493872c4c1628b28931326244e349ab93560b044e1495997860afc595494b92b227bc4a882c1129527d61618b1492b328544ac82bf13e926264c482c113594cbe36e932f0c05506e09a84cea0b7005c01280ce80df100c037433ba0b6081419d525b8022496aa0cc2cd279901fe0d8807ea82f1bcc1df541581565022a09cf7105de39ca7adce451eb60bdc7d1432182e20c82a08c1630281503e2cf84089f433e843098f9e9c733fe48ec4b8fa81e146253ecd6d05f238e2530ca61168e2e3c1c28a7c9b5f0bdc6d7540f8a2e12342a1540194c25002a06c48909d5502e114821d04462742a04c5c9051929465288a7aa80f08ac0658118a80b008c1735383840a4e0aa01c0df02fa01baa00cbc714fa0e245c751f3a79647ca539c37f07160e345394121840a04829ffca13042e29ea9fec23f053507361c593d9231207329efc39b27bd4fee5d78bad08be2e92528ca93058229429fcc52717bd29c610d838b27b246240e24a6194e229841c08b3a94e30e2c1bf8a70a7d71b9436d86e30da64faa9fbc5c7086d4fd65b382c116014fce050809f04254d6e9ad8970a7e3004400980eea7df04ec1b582e0a7db0b348dd53eba15e09a28c8c203232146ce8d984d4a7d308341bd53e7847e090448c939b12054f5e10293d690bf217c90753e582d60cf29bdc0e301164dea9f1c51f169d4f8602f8182a68b14dc9a253df8a6a06da8ebc23f047a09048eb53dda592104a9edc7d70f514f6610d838b077d1e762b785710c110e4e3ce83928243083c09053d7841e047a9e9d3d306794f561c280f28e5b06641c2872ca7a7082c1bd53d187fe139a8e7c19b0e8e473a82ac07120a94f3e11e8241066d4f368b08389033246c29e0c035207a480a997c3ff2781180e301932ea68b122c9a24fab9a9641447d553cb87be0f6c27353c983020cf480891b384820f7c320857482d30d2c8d9825502d14f1e2048418a78b08fc11e9378a7870b2c32153c1890e139a3a3c747038d4efe33e8362a77b1e2c19247238e4602f29ddc7870f260c841528362a773060419e519b83fa)) (q (ReplayFast.packedGroup 6 0x6d43498376839b0d1c0e643d98cc2426a0fdc46d0fca0f648d683d928f2522c234854b0a8e11741ef841507b60ffc2018401127a2fbc34784cf09aa114428d85350a6e050c5fd8a8f03f610bc218857507ba51c432143dd8a8e152c49e8133005a011c1ee41fb8a96151c49e81fb19521d9c5ce86dd0c064f0c9e6441588ba0f6420943df87b251e4a4584690a8a152c2a3845d07be521c20a848f127a2fbc246848b0c06114c22c84310a1e14241038211232a135a1ecd479291611a42a5854708ba0f6486d87e90fbe0ffc201893d17de123424583ef005a180c21880e70ecd1f7e1ec854b0a8e123c49e8bef091a122c1f784c70c0644ec22c84310fbd123e247848512764b123f4c46d21b61f942a58547194e11f43f487f509ed436e3f2846908da436aa52c4bd1865527e02783f0a1b712d425e8cab21b630caa4ec1af005932c625a8cb0a92b12e425a84a318fe142463e531b80264c6aa3cc54d0a8e2f32962c60308a61164217820f28f215d2228c20d08a2146291ac4e909ce083c36e8458a31346241df51ad8972320a89dc45308aa1b6c8d64ca9836a44ea347c68b0d1e15d2652c0e308b11f7602680a5019d11b63f2846d0c2215ec2a6854708ce1f743f18837106248d262cc4b518fd1fae1fa8c0a8fbf03ac016446d88da1f7c65484690fca01241f8840d093a1fac62c8ca5098e4b1438287e707ea11f46454ca5982e323262cc5490a8e146c2698bdf0a96151c2428bda8fd711a402483f1093a10343f290db09963164a458ca50fd611f46458c1787ea305c9b84ca58b82170c2884c5998b23292a48cc4908f932a6a438ca8a91312f460254878a96151c5ed854d0a8e0ffc5e64cb1897a30c2654c45d08351f7e6588cad08da1f942a58547096a13dc3f9870507ea32443ef840d18291f7e3f2854b0a8e32c465684b509ee11b43f987e708fa32a423487fd0eba1f7c2658c352946311a3efc3f1005e013c62387df186932c623684690fca152c2a390db186a12f427b87f30ffa1f9c3ae8cb107e200bc62387df86160922236c7df08d9316623e87e90fea4dc23efc7e50af65272236cc850fbe306c62c846d18711f7e3f2857b052a30e46368c59060e185c3ef442d8a9a152404e85bd08593186151925e98bf1094a488c9288d3317c6308468a6e3152c2a384f698c316349b886110c2e31829b8c5770a9a151c23387e3106216ca962c54b0a8e1fcc27b4cb1893a131c23e8ca898bf11a42c68caf0a8e117462f86250c2a2f923f0d08318d911b62a685470c2e4c4407e846c8fbf09143edd3710ea911a6a4f87e50fb630e42348c6d060e30e42bb8c830a9a151c62c861708ce521c12244699872320c2348295183511a62a6854708d24c423edc7df293e1f942a68547190a1f8496287db1962119a962c567202e1f9c2128c7924a2522463e47e1a93e1f8460d44698eb61f8ca4a84688fc3527c64287e50a8e1534a5284690fb6405c2128c790fc21fe43ef85690a96151c27b849d097a128c61392c518f95296a4f94948fbf527c641949f0fca31fc2a6854b0a8e12d427b87f70fbe119c30b8c58a9470c2ca2954a18f6a0f8aa4fc7e50aee52762a5854709720f8ca4dd2ff09ed52663da87f909f1525e26492c4992715242a38c92a6c34d843da87f90a96151c25c84f688fb15242a5862d08f9522631685490a965222a4ac0fd18b14cde2a4854b0c5a12a4a4a933708f952562a485470d3a12a4297548f814a00b2a44c4a308f943be051802c9963185462c4c878a92152c256862d190e0faa649c69d0a5d321e877847c98931f9c3f94c178ff21f023f2c7e5291d10962a685490b72109227cc18d09f11f966588c87182e1f943ae92031891321e658948f0fb61c14a448c8707ea103464943f58a9a152c1fa548fa91e32c2a49c7f909f1109e04b8426a923405c402548f8a9a151c233861718c5523609a802ca91715242a38bdea48f015c1fb47eb8a9a15242a387e90fd61f744038467248e14baa44d41d189111b623694878fbe1d5aa42d00f013609fc0ce8702a9071bec1e4425b803a096c170442b8b7210aaa40c7c50eba480aa3fc52d071e44c2a3ec6f10aad4136114904ca8f70ed433186e6864f194c36e8327049a0aea89bc5e1226d51de2fe93b2a5bf02b496f4fe99fd209a26d3d47706160bdc6d354798cd213b2a3bcd5f05f238b2a3ac63b05c548ae2c4922aa36306648d8914c81d303a413346398c7a18e4373547381ca4012878c0db21e151c632f865d0ae927be2f189eea8df17cc231861aa2070894881546d8cda4e7aa35c6610cdd4dfe33083ff2136083c22c45dfa5b2177c2145103a206041a731c2c5283d380637f937e8d671bdc3594d179a120be468b4aa59cc638024dfc66109d901f624a851880f701f4000807a92d325a4552897b057e2b4a4d5cf4d09663c7a4c2c9bf130925fe4d5897e92d351ac16282c112d151ae54d82c312dd0af611e82bca8d308948615467870e0e345c35465844a0f02a31c2cd0649512ea258f191e9a13146ce546188c6485aa2fc39f210d517629d86baa73f06048e0901121524e7a8efc6cf0db219ba882cfa91e091dde36d86cf0c4507de37985f503ee0ab40fc81ff23bd07de3bb90630f2a1e841b381f722094ece37e862692db015c30985792765257ea2e86f3058a) (ReplayFast.packedGroup 6 0x1a5472b853f09fa14242418e5487c7103c206844507c511ae6a387b11bfa1c1c9c343e39ca637dc1f1859725d91116048840f0c4a10340b083e31cb637d42cb85ad1052403c7fc883f1c0a16b44168839105e209c41487e7081a04942358135088911ae2068bd71abe397426a9263027e38b2222ce55248a4b4c2b08e51296612020b0c7b10e0e16b42cb94c71bf9024604884450afa058430b8c81298e0f8c048844502c232046a3857d2512185c2598d271a4637ec235936f054a3822693c44509723204048857d2512351c69484450976128424e8c81012215f4944846b1a4e16ec9228835201e3fe441f8df928523552693d2271aad320604881610c2e11142be8c811bfa165c2d688310f6e4d9c693846b1c1a0a949b74c8181224c8c2224161812211142be840f1a9239c402191430afa32041f48045093a12ec2598ddf02c23f3a6a4c57d081e184c9918df70b2e16b44148831201e3fe43db883f1c0e11ac9b38d1e9a8f184c2be94c726cd34b62d18661081134ae2be83e2990315f49b38d52888b02442078625081a11147d7861719023b4c2358d4d01fa2b8404589ba9903024420684451d4a165c2078faf054a396ca1892a70cef20a44198ff90eba0014123446b847e018c1ed804521dd111622280910c2615e4207840d0cee165c2d68831105a1f8c41c8c81047e394c23592d31ca132060488613088a19dc2bc85970b5a20a48078ff9107e1034702483f854a16ec99d800904f911ae206840f1ca6018c1ed842f1a36409c07e8e0508d610f42ed4677881a37d2222c0910c2615e422282c9048d111601f83db00c610342078091088a01143098579107e3a846e285970cee16b401688290146403c76782a5201520fe01f83db00c610342078091088a011441f8d750cee00b4062815e8cef011411f8677053120fe2068597254e20a44168ff91072001496982a5107e08fc6c29039053120fe022806307b610bc01680a31d9911162bc84452622091c6958d49005e165c9538829105a3fe441c800525a60a946a394d91a591116309857905931d5c9b987548123103c20683f31c1650c441f92891f5a3a8c6408c831f72352c07e8615012200ec9d4923b0eb61d5c92c87e30efa20e423582c70592156c22293db274d20fe2068e0b081e018c1ed80451da200b411f883e9da3028c41fd4dd1f5a3a8c7dc883f1da15376a1892889c17103c705938d0c4a536e51184f517c9382e2078625081a018c1ed8e59271a3a04a1983e30f6620e42ec902729b616e4705808729b2399aa6dc40f1cde018c1ed85d9204e16e47058e67047e02b4217802d1a4a022407e897aa9b308fc056802ca9af04d45ce54d5a97210242a9822f06a6534e331833ca9a3142426a54cf971e150265ec133008e090403183db262602340ed81e31979024e2b88092a99b038c06e8436a9970f6c202817b09d6124c2ba54c98542028c14c54c78f621ecc9b9c70710724dcc2d654c58bce0a62a61c40f0c4953068228ee6a97f1b648db54bd9e7e12e478a54bb81c20aeaa5cc66109d52d0e94f8b42a77308742908556a53f13cc4fc513b8cda4ee22dbceef05ea368a23dd13b1cb90eee94f923c854f0a24129c69106f5024e142903481234ea43ab877d0eb61c943a98ff90b0a00ec07e8615247602e416382c9177e00240488093054e086c1dd855d0b6e094c18a831721790f5e02b83d70e0a1c0c23d9232996f32dc86b54b780260232970c439296a4b82547c031151d52d696f90f30869524ea4987c0815302a42248434a96713f496f54b1882233caa40c3d700ae136c00787ef08fd4b46a4092d0a95f142424c4da585ee0c1c1858da49ebf52bc17a83051ebd52be6e182ef1b6152b61a282c1109552ae0cc8389039129ae4be82c515a920fe2c282a50c2a20fa52aca5514e629fc53554a98d2a0e9aa53c3a1079952762b485eaa07f0b1423190c28cb3195c32c903ea91f09dc1b143df845a0f7aa46c4d726a21352a45c1af091a144a0fcc22b03dd0426023948c8207040c0fc8108a3ab0eb40b8874a92df257c43287ab282e2b544b78ac123aa2b42a41c4b7096a368aa3cca210dbf1b7c50c5461896e12f473f518d81b25182283c557231a141a8eec381220e06648ee543d8d8e0d92a15c27706c14f0e1d09482a7630be471353af8dfe47ea1e5c6ff07952b1e57a8ad514960b041c08aa705022b1a962c34d0cc619d2489c913121e00b2453c8a7114600b295dca0f16de0d0c59f51a1a762084a05bd1a1016d46b6564942b15c1468e2b593fca277369c7b282f51b9d436e2c585890afe3eea84dc57d287932f6902811e8ad715cc2b585ea857b08fc15e4cb7a0221d8a65ac3b502f24ebc5fdc66306712fbe1be82a0977f161495793a8973b011c0b24957844208944ab41c38b7617720e0c1c31a1607046984ae995022f642968bd4846f08dc5744a8f81f225b242cd1a310b124f626d9232927704a4258862d09011fd62c692488fd3013406747e5835e0502128c25104f91f7e807827c8edb15fc9434545a576091a287c03f262d123e380862289170b348b08153177e1e5a236c66109cd11a611580cb03e1114665b8cbd05ee32d20d9c1b3293910be022948e882b198437f867487bf0e7c8b943cb869a0f2a121c68f0aea10bc28b4127848600fc093876c87bb)))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc33746678dfe51aa2dfc5bf0b821b9a2dacac9057e2a722cfc52915c514fe1618aa715462a648708a388a1f276416189488927159494d42dd880a19b49e4417380060f6c11e85a70ec605cc4f78667236d05ce207817328ee42a20b9c17321521d8c16e8cb721ae124c24acae115920b144b8448189022ada249d15120de0d3481042dd80c605cc0468015218a000c16e90a9081e10341ff860701da115c89285c30bd615a4a4682e7214e2fd42878bd689032ab4162896a85bb018c0b994b6842b18142ba85c5200905ce03183db010e022c8548173017e46ba0b9c40f011642a40708173023e085483a83db00c608f493085a720fa021c3b18445000602442e9840d004602fc880912504ee124c65b901108ae0b7424a84cf291a146c0a192e10a6a19cc331866f067e1ba429f84810b3e16d4a0b87a10f2647b22dac5b50bb32f1450b84f3178116d642f8b89171a13cc503459f8b3e29ec4e884f314f1167ea0b87a3147a2cb452544958116124c3b190a9010e103c070817327ae4d7c1ed8063047a49842d3907d088a19cc835941085bb43b489b86d10d9e0b743214493881a000c04590a90122103c249845700c6008c11e83db0212169ca4680bf22020a4409f808707fe0384892817326be41d4930907d0ec611149a892e1092a090c89b85e90b3e12042b0459f811628ac287ce2f1561124e09f8063004608f41ed81090006022c85480bf22020a4404380e1224a103c0b992610b4e41f43b184450122103486b866d0912124ca6591370bd2143c7178a928a1f41d404584810ac22d2a0b9c08b0ec642a411e806307b644d40bc8172888b46041158213023e03047f542c98cc6481a048c5bf0b8a4402001c06307b632044f48003010e02446a4417380c6169c83e802301c2022c1db840f0222153c09c92e10203115c65b409180460244001808b13d219cc20781010b4e41ac9c781730fca32dca5a845682e7040433985a721620cc4031907d13d2000c07083b7027208bc088822b02e6449415091b7074d05ce159829a820304044f4800301c2022c207862500c646f415d86dd281e05ec2758489273902464f4800301c2022c1db867300c6024409a8133025e04c40b982bb0b3e53520b9c08b081e10342d390b1196e0cc422b90f30cde163c3678643216d02464f4800301c2022c04383b70ce6320403183db0122057c2d3938f230208ac83e8212820304044f48003081e05cc24e911902c505ce207840d15422ff2080c40d081e2622001c40f081a2a44207867313d21114001814300c6011c046826b01220d440978135237a0cfc3128071137604040b987390e761e1c3d28bb3059227a4339826b012204cc098837d10ce103c312932085930cfc1df87ad10b61b0451a8c01069e52e499a8b8316ce2e04a318ba082e70b242308a35032205cc0b88bf91a9a2e0a164ca27032205cc0b88bed1a9a2dfa001c673081e1894001826b15c1000e22289e90546103455091bd0592000c5508e811ad6396425d8041210a408c3dc87b31cce1dfc41c82c70bb203f42da90511a490b268de82a325120b246e58fb9007e091c3ab877d10720b1c2ec80fd0b6a16e47d542c9a512143c1648247000200fc6ba85970ebe4cea287cea50a1e37323edd1bd27ee351a222c673081a103c222826b15221f6a287c5970a1d1f6e4f482a3081a2a8420787db25123a847d685970cee16b23edc40d1542103c0018e6e888b018c2228673081a103c03180910b4e41ac8588313011a431401787db1cde3eb47b78ddd05ea48e23edc7db1aca38cc68e8e728fb72a844c487db048d29fe6d58aae93132a849c689891bd212ec90a49e9881e27a49c6840d14fd27a620786251aa62bc420786251aa627a4a2286731a96103c3128d53012205ec5c8939c9aa719cc20786250116354c1a8894a9aa719cc1a8840f0c4a022c6a986731a9602444c3895902f613d45c889849aa7022c339840f0c4a13641a887e29a9b44ec09f90109a9709ac8544d49a7aa00b26a3c5db056d349e27a8bf89a4725244ef82c513d134862448b9e990308f4014809097fb4e3490a8988973f05eca5c4b918cc25032576c94b09ea2562563c0ad05352a86a18943320ed2a4ea6d8bd6878f0e7c1e34a91a71a29fea1892891313262430b939293133eb430a8fb892eb11943a048318dfe4b12417ca17070e281a3f1c959129613cc4c345618ac236d425c8dc28ac312ec25e8f968ab746f42ed453f94c214fc54989d709e62a4229fc53f17fa30042798a368a7f46c45cf8ba109e6282a241cb3f14fe29541c88b9089032b1c52a838f28ad11be7d48fa088d72bb455082c1159d119e55082c312e9111600a808c87cf373c25a8dc887c712ec25c8dec82c326244dd40038122103c20683e300060f9c0b0846b26cd0f9e25084bb1cd604d46b24161800605841f38041088a119c6b684a1026a39da233c041093a128423381351aaa34242cb85ad105a20e492292d30b6a49446b144679ace49046904445894212cc73a81351ad1000e0928e5b1ca637d42cb85ad105220c4416900f1ff21f9c39287e3107220fc70280031a36111472b84b7216604d46af4445893a049492292d30ac216d472892df24a2414427e8e55087a120c83984668007127407e846f00064914969855b0aaa13bc0dc85611ca2) (ReplayFast.packedGroup 6 0x241247bc701121d0cde120823d069e0cda46ec0d1048208f411f8ec71dbe0a9474b48d783f631ba464c65327c9224e29389288e032ff411f870117f11d262e98ab087930d441e446338ba602c414f427b84f618ca380c70123f62b2a33bc0b11a95034646e823d047e4de406843ad848208f419b439d86fe231a15ec4dd1119034606888dd1aaa369c23b40d191ba0eb406893c51b0a0e742308da71125034646e80d1278a221a068c0d1075a2374120823d047e484c15a86d30db60834103837b057a231c46483cd118647ec1d088ab0e82235a15ec8dd01a2484c36e91d7047e08f415a8207057a47d447b431d89da23f215ec8dd01a2090490986db047e08f415a820d06f60af448188e3059a3a6c7198f6f0afe165c33b85ae857b08fc11e82b5040e47d2068c3ad044e151c46e8d55047a08fc15e8907058a24cc87f874924260ad436e85ed01a2475c18e88fa9267237415e8907058a090411f8ee706ae3afa483cda7125d0af646e83ad057a090411e823f242641ec15a86db27d2242a1cecd55047a08fc83d8936857b089c6aa8241058a0af487e90ff0e92241c57889330a42147c45b839d12711d263d487d70e5e0b1484592eb00e20fcc20d42bd9aaa08fc1be82bd120e2ca414c80b10ba61d221d6c8dd1aaa24d44698da7128617cc2a68241047a08fc9e29213056a22446c286dd0db60344106820723ae0dec47f8909063a47d448d431d875a090411e823f058a1bcc1128ee71d7e3a341ae831b86be0c6c18e90bc9b4f08f411f907a922f246c44f84f3122d361646e8d551b4e36144484da791ba355423284631269369689890fd1b0b117c4444d818a5a43f215ec241047e0dcc1ba820d0db60af26adc8e311e20e0c470496f844a25ba6abc38328c9355607686070579354e2f9845f2831352e2e993fc9a93179c82d93fc9a8f3e9c72482f71eb93496120823f073642ea691c241047e0e645134d1d81624ff2676c0cb165132f61d08c81847e5312624c23f17fa416c14b4c01847a3a225fec23f2662460c5fcc56b05312fb637f945e97870b347154bc1a87a0c92578c1b515e12ece3318352974305340a78a5897230b641bd4b89814a44b25c1c5970afe16ba5c0cb5908ca264a5bfd4831b3916a632f85a8967b081c10680cd03d92cee1c68a8a965b38fc7874b1399da33cc31b8cfe95eb0bdc915449f8972128c7d841c1896a12cc24f8fb4837b07040de4af1848208fc349837a95a7086c10c88849597416c5944a5b94b60e341c58a8c94b72d741c78a5a958b089c558c46522c92a9e1a893c295371bf48734867a24a08344334a998dfa19ba54bc80322822182549d01325992a463f3884d284d29ee11580cb289129e66ab8d8105ee3632539c389219d1e5e9de879694d71beca53496f8be640fa496ce13283a3bca23fcc4908fd249e1a8826e914f0a8414d8395051900ae37982c10c39006600c896f124d009e654854080431bfc1e64019805600840138019125a13cc4534a55860e455251ed25728c9071e10d819b038d28e68ed9160866f198c19b4a2783520dca3f2c6ff210d1f563f287d4942f00d42c292af048d0f2637f83c8934716744d14a079b4a3d7a4f4c33104cd27667f8908890af3ba47a682f71c4111ae33e846a8bef3d5c3a085f68fa7443c3e9885693130a0414b49738712483a4b7c6612795257e8c3914122e123560768fe6917f0d341e4485f869a198c19c8205079d1f961c78a548fab29545398b3c8f7339747bf82ff1b9d0bc617883071ebd0bc61788d6f05e6356a178c2f1061238ea3d9cb3b168e2dac1c1904c8f0f2f0c2a1477f8712217a313c22f079d16d62da89708b9b0e64871453f889a4fc223dc21d0a424322235c52d043a4452233ca9b08ce2b2a1b7c5cd06de0a32233c7d522790f6e6d3847a85bb1dfc556417391aa22fc16088c88007103c00180bb8dfa02ec313400382e6000c23386f70a7e1e1c2f485e3157e50941ed867506a60b7423543db87b6198446894708f0f119c001806307b64cc404685e90bc6005ca3891b68a7f119c0b98063237a34b48db446782e6119c29f85a30f0e29ac57a478782e6119c29f85a31a46018c0b9853f237a34b423385a3000610340468045008e02fc15b82bb0522083410381eb16260a0414882770ba619bc3748673067e1e1c3d9838f28b51ece2b083bf0f421e8c3c98841158a257c162851b09ae25ca3c3cad315a228fca2b852d12dd168e07080bf057514fe23385a312d2509455f8223010e103c3c380cb228e427c3d9853f0efe146c1c683470c12413229fc17312d2021ca128abf0446032c2079147213e1ecc9eb935f045601c40f881ed028632f429f877f067a47a41a38a9727421e923d9c0d104560fcc1ed8ad31536232456585f5240a117c4e3851b0a524724566478788ce168c52494250a5a2afc111807115920e3c3bf91e9068e052c3d287a90e761d148cd81908eff2adc1608a948b472a9c57a82c115a914fea128abf0cc211ae279846a88cf05cc03186ff258a168c0468013002a011423383cd0406081c39c86d90dba197415d82e50a1f0ddc411446786fa168c37f81730006174c8fd8291072a19bc36e8661056e1d7c28784670a7e13cc4bc475fa88e2bc22d1c063081e000c11786ff079a199c39c85a30812038c14a811e8e73)) (q (ReplayFast.packedGroup 6 0x1bd489790ff0f521cbc40180310f42418c3eb90fd037217e48ba913d22e243c404b800f0a0221f2007c05707aa0aa41be90ff0f561e8437a82270a8e034406b83af04661b3426e90410f8a1efc00787cb249e067c38988c910f2062444e488185520e9448f487d806203448ba9171013a3ffc927472b8e4e02f219bc8ff066e234a38ec2a906fa034438e891b0dde51943d4872f100601c4469823d04e11c7606882a906fa1bb448790ff21fa44bc3d487a10a3e1cbc3eb9063100600c44908279a2ea44f48b890f1249e1f3c3e4871d0f7a4a542799040838b034457a81c5057e243a0e2c2a9112222141cc83a510fa220c44a887f0cfa071419b8880838b0aa41be80d106820b3458587ac80b3066410c854d01a2035c154837d075e08cc082873f0e521cac83187930fa241848b890f122c245d4a5581c504f20164167852702a21c243e5924e915b179c06793fc8c5703442fc854d115a086447882a906fa0ebc1d388e306aa2bc415f86ef22ae23a43d487a10f4619ec29391490f3e1f5c831882110821a9c2c0910d227a45c42cc862b047101ae15483a52345019e03580669a9731a40f64d29994607b2691ce4f05f238aa68bc0eb0059268e06680c5185920060cd90e510024e9a283c19b043a141a3b9c465044e1dca332c4e723821994172474f8e9e0fe23e1c3a503e516ce0278135099605922d8c7c3134501ee30b80ff00f61c7441985598b6615642d842158066499200cc0190429111600c844493df00644f74ced803246fa049c0190125042600c8108885f006421742438032090a347c0190d1d06ce00c81b2994700648c04ca1803251c264fc019227d327600c913680ff006403f41a78032069a64ac019265d180e00c860285fb006417e4c81803246ba63dc019240931be00c920c8c0b00643024c698032465262ec0192269315600c9014989f006481a46bd80321af2341c0190d05312600c8fea987f00647c64c2d80323fb2016c019005915d600c857498030e1c8e34bc18f4a1e843c587931781171e2ed94b50b8e51ca5fed35f015d2fe668b8d2897730e7c0af4b91a7623842594d1551d152bd61cf82a895970aa469283a511612b1643592bd0c99270e01f89578c5e2bd24a1c241047a0c2c6f849378bea4cfa49ac64b0a521a9a1f2c03d07c924ce120823d29a50b4e2b482d2923b1bbc6ab449f896a127a015c5f500551f561dc87d4922f0e6c8b142f186fa0bc2485c687177124060d68b90917f1bfc45f48478076211a47ec58b213523de1148956835f0894731407d835e01f247ac65d236d23b637a945483f707ec61648e183f6317246fc1fb18f523760fd8ca0915f07ec64f489b83f631a23b3c1fb189d1d460fd8c3e8e9307ec651470183f63252319c1fb19390e7600c82a301a243521afc21d21910b4e2b791b2847708ec16941cd8442073211cc2390ea101be075806e86bb43cc7c4431b874a0aa647e863311ee1c041d182a90557034415582bf05862472155c9c301a10aa611f82990ba60a5c44382a9044e089448d42a9847a0e74744823f1d6e237462a80b105520aac37886f312350aae48e86f512850aa606882a911ea0d7c155835d073a0ebc18d8749123a240446489428e930344558892a873b0e74319cced11ed0eb60718766873b23f447b87010746245c06882a3073a0dfc475887f11da25fc11484650bea18cca0f833f075a237c1a2889a873b0e7448b8241047e1c0485d80d11106242c4708909057e08942fa84650c66507c1a088ae873b245c120823f0e0242ec3a4839d11c11d2648b80d1047e0dfc475887f11da24cc3a44917847e0344442891d16520a6405885d31236241e3788ac491f7245c33091b68e9308a4594829901621d2247cc029002e057a47bcc4911ee090411f8701217623e445988fb120523e647b8241047e1c0485d88f911620dfc45648f9848208fc38090bb11ee0e041c588e091ef241c47c88f511ee2b2c078890f17fa221a47bc241047a23dc74b82cd1802034416088fd11d924a687f9065055d23de47b8929126a237406882a90556151c38083af047e0d74166831b298a24ca49ac229044e08744598bfd10f524ce37888ec9253241c47b8241047e1c0485d80d1075e08f448488bb11fe066446e8acb05322ff447e85d31236250c890821b0de617d416081fb1d120aa418d4907866e233247ecc810e0123262a380d1075e090411e86f521fe1ea43d082011192208247bc70111ee423456548f791ea1c0411f82990bce23dc48748fb870a238a47bc8f7070222d247bc0d1047e3adc160892e91eb090411f87012176241245cc8931172147c45d48af866e23d2319c7a7108a1ea439780d1047e5064319915a912f19e433d867d27cd21e63d090630f520ebc06b822510c20c7c100427b86ca09ec1b348658dde034489788868e0323dc46692f112621c0444b8d2310ca0e346ad48659652225c0dc86ef067e08fc14c85d311ca22bc47d867d0d4a21943d5887910b523ee6918904915f23740688241047a08fc47d4897867e23f444b88e511ba08fc14c80d1048208f445788fb9c7e0bdc70182a51be522be9d387a310821bbc2e988fb0d49225e47e88dd115a0d3c45782cd112e22c247ec38d071e22b244bcd23116921e6112822110f2032c44b48fb848208fc33c867d06ea) (ReplayFast.packedGroup 6 0xdf4068800f0bea01640a382370586035c0e281bb28d243fc49487a10f4e418c4229091005616ec2bc8597063617720e2c22701ae0b0c37885470bea1f643e8877b0e62210c84882af020e04148e6861d00aa00c42dd85790bba20d441e900f1ff21c6c392923d23b201e4921819923a906ee0078147046e09e402c822701a20b0c37885470bea43ec97581bb038a43dc280850304f5071606882bd0842108c1ea80d7058608cc0e290890ee6428494788110062015c2bc85950ffe177481888350cfe52141eb8504838b1404281822701a2035c16183f30de2151c06885f5075e090411e831d0c3a406c42488430ca61374934906302d60714157431d8af21654801831b905620da15ec423044e035c16186f10bea42444af877920c6206439788432772041c8e6861d006215e4951427b87e6034416185f5075e090411e87750c3642e4424865309ba49a40b581c5863e0cf418e41bb846e003c0a3827921f6016406882c30de217d40dd8779109242448e6861d0af2071213cc279055106ee06882a9037609e649c83a1122906ee11380d705861cbc082810700621bc440c85570a8e0ebc87d92eb012e09e426f84ef040206ec299872b101909e606b82c30bea09e4421906321220abc927900d208109e616185f5239a1874215900d246508de0a382a9112a08dc1d08884846f051c44a888900b2034400785f505520df41608da521fe08a486187a90f421e9c3eb9063108a45d48b8802b0af20c6c43d8521038b493c80b9000828f003c02c86f10a8e03442fa82a906fa0ebc0a38889038a0b046d290ff0452430c294851f0d321ea43d0888b111e20843eb8653227a0fcc26e91f1111907164428af510f6071443f87411105051e02c800f028e089c37880d104f62ac406b82c30bea186c424872f020e00c442190630fae43dc29682a906fa453c13c823684f709ec2e980d10a5a3474850427b81a20b0c2fa80d70de208dc15e910901a20b0c06b85f5044e0af43bc82af212217542eb86f10a8e08f419b87d90e62041c082807100aa09ec138886e866f034416180d70bea0af43bc82af212217542eb86f10a8e0ebc11990fb25d60f5404e805b066e09ec8c390a10e52147c34c88210882195c32a85b0866f03443bc909121f60b0c06b85f5055e165c2eb87730a3e493c41587c884f71e64154837d01a20ebc11980310776490c33e871f104a521413d42bd8baa089c40c872f0fae47fc0838105006243ec04b9306846f0aa445b839f122905462eb82c30bea089c06b87a90f421cbc8318107020a42441578031012a165c390414781a2003c16185f500b2035c378854705520df41d7947f28d2485c6d290ff1252175c34c87a90f421e9c410872f20c621142cd8803212200ac01880950e410166007802500b2221c014801f002e051c489405980b2003c154839f0c16416c8d1405980b20c6c45a405991220aa402c83a101a2003c16181b90482051c47188f9033e052c44f414781a2035c16185f505520df40a84059801e051c49089450a9a086406882c30bea0ebc120823d0dd624240cc867d10ee23ac02c80b127fa174c3ba946f21722124329926902d60c7c19e88fe833f368c6c782f71ab10546a348677242d051e0a38d251261051e0a3887f028e1a540dc82a9072a18ac4734147801e1bac578835501a217d430582a906fa0ebc1ca82ab15a6051c444888f110a153406d819b0cf6149c8a483c10fa6175c3d487a10f3e1f5c831882121ca44f48b8859902a1051e578889306aa00a400f8025002e051c48941518c6208e20a3c0d101ae1bac2fa82a906fa08cca34921728ca175405980b50f521e843a2872f0fae418c89c880321220abc02a90990ee21c3c1e992eb10e9003e154837d01a2003c0cf8151028e242445d8af1072a349410c893f12362514475867b057e0cdc45c914b0ba60af20a3c2a9046e141c0a38395118e17de11e8926828f089c2a380d101ae0aa41be83af10e6245448185f915e2349448c891f0c56066c2908f570dda225c0a3914e8a0f0aa41be80d1057e43f42968521120a2bc46928940846f0aa41be80d111622b2c5788395117a22cc45c82bf21f9051e4e390dd1022141c23d85b9104219240a34151833e003c43d8891038a220a0a3c6451286108c0a881470b3208da0e2caf1111e14840cd82a906fa0e546928885112a21fc37a904d21ba0c0c23d419f801e24bc154837d01a20ebc0e285f710f62224448821d0332067c2a680db110a43fc87e87a90a3614b4290852b0fae080444a888f111645d489e84df0d0e107c888888c8bef003c497892b10e20ee465e85f70e3921c61aa800f05520e9c0078d49125d0af606880d705520df41a083bd0f521cbc68e8104838b003c068823d038a0afc38e82bd11a6249c48d471d847a22cc49388aa857b071449782bd197a17de2fb8741126117de11988f110e2457a15ec0d1038a0afc007892f046621cc6a485f7123d0716007892f004a005c43d8891033e07144568894838b0d54a5482a8833f32f443f87411129003e154839f038a0aa41be80d1001e222444888850a9a17e437a90ff21fa1ea43d0851b0fae45d489e841f06362254294851f1116223c0d58af10a26220c24282bd2431003e154871d1102003c1d28944801f0aa400783a51271003e06882a906fa))) (q (q (ReplayFast.packedGroup 6 0xf92585c0c1018e2bba579c50715bd125e24b8bf495df0ed4624802d042604ec19e4aeb976619ba568c9e315a12b9657789eb09e62bca45cc4d709aa075c28585408a4b1ca445c442188422f7c5ea8525150d2b4e2958ad8959f01046844acba1a6533c26b8ac595d25142559ce171e3e0bdc7704ab18766084a54cc71d150b04e426a4a7d8ada102204ec5bd013a10fc950930e94bb364c1858f0e948b31ec9b54a1180823562503c585287127a61038d2893cb31241a949e393be13cc56749c791fe379a4dbc0a508b518e631c84d49317328433749658d264e6a4afcca11531060e00d818284130824108811892ab15943dd495188822ffa4a7c87504c1251e11581ec928b1b641b6833c92871c843dd4941822a0434109493f93c229040a58aae927314145ea4931a37a11da495c61701fe25ea494c9db156a13cc559492794821e6c56149218006104a48fc72104cd0cc619886e692371c74395427ba08a09ea260c4c10cd9246633684c5095d24562e0868d0ae9244e2968a5892133d8c17a8dcc920b263c4a68345131513be2778bb520e22eda277c4ef09ea13c45de490384462542348d12906f61a442ba48ff897612f425b8fb69057074441548fb8366145a0c1c023030523e60a0839c91e334b433748eb8ee2076c0e888b891d303b423b46ab8d561abc37348e78b4a27a2472d25f08311ad637b86b491c71bd40e648d3841a081c0f748c983be075410948c78f6e4d5245ecb8116b522ee87984769173060c10948b7a0da106216fc2df0ae9221e4438fa28d07328434148b388b611da458c26b222d22b6194925e91571c8413448a9811609d244fc1330059227671091551e3116de2db8b909133226444e894d02a6251a44ec14d029e257244cc9551326052c4b24897841e0502181c2ff0606389a44ac2ff1c39224e0d98514823f0824108811e912302bc01642339c3a0bfc79c8f2d1e7a3874119925c911f16e494e488d826e060a2dbc30b0b6d222e61684e8911300ec96c47f98ff213da443c30b1b75221631d82e48e671a3c28b44ff825206fc01c84ff0e660562441d06f0d864172440c305060e368a43fd4211ead21f60bc814090f7281c6918d5c90f3163400c487786d241ba43ac06900ca084a439c20d20ce38a42ff845890e304fc32092ca90df15ec7fa486586e2084a36ac0470c5119b633686d51bca12fc6e346d5894e12a46e7466d9bc6379a055c0ab0425172e10d8347274910d621b84350b9614520e2c213194618a20c0c66d03024e7c6a6802d18f606c410940d988c203641138fef108a46d40e240678daa019a424c6d523250c7636a831c907b1b546a548378daa51d22dfc6d50b7d111636a844490571b548d048258daa32d2400c6d526711f4e36a93f28c731b5431c47bb8daa3fa23cfc6d528f51dd636a933c8c771b5431d47718daa478209cc6d502711cae36a8c688e531b5486547218daa42ba35ec6d50d791a0e36a86828c531b54314471d8daa1eea373c6d50dcd084e36a82128e17086c1c0918921a119fe36a863925f513be50984ef142119ee33d867f15ce13cc572467f89ea2baa33dc9e313ca13bc4f34677994219c2327c57b0c9e4bdc2d74665807a428a32ac38f2099194e81b902c8ca31d5438392a488f7066c23d46498afe4a0231bc4a12581059e09981e702cd18c64a5814f130918ae00891b88c3b253c1a0895082cf13340b344ffa02e1f9c27f4233846614b428f8a5c8c37136c2eb926f245d17e6150829b05120e9a2fbc04702bd177628f8a448baf136c82045b1807648aa2cdc58905ee19422ccc03f22dd15ce1108a208a6726f428f89b68a47147c58f451d9756147c5d8450795c6147c56e45038a062f7c5f3852317a914168398a1d09ea2f42281c5030a5214745f1450397b2147c5e944df84d652ea238c44117ce2f7c2938a868883108c545851f150910ae512851f143d108e290852d17c509e613c8b5488431084295940a88432a1428e8a8087af197c32e86dd193a48421eaca7d061636ba19bc01321590c7602291928637088c0a5852d23a64742155c4cb261509ee332817b09d109e69f18b508467297c2938b6482a31e9c42286eb0bea1194a3f91cd02a21872007c8e504f6003a0a3d46b0d9e4d22007c00f110d03467738f3f05ee387200fcd151a5e0bdc69e400f86360aac06880d7001e007c11e8017046601c4046826f067e051c13c88a9113e1bcc8814279828e08f400f8017001e0c6c1558233011a09bc19f807101a2035c154837d043e041c7f787a7077a23ec13c4233847a0c741198271113108ce1548241005208cc11e823f002e01d419b8e271bfe384417c862f1ab2057c0b281e303ce06e424e8d151c422b1471283d520fe4a4c70b43d5855215cc1d29458866f01d4039843d066e3bbc76285b702be05940f181e7093a34f47a680fb012a3cfc9608f1f09963d1c096870b0c6e520479a84471e550cde03a82f7061616247438d8f02be05940f1849d1a5e03ec773824725821d4c7708705203a0c7e2058ee2863b090402c431b8bee233215ecefd1c260bdc76e427b801e17ec23893b284f308f4137835105520df48d180b1121e21944984237844e04120e2c6f10c3906ee2938800828f24bc44384651255016666591cb19b5003e443800f12421184495400f8552) (ReplayFast.packedGroup 6 0x2ac66908b4c9187047c010810f022e021c04084d50ce6488c09c802d0482067c461413b827604dc55882e286070c0c7098d9106163bf22d8c50b093500860078dc91c0a0ec42d885f7045a1cac0e880209c5b150426b45b19c5a38141d8811f0822372437f80bf110a16c2716c8311c0b19cc563c11f081e0d4c8e08e5a9243135449c45c39c2a4b0477f411f823e170c56389211c0a047c83a85c31ced2486310811f124239bc2e1840d1c5939be73789211a6a170c79e8e1d081a3cec2bf8f230b2a45b49d445c38c42248408f87f5009216342e1840d1d423a8c01280ad052e1abc4c54ea3a5ca02fc6524ea1866e0234972805d1d3702fc22c4e978afa48c401e91989c5b46b48f28d22924324847378e2c9d0f10343049391194939de14d85cf114d39d6a6884d6970736546ac8d9f23ee1ec43838b831ae139c68408e2288c716ec6ff446188c2118a248c491297139be31089e11bce4f5c3048adf07b213cc56d4e6b9b2e3cac1848f009beb37d4020803d1a1526c60a58d9c8b63352c2d88d271ab511864d889bb08c22f3a181c3031ab20c046d14e5796922d4c22f8b509ca30c2471345cd84561732719c2f3060e38ca5fed2b51705225644a8d9a963b395c7114acb867e19ca48fc79f123d29de58e84f3164124ce14083a6823f047c2068e0527ae24664df8e5a823f248408f45a392ae3b9a08fc4130c42381408f80631232168c39c808712662b2c05f93d712320cf49fe94bb17fa29dc9ee4bfd8ada15bc69283692809297652e8e148b47018c08f8e050c42021c2d1893387fe396a2d1c9190e722b2c2d193d7126629dc96485650ada2ecc2494acb86a651047284a779a9a51b453b8bfc92331b741d68d2c888b386c77282f71e69047e2098e05047a047c03080870ec642a49eb84570b4e4f7433184eb088a4f5414d802d050a163c48c4445847a0184070844506262aec8ef8673017e0ca46408135159506060c08241227539463048ef69c0b38147284e67956e25ac1618a949ca3248472846e388aa114c8f28207041e1b8a19dc6ff0cc60cea731c36905cd39467288e05881a01240078e051cb750ec56f4df19be2387472ccd9b06163cfa72bcd9f06163d42729c953144611945104d4ba0fe434c6a54e518c42379c7164e2f96a626442328b509c5b3c54a0e8e1c9a97352c0cfc5b7033d343e0218d0e9c531bdc33b4e0b8fb62f5255dc8f513dd2a7e54f942509ea2aec9ce4de98bd22eca693c0431bd128d677d8ef71df2382c7784a319a4e28c451a4d2789e2349a706c6e729760dba567c03d159d343e01d803f1a1d118e4dc8bcd08c62f92705c6112801352e6a5915507d2389c94c8e109c0f366c70e8f3f1dce12f44e14dc79b36130c79f45b1a1a6352c8aa8dc70b61381633089bf23e64f5c19b41bb83762a225ead2df07ba4a12321c6dd0db6190c30141739b4e05ca546c8d508ed26ae5ea89b308ca2f5a332c665135529de143802c8ccb12e425a8f188b6316c468a8e270cca385a2d8d2391a6616c478f4a6f94de2a341c18a7696ff520c5bf84bd1e99380e7468f231dce186c79b4dfd96362f5c5d38b751b1e286a6fdc597210137e61ff867a9bef180c22c4df59a6600e46ca4df19c3a48e478a4de9807a34526f3cae112e2119456f47438e8632026f2cf131b2a385c75c88511e3d0ae690f8061243a038415c4de39de648e47094ddf8b8a0a5a6eec5712939372600a90b483772fa45d781bb17c108e6317823886bb42a42d3835c9b8f389c3178e10892f127424b46218c42188e37e86228a0b24e42828bdb09e22882310c4750176372400786210b8a371a6e4c8ff0535371e2f2898a9b8b1e047fe924e9b872d345a884f313f50cee1a6833a90f3369c43c4151858a054249ac6ed126900666d380189b1f08846c7448b8c96122a6d7c585038533b69098cec8127159c04942d38ae20b4a637cda718dd313e6d38c4e818f18fc063468b88c643ea03ec68b00f9369e9e2800e8873142426385670872008c2b484989b4b0224041808b001e00b251ec2191479216601b88589b1f17d4a56448b8712122a54bc2c528d10afe15f8a9685fb0aa417e49c7959227841a38aae8b33165c2cc431d83be075418e48ff8bca178423a800f12bd0b7e0d682de896712cc4e343e791fe0f9a6bacd7505ea3a626c2ce191c3637bc70e809d1bfd356e6ca8e1705ea3b824e3c4b9138d120e3ea84829aaf135426b85370935355678f8e17061636526a5cf1f1dc2385c4e18d94924f249c56f4d49860e0bcc71a4d2f976214b453a433986724f3c6244d298a32145c263854297fb00b463d8bfc9a4b0a6c1b4828c898312ac2608fb486d30a6c1b482a09a47176c14d4d1d97760e4453b4d09a5ce4c4a64fd3cf193d33de28c84c70e65336e1668199178132f61eb92ee85bf0aa416f8378996b04ec1094927924e2b8a0d8c02303624c72650caaf071a2b8a634c1ad18b92ffe1a883a685bf0a2416f8376976b2ed467b4be3a4be09c25decc2d09d52ede1118a0e8c4702fc31149198052532a257c4af12324334336447588ea02ea5dacfa51c921db47cc45b7828616da5d9cca1236d031e1b682e281830304063802c9723176c1bc4b8187e644f25b2c401048506061da81808e43488439044ff895613fa057c20b015e312205bc03d016e)) (q (ReplayFast.packedGroup 6 0x153e6a48e7f05de3dd209dc13b05c90f3e2a783ce89e32d7c27889fe8a9f153c73983091ac925862b08f911c8a0f3c8aa45198d1e14622cfcadf0b3e2b624a8ccf501f2350a055c0a7015525362dc910a900304cc400461d8c3a241249cc4750b6924ce04f89b6815b02b4705492192ce2c9c4b0488d99422b22432c88d10c9247e0ad81cf00ce00b22eecaad15820e1c56a44e58a5a1772271c4d509ca138a468ca43159a2b9c569886891872b7c5648a4115ba148443447438bfa1d0a44acaaf15862904571874115bd221e4b2854090f7056c64041b7803a06da431cccb22aa337a424c6110ab1138e26a84d709c61e1a0dbc01b036e21d2415c87501810406080841a904b0884a0f47398a3e47fc3b9881103fe1ffc87246d788e61022176c2ed1c210f76904904507b9180e30184528dab2dc45d8467f96720e0c5b4462186fe0e345cc44d194b634745a044b394f2134417a830b1d910f9e25983e686d70dac5378bbb07122e1a2d8cb8d070e2f122a7c30716210f3e4438e4486d729bc1c7838117350cee25184bd1acd0cae5d38bd9071a2d2a0a9c153029e274a085c10b167e29641c78b54863b476c0d142f192a626e427989b484674f4c195836b0425060618382ef1ec905ce2f18de8823f39742518e5482230bc443d410b82162ec41c88a7482170e2c59d408d97ee28b45f9408183c2075c109405f823e3be2010c4d70b621352001c0210466017c0898081022202341d886ff06760f340c0810b00060e5423a80bf194a20dc3048a7e8217017c046802102221bfc1e6808107620604119833b0226042c206839508ea02fc65288370639042e02f808d00421bfc04083b1030208cc08590d3127219ba085c0cb093a24fc5c1408d80be00840858111010211d41198045011a05cc061811706a64e44a5d91ac822f198c577408d80be0204010811308ea08cc08b840d011a4e4436b8ca50c123cec7468ef7030238746cd88950b31023602f8021021604440408233008a0d4c331808d01862344577431d8c12381a0c0c10b0222188208bc6730042017c0858111010208cc1a983b50cc6045c36a8b0b03c60aa208bc3530cc6017c010810b0222020411980450196030c5778241227619ec15491b71c5a2bc41d3408da27606046a68241271200b202fc021008a023402f86ff23f6496a02fc673066e008402280cf00be045c1da835280bf0084022808d00be018c4df8337079e10440679221063a135c33d43cf80420f3c19b8045019e488408b43cf86a60084022808d00be08cc1da8663067a0084022808d00ba017c19b80cf063a0ae40108045011a018c02f89bf0cf6008419b8045019e0234031805f137e017426980bf23be220c837845910e62e4215cc1dd03a6084a119c021008a0184046811104661bfc1e7867f079908ce010804500c20234088810b243e08f462e871d0196044c23a854f2722425c412891f243a0ae43b186f723ca0a04149828f0bb6104c5c794cf0466510471e8a6112a23dea119c021022611d451a87390466366a2a7c35300c2239c0108045011a08f462e921f0222042c09c8b9f0e3a030c065832f0a9e4b8433d91b709a6477ca674101820242a239cc021022611d4743467f851e0ae2336c43d2039199e7288d588c431c7436a81e305520302261c02d098304dc65a411f8c223bea08bc045039e0764424410f8e3a0592010c11f1c0a008437f88310982043c08b808110563802260ce05004237248fd85f6895f159c1464021823e1044010402f895e19b426184c080430084017867306a61bfc33786610cf5008601780210006470433d4087810e279a017c02f0ce514960d588628a17052c1af44d1954a383a043c739139500be08f802f010e045c1d8810f150a047c0178087022e1bfc31386670762043c29280bf09ae1354285867e834b09dc4934087805e021c0408621004205cc08f810f022e0d4c33191b7034a46b405f8c80834b0ed40118139034a1342431c537128d1ce64ed89dd0e8227aa017c02f0ce5122e55e8ae31482122c5614639946228aa017c639005e19ea31cc0210006470433084fd8e720d4a213c997129a13cc4ca40b796ce28042798b60805f047c26a84d7017e488c24e8dc9066e0084001862110c620c437f888528d618e424d8e1308ee02dc27e850b087a116c7338207109200bc6d683db0afa0fa496087af17f2009480b842690c7047c6e483370042000c310896906a6470405b4433853624cc15040b79c262a32012cd631cd20be471840218ce6008419b80dd023e045c00d840f086620ac0118013244600942fb8ca304260cac8e080f10822008c0098165093a06e40478dc3003e02dc5594433958e0ec40108337023e045c208802321a610cc37f866f0cba19849f0886309362482219c021158e189c19b406b8ae210ca010c8c3008e047c0108117021e020473b806b28820ec438e86d515ea00b2035c11f0042043c08b88c3010239dc41580470c42314c38e86d500d600b2415c35307621bfc1e686d528d620aa73bc021023e103c04088c3008e045c08783b523821c74468802c9187047c20888c29cdf4d442b894ae9187230c08f840f21a602fc8ef86731cde0d4c1d886ff0dce24e633089389cdf434c8e089389c27135426b948d0a124c020d2c3b51892153c10981a50a81) (ReplayFast.packedGroup 6 0xbc86c906b0a760a04200829108ee0ffc21384830aa604446e144279b861254596418184e210640c082f1869e497a0c0c02f04e2436429d840105260a4419f828104aa106424e845d1bba11dc17183ff084e135c2a984831456170c425818105e1109e171849d0a36109c4cb81810992154c2418637165a0bc666780f905e1109e24e884b090616c42a987b31966352c21382c51685212e4ab9239132225442e1455382ba21ea29dc41908ee0ffc2824401880200bc11f8aba8987488411f82b104ae0a0c26144038bd208fc2e28bb2822f0314066802c80a30ca4946402f80a200bc06580cd018a0a5415489e304e2107420c847711f2113420183ff005a0d4c1da8c490cc6045c464853b03b2135c16c884a805f014414a88d113c609c420e88f906a60ed44a2855309064bcc2a084d7005d154e13885610b8625a416e8a49157e03c40a5855293c701444688493052a0aa420e841921b228c423b90f313c528c69108473022a043462e90d702722e7a4f1d0a9069e09a24a2d03b12032c1c097813112812346468805091f343cc9bc847691a3178c2f48295117b0aa45d948b9865204423e1ce151e1633749688f008e2f12ec96045539b0636d46df8cc50e2e35ca29fcb2105822f92268ce270943507478f402f89a2120c250802e8a770d4c1ae833c89c734549608d32892314ec3e1432f84d20d3c1324209973e14120f5c20f11f1078610680af840e07aa028ca310ad60a5c05781e10732138c028832f0a7e08249bb93830eea4dac11589470aa631ec29e84910cc914fe2e9833f046614fc2b7884b04e20d3c12d826890970d4ca36867a8a7f41bc99282e304e2404433d432f817e4014103832e89c728c414b80af03c20e640ed81d109c614fc10493830eea154c42588b784e20d3c472484b86a651b4332c493278d14fe910833f092614944b486648a4b09c41a787ba89c70a5c0f081db065d08ce11990d3033e22f442541e1946237742498297015e058c1d391df017e0784138834f09c64ddc893837b04d2007496544e384620cbc47241e1867e078415b841d08ba097e54f88d083c30d4c480831300a20ca462a837b03c240149bb823395da26120f0c54321a62b12057ca31015e09c4119825f069e0a5c910849309ae22e40f087bb065f22ec20e425f846602bc14b8a31069e2ffc45c8a8a846702bc1389221052e28c41a7823303b6056c0ae81d110ea29e412f4233815e0a5c51883a70c560d3c138823304bf124c1344233869e02fc802820d23be0dec6ee8550815f097c5188297015e2b34028856b06a6198c119839928da0cbc9c18525067a417426a432f86a651b43319223083a106426b84d503ae078429b84771bba019c24d844d00462bba119ca31052e02bc12f83530cc62b34911837d0ba60cfc1d38233270604744a2845d083211cc22583f30dd2135c271851b0ebe0cbc233d425209a278a197c9d508ce2b445519121148d08ce12f92230462107420c8233089a11da119c2970cc608ca12fc0af00a2488c14b8a3106a614fc197825f116e019455248b78102135a12fc0bf04be29e48028d21116d14fe1a98329052e28c454640af852e28c42b5833f06a6198c5608acd015e4e0c19e8133148a047422e862b083211cc2498409234e46b446140af959a0d4c9118a310ad614fc0ae80ae8a7f0d4c331823115a6083c19e9313083a14fc20c4ad386a6198c1d38233a3be08ca566c0bf056d2b1e0ad8a4582ba2912546c3a7151a2b1a560cac102b6057453c8ac7a1521062560d2f50c560e9c5468aa589260992546c0bf200a08345424a8b89aa477c891444b88961072542d1df06f519966f388d103ce199456c48d18a8619944684a7f9a4e4b047384a79817e0e748024891a58238720e2ce21283a3c62057c41d076a11dc20c8447089a100c05781c5112208c2518c2970d5e178c2f48a3104e208f44c54a31919a262a225c44b083122eea2488ba941b0fcc97549ff94820e445714957999e393c715862f12ad0f964ff818107ca392c6f98e4f0f621c1c4374715945628347258df31c82333c8ec871507c9283665c90db146120be417837f071a28324abd42d1c823d6465c895688cf155c434846694df21a4556438795160e1c536489182ba056c651889094c3039c22d46418c82133a52dc391070a2e62073c0e71a2d112e2df844b0dcd290e59f8a75070a2e1251ac4f3144528c612392c10ea63e5474f8e3919e928b61e792c712cd0606960818113fd0bbe177941d13fd06069608180945734649608d4293df26ec4d3912113051c8639089ee92cf259c7ad4a15860a0c1c6e74a01802648fa31bcd451a3218dc6a148918806113422388909327165c2a2484b93262d0457f8b5b044a212a4ffce411eb20bdc7cb463fa386154431f91e693ef2d145998b0113fe363c5b3436b86d62ba424f479d85c220dc17184c1089e1e7224fce4925823e4a0e0c1c1093d18f6a338bbb06fe2e6a2d8c63d0b620e341bf8ba2811b0e34046467f93ee280c1c189f88c7b19fc5a244a1a5e6285431e449f893e3edc2508fd48c7b0dd41b9863d2759212e2fa884a93d706ac2894401883a1064200847693cf2c0c23b454f8a9e351a177c2ef060e2776a0e8f6493972d5452c8389166d26de6b583091d05265e26a8995a08a04424b3ce332825))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15441b543db82b607440ed8a790a490dae0af83a70262094a12fc02f0b1a08cc2f585c50b823774027825f04cb4c4c8f392c684bf00bc2c682330bd6003c02783f10b8a08fc049897f1eaa478c6ee858d04e210440418a2c847f488414b8b0702b61af2119c00f005e1634111c5e3176505ae0b58e0283633c047448f070c363b7a0b5cf3f1e7212a479b40a7826a222a044c6ab0925020e0078ddd2492180c2304063a59615bc967402f817e00bc47c8ddd00c6174c209816b01060df414a829101124ebc1cc800308261174478833f04d60d3c15b82e3014e127426b85370a3604f483f8df5033e27dc2e190fd12624a7c43d413d86d625644a5904d0446453c88a867d1715029e24b84b3033e36a46d683db130a165447e8552811311740018ddd0ba609ac1a8834f17fe0adc8ef8557036241146d2813d06f5020e017800311f2018c01788f1082608cc0b5800f00e20cfc135808301120d3c651823f275e377424985d323be029c82282e505c613545fa82df23ce125c4c28577052635547358b1d1bea3332053d3af08ba04441bb849712fe135c23b851b13ee029c43487b301623fcc4c7423f856e0aec14981e0846700bc001816b005e23e4031826b010602241a8834f082611744788233052e208c23b42339bba174c119904505c60a042ab4233822208cc4bf810b047d08ce8de8867090610020b5c02f11e2018c20988f9001e000c1a88ddd069e154412f829107ca11dc0ed80470106328c13582b7052a0df40a1845d00e2174c19f922123be08cc2fb815b1b4a039c22d88eb0426492421884d902d615dc4a4895104ca4b04693887b1bdd25461b589591296088c8a781910e761e948f48baa929325fc28e85c30b2e1344327862f1dc638449488ee08bef11746fe43e58bee0e9c0988a8484bf23e46ee802f00060d3c2a88351010609ac478800f00c60f944a48297056e289c0f280c51b4a04240ad81c104bd252601788f1001e011c001808311f2018c13583511bba0d3c2a883e51946104c14991df06ee029c23b43e591e2174c58381630bee127409891df06ee029c24183e491db36ac4bf445981ce1162446cdb506163e5a2a9c4bb0972344c6be8d6f007a016c2a94823801e10bc95c8a608aaf13545fa8dfc8a3b3c6c9608e2284bf261412f823e87cb10041f28a2a8a1f2ba42a1933316950ece1d982e0836706cc28c4063817e018a24fc0891b4a0e76141839c80c700bc4788062846712740b1922d14022e7465181c10266143a031c02f00060d3c1a8826b111a23e42e9833f00c6127c119849d09aa4114411819f1b561f8c9bf8460846708cc8228bf5130a26ac6f8449fa37a0adc15d828108c20a4414981e109062582031c8f91bba124c8ef9221005e000c044834f04d622342a8806312a2127c24e800301120d3c1a8826b00e20cfc411851d15664b046f789491c4514760a1894b13020dac4ac817111da088c0c8873b0f4a20548f484f3130e4dfc690846102be155c0a3851c893f33b4690849e80c700bc001808906a209ac007806302c648b45008b9d19462e7c24f850f0382208c4c28ab313562242287d38b03ca143a4a8c00f160e03143c349498b2e29fa498cf1b1c2e16646ca491f9b960bd47b0442f801e4ae421748f9805e23c4007817291e3022c00148d184d6000a446c40f005d154e15285448a7f14fc5d642659aaa154455941b7836e099224dc4cf0aa6126a43dd2c107d24c7c70c484ba0f2337a411ce2f12fe3f823c3c1d9123d13964a4897d12f225ac4ad89771c6e052c27286ed0722473a371d2850dc5154ea0d84d6814f46f414b88230aa6029a2adcf051e7e0c1c70e45538ab64a1224bcb4b12fe434a053c0a708b500be01784970aa60a540fa80e301be0f1447884188aa7154c6f3802f0aa6125c1d0839f072a2252235ca3b156a2ae42358aaa873b0e7415a47158566320224bc02f0fca125c20e46fb932226645a9438794b60e1a372c34b17c5125e24b834d005d170e5948dee892f154c23b85c31bba00bc20c83ff23be1bfc1e682030dca0ddc2a89045092e135456c46e5805e1bfc8fd866588ba225231eca991aad18de79c8d5101f233f22e1c02f055217a42f186fb1315154e1a8802e893f41b415d440196922d4c4c8896f167d06ee0dd927913de258a1b5c9f513790bbe1628ba684bf18f45a5423f9dfe3c3c25c85c2834b3c5c78f84a91e31060601b8041197d00be20081a5005e08fc14882930302097c225849d05de106485483530626042c38a41a5805e0604177825f08060a041488293023a08fc225845d0349097e1b582ef005e0a4c0c0811d08ba4ddc148823f067e1064854817304be11a428d83530626223438a8adf209a13d44ef436b805e0a040c08a7b052210042a1836a88974ddc563937485df22dc0c0802f0526047423985db08023774225849d04e24e0c9bb829114f60a0412b825509064c9420c91df0cca34b48998787093e110498282ef16f22f0c5ca444b880200bc1498181023a4e0c148847304e2106486c82f121ae34b453d82810f0e0dae0b184830ac20daa213c23f04b20acc3414401880600ba0c0c1810dba1b4c36d86e5089610749be818183021072178c2f104e106060c084270aa600bc1488969093a170c200888c8aa7060420c8df908ed109e49884190302) (ReplayFast.packedGroup 6 0x12cc00c44a996c613cc5b4436b8aa600bc3394161a4f20582131c887074d08ce66a8d0505ee33ba108c8911e29081e407857f0ca101de03b8672812714b44de40778aa608cc03b839f003101de2a98233040e01dc2a985570b1a08cc00182950ba6003c2f585c1012616cc315804f2606224c238836b09c9024e2ab858d0aa617ac2498ddd0466000c0078019072a0d3437f813d0126098c2548e6709fe067a03bc553046601dc103c3a1003101de2ab840b0aa6163400185d3001e51642e080770b6618ac027930308da224c00c834d012611c4132875f09ca0b0c54e40778aa6155c205823328b217042c68b090fea000c14a82910ba611dc1ed90f3041a081c10782111a5226fc2a08471003209941ca834d0dfe24a43af879d09ca0b0c03b4557805e154e00784b28a7b012c0b242df80460b7c1464533a32e0a5a287ca0f14460b144a944d9882209d2260c40f04e112b629989b8880f2cfc8268b5085f7056c17d436b8c6e101c1b544a59e8212b47a64233801e12cc0b9867323be02fc01780190b1a1fd41a888bf0dfe0f346ee849328d6081c11983db094912ce2f285e112bd12c65a88b4b0a522d52252c9291bce259a217caab15720e0c5564249849215fc93d40798e36002c03c4423a4b610ba0ebc42303ad06ee33481ba892f032c2e642418482227a22bc00f08ea24ba06cc5f301b10c6e1c8831a87a70f4c3a744318d1e33da210c5ef0be2207a20bc4170b4e09c20f8cca303e1104e0ae815b0059101e07f80fd1975100625c8760876b26844d3433d892e3a52179c2f31c210cee302900485f7488435e42e596aa2cfc1c18b3684670b9416f82e283df2d4c4c882c5167d07ae26082e083af4fe45f341bb880a139a0dbc33b1cf212946b741b39b7a12f47d3413d85c60ed419685be82030c2c6654077996612cc6d68cc31b521db402b8bf9004a03e403b878081d326f45d882c517d1020e20682f0803300bc08081b3052208cc0f787f5052a020c209813d0032366c69a8e1d01d23ce40df8e59096241bc1cc8a58803300bc0d98291046604040f78083027a16346ee849316121fd414a800f0ba600641f784d3036e0e648378dab12fe1204627900504ae27a20dbc47906fa003c19f83a70d8606ec627900514f221c410686908033377424987f50b1a0fc400a81b707322cf4173801911d906de1d3850f0d86108424c81b681071fd42c684610106115c20682f11bcd04f60178233092604040d9829103de1fd409e8ebf1b363cfc7968e1d10a2381c15184310652497c458841a827b146c1198ddd005e1634584810103660df414881ef0fea174c19f82fb07de131c01383990a6e075c09e8c4f200a4c940f54027804e0e9a17dc58d0bd617046ee8b090fea0df42e990c70a8614f400a839925aa0b9c8538dab26fe10020f7c7f50b1a104423b840b1612124c879922108b60834103820f0a4a24620d9c02f0b1a13642f585c50b822c243fa81b30202003c14b9197009a134c0f7833d0aa61664822888320de04fc3cf91c1080e0bea2a9c4d90202155c4bf834f13290cf69a6900511a6033a0f7c04d07b60cf4106820703de4ae226cc1b304471bdc8ef86b6836700bc2c682330bd617142e08ddd09261fd42a98223020213648cb804d098e06cc8f3859905c64c941a784a88b3304447178e068aa700bc2c682330bd617142e08ddd09261fd40808297232e013426381b323ce07542a98557805e16342f585c51bba040400789690902024c45c8c4e8aa70d3c171811112fe31bc44b8a788367003c92d81b30a8114461a7827105664faa111c02f0a361634208851104461fd458485eb092617042e284d9009a4884205845d067e11dc1ed833d087a43cc106820705be1f0c29285b110d21772111c58d001e088a288c02f0822003c26c8293017e48840b987f5092611dc1ed90f3041a081c292896889b300bc007858d02e6377c2f540e99c3a3cfc26c85a2812717ac2498ddd012603a400c44ff998636b44958daa89b3371c79c40c7818e4fbc4a144b19b363ce47968d351cb213fc79b44aba6564c3a254cde708610bee17d802c892f35c41858dee8863366c79f8e1d1e763a341858598813b3cc47488ec1013a3c9a209c413007200fc68f44139aca00ec68841b7836e3f2c2588dda86d7338c07d8d368557102c8e041b79bc23f342558fd082d70b1453a4101805e0dac0b581b706a6198c8db87f5017e000c0ad84cb009e16342f584930b8a29e44b481011bce0aac19ec00f0816298423b4101820242a462a88b2836f05ac001802f06d6132c0279303001e488c8ef81730fea14441a9815f262608c4331812f067a013c0af813126261fd42c685eb09262c1c08085c5054e22ec0db426584ca3d221b5d30b005d0aae79d8ce11e7e3a3470e85970b124a0212fc2570e2908fe12b8c8082d708fc148825f005e0aac027858d07e24c0c00782230bd6124c6ee836b04e210442068d0902d50f9617b8eea84cb338c710876d1e4908fe017858d046617ac2e285c11bba013c132802f009e16341f882330bd6171411f825f05564c0c1f28411081a05ae041816a87cb00bc2c682330bd6171402783f1047e09c21edc40b1165097e12f8291005e0aac027858d07e2003c11185eb092637741b5809304e2103423687e286d709ac910834f07b6)) (q (ReplayFast.packedGroup 6 0x4c008829b114e0b542b68661103d13a6023804f0831129e027887a88df2c8c590845f1631101e264922c84ff16ec13f43979a1e2b3a1b8ca3922ad0cc6198857317590cc61148bb685ab17241458e0c85670d141a38b3084a31674128429391e24472148c39707b9096e01a926681df0be416a405d80ba03ba044c08919c908e643a88e683eb17340f5d42f1e3902de8de8607066102260c68d9e8107022408e80b7011211d4149802f083602fc88080828113014c05b8089055207d423a802f018e0a5c2e281eb0bd507d60868115128a073c38e882b04e1022602980b70112078c4a240b7847204740658239083a08e408e823900a6058c26691df0d6616cc027815f026214542388d21262647e40fa8377090610042a780b683eb0a3c0fa4253a3be1aca11cc25301964ddc029822b27fa4e0c11c8a7b069e1d8445b425380a625141508053128a18ac8fc8473017e094c20c8d2d236e0e9c89382f084a7058c8ef847306fa4e0c9bb931b08ba0cfc2d9804f099a102ca5c9313086a1acc0fa83a708e20a04132847510a108e63ba940701ba104a0d9c21b042e27e2036ccfd1cda3aac31b405380a60474065806c82832234720406d80da09c411e814123be1bdc47a87210d690506147827100a60d3c05f9101036501b60298239028209c4029825304e2050402989d5017e21c409094b90652093403682cb01620cfc23a825b224e440437484830526100405b88850c720efc26987a50f42146c3c58793110e07341908a68816f11d405b425b84e211d4070825904b60a640178ddd10f1096e138825706521444140883680db0504029827100da0e9c05f912704a722b420d406d865208bc82f806c8367497c20d414184a6014c04280c304e2464409091f90222477c35e8377090606cc20e8543098e050420d41b38366129a129c05323220a3c02981f50473417c372841a83eb2a141d3414182821d3a0b9c6db1a51031e2c6802e80a705cc0298475005e031c0f5c5e30b1a22f2063c27108ea00bc22e833f28b237742e28297021a045406580c723ea04447aa8483080d05ce029829501130a441389377270607241a7823d08ea00bc2c68291052a022400e80df0eea07d40b985eb1bba0e9c965825281134fac13485a50111072605f9100818f0ca409d406d878a031a029d1f900a6096c08a810d04e20cfc06580c901860d3c0e4806d0b4e1d3c09c8b9f0dad072614c8271039211748ef86b50222042c20341c986e207ac13d887510c9014e239825b022a0434138823d0192030c029806d0b4e10243a78c2d027252e2029c25b051e030c065847306fa045408680b104e208f422e833f08ea03c420c834f017e44040e483a705660d5423784d310e204e44b28c5d20d211c402982650472197c38a86130c4108e66d6861b047111be06583a701920fc42b285690f764eb410584e90a09072605f910123be27541be847507361bdc8db90c1251a22ac4a186610a3600740c986b709de18e4a0b904d0f521d140e48a51033e297a159c0cb074e0a3c2a08263036a45f44a0425b85420acc138829b08de0da41d3825b264a1bdc288863a85670acc2378683067e13c41be819f08ba477c2a9851b0d661af2341c29b04e20a1414083a722b2109a278c29b26ee09c411e833f05e20df465984f10831197e5a3904d16cd13c622e847501e211cc1f685db0daa13c48db84078d7a101a278c65f08624c1459f904d27e90ace237829b05661a0c14083a706fa4e0c19f840b1116067c22e91df137e13c4359488b99664e0c19f888a89e3146c278488b88ba03c48ef89bf0d66146c36a84f189de41342788b588dab330c6d68da90daa4eac4b6818d1ad91a0e1789383137e1412237d37704564dac53d80dd08de15b429242b38b1e0a6c138823d069e239412c828505020acc34183a6910f11d451b89d722c2282a442c4752729220e06f80e314fa533231ec4d7119230b431e487b88ea00ba1c3c3871395219e73a92de90a314fc8268bf084a30a9402d8250904716042bc8f50903f11cc9e347c3a70216ba3d9d0fd167d11be24b911a880311bc882411f8802047a3ced13b0cd610223b0d49f12aa09c23afc6890d690f561ea8f791d0a0bd46f6474f847a01b401646218c42160473d903d1a011c566818e7d1f8a510c7ec46d59b5a330c6d4861b21490dc61b881ea8d7b2d544898b508d6f4f7c13146ab805e0a6a348d4bf0d691a0634091dc8cd321a459f4637a03e18dc2c28fdc8c6f162480f46238c363a042c08e828c43341473f94231fb9186e2bf857b0af23a12302c60519a508e611c861a8c0b33ac17b8cf8847308cc3028595275638d47048e7f0472399230dce7b1fb60bdc7b946059ece397c17b8fc68c070ec49bb9043129d17de1b492b31a49178662e93828bbb0a3c9c144a79f4e39246de89c31eb9046662e8118843f23dc253821f1359173678e91551c49170e1b483a685130a2414c45bf80ee18922d1c0770541166658382a08aaf078c5834553833e101a289c0770c4513fe31086d4894f23dc2538a12838348b40e044e5804612245de427ba38209ea26ccb5713f912ce12a91bc820333040808ce8894f089c48143b38766221221ac4350a250dae25f84a71e8d05860b0927480ef19cc03b835106d602ec00c436b86d601dc00784d906a2) (ReplayFast.packedGroup 6 0x142a372c5f5055d1b866cb876d198110e621c84c707e2004c00a8e6e82af04cc027816480f300fc971815700f21d6a36bc9011fc513962c292288807128ca1342458eb2209c185824487c313340b143cda4420f3211cc6e104710ece00a84e4872f1b741d9433b869e000a133c3e1072d031e2f280c684c311d4201423d84ce15bc11e856506760982292c52504e91b56232873889ff1b9413a442780961e1a1dbc3b7084d0bc6178827483e30aa40f8413d8ae204f2172c4ff05c91b464d193428d5f0d3c16446ad88ea0a842018296834f069c9bb4667809e132c87445c581060d4a201c5c5080617ac06386728c07180c56a8ab90716292a31bc0c70bd517a633985e380ee4cc447885e90bc622f435784f08b7f4c6c120449984420e2c87c85ca8487184450b422384461bcc3778be884472ebc3758bb080a737ac0298dcf264635ba09cd2510a1215c40548499268e04e2103cffb0485014e6f58053199235bc2bf840d082223c46ea8de100ee37b402e8dd9040e36342dd9144840f16542ed8da3087a4a9c96e80f990521c14804405d8c224afc96940539b4637ac07c8d1300a637b43098d6f24061d54383855880a701c41038c370b1a199c3688dd50816378402e8db300ee088c02985eb012235bc85486ac81f337ac2df8ded01f202c431b840b1baa1b469d58d6e8c6f01c431b45bf951e375430980f9016201c4103840b023a26ea103cd6f283a373c47f82071992182c6f586250ca2102c6ea420788ea1b446ea85bf040d1b4623a80772985081e6b78dcf1bd6182c02182068d6315fc30887ed177d1ab66be86ad0d621adc2058dce8d6f00d440787550e0e165c84e46b18eda3752356c0351bc235f42cb82c71b450bae17580048d0b03ec80f467f905e19fa124c597049101a6910925b00ca01a446446838d3a36ba2d2c6010b4909be126826e8cef15b42b2807708ea17aa336c22510b5194e3d98b508c7f06a431f837284470a541114631810609d2111c2230b5b1ab42d685e90d620aa42f186768c434cc435684f08b5b1ab4478933109e1162e01d8bfc8a8b25ac55a8ab721422a521d9c6d1065a0eca1fcd18510b90916316932881fb290c07e8a6d06fe296207ec38107162cda02ec18f00f5001e91b9310800b38ec0038e9d01fa3dc47bb8597000a33cc01a8544800b00143038f78800b38ec2c5803b1a8200fc6d880431eca0004122800f000e3a747bb85970afe03f47b88c6b0c2216b441487051ff20014151840d1ed64c3c1fc8f6d087a02943ee805d10e6076448d458b800e3a747bb85971c7603f42a28f70848b23c412245459dde0b1e95a92a6848b03c40038e9d1eee165c71d857f19e600d402a87c281fb3bbc71d80fd1ef21614122875310524b0c7b2840b0c623dda122c2451eda0b1c07e8f79000e3a748078ff925623dac9298ec9107e3dda163ce3b01fa3de42c282c71a824ea43ad87570e4a20e42a28f6d111e22222a2ce3b01fa3de40038e9d058e35049d487530e0a0a9476492530bb619b47b542c7800e3a741528ec9048a3db414780ac848b03f47bc8f770c26001c74e85971c7616141228f6524f638ec90194b0848b161432992c281fb38ec0038e9d048a3d947bb80fd0b2e4b0c3aa87070ea63fe42c5930d26d24c62122c0071d3a38ec2088f7719e6102c2bf8597006a01547b593190a8a0b0c32840fd8c0e33ca003ceef1eee001c30980fc800f001c07ecf790cce0b1a003c2c701e238ec7778f770afe18843418f6b0ca233cc3428f7101fa4b749548d41007e001c4198db11eda1d7446887dd048a078c17446858c4238ec7bb86831ed61944a5846838c420b1c777840b1ee203fc2068cf28c43277471d42c79c76277471d8eef1eee0b1c679920327561d547b5870708163dc430b8558858f0b1c1358672858f1a0c7778f77058e33cc47884110c4225ea163ce3b1dde3ddc90193ab0eae3dac3be840b21523dc41518617058d1a0e23a868319e616fe20885be8d0711d471d8f7727563dac20585be8ccf03c403b46518afe1944901465f8afe19449d1463b8afe015c12d4637823a01da318c613254a3daa310c6171ee1186e28492de8c0f23c403b45aba7522efc3aa855d0b55180e3018391071e2ab2301ca3b071a28fa2e8c9ff155d172652e88810ccd169e20c84470839169634285d0892353246d2444b874a0aa42f485e30bce07840178e2885fb0aa422541e1874a167403b80cb03c24c0c17e846908224dda0f0c59d00ee032c1d281e10922298ca03459d874a1a4210fc8f1280d04160828237043d0ed61da8bac8ae718c44bf455386fe471a0a0ca150281144e02a825a894b2e9c5c9837f16950daea2683e8834b06941b584a48a2300ec92a93628387490c8bb81c289e348840418aea8117022c04144a7a08a482440b444188ea144a1e2c39922350ec688f8003023901b616a87e5000601b49c18bb9026a52e472d406d8fca000c1e28adf094e0b5411783b108ea03c40f1903902c618a4014813101c2038c0868d21069a253c14a8c3f0c124cc440d844120ae01b2253c2d5045e0ec43f2938b03ce000c2668629094e043420e44a785aa1f940f3815f27163484001811d0c5613341e2881b103d0f360f28944823723c408d42d5845e1bfc1e6804723f2012c1a68603094e0ec408e9043009e))) (q (q (ReplayFast.packedGroup 6 0x86c1a094170f4a1e843c5879306c20d9413b86c726f2093419140f3a4420b341898385033214fc06d833f01e6283c10d83e10bfa288c28794170b8a1e84468879328564de21f0d2210a7e036c37c850f0b8a2344a5d40f3867e0b341898385033214fc0a5817117820f842f480db1536085c19f85a50bc603cc3628c3518660efc3098bae8bc7269ca0b89ba8b4b488447885c487c3058c98d86f701b6369c2f194bf12161acca5a83e10b4a163c5d946158bc61a42305c38503320d5429f83a7176217ec5be8341059a28940a5817103f22f048e193d9044611d463280f3137917ee10185e7869e19ca29fc20309db0d4433942b581c2369c15a44e785664aea10fc0db01c2087a24ac0770531122e5b782c516f511ee13b8dc521e61a2c5d2446f89e634845ee416b951205ac4b1445780ee0a721cec02307390bbe1778bd687bf0e2c1bf8a890e9a2e5a177c2ef136508fe11f8cec874714b432a42199a5e2eb2101c203043202fc571800301b60384a038a4115be14b423a8ae10dd6440489282771586249c30a877e8433036c571821912e2036c24a8ae1275e45445208ac3155e25d456f431b81b6086603b8a9a840702fc37c80bf01b6080c24a83a3122e0e849e188bf067e25c44f08a4115862b7c557893f157a151c595420381b6440413b800301c21bdc48b9331280e271c07e820315c227845208ac30de6085c0cc83bf0f421e4c1b383610cf21e7c55e82cd155d080e9988ac882a71bdc27840db81b6054c10185e707421ddc35a420384322b8c10c815301b60f7c34a847500ee080a10cc1530c16115c06d83511979054e06d8153063626ec570846f17d21bec5f28219275e2a2210cc2190a5a47d41e48351144608141ca814b172e4f344d482cb17f62dea237c31b15c22a9c06d431b81b60c6c54e846f154e2c92237c31b02a6260c54e80db0df611bc9d78a4e88df11bc5868395079111be4ba8b208637054c06d82c30636258c237837d072a0e844d286fb137a1bac0cc867d137208743a0852d0c2a1aa40a5895288df054c16189710792036a18dd3af01b5054e06d91f908de054c06d8003063629041cf82fc88df036c23789e1266211ec5718adf0a5a1f943138395157a26a4561447b955e11be8fc80da82a7054c06d91f917da290218dc0cb1481054e06d831b0fca06e406d839502a647e456c415381b608bc8fa8e010c4e0cfc2458aae829b06e40a68a1b02a627ea0a6c14b029a2d2a18dd33101b50b0620c84ed09ce131c26586d082c31d1c5d540db888211bc06d82c1144605845ee84f30a7d058618d81610ca2107e37b808a8637058423780db0582288c5a9834717d247a43d287a90e7620643a287d7083e2f74330853f08f62a242968f5706364154471447b82c21944065822b11e24dec08e9383179e11745c084ec883f036c23782c1146a14fa06dca0f0a7e036c0d3c4f5174d036e33b8ba527f62ebc29f86f102c211bc32880db083e1bdc5f8808ba4421984045867081b711bc33b8ba501b64fec5d7853f0de2058419885f50ca223c40658a0f121e501c9c180df01ba104c0d3851b26960fcc27985fa883f2ec45078b3f14ea042c697814b0e8221fc23d835f170a107c5d581930d2644cc5f846778a7e0584478847308360ffc5f84665802a0b6419c45fb937e2ea2237cb0f077211040b089f115fa11bc1a385fa88df23c44f8845d08de04841ec8a768bf727c459083b90ca217ec27a8b1a8ca324e48d645fba4422bf41dc844102c223c42fd8b250ce61abc2e245fb96420e348268a770a3e14b43308b1f149e03d410794068b071894230455d897212ec02942df84b224520fccdbf03f2160c6dd41f99aba0b7c662920305be07e46e08cc51aba18443aa87072556157450b45d18d6245ac9d4458383f237042c182df198a35742fd8db5081619446db42df8bf636d420882de8b07184c6c942df8bf636d42068dbb03f237046db92ad03f237043088d5d0b0a20b441c82df204e360a16fc8290e0a16546ae81f91b82364c163805d05be40222bac5830ed21e021fcd00f1ff220fa16fc43d0bb636e2146c2a90aea0a3434682de83f3181c33281f91b7633146df83f900ed07e6332845d00ee07e42c682a908ea098429988f10b5a131c08e91910cee492428c80cb0a8107e61548dbd0ba219942c6807708ea23c48c8811d03f2465c2f486770fea10c423845d18ba219966da85fba83a35722e8c0771b7e104466283f9881636dc07893ab1ab90de6501838f13990ad61409005056a095c36d898918d20de21b9c28106e608341fc45b5a9922c5c150448f88e2042c7ce427b9e76165479142378586035c11b420395c6290423a862508ba17443328203072a16d43d488191eae2b7a101c62508ba1ddc23a8971153a035c52082190dde123c8b98adf0bda17ec4f082030dda14b456b84f306ee4d2c56d83f304f51bbe312845d08ea25c454e8ac90dde44bc05882a08ccb199431245b5959216d48ab4079861601e2094c62d02521ba626d92710e69069e06581a7128d18f607384548a13015428482148b4f169c2ed4509a03221ba0aad36d02a903be34f80ee86af1a745f440ef86ae03ba1c9c44108ed02a60ef80a50a12494409c80a90ae218f2077c39301dd16e60c68cdc80bb15e402e43d38b720f4a285c6f10332) (ReplayFast.packedGroup 6 0x12d42cd431b85c249dc171430fa5160a6a177c02f05410b7e7f2841885730ad456c42b791e2020a15ac8f104250ace0a68a80824f0bd4093429785ea001212ccdad19861db46d44139a44204e212ad2210b8902a691080a8843f48844804217a4424eda087d221021d084e9108630815748840554083a442020a05bd221016d080e910842683df488429241e1a4422002040d2210101073691082b8839348844a041b3a44221d2033d22100cd06b6910883c834f48843e941a3a4421dd20c9d2210ee105de910872a82d748843944131a44218a2070d2210e39036e9108212812303d4242944e81170c04029407fa4421b5a00cc08b00fe14fc10180db02d619cc00c89a701c2137ca034019811614fc3398b3f0bf62dbc06d807f003203945c282cd02620b9454d8baf141e0cfc0b58bb101224fb41908ba9049a46f415d82b7174a083c13b93bf0f321f5c97583f3137d0246045853f167e17ec5b780db00fe00640728b85059a04c45d8867d05ca2a6c5d782a30f1a1e243eb8795180211ec1b140198a7e19cc09880db11fe18dc048801882d714fc04581311762036c03f86db27762e1433e85fd0ce60cfc11186d30bda17ec5b78b3f0f1e51ac5d441318a7e036c101915d011601fc5d686730f06078401783a528ba069c28740fd8026008c11f40f380260e72074c57f132503961cc80c985020a62045c07f0406036c3c180c90ce60cfc045807f0a7e036c28781ef044247a4074874d01ca0dfc1ef82c513490396a0b87ad17c90326339833f0116080c29f80db08ea45740c982e50f5a0324110885b17cd03264a9866d1449022e06d808b018601fc29f820301b61e0c287408b81161e943c2807f0406036c06480e501e61e0c29f82ef03de0e340a7864b01fa0c3a079c0c301b50396220807f0406036c3c180e517ca0b144dc40e58f4a1e2c04580db040601fc3c1853f03de03f4190824d01ca03ca07ec07f01b60b2c166825507320dca079c2710405039606d820300fe19cc3c1826b09e6127c690846f058a26d2064c08b019201fc29f820301b611043c180e881931e843c9807f0a7e036c1d2874d08961bdc29c945d01922e545a8855317bd032606484f517a503263d0879309ea12945c991c71695022e2fd853f01b6022c4cf848b018723fc54d408b843e01fe29f80f300fe17ec5338b6f16fa030c9d387a10f26022a061c5fb018614fc273408b80fe17ec072820301b61e9439d80c916da449c36e86d3011601fc2fd8b310a7e2dbc53380c301ca47ac07e85ca819303cc03f85fb16fa039453380db229a09dc0e440c380fe17ec502407f81ca11d429f80f30446080c06d807f13a6283c4fd834127b20c8c3d28a090f160a0489393790da609340bb808b143901fe29f80c314ea085c07981710626039410180db09ce2cfc0a580c9224e01fc36e86d30f1a1cf40c880fd80e248842f140c9967e2ec453a8b85043226a2061d22102e20c4c07e80e508ea14fc079822301b6080c1108345077e1e943d0873b0f161e4c03f80c304ee05ac06485cb00e2171433940c9966e45345aa40c381b6080c072834508ea14fc0798223044203f41df87a50f1601fc06183a7052d030e1a280e508ea14fc0798223044203f41df87a50f16036c9bc820304ae01fc6d380c90186317409880db21e64404300905101620d1423a822304420efc3d2878b26f209340bb86db01c2369c0b583a7034604545c794cf091e11c40e68e5683474884314821303f230b40a58b4c82630d1407284750a7e03cc111822101fa0efc3d2878b01b64de41268177040601fc09883a703f205ac0a58ab1029901fe6d38281224e4de436d824d04ae0c84165837b00fe06b462e937681fb039429f820301b60df415a80fc81e70d84189853f01b6080c072861501fa1a5423a816b01e62d4c4fd8b3f03661bcc15983bf0f4a1e2c0d1824d02ee107c5a641a38a7e2cfc18989fb056606cc23a8b530de60efc3d0879301b6080c30a8b3726f252ec13b82610da61b6c0d18b4f0d66242c28d814d0e1505ae18980fd08ea036c4e98a8914ea29b452c8221056605c4a0b82cd0f4a1e843c5879306420c9412686c7291e4de2072c53f063605ac0f791df01c9095630589a48327488454d85e51b4e0f5c2fe86fd0dce0a0448a825920f5039691080db1b4e03942fe86fd07ae1b9a072c0f307221a5429f86730a1e00640a580e5074e16640fc40e5817e14fc339801901b60a041019125056e083410780e504aa0dec822829b225a4ae406792cb072e013427582d30a0903ce91080f30a7e080c06d8da706ca0c9c0858b990502064c07485fd0dfa2a6c1eb907b0dce179416f419381b60a0429f8bb10682086c23a912726f22fa41118a250db60934a0b814b02e21e9439d878b0b960c8403882cb06f6064c9bb80b114e10c9e2fd853f0406036c37b915d07c20c9c30ac39b05690c9e91080db01c203f45c28b971412086c1a0941702e21e9439d878b0b960c9c03885e38b8a19c21f0c0db22ba14fc33983e10bc62e14305c2c5172d178e1cd868900321ad21f0c673134a0e6c30a43658bf614fc10180db16da2df41cd915d056a122c4cf40f38c1603cc1b0c5fb140a17ec29f80db04064574245899f16f213cc20f8b76864711d419140f381e619ca191c2cd070a066406d8a0f1446)) (q (ReplayFast.packedGroup 6 0x521c1d8800d0822302a035c03707620034619840b191e01ac2088c1280d7152c2a3818d29260d8201bc00d0762104401b8327290e01a623c84a307bd00de1d8800d082201a4382840b006e1fac6094037801a0ec4034870500d6132c02683f10ad242ac155840b06ca0c9c1b08c91191e04d42a5854707ea30ec01b875b0ff613dc25a9429191901ae1d8800d0822152c6078ca72466102c6454069801a0ec4208875300d2303c6539203188101a6414875307620034208804d06ca0c9c265813507e2102c2bb856921560aac034806b006e32bc9668c9080d70ec4006804d09960fc42bb840b188a4b3461d40699826302c60b84b52852304201bd083264e31cc2a8927f18c90036193800d006e31642378037819a01a4006832701de00dc054810902260564035813f06ca0c9c2a48547171206e40f18c750d420c1c298837321bd056600680ef019a00dc05480690212044c1b28327195a07ec64b8b8903c62954638413f864e161c1f487b510121ebc80b83650a92151c035852f19361a842168c75051e3142084c00d01de033401b8327073a0422089c365064e310c0358c4682130d941938c3100d630d2077c069001a00f41b283270a92151c60d8c8518fe1a7462f8c7901de1d4c402853103722e241f08c2681df00f460d832706ca32140068c7f18be31e434e80690a92151c084853103722e240774109864e0d94642800d18fe317c63c803d18360334034880d0eba03bc5c481e302b103be193870507620d94642800d18fe317c63c80cd0a9a151c1b08c77088e135c5f540cd80d2003c006803d06ca0c9c2a4854701de306c6428c7f18121a740898c5f18f2108c0dc80cd0a62309c406875d07c103362a485470372073c0ec853102d6201480b87e7019a11f40848c7c822703bc006813e81df0c9c25c811300d2003c0068365064e03bc6568c1103aa30c4621804303f6325c0528b8903c6073c0ec86bb18e205dc34f830702b62d720eac00d07620c9c020840f191a0dfc65540ef86ca0c9c0778c4700860dea077c3270b0e03ba089c3270b0e003401e83651846307c25f80ef99262024a50406980d2044c07783b0822700f44788c0280d301a41d8803d00e2044c60d8c27022a04340259407026105663f08c38827f3164193406b8b0e01aa089c327097200dc1bd832681df044c00c8c0681530c9c2c3803d06ca308c60f806b86d6324a034c143001a0ec42a6854707ce135c2398bea801b0ec419385490a96151c035821f00d202a461384bd001a044c604818d145228cc2428a2e801b087c61c800d00d60c9c10f80a9184e12f42a5854725c61d4c3ad90170ff6033458b84f91811033605280a307ad02a6034942900d501a6035821f00d2309c1e683b080d30c9c10f839118fa11f43f3884d0c5a01a49258c8280d3087c193830b1871003610f832706ca32142c0806b0a9207940f48c2718da12f434f8309001a31f4548893a801b087c193806b03d231b40f28c2706ca321418481b9097a003462680ef18ce033406280cb055207540ef83b1015204fc63c802d085a01a403387c9189631dc3de83f6801b0c2434f854d0a9230e401f90290e1a1d4c3ad875918fa405c39b88270c3605644368c79001a4b6a1f0d2e31871087e10f806b07620f341f080370082301210fc3b100d601141f581e5043e057a1f5c3eb064e12e41d8840f1852305c61943eb864e12e4020837a80d700f40358c1a873b13142a5854729324d920fdc4250f8e0faa035c03d18324d84193403d80d60c9c1b2874903f622bc3a8803d0c6612d4649880d1012202c3ae883b10a6211c435832311ae1d9c43b889a83f701ac19383650e9207ec46f84b9073a23720fdc03d0c6610e438087510a9a10a43e7875d0e4e00f4319803b25c649341fe81fa807b00f446f9337115e107c26681fb09ca1d4220fd337115e128c23e87ef0eba1d44971884703f64e2c46b403d807a321a1fec1b90ccd0fde2a6854b07f901ae1b2806b07ee109c64243e187c20c9a1fbc365081610446488caf182a1db4623406b864e15342a5854700d6102c208847b07be0fdc27b87f30fee1c1480b880707ea10a4649848a87ef15342a58c8f1826015c1fb87c50f821efc3ae88090f9610a4649841e87bf15342a5848f0f82137c1ef8c8e89bf152c2a383f509ee5244645448f8a96151c3fc447b894611ec6458c0f194e1db4620447b8a9a12d426f848f08f610a43e587f689bf15346058c1318220fd421c87bf2612303223dc4b5097a15342a585470062123c21485df0f921ef427d807307ee30a4027847a891f15342a5841f0ea61c14923848b991210e4646447b893a153421490170e3e4c54874441f883e32ac9018c42883f10e464c9203187901ae0358427190501ae193841f064e16040358c09081e31dc54983f480d70c9c0359203187101ae2a6854b0a8e1d4c3ad8705202e1fec1fa842918ee31e427b84bd094612d46138c7d18fe111ca4a806b292d11be25c8326884f0c9c20fc03d07c312e41bd43df87ee015c60943d7989a10b463c43b1803223821cec54b0a8e13dc97f8d2a86f7152c2a3837a872f0ec403b436580320d921c8c4a318f90d961b2807686ff4d4c81983f486f7526c9a943738eba20321b2c8e10a9a151c2398bcc86c315342a59246864f006463143238d3a) (ReplayFast.packedGroup 6 0x2d3a176cc9d06c100be0b1804f099e121c242801900960054220802f1cc62d3c06cc47110ad025e267848520fe0ec41be83a1073617a4837829b08762f2c5a78a1f17562f7c222801f00b22acc87f809708821e9c8fe885901b22f8215ecb51167e264459b86f5033228f2060c2bd01820bb471343b18d5a168a1b6c07708ea0d820f0c6ff117e217c3cf836d03c10e761f18dcd097a3ef21c8cd0f1a3600e46af437f829a07e21b5c1530ce50aee0cc91c4849301ac19e415782ae181c12488f10576000ca64830fa25a056c6d242bb8c0e0a82124c2490c0e055c24e88f10822189423081f9080239147d18f9f079e00fc1b5855f245509260ab8411081a3a6c303824911e216d44698537061e02fc96f845284f748d464a848908b109260ab83ed081a104447880490552132c124827b01ce11646fb85ff02be4d1496f905308ad09ee1548049082210340ab83ed099609248f288f102b604cc95c8bd508ad0926229863d0266190a122c0191e15084600c803a83f716142d541578ce62344208840d11e2012486384010c4a000c1a8815729ae11b431c415783f218942008157017e15cc15d820f137e18e20abc1f90b9238547858e89007e0922068c5bb04a100ee79f80d10ce6000c01d8d9b1c3a0c2c2c484bd069e4b8c3ac8245104e3cdc91294c081a3338401d8d9b1c3a3cec03cc18d097a01e201dc21101a24c0c79c85d306fe387479d857f18b63cfc01d919709963cdc0fd862d02ae514c3278ce1081a09ea0abc03b02ae3b9c09990390ab500ee10880d11e7e4c0c79c85d306fe387479d857f18b607ec70e8d350076203c79d41fb8eb21d544138707200e15642d7869b0d2e07ea0abc21106fe387479d8f3f0afe0bdc1c840d184220dfc70e8f3b0afe3cfc0ab8ee701a20e469128855109e1d743839453259a33842068f2282af3cec79f8f3d04220dfc70e857f02ae132c2668f371e7218b4326884f0e0e4b347918391081a33821c8cf3b1e7e0dfc79e821102ae133479c84cb1e6e18b432688550eba480c70e415782ae0846108837fa97a3cfc25a84a31e723cdc21c8f2d1c3a3cec2bf94290cce34d40dc851083f716442c981fa86eb1274a25908f03490d860438396865f3174a0a430183a2076c06d42fd941e288c4a9918d1431060602181808083010401f8cd085d72abc4f08ac315c626a455e42dd8dee242a12cc0191e75095600c88c284670ca443e4183834e2c540c1413d97d211945f340c7860a0c1c02940c186020baa043c67300ee17a447882e708ba031c01786372492102c2e080c117da1f948fc86ff072a0e7409e851700da2abc043847104b243ac11940c180ee17a40638b0906c218dc2e0802f0816492419f856b11e20b9c22e808301820df414a839d2706145c4df825508e2068c9b5894701ba104c985425588ce0992060c02f00ee23c42f480c7161218dc2e0808306c2102c924833f092615ac13082e708ba09540608329065e0dd400883f105ba0bf431581110d790bf606582fc85bb2ed42a785b105ba19a2060c07704c223c4a01853301820fbc47d84710c062ed20bcc1790bc10b9e339837f00ee23c4063802f26060e442d684c70a8215ac24992491952146428694cf073a1f94173439d852a4dda173c0831bba11742e9848305ce044423543918c42150a1bfc67300ee117447880cb067e020c5f686ad11e229ec28d837d287e50948268ac886f711fc27b4373809a033c03b94c8837f479437141558e4a1cdc0df815486d715fc98b4365871e360217cc5410eee34a2079c0f30fb50bce2de8250856b00646c842438b7a090a105ca93127903fe07f871883e30c1c17941bb8c5e0be49ff40c1845645e415480c103e605740f841919ff6107420d83ed16c903d652082b5150e274c2798a830cc213d45408673067e064454488b50032258c2328a4106a229d407a91b710d206ec28d83ed09ad06ee28d8471012212140dd868e83231bf454389d309e651ac54140f58286006419f834f06a2299c53a89d302e2088441287a50e760644038820b010603d2105c9d30dee51ac54184f3150d03d64e9835114ea258c0b1931b02162a1c27991311506146c238866101ea12149e8820b08690d861309100867304cc97440798af601e219ac5950dd10cb601f830b25c645bc3ac855f104e492a046c4ef011a1362056c0ad08b5071600c81c4824f063409340ad815a0a6217fc035198d024e4b180931371022e17f808a864f0a044bf42f5865a0cd413642ab91e2107211ad41d1c49087e0338d2c84033bb471282f51b41003600690bc83f7003485c41d5801a47520bbc00d24310566006873e827f00341004139801a1c4a09ac00d0e95044e00686cc8213003441040d9908a354c50680d881df11742c140cd819a284470b40cd808600fc6ca40a984820ce203fc44b0b3901ae0cf8329060501a61a88274807b079403f40378afa0fa2006c00d007a00dc1d880690822300a034c03d006e00341d88c21064e0d94611858108163074966901306c100de00683b106ca0c9c2a6804d006e01ac24e841107e2102c2bb8cb12912529403484bd186a30bc6128c29027208d401a93b50b2a015c615864707a501ae006806b006e0ec460b80a9019a102c61440cd801a0ec4205832726e21ff43ae94a3182e30ea054c06b182e)))) (q (q (q (ReplayFast.packedGroup 6 0x1e843c987a90e5e034413b809d144a110451189531ca604140a881ff020627c205ec0e90882286407c8e5312a602745128a210a52286c21581ab0a36033c5078a230dd6006487f8a970f461e9c0a886c9108221144f886a50c32477c0a38515143a11e408d857b0032033c5078a2121fe1e843c987a50fe2110451185ef0be21b24365809d144a10ac068827703722284452934f13f6282432283670842158c0fe81a10e3e1ef427090090179046e0678a0f1442027451284411446006487f815113e21e843c98a970d92034413b86eb225607fc081c367269e282207cca21013a28942948a1b085606ac28d88a311e211cc0c840e9813a289406780d9141d0346220801901a251e407c844101a251e404e8a2501d2033c5078a21114600644789407041a037406f89fb071a43f428d8529128e104c50d40d181d20064068822b01c603dc239803a81ef117408d40d1813a28940678a0f01b211044a9809d144a288c0678a0f1442006487f815101a1034e895810303fe035406980f706ce480413e82cf233903a60678a0f0882288c04e8a250dd602c407480cb12a6394c0de81d1225e03420e8c0b101d2027451284411446032c0de895314421a8c85080d0837b254c0678a21013a28942208a230032286417e91870d462762074c0cf0662283c2208a23003206f450c94790be603a486141bd816228842208a2321e627c448380cb12a5033e0de822f03ae074407a8a21013a28944fd80cf0e820e5450441d79442110422e82930dbd07465f681bd837a28844a982270882394c04e8a25144622844529151072a27c40ba8f5723fe422407a8a1f0a360f2c14841bd941202745128a2113f611047298741029b4ebc07a40f988ee00ea04bc09701e903a604e8a2501b30e344fd40d1a1e627c202dc0f502c6016a067c3c913c1027604e8a09073602de2f48690813b01fc51080f5043a06642208a230de2006404e8a1b0a5617a4348837d13f60534396835f20c2117472994790f4623c407190ff2096283a04ec5e90d220b7450f809d0742283a04ec9fb06fa03d42208a230032441c3d08793013a471c502409d8cc646da04bc16306fd024e4998476810b088c1988019144628845128953141e27c41c681510781016e0a682b4805f00bc47f8086808b00640de81f301e900be2c68019007623fc01780770bd22c243fa83ad0c1100be47f858d003201dc042826111e20fc41cb91910bd2032c14a856b092617ac3fa80f522ce10c40eb8541070e3c22000c00111e2108a000c003000223c40178019283a3c6a017cb17082210340518259008a09ac017404580323be2017c0190139000600c8001000600bc135892c805f23c40008019162e028c24a8557019a50745fe8e8a800323c4022805b0ba62c5c04f840d0822189422a8461081a2c5c051857f000600bc135837300764d742ab9283105220cc7fc875d048e4e8c0008d8925f235e2017c40d005d016e20688f1008a15fc03b805b1f0616542088efb1f160b1c954843f01f1016e58b80a3011e01dc2bf800304d60dcc2ab841100b6368479e8e931e5212ac9d1405b81263f0c7568dd30b2e016a049c59501260bcc76d805b1b15024e7598d7b00b700fc16340458006011420688f1162e01dc0518fc11f0e3b6413583731e663ac42ab805b054a375c01f80e8808b10340228093014623c4067409391e2000c58b808f012610447c28ed71f7e09ac2dd803b04a23aba049cb17011e174c2bf80030c22024c13582990aae025c9d1865f0ea63aa479083f91da9025e6c38dd11aee03446cc40939d9645147c0402f80323bdc02e8ef4802f075440e401588ea021a009c04b07620054009839f009e00640238275138e24b2009c04b06da0cfc02583b1002a076c0f381d1002e004c0088413008e013c00c802f2892030c29d841c805f0a6c13b8399073e0df41e2836f250a15c428b8375174e2e4c50d8bd304420c741de4015808e013c20e804b005e024c14d8047009e169c025802f02c6024c24e83b10032011c0278015016e025c9c883690b8607848e140b7802a012c017816301ea132428d83b1016e03645ff82ea81b30e5401340b787620d3401340158032013c025802f02c6024c07a80d90536146c1d8837d008e005400981430d2a0e841cd86f7297e0af41648393087a0b543cf80b728110b5600c804f009641fc8e1801f15661114a0e87cd1c490b2624e809705920b8206cc04b005e058c049829b08e6176c02384c9076203641b5802681b30b54700409380ee0e5c23a82e6805f13a4025836d02c6012c1d8804f053600bc43b84ce805f058c24e8019008e013c04b802f1b860364025829b07620064023801f00b2215c1768019008e012c049845d24a61b0c1d383511129024e01d811d01f6024a176c2dd02c5036607a8163009e1104025829b04ee00bc00c849d0762005c06c88570936163c2b88bb308e103665a78b5306c20e841cd8b3f0d022cda017c16300960ec41be8019009e005c00a840507fe133c242848705da0a6c7318277087603d4017844101b20e841cd83cd167e2d449828e5721f90f3642b84450a4214045d68be523ba2e5206cc019009e03d4267848501b2127400c804f06c32d54293889c812f03046f18863031e27ea017c163009e133c2428019008e012c04b802f0182) (ReplayFast.packedGroup 6 0x59a079c4a9140503b604a919d26b103ae009824081cf01dc24840e581ae0b0c3b940df802648b206dcbf509aa01ca069c04b207503160628053060e32fa062c3050612335a061c0c314ae27341a28a528187030c4e88341139d030e1a3834314c902f609f87790dc902e60d28072815b004c0984065801202e2020c0411abd01860328060814f40dc125409788e602f2042c351082901f60cc834704360e2c0b882cd17820efc35f86c10f2e03e2039c0a700ee01cc58d807d06564cd4252407d810a19cc19f80a7174e00640568225077a2d2c56c834f00d62dd40b8807d00fe0e6c07a8cdb172501f60398b1b01862f5c05680a7174e01dc5ec807d234a03942198bc90162463203ec67315b20d3c5ba806b067e029c5d38019015a08941de87a10f261e943c5807316362d2c5c982cd238e4efc1908bd31b8a093403e80f31dc90216339833f014e2e9c00c80ad044a0ef43d087930f521cbc0398b1b169601dc56c8923124a3c341a78b7501863c2c5eb80970af21bcc306861100fe03945ec8b930cfa1754166817706c619640694073815a029c5d38673067e01dc0398085073206a40628a2706ee09dc3bb917b17ad0316053807300fe0cac00c8077010a0e647868ad91e1615e4339834f16ea2e9c056822516960cfc5ec921b0f521e943c580d707520b2c035904502e246ec19083251e0e04fc1278657025649ca042c0a7174e02b41128b4b0ce60cfc039807f17b2486c3d087930f4a1e2c1958b93010a0b2c8238bd300fb2e4c5a58673067e2b641a78b7505c20b8c9f68023026e15c403e8bd107b210da042c0a7174e02b41128b4b0ce60cfc039807f17b2486c3d087930f4a1e2c195807715b2248c4928019069e01ac5ba8171059a0c9477693bf1dd6164c32b85bb0af249f2039c673067e029c5d38019015a08945a580f507160ef43d480d7075201dc56c8923124a0d3c03582b302c62dd46d08d9f02e204fc0428199032e065403a80730e061c244148ff70ab209fc8bd40ad857226ca053c67306a22b62051d47f01e9024e5ee89b508ca2f6a046c44115c1006e115820d0035021e11580cb2392000c9bb940703da057463d401b81ba037c20981ec8023004400d825d193d01de00a8076805b3a140168acb1f1d00b6478800f0126021c75a826b0059021e20684111f923f7c0178fd3011a014c7a992a910521c142d98086811b3f7c2068fc90b2a10447e9803f0119024e7de8093073a4b02049cfbd25821274a6b8fb2811b0b1c7a940878bae3f5a017c5852869005600a802f05550186180862a8093198484a9348805b372419b804900c200b2033c861233e0ab2025c067010e07640e781b304d6032c0b581e30552012c0468413021e110404988e905e209a42b282de81270d3c033408d80ce021c0ec81cf036609ac065816b034e060c58a8441014611dc87983ff27d6024a043c08700ce05ac26080c50196019c0b581cf03b2110423b91bd011a02fc18785a903dd02360f281e3019605ac220807f08ee46f415481d90096463c087853d245a113c05385a90fc602b40d2808d036102b60b58067039e076420881ee810f0d44033c0cb03b2073c0b581e30882019c23b80db010e1b6436e807f0cba198c11c8551015a078c15481e5009602c4075844901da23ec579854f0a89036e0b581d9039e11040338477018a078c154804b23be19bc37f80e713ca036a073c04b039e000c04381e30552039c076815b0266047416f8377095d019e062816b03c60aa40e781d90096080c033918f0a7a043c916812f089a2e7c2048cb7043e19ac27e416b82d6000c0d0841a82d7078c0ec81e5032245e415481cf035605ac08b41ab83220bec13841a18322078c15480c504050646025922d04120592053c023014d04862cb8648823b0a640f1829a823700b412b8cec820707c471f40f9870a0aea07bc465046d03a62c2902681c7099c1c8404380860bfa06cc0230cc900a601483b281a3006432940cf803250fa04ec2270da902161a3849880df18ac00985be80d711045118a210032027404291ef019e283c51280f5071e43f436f845d22ae1e8c42087a90e8a1e84a3f89530dd6228c05e8a1d00d6282433e8371231625cc86886a70c1e00e4815865b02ed01ae0678a0f1442027451284411446021407a947f12a600648f7838f21fa23c422e812113f60064510809d010a47bc0678a0f144a03d41c788a30882288ca3f895321fa117436f88f122ae1ea43a2811d0162072c109814306060d4c0a188f10b6e01ac16c806f18b902f647880e30c3e05ec0bf832e810b027451280cf141e036404280cf141e28842208a23003244c487e89530dbe08ac07180cb01ed02160688277019e283c1d48a210882288c04e8a250dd6006428d842b0a52286c042843d0be6117c2ed911313d61b0c33c8485141228741c190ff0f521e843eb879302120d9c26e81ff0885021604e8a25144210ac0688277019e283c2208019143202f435190ff0f421e4c4fd80e9010a4d3c50493bf059a281425989e081d303a4058809d144a110451180bd0d321a8c50c8a210a52286c21581ab0a36034413b80cf141e228c00c822b042e11a48e485dd073206b4504828303ee27c2074c09d144a02f434e86990d462884215801901d2032c69e40e98032033c5078a2121fe)) (q (ReplayFast.packedGroup 6 0x7d41be824d04d60284134841708ba03d42688afd16a6042434e80d70bea0abc82c87788143067c1be833f06962bf45a98109126e2cfa04fc01920fe05e41478077012f03340318097283a118c8124097819a385c75c8d5b012d018e11a8f1c806b09ac24f40338032000c01a8419006605e401a8003051e018c1ae87630882069c20e406380ee281c0318717198235c435b8d9e80c7337c745884b0a2500d6019800302f20a3c095813b0356013404f803500c602846608d710242367a050c07700b6102c01d80bb15c2281c0c6813f0a2618447484063847a42a487987430816182401d405b99d20cb46724035800606ac04f803502a600cc28d8179051e04ec19f841b00c6117422083a100b603c40bf8101163a43cc2d081210679018e0d580a102a600d4001807708360be40d580a1013e054c01a817f02e61502019c003199605e46ac80331c46389c0c685091efa49ac6f78e1120d6386201ac019000605e4147807700c600d4665801b1ab100d65038035020233a46738cd919821a7401f8096806b281c01a82470eae20e400d8da100a61a0c6bf406382f200645bf8003025604ec03b8d9d1c423d2c6718585024e063477480630a263a3a007c00f0181005600a80b8835b005430e41ab802a1fa2049c015012506a600a83b4834f00544f341a5802a0dca0d1c0151355068600a8326822f003c08b40ef802a03ba0cbc00f058106460078206820b00540824183802a12b20bfc01507b505f600a8e2e82f7003c5d94179802a2c1a0bbc015124105c600a935a82df0054230416d802a379a0b5c0151209059e00a889882bf00542404153802a1f720a5c01512fd04ee00a925a826300544a5412f801e47ca095c015257104a60078c48823700541184119802a263208ac0151335044e00a8970821b00544c1410b802a2702084c015132103f600a895c81f700544ce40f1802a11da074c015134d037600a89c881a300544e240a7802a26ba041c0151379003e00780158ce623c40418014812f029c6d7401588ea005430488cd012e396a065c16700e503061ff827a8173003c69080bf01fa046c6d283ef2415019601a80fb00ca1a12057c01919b902b67a78f510d3a3d22054c1710cae042431a832480f71d5c41c875b0f6e184484280e91d7100f601e80771c9900f68bf82450af201ec2058e43007a392405680a91fc902b6122857902ae333c05684cb0416391a056ce4f048a055c667943703f100f6122859502ae333c727803d093a133426381f90252391a01ec24502ae333c01e81f900664cb203dc5d31c8a02b403d8691025501ee1228157199e07e40c6807b1c2902b67228e49048a18442e98e4f0d7618941ab40a987da393c043c4b500e501f60c681f880db1574960400d81ae044c006877b062a2182017c589005d016e5378ab4808b17dc14d8287256d00860b6816f0e1d007614083990352454c31f80ae803706340354015842219cc00a88f1003a13c200ac8f1003a020c2d28015280e037402d93772706068c10b8a7b0036008408c86cf083242a43ce80eb092e41bca3684d511064b5a013c3a7090607e200ac0270036146c02d8021003a005408c88f108ba03c42a1849d008a006408580f500d60344425814b1a1636841e88d98808b016c00a84731a45009e00d805b0042007400a806f004e11cc2ed82630539009e00c80130036058c24e840700b6008400e8015023203c408580271dfe3c3469883d11e05006e02d8021002a0464078806d0032006c022801302c6057c24e948b08e23cbc78c8f4b07a234da022c0f500420074085806b0032117402286c30151006e00a93fd11e24ddc08c822b280e07b400d80df017101b603688f1010e501c06e807c810f01b408c807d2636135c1f382b880fb11cc21b406d80b6046423a806d00fa173c355407d8ae2159c2b6801527fa23c49bb8021003a04643998019015a0a9c172807d280e006c043407d874e01f2022c021003a23c402240ad802a23c42b88021003a0da49638045825e0112054c47113620342043c01906ea01ca036c8a900d901f62388f0880db005402d93fd11e2008400e845d00da004c2fc86ad053629ec043839900320df414585cf22d2463c06080d12226140a036c05b0042007400a88f1025e17e2022c3a70089016e02d828f003a008406583a7021a0454056811911e201f42a0854304c606d457881c900da0b4c09d407d80b60a3c00e802101960e9c03e84710232071203ec8f1036a2bc44b281c900da129a02dc0cb00420074085810d0196045405688f103f200642dc806a80432b2c010801d002a117423a805b00d61a441be83a501ea01f428d825280fb006443480d1175e142c5c2402182a6007403f801508ea00640358bad16a22f9407a8131104a0e2c15a87a9263618ac3a280210d7643041cd8b9500fa2de400980a8826301ac0988b5082a70074478815280db05f40bc405b87361d7a010c51b16a201ac07a805b0296071c29a8bde803b38048fc822f11e2046420c806d08e61bfc33786610cba34b410f801d004219ea0b3cba100d5057625b84b500a504fe7128f531e9e0cb46d041198ce60adc72d8673056e102c47889bf040a083c0bf817b119a0462098c14b01e904be1159407019608340f6412b899a07942a1410f8ea616ec3ef40f9809e) (ReplayFast.packedGroup 6 0x13d4085409b80fe020a02ac07f010601fc9d780a70076045406e809b09e60344330806300aa060a03dc07b017500e605680388127110404941038882069a080c44105dd020e220808281f711040d040f988821aaa078c441044503be220817c81db11040b640e98882057a06ac4410c710306220814a817b110409840bb88822daa05cc441164502762208b52811311045f2408788822f1a01cc0431a723d4403b800b1c4600e4043830705ee16cc1228eeb1e8603e431684a31e924ea403b800b0eb2209c3264087809e010c69c8f5100ee002c411902f010e1d6441384031e86132c21c918f1e920c8c7754039808601dc0058e231a723d446cf8b1d0112139497184bd010e3d0c3ad803908723d22043c94d1e61010e339807701721044205804b0002027406081a500fe021c02680bf1266010c079409d8016027405d80bd0dc1030622080f1017102f6005809d01760cb46748f2b031a18ea05dcf510d3e091205cc441007619cc043817c80130c2c004409f8ba2342a04cc6110015021e000804b0b91002671384a11ea217241818e2700ee281c00580091a7a01062e8803b00823d4203dc2c502290196220807a80c71104078400b80c6339c11a8f1d00161034794400b80c6339c11a8f1d1e9e3d4c09f859500ca127426684cb1e963d14316800b0aaa104401d400b89b60dec27b800b07f61fca032cf5300ca021c7a5406580c6339c7a785951ea6389409f80472716463c081926c80c7027c69d8e25140e3d3c03192030eda1d6c794872500ca026204fc13f009619ca04ece251c2a1a7c713409586160ad2014c4f5013d005e73082f71ed100562208ac900d6005c5878bad17e213d43308073005202fc11f801521e60fbc00983ff10ce235202ac3ff23e1005e0d480e9175a089c00c83af01ae01ac00b873100aa041c0c48134802f2eb40748baf17e2005c03b881d0fb24224975851b174a094c1ff809d043101565d6801901d224444868baf03522fc433085f501ae1bc4113877b0e6242444308105020e025402a8031236e2ec405c881110863d5c8e683bb033a1c8a05ccbad00d603a45d784f500e62fc433080170fa21ffc9758ba507fe4f4404e91f108f2058407a402183aa04e48ec80210ec9019e06b8066802f0fcc00b80f5013b01ac5d780e9175a00645f884f50cc211b403991f108f22eac8db8bb1013a01c40cb401780d60fcc07480d7175a2ebc37881a9044e2fc427a8661238201cc8f88b6f17564ee40cd801680cf06640ca8066814b01dc12940a18a5a4224409884120c220443c9881d08ca1bb41d5897322c20664a55867d0f3602cc353862f047600d409c80d501d9027e16e807281370d1c434404b809605e204bc0770d7100b60168d06807300e40aa402380460a32041c13d0105023e03b80ee80f705bc078803a80f30ebc18b83190179016e68a8e231c2e3a5c70c405780260592028c16b035a0d1c1a180fa8087198409740419c4e34f47a993a9283a1d5478f87070816025a01fc13301a500d61d780d7026900ce0c080430081000600c8001009607a400484d7001200040f4804b289601ca004c00103d2002420880bb0076012c5bf81a30012104405d800111a20cec0f4803b009610340b7817d0732074c1f680bf08a616a40c890530ae20b8c0cf4009800207740e9800904e206cc220811707320a3c03b8033006a43cc07880ef007500d6000807f03d2012c92f805104ca067c2588279091a134a019c001009600240ee81d304e206cc0f48117049a2dfc03f8313065208cc12494511696123413c4009800211040b6803b01e2002420588d5073e0e641a9946d1cb5002602680a508920e7c0e6812906a50006220801902f201dc004813f027604ac1478179006600640a981ab011e00d40008271018201dc03d803f00ae388c6658e111efa389a02bca07274500fe0a9828f0eae20e402b8a0700b6336475e8ec1007e4b4c04c40578eae20e43ad871b1c46332c70d821525a6015c04d405b8356023c3a9900f04fe0d543ab8839140e016c20d84ff074e1a546d7405b8816016c01fc03f0eb61c6c0c68079252a3c9a03cc7550e0e01e404bd2cd1e5501ee0a98077067e35646bf8d991b3e01ec6608a0704861d5401d870708164b346cb400182a60cfc000826b081a10446c2407b9ab2367c0009203198100d603b82a3006a01ec04b8d59198235fc6cf810f2405025e04b8dff1c46386c9ab85790ed6403c3838835259a4b4c04dce190133102c01d4097940e00fc12387530eae1d5480788390e0e4d5c75e8ec125a64b3475d407b9d8636847128f33140e00fc9c24009803200cc0bc828f025601dc04f82a321e600d413880b900123c7410080a080130a8c14790f3006609c405c801920fe05e406680b100ee002403d8dff0aea386c2e38965012e1a545ff407b81620a3c0bc8019283a002683f80cd18ae385c75c8cdf1b2a3c6c12385bb0ea6403c13e8009013602649e0825b0316061403d8158817305e400c80cd051e04ac05c92cb10e215c485f90511bca4b046ff85751c35027e00c8179019a00cc095813b067e027c06082710002388c70b8dfb1bdd030616d8050817301dc78e8e2503d64b02050cda10976173204fc09f003200cc0bc813b01620cfc05082710002356470b8e110376389a050c077033e))) (q (q (ReplayFast.packedGroup 6 0xf947a8404780ee04cc208840d207208441b4829b037e023a014c30b052d00263398027000200642088077001a002c58e8009013e00ea013c029008e009c960849d27160702013c0550ce62344000800d004e0bdc6a78fbb0b163a9a02fd41d156500a6339800100ee19cc02a8aa10052038c12387550e0e5074550800d1212247c309808d270e09ac6ba4055803200a4023918f093a4b0433988d100963a2c28e858b1a6500a6a0e8673000201dc0058585019a091c78d87550e0e34cc2e8803b081e4b3478840279ec234fc2c58e98802300440a68026804301f4057401180522b8c013808d01da2b7c08988cb119e3d5c010801100aa2b0a013c00d00d600541a380ed002a00a4046811315c62b7c06780a30b3e009c72d402980d601dc076800d00f2005403f834715be00a412a4055872a05d4028c05500a2005202acb2101720434162805f016e0154232806310d2146c03383dd10d2148c59240678bce2a72031c09b0019017e1be805f1642015408683990172028c592405f80ee02e41dc82530ce6146c19f8331282e1ea440c8b212112043202acb25021a02e45868055163614a484488131082017c1c1913080bf2c3433e8051001a2bec49a4055961a014402a80150cc20e0c898851b0a3e2c7c04886cf28d5015602a8a7713e50156279806a80a313b454e4049853606fc1b4819f001900d603b92c7007e0da2018cfdf250e3f22015c0c7136d009e00c8003004e19840cb83ff0ec605c406e4027803200ac9cc8015288201dc02f88690092009a015c113067e0054162846510d200ec0139349090a1b649e88062804f01fc28340218e820032008d151158500360848021001a004459f809d16a201dc05b807f05ba0df498291308043004459f8b51013a0084a3f8b5480432b2c01a809d00222cfc0d787a7108a1ea439780ef16a21bc48bd815101ee200c8e6802b00ea280a006c00d00e5004600880210742009c04280f2804300841e4802780222ae2010c021013a2d4403b8a6b045a0a6413b909100621de2010c011004e01e45824011802200645a88227013a03bc03b800b0baa00d41d785f501ae4ebc028852d1eae029c85080e51022207405a80b320c62314460806710c200844ed4051802228ea01ac02715f900460138b51013a1bc407793af07920df41ca803511b2236c4f68a4d15f214b40cc8011028a0d7a01ac351275e027401a82c30bea1de41378860806b02745a880319032422428d86bd260a1a1c04b4027804e146c03b803100fe4c1434386b28063009c35e802704f212c45a880bb00d5009e03b8b51013a009c59f913106fa00c401a80c9085d009e4188026806b2d4404e803527862cfc898837d016d00d65a8809d211220743d5833f035e01e459f4031804e02740778b5102d22cfc1628869067e4e5a013cb3116a20274844881d0f5603bc0138b3f058a44c44348345006224741be807705320a0459b403186fa02dc5014027804e01e45aa4027a75e03d48a88b51013a0a8c00680ef166e4224409884120c220443c982270de219f4a5589730f3645841c4904f21264d6416892970edd0046844881320c2089c050814914e50036084802700fe00c45a8809d01de00d459f822928fa20743d5800d226206bc0088b0507062be44f68345152a2bdc03b837d0cc60cfc06c9341022e0a82008c03116a202740778035167e08a4a3e881d0f5606bc19f913106fa0b14013807f00ee00449cb8299050219fc02a834507062cba008c03116a202740778035167e08a4a3e881d0f5606bc898837d004e01fc03b842f067e4eec14094410db203640088117053d009e0188b51013a03bc01a8b3f045251f440e87ab001a009c07e8a4d035e0cfc0619397147500d65a88027275e13d44e6400d801a00c628d849d014a12c2006c09d0546009c0778b5100a22cfc060822910d243f4084947d1022418c40e85f521ee43d437890a101ca4244430803107760d641ad8035001a061c1a4879123b101460138109013a17d41d78b510de203bc11390890586039440a881125fa43dc038878b20c615e484888610b7609342cb8051010e28ea028c39f078e0f241e5833f13b602c40548aa8804f2d44295802700a20a8c5a8821d013a03bca3e81b9167e030487e836506fa02dc0bb88f311de05d43ea402796a2087404e80ef0a5651f440e87ab00ee009c0288b3f074641243d681af01a201ea013c02700a301e40dc849d16a214ac2a181630032032c6ce4027867e2d44295809d167e2bf401380b70dee0df433891310cc60142013cb3f16a2087404e80ef0a5651f440e87ab03721274013913109ea0de2013c1b902c62cfc19f811502ce01448ab802701f603a2068c0d107020462068c39b01a103ee07d871081bb040c01d40d181f60a6205dc4f3028e2d32058c5af118223148d44079874202da006c5f501ae0b0c1d780790019029e2fa82c30a5a4bf204cc6170131026e1a3806a810f0d44139405b8162507402d40758af201d40e14055867e01fc1e38055178a0d1c5b44055867e0f1c02a807f0136021c232803b014e040c2ec40a7813601fc19f83c716e60d0c04d833f078e2cfa04dc05500fe0d1c1a28b35031e0cfc1a3809b007601fc053810315c9029e331807f0cea46ac05d80f3160a4e642fa824d057d015603f80dd00aa) (ReplayFast.packedGroup 5 0x16024800d000609c4002811110e200f2002c00300ee0124150804d000a069400d827100ee0a8414c800d00aa0314015811110e2134c0ef8053009e001c020401780e6018c8228dad07aa36a46d5815d00ba009421c8047002d012603b8067081a104400080190076012404740038006019e00c801a807b018c039402f8076103c00f401b805e006c0184005800a00f2031c005036d0146219805080c308fc02840238546008a02fc005023d0156002862280a7130c028404f85460bc2012c0050049011e0029460808b46f40284041854602f201fc0051c4500d614280508067001470b4031800a3562017c005199500b6002830c805300141884027800a389a010c0051bdd007e0028e18803b001470f4017800a35a2004c073029e01aa003c005031a359c1058d60800b00440048275000a003400c801d00a90016002800900d10016003804b000a003400e8110800f0ec4002c00d000a006400e805e800b000401085b3009e0024138857f00ee003400e800505ee001c6748451162600b467f93110c2604b43a987570eaa0a6c00b812310721c1c8168cfb250a0d5416b831324be4a9430240078042003400282f7009e00241388077002e001c00f80090afe01dc1788030803f48dc90140078afe00740058041003d001600680770042001c027800904e2005c0024007803a002402c8451000e33c200bc07705360ac412f819302360382002c00d00ee009c90187550e0e007400280090afe4b342ac82f10c26005a013d2030eaa1c1c00e857f0016007c2e892cd063e0842010c00d00ee000400e802907aa067c029861305ee07ec686401d8022009c004827500ee0034019803f003a00bc021801d0012031c057824503f2008407f830b0c760f3c2058f9a80670ec4013c00904ea00cc000802680670074004827504e20ca40278133067229e40304027803a002413a827110e20ca403b804505360da414282b1264a0b842b48137076e2ffc04084d3063500760238077003a009c09980d30201009e550800d001200cc0638141048e02bc0fc88c70eb500760338027006a470c03181e3003901862a8856f238609a48be806080cf19cc01a80770002011201ac011004e018c0f38067026600d4320805680cf009c03181db00120bd403b826d26820ccc07580ab0239018e0378026808f00440048274804f009c023887101b5011e00482710021009e036800d011602543dc4009804e011c0318009001a012c1744063804e04cc013804701a619ca023c07700120a82013c009001a031c0ab81410ac24b02004c673000200640138009082208440238077001a002c00f85d100ab)) (q (ReplayFast.packedGroup 3 0x64000800d001200c2000c01900060034018807709aa16dc2e4800106d241ba001c6730032000c2d98077000e015c5cf800f0076001401f400f800600342d98013000e463c02b81250822102c00e803f00b2007c013862d09460cd2003c0770006004c1f684cd00d60294003803b00ca020c00780ad012602642798088800f01ac00a8221067e000c26680a501e20f0c3d28785093a01dc021800d0822102c01c8bef0b660cfc0a1802d005218bc165801d00b2007c09683348007000c339400581320352001c00d00060d3c03b8049000a2344206841101ce084400b807705320fb40478045037e02fc14485a90045) (ReplayFast.packedGroup 2 0x67300020d4400840018ce60004001800501be017c03940058002012c00c849d00220d3c000800300ee001401f803309c6349c02d8dfb18c20082002c58f017e004c030815b01f2014401a817a8003006403b80030002002c550803f006200cc066801104ea12ec01b87b10e0e2124966802e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27630 : (runProg 6 (evenMask 217) (s27630,get4 s27630 0) p27630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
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
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116 h122 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R Z4976 u76 76) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1797 100),(R Z5870 u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2847 127),(R Z7189 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z174 100),Z3998,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u86 Z1051 86),(R (R Z5158 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2108,(R Z6557 u116 116),Z2108,Z2108⟩,⟨(R u63 Z3140 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z373,Z4458,Z373,Z373⟩,⟨Z1303,(R (R Z5427 u90 90) u112 112),Z1303,Z1303⟩,⟨Z2303,(R Z6878 u116 116),Z2303,Z2303⟩,⟨(R u127 Z3299 127),(R Z7513 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4800,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z5640,Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z7069,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,Z7652,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,(R Z6091 u116 116),Z1885,Z1885⟩,⟨Z2899,(R (R Z7211 u82 82) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5216 u20 20),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u44 Z2138 44),(R Z6643 u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3196,Z7355,Z3196,Z3196⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4590 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1362,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1362,Z1362⟩,⟨Z2352,(R Z6911 u82 82),Z2352,Z2352⟩,⟨Z3373,(R Z7531 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z632 15),Z4835,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u86 Z1541 86),(R Z5702 u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2633 113),(R Z7093 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,Z7716,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5064 u20 20) u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R Z6211 u82 82),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z7238 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z275,(R (R Z4197 u20 20) u90 90),Z275,Z275⟩,⟨Z1191,(R Z5247 u20 20),Z1191,Z1191⟩,⟨Z2154,(R Z6734 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3233 63),(R (R Z7408 u88 88) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,Z4706,Z455,Z455⟩,⟨Z1395,(R Z5535 u90 90),Z1395,Z1395⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6970 u122 122),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3452,(R Z7553 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z690,Z4888,Z690,Z690⟩,⟨Z1630,Z5742,Z1630,Z1630⟩,⟨(R u113 Z2731 113),Z7126,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3647,Z7774,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z964,(R Z5112 u90 90),Z964,Z964⟩,⟨Z2039,(R Z6395 u88 88),Z2039,Z2039⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7263 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4374 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5282 u20 20) u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2215,(R Z6799 u88 88),Z2215,Z2215⟩,⟨(R u127 Z3259 127),(R Z7491 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4757,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1468,(R Z5574 u90 90),Z1468,Z1468⟩,⟨(R u49 Z2518 49),(R Z7044 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,(R Z7594 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z713,(R (R (R (R Z4928 u20 20) u38 38) u76 76) u102 102),Z713,Z713⟩,⟨Z1712,(R (R Z5808 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u86 Z2783 86),(R Z7157 u122 122),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3746,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5991,Z1817,Z1817⟩,⟨Z2855,(R Z7198 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u100 Z183 100),Z4018,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u86 Z1058 86),(R (R Z5162 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2113,Z6571,Z2113,Z2113⟩,⟨(R u127 Z3154 127),(R Z7309 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z379,(R Z4498 u112 112),Z379,Z379⟩,⟨Z1307,Z5440,Z1307,Z1307⟩,⟨Z2326,(R Z6884 u82 82),Z2326,Z2326⟩,⟨Z3321,(R Z7518 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u44 Z574 44),(R Z4809 u112 112),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1510,Z5657,Z1510,Z1510⟩,⟨(R u49 Z2550 49),Z7075,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3574,(R Z7670 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R (R Z5038 u76 76) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),Z6135,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z7215 u82 82),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4110 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R (R Z5222 u20 20) u90 90),Z1141,Z1141⟩,⟨Z2142,Z6667,Z2142,Z2142⟩,⟨Z3201,Z7362,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4602 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5496,Z1369,Z1369⟩,⟨Z2360,(R (R Z6916 u82 82) u122 122),Z2360,Z2360⟩,⟨Z3392,(R Z7537 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z647 79),Z4852,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5719 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),Z7098,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3618,(R Z7730 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z888 u20 20),(R Z5070 u20 20),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2007,(R (R Z6231 u82 82) u122 122),Z2007,Z2007⟩,⟨Z2983,(R Z7244 u82 82),Z2983,Z2983⟩⟩,⟨⟨(R u86 Z285 86),(R Z4210 u20 20),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R (R Z5259 u20 20) u38 38) u102 102),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2169,(R Z6747 u122 122),Z2169,Z2169⟩,⟨(R u63 Z3238 63),(R Z7422 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z470,(R (R Z4734 u20 20) u76 76),Z470,Z470⟩,⟨(R (R Z1418 u20 20) u60 60),(R (R (R Z5551 u38 38) u90 90) u102 102),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6994,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3460,(R (R Z7561 u88 88) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z695,(R Z4900 u112 112),Z695,Z695⟩,⟨(R Z1654 u88 88),(R (R Z5789 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2739 113),Z7133,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,(R Z7796 u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,Z5124,Z969,Z969⟩,⟨(R (R Z2052 u36 36) u38 38),Z6423,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3061 127),(R (R Z7271 u82 82) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4402 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,(R Z5295 u20 20),Z1289,Z1289⟩,⟨(R Z2237 u108 108),(R (R Z6805 u88 88) u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3264,(R Z7497 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4769 u20 20),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1478,(R (R Z5583 u90 90) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z7049 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3517,Z7603,Z3517,Z3517⟩⟩,⟨⟨Z717,(R (R Z4934 u20 20) u76 76),Z717,Z717⟩,⟨(R Z1736 u36 36),(R (R Z5815 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u86 Z2797 86),(R Z7170 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z5006 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1857 100),Z6015,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2871,(R (R Z7202 u82 82) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z195 1),(R Z4034 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1111 86),Z5180,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2122,Z6595,Z2122,Z2122⟩,⟨(R u127 Z3165 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z390,(R (R Z4519 u38 38) u102 102),Z390,Z390⟩,⟨Z1314,Z5457,Z1314,Z1314⟩,⟨Z2342,Z6894,Z2342,Z2342⟩,⟨Z3326,(R Z7522 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z586,(R (R (R Z4817 u38 38) u90 90) u102 102),Z586,Z586⟩,⟨Z1519,Z5662,Z1519,Z1519⟩,⟨(R u49 Z2595 49),(R Z7083 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3581,Z7690,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5044 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1912,Z6155,Z1912,Z1912⟩,⟨(R u49 Z2926 49),(R Z7219 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z247,Z4142,Z247,Z247⟩,⟨Z1167,(R (R Z5228 u20 20) u90 90),Z1167,Z1167⟩,⟨Z2146,(R (R Z6707 u116 116) u122 122),Z2146,Z2146⟩,⟨Z3223,Z7375,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4618 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1376,Z1376⟩,⟨Z2371,(R Z6948 u88 88),Z2371,Z2371⟩,⟨Z3399,(R (R Z7543 u88 88) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4868 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5724 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),(R Z7106 u122 122),(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3633,Z7755,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3847,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z940 u20 20),(R Z5098 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2016,Z6343,Z2016,Z2016⟩,⟨Z2990,(R Z7249 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z300,(R Z4230 u20 20),Z300,Z300⟩,⟨Z1248,(R (R Z5264 u20 20) u112 112),Z1248,Z1248⟩,⟨(R Z2184 u108 108),(R Z6754 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7450 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z476,(R Z4740 u76 76),Z476,Z476⟩,⟨(R u124 Z1438 124),(R (R (R (R Z5555 u38 38) u90 90) u102 102) u112 112),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7018,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3467,(R (R (R Z7565 u88 88) u116 116) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z703,(R Z4910 u76 76),Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5796 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z7137,Z2750,Z2750⟩,⟨Z3680,(R Z7829 u122 122),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z141,(R Z3919 u90 90),Z141,Z141⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5135,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u100 Z2062 100),Z6519,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u124 (R (R Z3120 u108 108) u122 122) 124),(R Z7276 u82 82),(R u124 (R (R Z3120 u108 108) u122 122) 124),(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩⟩,⟨⟨Z353,(R Z4418 u90 90),Z353,Z353⟩,⟨Z1294,(R (R Z5307 u20 20) u112 112),Z1294,Z1294⟩,⟨(R u44 Z2246 44),Z6816,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3272 63),(R Z7501 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4775 u20 20) u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,Z5605,Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R Z7054 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3524,(R Z7617 u122 122),Z3524,Z3524⟩⟩,⟨⟨Z721,(R (R (R Z4957 u38 38) u76 76) u102 102),Z721,Z721⟩,⟨(R Z1763 u102 102),Z5840,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u63 Z2811 63),(R Z7175 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6035 u82 82),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2882,(R (R Z7206 u82 82) u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4054 u20 20) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5210 u20 20),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2134,(R Z6619 u116 116),Z2134,Z2134⟩,⟨Z3185,Z7322,Z3185,Z3185⟩⟩,⟨⟨(R Z400 u88 88),Z4534,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1351,(R (R Z5473 u38 38) u102 102),Z1351,Z1351⟩,⟨Z2347,(R Z6906 u82 82),Z2347,Z2347⟩,⟨Z3352,(R Z7527 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),(R Z4823 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),(R (R Z5679 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2608 49),(R Z7087 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3595,Z7701,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5058 u20 20),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),(R Z6195 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),(R Z7225 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4170,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5234 u20 20) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2150 44),Z6721,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3227,(R Z7401 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z447 65),Z4646,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z5528 u90 90) u112 112),Z1390,Z1390⟩,⟨Z2384,(R (R Z6956 u88 88) u116 116),Z2384,Z2384⟩,⟨Z3432,(R Z7548 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z671,(R (R (R Z4872 u38 38) u102 102) u112 112),Z671,Z671⟩,⟨Z1606,Z5735,Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z7120,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,(R Z7766 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z950,(R (R (R Z5106 u38 38) u90 90) u102 102),Z950,Z950⟩,⟨Z2028,(R Z6363 u88 88),Z2028,Z2028⟩,⟨(R u63 Z3036 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4313 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R (R (R Z5278 u20 20) u38 38) u102 102),Z1273,Z1273⟩,⟨Z2189,(R Z6779 u88 88),Z2189,Z2189⟩,⟨(R u127 Z3253 127),Z7466,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z484,(R Z4748 u76 76),Z484,Z484⟩,⟨Z1455,(R (R Z5568 u90 90) u112 112),Z1455,Z1455⟩,⟨(R u49 Z2509 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3493,Z7578,Z3493,Z3493⟩⟩,⟨⟨Z708,(R (R Z4922 u20 20) u76 76),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5801 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7151 u122 122),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3688,(R Z7849 u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3974 u76 76),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1037,Z5142,Z1037,Z1037⟩,⟨Z2083,Z6539,Z2083,Z2083⟩,⟨Z3124,(R (R Z7282 u82 82) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z365,(R (R Z4434 u38 38) u102 102),Z365,Z365⟩,⟨Z1298,(R Z5419 u90 90),Z1298,Z1298⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6855 u122 122),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3292 127),(R (R Z7509 u88 88) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4780 u20 20) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z7061,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3542,(R Z7632 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4968 u76 76) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R Z5857 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),(R Z7182 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4978 u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1798 100),Z5955,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2849 127),(R Z7191 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z177 100),Z4002,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u86 Z1052 86),(R (R Z5159 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2109,(R Z6559 u116 116),Z2109,Z2109⟩,⟨(R u127 Z3151 127),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z376,Z4470,Z376,Z376⟩,⟨Z1304,(R Z5428 u90 90),Z1304,Z1304⟩,⟨Z2304,Z6879,Z2304,Z2304⟩,⟨Z3317,(R Z7514 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4804 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,(R Z5647 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z7071,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3559,Z7658,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,Z6095,Z1886,Z1886⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z7212 u82 82) u88 88) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R (R Z5218 u20 20) u112 112),Z1129,Z1129⟩,⟨(R u44 Z2139 44),Z6647,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3197,(R Z7359 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4593 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1363,(R (R Z5478 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2354,(R Z6913 u82 82),Z2354,Z2354⟩,⟨Z3375,(R Z7532 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z634 15),Z4838,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,(R Z5704 u112 112),Z1542,Z1542⟩,⟨(R u113 Z2634 113),(R (R Z7094 u88 88) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,(R Z7717 u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5066 u20 20),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2002,(R Z6219 u82 82),Z2002,Z2002⟩,⟨(R Z2961 u122 122),(R Z7239 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4198 u20 20) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1192,(R (R (R Z5249 u20 20) u38 38) u102 102),Z1192,Z1192⟩,⟨Z2155,Z6735,Z2155,Z2155⟩,⟨(R u63 Z3234 63),(R Z7409 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R Z4710 u112 112),Z459,Z459⟩,⟨Z1397,(R Z5536 u90 90),Z1397,Z1397⟩,⟨(R (R Z2400 u102 102) u112 112),Z6982,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3454,(R (R Z7554 u88 88) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z691,Z4891,Z691,Z691⟩,⟨Z1631,(R Z5747 u112 112),Z1631,Z1631⟩,⟨(R u113 Z2732 113),(R Z7127 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,Z7780,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z965,(R Z5114 u90 90),Z965,Z965⟩,⟨Z2040,(R (R Z6399 u88 88) u122 122),Z2040,Z2040⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7264 u82 82) u122 122),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4378 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z5284 u20 20) u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2229,(R Z6802 u88 88),Z2229,Z2229⟩,⟨(R u127 Z3260 127),(R Z7492 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4759 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1469,(R Z5576 u90 90),Z1469,Z1469⟩,⟨(R u49 Z2524 49),(R Z7045 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,Z7595,Z3501,Z3501⟩⟩,⟨⟨Z714,(R (R Z4930 u20 20) u76 76),Z714,Z714⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5810 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u86 Z2788 86),Z7159,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R Z4999 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1845 100),Z5995,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2859,(R (R Z7199 u82 82) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u100 Z186 100),Z4022,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u86 Z1059 86),(R (R Z5164 u38 38) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2115,Z6579,Z2115,Z2115⟩,⟨(R u127 Z3162 127),(R Z7310 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z380,Z4502,Z380,Z380⟩,⟨Z1308,Z5443,Z1308,Z1308⟩,⟨Z2328,(R Z6887 u88 88),Z2328,Z2328⟩,⟨Z3323,(R (R Z7519 u88 88) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z576,(R Z4813 u90 90),Z576,Z576⟩,⟨Z1512,Z5658,Z1512,Z1512⟩,⟨(R u49 Z2551 49),Z7080,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,Z7671,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z5039 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),Z6139,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2914 49),(R Z7216 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4122 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,(R (R Z5223 u20 20) u90 90),Z1142,Z1142⟩,⟨Z2143,(R Z6691 u116 116),Z2143,Z2143⟩,⟨Z3212,Z7363,Z3212,Z3212⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1370,(R Z5503 u112 112),Z1370,Z1370⟩,⟨Z2361,Z6922,Z2361,Z2361⟩,⟨Z3393,(R (R Z7538 u88 88) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z648 79),Z4853,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5720 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2669 u20 20) u60 60),Z7100,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3619,(R Z7745 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z889 u22 22),(R Z5072 u20 20),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2009,Z6255,Z2009,Z2009⟩,⟨Z2984,(R (R Z7245 u82 82) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4217 u20 20) u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1235,(R Z5260 u20 20),Z1235,Z1235⟩,⟨Z2171,(R (R Z6750 u82 82) u88 88),Z2171,Z2171⟩,⟨(R u63 Z3241 63),Z7426,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z471,(R Z4736 u76 76),Z471,Z471⟩,⟨Z1425,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6998 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3463,(R Z7562 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z696,(R (R Z4904 u20 20) u76 76),Z696,Z696⟩,⟨Z1655,(R (R Z5791 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u113 Z2743 113),(R Z7134 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z7819,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z5127,Z1004,Z1004⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6446 u122 122),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),(R Z7272 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4406 u90 90) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1290,(R (R Z5299 u20 20) u112 112),Z1290,Z1290⟩,⟨(R Z2238 u108 108),Z6809,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3266 63),(R (R Z7498 u88 88) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z512,(R (R Z4770 u20 20) u90 90),Z512,Z512⟩,⟨Z1479,(R Z5585 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2529 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3519,(R Z7604 u122 122),Z3519,Z3519⟩⟩,⟨⟨Z718,(R (R Z4936 u20 20) u76 76),Z718,Z718⟩,⟨(R Z1737 u38 38),(R Z5819 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2800 u102 102),(R (R Z7171 u116 116) u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R (R Z5008 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z6019 u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2872,(R (R Z7203 u82 82) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z199 1),Z4038,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),(R Z5187 u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2125,(R Z6599 u122 122),Z2125,Z2125⟩,⟨(R u127 Z3166 127),(R Z7318 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z392,(R (R Z4520 u38 38) u102 102),Z392,Z392⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2343,(R Z6900 u122 122),Z2343,Z2343⟩,⟨Z3327,(R Z7523 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z618,(R Z4819 u90 90),Z618,Z618⟩,⟨(R Z1525 u22 22),(R (R Z5673 u38 38) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2596 49),(R Z7084 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3589,Z7693,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R (R Z5047 u76 76) u112 112),Z811,Z811⟩,⟨(R Z1918 u102 102),(R Z6159 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2927 49),(R Z7220 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z249,Z4146,Z249,Z249⟩,⟨Z1168,(R (R Z5229 u20 20) u90 90),Z1168,Z1168⟩,⟨(R u44 Z2147 44),Z6713,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3224 u122 122),Z7381,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4630,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z5517 u90 90) u112 112),Z1381,Z1381⟩,⟨(R Z2373 u38 38),(R Z6949 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3412,(R Z7544 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4869 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5729,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),(R Z7117 u122 122),(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨Z3635,Z7757,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨(R Z941 u20 20),(R Z5102 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2024,(R Z6354 u88 88),Z2024,Z2024⟩,⟨Z3018,(R Z7250 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4238 u20 20) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1259,(R Z5265 u20 20),Z1259,Z1259⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6755 u82 82),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3250 127),Z7451,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z478,(R (R (R Z4742 u38 38) u76 76) u102 102),Z478,Z478⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5556 u38 38) u90 90) u102 102),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7020,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3488,(R (R Z7566 u88 88) u122 122),Z3488,Z3488⟩⟩,⟨⟨Z705,(R (R (R Z4912 u38 38) u76 76) u102 102),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5797 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,Z7143,Z2753,Z2753⟩,⟨Z3682,(R Z7832 u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z146,Z3931,Z146,Z146⟩,⟨(R (R Z1021 u88 88) u116 116),Z5137,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u100 Z2063 100),(R Z6523 u116 116),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u124 (R (R (R Z3121 u108 108) u116 116) u122 122) 124),(R (R Z7277 u82 82) u122 122),(R u124 (R (R (R Z3121 u108 108) u116 116) u122 122) 124),(R u124 (R (R (R Z3121 u108 108) u116 116) u122 122) 124)⟩⟩,⟨⟨Z356,(R Z4419 u90 90),Z356,Z356⟩,⟨Z1295,(R (R Z5309 u20 20) u112 112),Z1295,Z1295⟩,⟨(R u44 Z2249 44),(R Z6817 u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3273 63),(R Z7502 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4777 u20 20),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,Z5607,Z1494,Z1494⟩,⟨(R u113 Z2536 113),Z7057,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3525,(R Z7627 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z722,(R Z4960 u76 76),Z722,Z722⟩,⟨Z1765,Z5842,Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R Z7177 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6063,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2883,(R (R Z7207 u82 82) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4066 u76 76) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5211 u20 20),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2135,Z6623,Z2135,Z2135⟩,⟨Z3189,Z7325,Z3189,Z3189⟩⟩,⟨⟨Z401,(R Z4538 u112 112),Z401,Z401⟩,⟨Z1355,(R (R Z5474 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2348,(R Z6907 u82 82),Z2348,Z2348⟩,⟨Z3357,(R (R Z7528 u88 88) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z622 15),(R Z4825 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),Z5692,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2609 49),(R Z7088 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3596,(R Z7704 u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5059 u20 20) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z6199 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R (R Z7226 u82 82) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4174 u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z5236 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2151 44),Z6727,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3228 u122 122),(R Z7402 u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4658 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R Z5529 u90 90),Z1392,Z1392⟩,⟨Z2393,(R Z6957 u88 88),Z2393,Z2393⟩,⟨Z3434,(R (R Z7549 u88 88) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z680,(R (R Z4873 u38 38) u102 102),Z680,Z680⟩,⟨Z1624,Z5737,Z1624,Z1624⟩,⟨(R u49 Z2707 49),Z7121,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R (R Z7767 u116 116) u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z951,(R Z5108 u90 90),Z951,Z951⟩,⟨Z2029,(R Z6373 u88 88),Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z7255 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4315 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R (R (R Z5279 u20 20) u38 38) u102 102),Z1274,Z1274⟩,⟨(R u44 Z2191 44),(R Z6793 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3254 127),Z7472,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z492,(R Z4751 u20 20),Z492,Z492⟩,⟨Z1456,(R Z5569 u90 90),Z1456,Z1456⟩,⟨(R u49 Z2510 49),(R Z7040 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3495,Z7581,Z3495,Z3495⟩⟩,⟨⟨Z709,(R (R (R Z4923 u20 20) u76 76) u90 90),Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7154,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3689,(R (R Z7850 u116 116) u122 122),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3978,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1038,(R Z5144 u112 112),Z1038,Z1038⟩,⟨Z2099,Z6543,Z2099,Z2099⟩,⟨(R u63 Z3127 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z366,Z4438,Z366,Z366⟩,⟨Z1299,(R Z5420 u90 90),Z1299,Z1299⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),(R Z6862 u122 122),(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨(R u127 Z3294 127),(R Z7510 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4781 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5622 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z7066,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3543,Z7639,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R Z5859 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),(R Z7184 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1799 100),Z5959,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2850 127),(R Z7192 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z179,Z4006,Z179,Z179⟩,⟨(R u86 Z1053 86),(R (R Z5160 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,Z6563,Z2110,Z2110⟩,⟨(R u127 Z3152 127),(R (R Z7292 u82 82) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z377,(R (R Z4478 u38 38) u102 102),Z377,Z377⟩,⟨Z1305,(R Z5430 u90 90),Z1305,Z1305⟩,⟨Z2318,(R Z6880 u122 122),Z2318,Z2318⟩,⟨Z3318,(R Z7515 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z567,Z4806,Z567,Z567⟩,⟨Z1506,(R (R Z5654 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u49 Z2548 49),Z7072,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,Z7660,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R Z6103 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z7213 u82 82) u88 88),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,(R Z5219 u20 20),Z1130,Z1130⟩,⟨(R u44 Z2140 44),Z6659,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3199,Z7360,Z3199,Z3199⟩⟩,⟨⟨Z406,(R (R Z4595 u38 38) u102 102),Z406,Z406⟩,⟨Z1364,(R (R Z5480 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2355,(R (R Z6914 u82 82) u116 116),Z2355,Z2355⟩,⟨Z3378,(R Z7535 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4840 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1546 86),(R (R Z5717 u38 38) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2635 113),Z7096,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,(R Z7727 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z5068 u20 20),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2003,(R (R Z6223 u82 82) u116 116),Z2003,Z2003⟩,⟨Z2972,(R Z7241 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4199 u20 20) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1202,(R Z5255 u20 20),Z1202,Z1202⟩,⟨Z2156,Z6737,Z2156,Z2156⟩,⟨(R u63 Z3235 63),(R (R Z7410 u88 88) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z460,(R Z4718 u112 112),Z460,Z460⟩,⟨Z1400,(R (R Z5538 u90 90) u112 112),Z1400,Z1400⟩,⟨Z2401,Z6986,Z2401,Z2401⟩,⟨Z3456,(R Z7555 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z692,Z4893,Z692,Z692⟩,⟨Z1645,(R Z5749 u112 112),Z1645,Z1645⟩,⟨(R u113 Z2733 113),Z7130,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3651,Z7792,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z966,Z5116,Z966,Z966⟩,⟨Z2050,Z6407,Z2050,Z2050⟩,⟨(R u127 Z3056 127),(R Z7268 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R Z5292 u20 20),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2230,(R (R Z6803 u88 88) u116 116),Z2230,Z2230⟩,⟨(R u127 Z3261 127),(R Z7493 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4761,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1470,(R (R Z5577 u90 90) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z7046 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3505,(R Z7596 u122 122),Z3505,Z3505⟩⟩,⟨⟨Z715,(R (R Z4931 u20 20) u76 76),Z715,Z715⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u86 Z2792 86),(R Z7162 u122 122),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z5001 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1848 100),Z5999,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2860,(R Z7200 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z188 u76 76),Z4026,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1075,Z5177,Z1075,Z1075⟩,⟨Z2116,Z6587,Z2116,Z2116⟩,⟨(R u127 Z3163 127),(R Z7313 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z383,(R (R Z4517 u38 38) u102 102),Z383,Z383⟩,⟨Z1309,(R (R Z5445 u38 38) u102 102),Z1309,Z1309⟩,⟨Z2331,Z6888,Z2331,Z2331⟩,⟨Z3324,(R Z7520 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u44 Z580 44),(R Z4814 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1513,(R Z5659 u112 112),Z1513,Z1513⟩,⟨(R u113 Z2573 113),(R Z7081 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,(R Z7685 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R Z5041 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1897,Z6143,Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R Z7217 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4134 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1153,(R (R Z5224 u20 20) u90 90),Z1153,Z1153⟩,⟨Z2144,Z6695,Z2144,Z2144⟩,⟨Z3217,Z7368,Z3217,Z3217⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1371,Z5507,Z1371,Z1371⟩,⟨Z2364,Z6936,Z2364,Z2364⟩,⟨Z3395,(R Z7539 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),(R Z4855 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7104 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3620,(R Z7751 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z5088 u90 90),Z917,Z917⟩,⟨Z2010,Z6311,Z2010,Z2010⟩,⟨(R Z2986 u60 60),(R Z7246 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4218 u20 20) u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1236,(R Z5261 u20 20),Z1236,Z1236⟩,⟨Z2180,(R Z6751 u82 82),Z2180,Z2180⟩,⟨(R u63 Z3247 63),Z7445,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z472,(R (R Z4737 u76 76) u90 90),Z472,Z472⟩,⟨(R u124 Z1427 124),(R (R (R Z5553 u38 38) u90 90) u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6999,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3464,(R (R Z7563 u88 88) u122 122),Z3464,Z3464⟩⟩,⟨⟨Z697,(R (R Z4907 u76 76) u90 90),Z697,Z697⟩,⟨(R Z1656 u88 88),(R (R (R Z5792 u38 38) u102 102) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2744 113),Z7135,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3668,(R Z7822 u122 122),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5129 u38 38) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2055 u36 36),Z6495,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z3063 127),(R Z7274 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4410 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1292,(R Z5300 u20 20),Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z6812,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3267 63),(R Z7499 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4772 u20 20),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1480,(R (R Z5589 u38 38) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2530 113),(R Z7051 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,(R Z7611 u122 122),Z3521,Z3521⟩⟩,⟨⟨Z719,(R (R Z4952 u76 76) u90 90),Z719,Z719⟩,⟨(R u100 Z1752 100),Z5825,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2806,(R Z7172 u122 122),Z2806,Z2806⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,(R Z5009 u76 76),Z758,Z758⟩,⟨(R (R u100 Z1866 100) u108 108),Z6023,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2875,(R (R Z7204 u82 82) u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z200 1),Z4046,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1122 86),(R (R Z5208 u20 20) u90 90),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2128,Z6603,Z2128,Z2128⟩,⟨Z3177,(R (R Z7319 u88 88) u122 122),Z3177,Z3177⟩⟩,⟨⟨Z394,Z4522,Z394,Z394⟩,⟨Z1349,(R Z5460 u112 112),Z1349,Z1349⟩,⟨Z2344,(R (R Z6903 u82 82) u88 88),Z2344,Z2344⟩,⟨Z3328,(R Z7524 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z619 15),(R Z4820 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u86 Z1528 86),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2597 49),(R Z7085 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3591,(R Z7694 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5051 u76 76) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z6163,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2930 49),(R Z7223 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z258,(R (R Z4154 u38 38) u102 102),Z258,Z258⟩,⟨(R Z1176 u88 88),(R (R (R Z5231 u20 20) u90 90) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2148 44),(R Z6714 u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3225 u122 122),(R Z7397 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4634 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5520 u90 90),Z1382,Z1382⟩,⟨Z2380,(R Z6952 u88 88),Z2380,Z2380⟩,⟨Z3417,(R (R Z7545 u88 88) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4870 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5732,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,Z7118,Z2700,Z2700⟩,⟨Z3637,(R Z7758 u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z948,(R Z5103 u90 90),Z948,Z948⟩,⟨Z2025,(R Z6359 u88 88),Z2025,Z2025⟩,⟨(R u63 Z3030 63),(R Z7251 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4242 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1260,(R Z5267 u20 20),Z1260,Z1260⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6760 u82 82),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3251 127),Z7453,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z481,(R Z4744 u76 76),Z481,Z481⟩,⟨Z1447,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1447,Z1447⟩,⟨(R u44 Z2465 44),(R Z7037 u82 82),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3489,Z7567,Z3489,Z3489⟩⟩,⟨⟨Z706,(R (R Z4917 u76 76) u112 112),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5798 u38 38) u102 102) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R Z7144 u122 122),Z2755,Z2755⟩,⟨Z3684,(R Z7839 u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z152,Z3943,Z152,Z152⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5139 u38 38) u102 102),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u100 Z2075 100),Z6527,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u124 (R (R Z3122 u108 108) u116 116) 124),(R Z7279 u82 82),(R u124 (R (R Z3122 u108 108) u116 116) 124),(R u124 (R (R Z3122 u108 108) u116 116) 124)⟩⟩,⟨⟨Z359,Z4422,Z359,Z359⟩,⟨Z1296,(R Z5311 u20 20),Z1296,Z1296⟩,⟨(R u44 Z2255 44),Z6829,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3274 63),(R Z7503 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4778 u20 20),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1495,(R (R Z5618 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z7058,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R Z7629 u122 122),Z3536,Z3536⟩⟩,⟨⟨Z723,(R Z4963 u76 76),Z723,Z723⟩,⟨(R Z1786 u36 36),(R Z5847 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),(R Z7178 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6067,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2884,(R (R Z7208 u82 82) u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z213 1),(R Z4070 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R (R Z5213 u20 20) u38 38) u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2136,Z6631,Z2136,Z2136⟩,⟨Z3194,(R Z7331 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R Z402 u88 88),Z4542,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1356,(R (R Z5475 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2349,(R Z6908 u82 82),Z2349,Z2349⟩,⟨Z3359,(R Z7529 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z630 15),Z4827,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1536,(R Z5694 u112 112),Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R Z7091 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3598,Z7714,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5061 u20 20),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z6203 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z7227 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4186,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R (R (R Z5238 u20 20) u38 38) u102 102),Z1181,Z1181⟩,⟨(R u44 Z2152 44),(R Z6730 u122 122),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3229 u122 122),(R Z7403 u88 88),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4678 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R Z5531 u90 90),Z1393,Z1393⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6958 u88 88) u122 122),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3437,(R Z7550 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z688,(R (R Z4875 u38 38) u102 102),Z688,Z688⟩,⟨Z1627,(R Z5739 u112 112),Z1627,Z1627⟩,⟨(R u49 Z2719 49),Z7124,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,(R Z7768 u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R Z5110 u90 90),Z960,Z960⟩,⟨Z2030,(R Z6375 u88 88),Z2030,Z2030⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7256 u82 82) u122 122),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4334 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,(R (R (R Z5280 u20 20) u38 38) u102 102),Z1277,Z1277⟩,⟨(R u44 Z2197 44),(R Z6795 u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3257 127),(R Z7489 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z503,(R Z4754 u90 90),Z503,Z503⟩,⟨Z1464,(R Z5571 u90 90),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R Z7042 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3496,Z7584,Z3496,Z3496⟩⟩,⟨⟨Z711,(R (R Z4925 u20 20) u76 76),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5804 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7155 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3690,(R Z7851 u122 122),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z3982 u20 20),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1046 u22 22),Z5145,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,Z6547,Z2104,Z2104⟩,⟨(R u63 Z3128 63),(R Z7288 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z369,Z4446,Z369,Z369⟩,⟨Z1301,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1301,Z1301⟩,⟨Z2295,Z6865,Z2295,Z2295⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7511 u88 88) u122 122),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4783 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z5624 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z7067 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3547,(R Z7642 u122 122),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4972 u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,Z5861,Z1791,Z1791⟩,⟨(R u127 Z2841 127),(R Z7186 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3745,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R Z4991 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1800 100),(R Z5975 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2852 127),(R Z7195 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4014 u38 38) u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 Z1057 86),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2112,(R Z6567 u122 122),Z2112,Z2112⟩,⟨(R u127 Z3153 127),(R Z7307 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z378,Z4482,Z378,Z378⟩,⟨Z1306,Z5432,Z1306,Z1306⟩,⟨Z2319,(R Z6883 u122 122),Z2319,Z2319⟩,⟨Z3320,(R Z7516 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z573,Z4807,Z573,Z573⟩,⟨Z1507,Z5656,Z1507,Z1507⟩,⟨(R u49 Z2549 49),Z7074,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3572,Z7665,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R Z5033 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),Z6131,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R (R Z7214 u82 82) u88 88) u122 122),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1136,(R Z5221 u20 20),Z1136,Z1136⟩,⟨Z2141,(R Z6663 u116 116),Z2141,Z2141⟩,⟨Z3200,(R Z7361 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4600 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z5491,Z1366,Z1366⟩,⟨Z2358,(R Z6915 u82 82),Z2358,Z2358⟩,⟨Z3380,(R (R Z7536 u88 88) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4850 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),(R (R Z5718 u38 38) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2636 113),Z7097,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,(R Z7729 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5069 u20 20) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2004,(R Z6227 u82 82),Z2004,Z2004⟩,⟨Z2975,(R Z7242 u82 82),Z2975,Z2975⟩⟩,⟨⟨Z284,(R Z4206 u20 20),Z284,Z284⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5257 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2167,Z6738,Z2167,Z2167⟩,⟨(R u63 Z3237 63),Z7412,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z465,(R Z4733 u76 76),Z465,Z465⟩,⟨Z1406,(R Z5539 u90 90),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6993,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3458,(R (R Z7556 u88 88) u122 122),Z3458,Z3458⟩⟩,⟨⟨Z694,(R Z4898 u112 112),Z694,Z694⟩,⟨(R Z1653 u88 88),Z5751,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2738 113),Z7131,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R Z7793 u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,(R (R Z5118 u38 38) u102 102),Z967,Z967⟩,⟨(R (R Z2051 u36 36) u38 38),Z6411,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),(R (R Z7269 u82 82) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4390 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R (R Z5294 u20 20) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2236 u108 108),(R Z6804 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7494 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4767,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1471,(R (R Z5581 u90 90) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z7047 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3506,Z7601,Z3506,Z3506⟩⟩,⟨⟨Z716,(R (R (R Z4933 u20 20) u76 76) u112 112),Z716,Z716⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5813 u38 38) u102 102) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u86 Z2794 86),(R Z7169 u122 122),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1851 100),Z6007,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2862,(R (R Z7201 u82 82) u122 122),Z2862,Z2862⟩⟩,⟨⟨Z194,Z4030,Z194,Z194⟩,⟨(R u86 Z1110 86),(R Z5179 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2121,(R Z6591 u116 116),Z2121,Z2121⟩,⟨(R u127 Z3164 127),(R Z7316 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z386,(R (R Z4518 u38 38) u102 102),Z386,Z386⟩,⟨Z1311,(R (R Z5455 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2339,Z6891,Z2339,Z2339⟩,⟨Z3325,(R (R Z7521 u88 88) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u44 Z585 44),(R Z4815 u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1516,Z5660,Z1516,Z1516⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z7082 u88 88),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,⟨Z3579,(R Z7687 u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z35,Z35⟩,⟨(R u79 Z792 79),(R (R Z5043 u76 76) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,Z6147,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z7218 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,Z4138,Z244,Z244⟩,⟨Z1154,(R (R (R (R Z5226 u20 20) u38 38) u90 90) u102 102),Z1154,Z1154⟩,⟨Z2145,(R Z6703 u116 116),Z2145,Z2145⟩,⟨Z3218,Z7370,Z3218,Z3218⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4610 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,(R Z5509 u90 90),Z1375,Z1375⟩,⟨(R Z2369 u38 38),(R Z6946 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3397,(R Z7542 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z657 79),Z4858,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5722 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),Z7105,(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3632,Z7752,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R (R Z5093 u38 38) u102 102),Z935,Z935⟩,⟨Z2013,Z6323,Z2013,Z2013⟩,⟨(R Z2989 u60 60),(R (R Z7247 u82 82) u122 122),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4219 u20 20) u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1241,(R Z5262 u20 20),Z1241,Z1241⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6753 u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3248 127),Z7446,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z475,(R Z4738 u76 76),Z475,Z475⟩,⟨(R u124 Z1429 124),(R (R (R Z5554 u38 38) u90 90) u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7000 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3465,(R (R Z7564 u88 88) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z702,(R Z4908 u76 76),Z702,Z702⟩,⟨(R Z1657 u88 88),(R (R Z5793 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),(R Z7136 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,Z7828,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,(R Z3907 u20 20),Z139,Z139⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5131,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6507,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u124 (R (R (R Z3118 u108 108) u116 116) u122 122) 124),(R (R Z7275 u82 82) u116 116),(R u124 (R (R (R Z3118 u108 108) u116 116) u122 122) 124),(R u124 (R (R (R Z3118 u108 108) u116 116) u122 122) 124)⟩⟩,⟨⟨Z349,(R Z4417 u90 90),Z349,Z349⟩,⟨Z1293,(R Z5302 u20 20),Z1293,Z1293⟩,⟨(R u44 Z2243 44),Z6814,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3268 63),(R (R Z7500 u88 88) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4773 u20 20),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1482,(R (R Z5599 u38 38) u102 102),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R (R Z7052 u82 82) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3522,(R Z7615 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z720,(R Z4955 u76 76),Z720,Z720⟩,⟨(R u100 Z1753 100),(R Z5839 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u63 Z2808 63),(R (R Z7174 u82 82) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z5011 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6027 u122 122),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2878,(R (R Z7205 u82 82) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z201 1),(R Z4050 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5209 u20 20),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2133,Z6615,Z2133,Z2133⟩,⟨Z3183,Z7321,Z3183,Z3183⟩⟩,⟨⟨Z397,Z4530,Z397,Z397⟩,⟨Z1350,Z5463,Z1350,Z1350⟩,⟨Z2345,(R Z6904 u82 82),Z2345,Z2345⟩,⟨Z3351,(R Z7525 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4822 u90 90) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1529,(R (R Z5677 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2598 49),(R Z7086 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3593,(R Z7696 u122 122),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5055 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6166 u122 122),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4158,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5232 u20 20) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2149 44),Z6718,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3226 u122 122),(R Z7400 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4638,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1389,Z1389⟩,⟨Z2381,(R Z6955 u88 88),Z2381,Z2381⟩,⟨Z3418,(R Z7546 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z669,(R (R Z4871 u38 38) u102 102),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5734 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2705 49),Z7119,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3639,(R Z7765 u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,(R Z5104 u90 90),Z949,Z949⟩,⟨Z2027,(R Z6361 u88 88),Z2027,Z2027⟩,⟨(R u63 Z3031 63),(R Z7253 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4250 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1261,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1261,Z1261⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6763 u82 82) u122 122),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3252 127),Z7461,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z483,(R (R Z4747 u76 76) u112 112),Z483,Z483⟩,⟨Z1452,(R Z5566 u90 90),Z1452,Z1452⟩,⟨Z2478,(R Z7038 u82 82),Z2478,Z2478⟩,⟨Z3491,(R Z7577 u122 122),Z3491,Z3491⟩⟩,⟨⟨Z707,(R Z4918 u76 76),Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5799 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2764,Z7150,Z2764,Z2764⟩,⟨Z3686,(R Z7842 u122 122),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3959 u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1023,Z5141,Z1023,Z1023⟩,⟨(R (R Z2080 u102 102) u112 112),Z6535,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u124 (R (R (R Z3123 u108 108) u116 116) u122 122) 124),(R Z7281 u82 82),(R u124 (R (R (R Z3123 u108 108) u116 116) u122 122) 124),(R u124 (R (R (R Z3123 u108 108) u116 116) u122 122) 124)⟩⟩,⟨⟨Z360,Z4426,Z360,Z360⟩,⟨Z1297,(R Z5418 u90 90),Z1297,Z1297⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6835,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7505 u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4779 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R (R Z5619 u38 38) u102 102),Z1496,Z1496⟩,⟨Z2541,Z7060,Z2541,Z2541⟩,⟨Z3538,(R (R Z7631 u116 116) u122 122),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4967 u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1787 u36 36),(R Z5849 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2824 63),(R Z7181 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z6087,Z1871,Z1871⟩,⟨Z2885,(R (R Z7209 u82 82) u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z221 65),(R Z4078 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5215 u20 20),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u44 Z2137 44),Z6639,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3195,Z7343,Z3195,Z3195⟩⟩,⟨⟨(R Z403 u88 88),Z4550,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1361,(R (R Z5476 u38 38) u102 102),Z1361,Z1361⟩,⟨Z2351,(R Z6910 u82 82),Z2351,Z2351⟩,⟨Z3372,(R (R Z7530 u88 88) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4829 u38 38) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u86 Z1540 86),Z5695,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2632 113),(R (R Z7092 u88 88) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R Z7715 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5062 u20 20),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,(R Z6207 u82 82),Z1978,Z1978⟩,⟨(R u113 Z2956 113),(R (R Z7237 u82 82) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4194 u20 20),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1190,(R Z5244 u20 20),Z1190,Z1190⟩,⟨Z2153,(R Z6731 u82 82),Z2153,Z2153⟩,⟨(R u63 Z3232 63),(R Z7404 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4694 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1394,Z1394⟩,⟨(R Z2397 u112 112),Z6961,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3451,(R (R Z7551 u88 88) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z689,Z4886,Z689,Z689⟩,⟨Z1629,Z5740,Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R Z7125 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,Z7769,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,(R (R Z5111 u90 90) u112 112),Z961,Z961⟩,⟨Z2038,(R (R Z6391 u88 88) u116 116),Z2038,Z2038⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7261 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4370 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,(R (R (R (R Z5281 u20 20) u38 38) u102 102) u112 112),Z1280,Z1280⟩,⟨(R u44 Z2198 44),(R Z6796 u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3258 127),(R Z7490 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4756,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1465,(R (R Z5573 u90 90) u112 112),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z7043 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3498,(R Z7587 u122 122),Z3498,Z3498⟩⟩,⟨⟨Z712,(R (R Z4926 u20 20) u76 76),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7156,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3691,(R (R Z7852 u116 116) u122 122),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z173,(R Z3994 u90 90),Z173,Z173⟩,⟨(R Z1048 u22 22),Z5147,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2107,Z6555,Z2107,Z2107⟩,⟨(R u63 Z3136 63),(R (R Z7289 u82 82) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z372,(R Z4454 u112 112),Z372,Z372⟩,⟨Z1302,(R Z5424 u90 90),Z1302,Z1302⟩,⟨Z2300,(R Z6873 u122 122),Z2300,Z2300⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7512 u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4799 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,Z5629,Z1501,Z1501⟩,⟨(R u49 Z2545 49),(R Z7068 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3551,(R Z7651 u122 122),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1796 100),(R Z5863 u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2846 127),(R (R Z7188 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27630 ok27630)
