import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s34706 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 108856349163556) (lf 57349)) (node (lf 10773348921001831055364) (lf 12214255640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107553867) (lf 1080977167783559246) (lf 6107553867) (lf 6107553867)) (node (lf 16040943823) (lf 1004411581171810364) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3277173) (lf 909828284765110320) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 131951865233436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852433491) (lf 14966128648) (lf 7852433491) (lf 7852433491)) (node (lf 16712130803) (lf 129749620613212) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 786467) (lf 8707746011679214305340) (lf 12013723795)) (node (lf 101717107957927) (lf 9298086847040151207976) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331803290) (lf 909832138022010900) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606910140) (lf 103360267517960) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537319477269) (lf 9150368766067990708240) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423205656265465914) (lf 116561118134336) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852564517) (lf 1099000915765919782) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 1062926485121990668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3408207) (lf 103360267517988) (lf 1335435)) (node (lf 127004935774343) (lf 1135009369000722456) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315628107) (lf 1117010363385905238) (lf 7315628107) (lf 7315628107)) (node (lf 140753663541484) (lf 1062957277017636932) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940485) (lf 3539327) (lf 909835981346619440) (lf 9731940485)) (node (lf 25841409253391) (lf 9150539909450900865052) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045589) (lf 122604942131212) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131065) (lf 882782497342062600) (lf 8121131065) (lf 8121131065))) (node (node (lf 117108525670547) (lf 1080966176089964602) (lf 8707773037675025088580) (lf 117108525670547)) (node (lf 31339772715033) (lf 9150666016837537234984) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 91265840758820) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 666609713080860684) (lf 2056431) (lf 2056431))) (node (node (lf 6936696433977169445004) (lf 9150449830861283524624) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516151) (lf 119861129461846) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1099000916034355242) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 81370840170516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 1099008059235991588) (lf 13221666949)) (node (lf 57727649128487) (lf 981902372551442456) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714439) (lf 105013292728328) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 122608834904134) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 10940022812) (lf 1099008059235991600) (lf 13892706443)) (node (lf 35737416622097) (lf 8855220874082240544808) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038389123694614) (lf 1004418175020449804) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599019) (lf 103358119837704) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 138549404860512) (lf 111057654480970) (lf 14429642899)) (node (lf 1116998273120780456) (lf 9150449847353957941294) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 827459) (lf 108858027065380) (lf 827459) (lf 827459)) (node (lf 8658034785) (lf 828739301008605196) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 756690501989793816) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151776) (lf 9298023804341949300790) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846266603) (lf 12818645040) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 846758099980615700) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3228003) (lf 846770192460939306) (lf 9739988966106397196292)) (node (lf 12349415590) (lf 7822176177757792567324) (lf 12349415590) (lf 12349415590)) (node (lf 120410953392339) (lf 107764957872136) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 1098989372571549770) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715085) (lf 92369916264488) (lf 882806688208945208) (lf 10805715085)) (node (lf 837769598262853778) (lf 819747497601056808) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120868889) (lf 747678908379611156) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672658419804) (lf 108856349163528) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959660571) (lf 6420223621556246741008) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 9298239972726016966702) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 134148203995172) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 7231970430594467725324) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 927833887449874456) (lf 4362346513) (lf 4362346513)) (node (lf 56630687948871) (lf 9150548936441364922432) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484331) (lf 97863514972210) (lf 16980484331) (lf 16980484331)) (node (lf 3522871) (lf 81370840530964) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 6979715108) (lf 155655)) (node (lf 30239724216359) (lf 14227767320) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 8855401042256591503444) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 909834889686761540) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3449251) (lf 1098979471933243440) (lf 1155085)) (node (lf 15906349197) (lf 7822239228152575868956) (lf 15906349197) (lf 15906349197)) (node (lf 51132995624981) (lf 134153237331976) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 129757338239080) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 16643981347) (lf 909830484996472892) (lf 14161436819)) (node (lf 135802102669479) (lf 9150539916047970631720) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 1004418175557320724) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 107758314094600) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 105562780467216) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 131954281152576) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547845) (lf 882810541734133802) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 846758097832935444) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3162451) (lf 107759119400996) (lf 872488965)) (node (lf 127005875298439) (lf 1080969471201902616) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241689613) (lf 1080983764853325914) (lf 6241689613) (lf 6241689613)) (node (lf 7852679251) (lf 1098986069003329604) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1062958370958917680) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 9298122869240100470812) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319253) (lf 828739303625916428) (lf 134704470319253) (lf 134704470319253)) (node (lf 140754200477940) (lf 1062926485121237000) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 116558702747794) (lf 105564055797824) (lf 107759119597636) (lf 116558702747794)) (node (lf 66524816023593) (lf 102266258800686) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 12818186276) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 666609717644263436) (lf 2023647) (lf 2023647))) (node (node (lf 846763051944411276) (lf 8855391997673941401616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564855) (lf 138552827412566) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 107764957872176) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 801722103706828820) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 846767993437683750) (lf 4764803079)) (node (lf 31339370061861) (lf 1135024762163740696) (lf 31339370061861) (lf 31339370061861)) (node (lf 1974479) (lf 6375637000) (lf 1974479) (lf 1974479)) (node (lf 68727329415253) (lf 1098987168514957382) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7600842263877932630150) (lf 927831143905607708) (lf 891810588928819250) (lf 7600842263877932630150)) (node (lf 62126769446953) (lf 102265856147496) (lf 62126769446953) (lf 62126769446953)) (node (lf 999917328870719638) (lf 76972793782284) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 6979616776) (lf 16846315707) (lf 16846315707))) (node (node (lf 963870385950048390) (lf 783705503086870544) (lf 1098989367538286666) (lf 963870385950048390)) (node (lf 33539064487963) (lf 8855392014166615818286) (lf 33539064487963) (lf 33539064487963)) (node (lf 843811) (lf 122609103093796) (lf 843811) (lf 843811)) (node (lf 8657838145) (lf 909804095509233676) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 864776894657298456) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 9298023806540972556346) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 129757338239024) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 7453367392674450538516) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740061028098951421956) (lf 3211625) (lf 6936777505910978658346) (lf 9740061028098951421956)) (node (lf 1400875) (lf 9150341751067296202780) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 108858027065352) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 115455097012306) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1812111379) (lf 11677319203) (lf 891813887463702584) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 7896044225443127574568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248285167640) (lf 860285395295158292) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 114852565098911132447113276) (lf 6979715080) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537361555) (lf 7822176171160722800656) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 116560447045686) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 122606686961702) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 882782499758440460) (lf 3350935) (lf 3350935))) (node (node (lf 12953329821) (lf 92365419511832) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 1116998268757999680) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484325) (lf 860290895269298232) (lf 16980484325) (lf 16980484325)) (node (lf 3522875) (lf 1098959680724336660) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 97862709297188) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 16107044888) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053962173398212802) (lf 1080980466318442580) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722695729) (lf 945863680263340100) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15944059559941) (lf 3416479) (lf 1062952873400696880) (lf 15944059559941)) (node (lf 129754989936780) (lf 7822284264148849655836) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241820741) (lf 666609717040283660) (lf 6241820741) (lf 6241820741)) (node (lf 16577650871) (lf 1099008059235991647) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496389) (lf 16912449571) (lf 103361073086524) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 8855401018067335692328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 105013293416468) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 111057654333448) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 131951059927056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559197) (lf 13825212494) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 1004411579963850794) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 6936723450620822208532) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3342675) (lf 111057654333476) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 113256140750872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495254456089526284) (lf 1135039055815114848) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7718199347) (lf 945864786217418822) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 963859940119330832) (lf 1062960569982206000) (lf 5301739535)) (node (lf 855780147877691534) (lf 1134992876326617116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134154714497172) (lf 891817738975625228) (lf 134154714497172) (lf 134154714497172)) (node (lf 140754200477880) (lf 846758097832804360) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237015) (lf 113260637192270) (lf 1098986069003403332) (lf 1237015)) (node (lf 106115288719529) (lf 11677728814) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 97862910623780) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 882782497342259212) (lf 1827007) (lf 1827007))) (node (node (lf 188431) (lf 9150548910053085855760) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 138553095848026) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004648) (lf 108858027065392) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227943) (lf 7453313349478921994260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 7231952430489609371686) (lf 11208417415)) (node (lf 57728185999397) (lf 131948912312344) (lf 57728185999397) (lf 57728185999397)) (node (lf 16107815056) (lf 122606955347976) (lf 16107815056) (lf 16107815056)) (node (lf 13724936103172250681444) (lf 111063492952138) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 26939175837705) (lf 1134996726765027356) (lf 97863514947634) (lf 26939175837705)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 1062926485121916940) (lf 6510272597) (lf 6510272597)) (node (lf 9298289549712696230074) (lf 828753594659684360) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143619751945) (lf 963849490866044944) (lf 1062964968028962898) (lf 18143619751945)) (node (lf 67623924949035) (lf 8855401021365870575662) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 12818546724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 1062926485121531916) (lf 17249018097) (lf 17249018097))) (node (node (lf 1318945) (lf 981870486713761816) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 9298086860234290741312) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 882803389875388466) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 8707745989688981749780) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885902347) (lf 3244397) (lf 846774590507466800) (lf 2885902347)) (node (lf 10994736874783047434250) (lf 9297942725255005323292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056162730178) (lf 115461539381256) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 122609640210514) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570224147) (lf 864786790463569966) (lf 9002920936257845018680) (lf 5570224147)) (node (lf 65424767508519) (lf 7822284270745919422504) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357961242) (lf 828743701672427540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 1062947375842476040) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627475) (lf 9150341744470226436112) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 138550679928886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 1004406082137194534) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 891789699013197836) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 11677319192) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 9298276011418640646208) (lf 13893165191) (lf 13893165191)) (node (lf 7584211047) (lf 1004411580903374904) (lf 7584211047) (lf 7584211047)) (node (lf 3408193) (lf 846767993437601828) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 101162049536036) (lf 1138823)) (node (lf 96218610196615) (lf 1116992771199516696) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 981902372954128470) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209264) (lf 122608700588100) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 86321394720907) (lf 3383707) (lf 107758314094640) (lf 86321394720907)) (node (lf 26941189349415) (lf 7822347314543632957468) (lf 26941189349415) (lf 26941189349415)) (node (lf 5704818709) (lf 122604942032908) (lf 5704818709) (lf 5704818709)) (node (lf 70926621122665) (lf 747674506507681800) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981046451145187346) (lf 100066497658934) (lf 1098981670956892220) (lf 10182981046451145187346)) (node (lf 1515577) (lf 9298140890235679752232) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1062930883168428052) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 134148203970568) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 7822284257551779889168) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 14227865684) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7986798663) (lf 1004418177033715754) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 846758097833033748) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 129749620588580) (lf 4630683653)) (node (lf 31338833174565) (lf 116554675683352) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879339913230) (lf 12818645087) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662515) (lf 108858027245638) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 92369915805720) (lf 129749620588592) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 6862972514117985091624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 909804096918732812) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1098959680723648520) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 1080981569252753494) (lf 1062958370959097926) (lf 5838675991)) (node (lf 105565532897448) (lf 7822284274044454305838) (lf 105565532897448) (lf 105565532897448)) (node (lf 12987084341976450695200) (lf 107764957872164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 1062926485121433612) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 1116971880478933008) (lf 1319055) (lf 1319055)) (node (lf 141300197728441) (lf 136355548954736) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742795) (lf 115461539381296) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 8707691946493453205524) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 909818391173873702) (lf 13745036271623)) (node (lf 57727649128457) (lf 1135039055815114776) (lf 57727649128457) (lf 57727649128457)) (node (lf 102157552558725185994768402) (lf 105015306240008) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936103172250566740) (lf 111057654505546) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10035244966473436872716) (lf 819747502097350696) (lf 846777891995222072) (lf 10035244966473436872716)) (node (lf 11289920813158002606098) (lf 136350717116456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510272537) (lf 1099000914021089292) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366109) (lf 97859890708488) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214797321) (lf 1134986279256260624) (lf 1099008059235991656) (lf 2214797321)) (node (lf 103916399648939) (lf 1080959575597514798) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 6980100132) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7453313345080875483148) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 783718697226534936) (lf 6509830173) (lf 6509830173)) (node (lf 15369674949) (lf 9150539929242110165056) (lf 15369674949) (lf 15369674949)) (node (lf 8389533805) (lf 909832140035276850) (lf 8389533805) (lf 8389533805)) (node (lf 3309875) (lf 909808495569223700) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476770955) (lf 3482023) (lf 1062947375842476080) (lf 11476770955)) (node (lf 15772016811) (lf 116558702215196) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056095482002) (lf 6376095752) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 6980075583) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 12483584058) (lf 9003074058645175894072) (lf 10134659219)) (node (lf 65424633258007) (lf 9150449844055423057960) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407790235) (lf 1004410478975811604) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104664527037) (lf 101162049536008) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698373275) (lf 7822203192758487072784) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 131953878499386) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 1004418176765280294) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 945832894541742092) (lf 3408145) (lf 3408145))) (node (node (lf 1400995) (lf 95663954444312) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 9150548944137946316878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 105015709335608) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 93464662720548) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 111055640854564) (lf 90117)) (node (lf 10773348921001831055364) (lf 12482723864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7181295691) (lf 1117005965339394126) (lf 7181295691) (lf 7181295691)) (node (lf 16040943791) (lf 105015977672764) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3309941) (lf 101161244229680) (lf 13624369291)) (node (lf 12684976269) (lf 136349911810076) (lf 12684976269) (lf 12684976269)) (node (lf 5704933397) (lf 129755190755336) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 134148203995228) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1335392) (lf 9002893916859104002108) (lf 14161207443)) (node (lf 101717107957911) (lf 7896161319033439420456) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 1004413777510744084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 103361072824328) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537050976269) (lf 9297942718657935556624) (lf 33537050976269) (lf 33537050976269)) (node (lf 1423205656064114716) (lf 117660629778496) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 6778560549) (lf 93464864096298) (lf 6778560549) (lf 6778560549)) (node (lf 3195157) (lf 1098955282677825548) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3457359) (lf 103361072824356) (lf 1335443)) (node (lf 100617059360903) (lf 954868679756480536) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241738765) (lf 1135024762163822678) (lf 6241738765) (lf 6241738765)) (node (lf 1990771) (lf 1062957271447494724) (lf 1990771) (lf 1990771))) (node (node (lf 10537279629) (lf 734172510832263184) (lf 945864778902454320) (lf 10537279629)) (node (lf 61026049810471) (lf 9298113862040845713436) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 860285394758287372) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121032761) (lf 909804095508938760) (lf 8121032761) (lf 8121032761))) (node (node (lf 117108525670533) (lf 927847087293972544) (lf 9002920942854914785348) (lf 117108525670533)) (node (lf 66524279136297) (lf 9298239969427482083368) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 122606686879780) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 666609713886167052) (lf 2056415) (lf 2056415))) (node (node (lf 720662262378037388) (lf 9298023783451228373008) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516143) (lf 14362083414) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 105015306240048) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 1062930883168043028) (lf 3195173) (lf 3195173)))) (node (node (node (lf 107762072780933) (lf 3473755) (lf 765703199339659302) (lf 107762072780933)) (node (lf 31338833174537) (lf 117654187327512) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893165199) (lf 81370235961352) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 1062958370959122502) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 7231970451485188653106) (lf 11745222791)) (node (lf 62126769446959) (lf 9150368779262130241576) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804116164807) (lf 105012756447244) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 107756703219720) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 1117024659922944112) (lf 1062960569982353482) (lf 12282159239)) (node (lf 136352328261800) (lf 9298023799943902789678) (lf 136352328261800) (lf 136352328261800)) (node (lf 876647) (lf 122608834625572) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 846753699786522636) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 783712100156669976) (lf 1564827) (lf 1564827)) (node (lf 1153027620231119008) (lf 954863183003811894) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726091) (lf 6980100144) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 846758100785922068) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 891806189405732906) (lf 9740061023700435124228)) (node (lf 1384614) (lf 7895963154052764991516) (lf 1384614) (lf 1384614)) (node (lf 133605092925651) (lf 107758515421192) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 1098989367538212938) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87970662170764) (lf 1080956280485314600) (lf 882806689014251576) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 9150404808059149271080) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120967193) (lf 1004393986301149204) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658419772) (lf 111055640854536) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107144219) (lf 92368640737296) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 102266795671606) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 134155384815652) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 846753702739410956) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 954855485616750616) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504854511682) (lf 9298122889031309770816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091621) (lf 1062954527366152242) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178809) (lf 1062930883168403476) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 129749620228132) (lf 155659)) (node (lf 30239724199943) (lf 14362001432) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 9150548947436481200212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 909834883244310596) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559947) (lf 3187075) (lf 882808885621522480) (lf 15944059559947)) (node (lf 12617859212) (lf 9297978754052024352796) (lf 12617859212) (lf 12617859212)) (node (lf 64327135158341) (lf 134148203995144) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 134153237332072) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 16644333688) (lf 909830485801779260) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9298113868637915480104) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 105013293318164) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 107759119400968) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 116557896908816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 136352327729216) (lf 12685107357) (lf 12685107357)) (node (lf 134156258156740) (lf 882798991828877354) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424537) (lf 81370034765844) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 1062957271447273508) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 1116998268757737496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315431437) (lf 1117012562409160794) (lf 7315431437) (lf 7315431437)) (node (lf 7852679219) (lf 1099000917779185732) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973579) (lf 864780748316999696) (lf 1098987168514752560) (lf 1140973579)) (node (lf 91277957943849737030778894) (lf 981870487116922908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470204565) (lf 882810539720867852) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284664) (lf 81366276538376) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558232961156) (lf 1080969474624847936) (lf 1062957271447470148) (lf 116558232961156)) (node (lf 66524816023577) (lf 105564793733166) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 6375735332) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 747674506507878412) (lf 2023615) (lf 2023615))) (node (node (lf 846764701413179532) (lf 9150539902853831098384) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564847) (lf 14630518874) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 107758515421232) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 6936804515414115024916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3342685) (lf 91265639514150) (lf 4765048839)) (node (lf 26940786647049) (lf 119853210615832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695889) (lf 14965571592) (lf 1695889) (lf 1695889)) (node (lf 68727597867109) (lf 1099000917913403462) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1187857) (lf 981874339434151964) (lf 7748542335944778924082) (lf 1187857)) (node (lf 62125695639569) (lf 105564391079976) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568553951382) (lf 105012756545548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 129749620129800) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910037) (lf 9663873040) (lf 115455700992082) (lf 1677910037)) (node (lf 33539064422427) (lf 9150539919346505515054) (lf 33539064422427) (lf 33539064422427)) (node (lf 942187) (lf 115461539381284) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 945832893065068556) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 927827290380009496) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 9298113878533520130106) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 134153237332016) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 7748515297854340235284) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1138699) (lf 3260777) (lf 846770194608521258) (lf 1138699)) (node (lf 32438747488267) (lf 9297915703657241051164) (lf 32438747488267) (lf 32438747488267)) (node (lf 133604958691475) (lf 122608834625544) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863588) (lf 122609640112210) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 11678277678) (lf 909828285973217336) (lf 3422724115)) (node (lf 1499191) (lf 837761896110571560) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272664) (lf 801722103908155412) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 114852675792886373586534460) (lf 129749620228104) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361547) (lf 7895963147455695224848) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 12214599734) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 8707745985290935238668) (lf 3178761) (lf 3178761))) (node (node (lf 12953329809) (lf 1080956277062172696) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 1135012667535917120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399416036) (lf 882810542673657912) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277117) (lf 9003074038853966594068) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 846777889042399268) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 16643981336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 1117009263874277460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 1004418178778546244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140957189) (lf 3506557) (lf 1098981670956531760) (lf 1140957189)) (node (lf 129754989936780) (lf 864776896805077020) (lf 129754989936780) (lf 129754989936780)) (node (lf 7852499029) (lf 1004384090159480844) (lf 7852499029) (lf 7852499029)) (node (lf 9150697582724241866934) (lf 1099008066416705644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190542357) (lf 16912769148) (lf 1062952873400959036) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 9150548923247225389096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 81370840555540) (lf 6510321749) (lf 6510321749)) (node (lf 115457138689183988937637950) (lf 1062960569982205960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 136349106503696) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123837) (lf 136353267253326) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 909832139498405930) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 765693303735009300) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 1062960569982205988) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1117005965339246616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495254456089477132) (lf 1135043453861691488) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16577896691) (lf 945864779774967878) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 981874338628845584) (lf 115455700910128) (lf 5301723147)) (node (lf 1071961176664260774) (lf 9298239962830412316700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098995421161226388) (lf 891789698409218060) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754200461496) (lf 882786895388639240) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1677910035) (lf 1135020366734786638) (lf 909835982554611782) (lf 1677910035)) (node (lf 136902151184567) (lf 131953073193006) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 105015708942372) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 909804095509135372) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 981863890047156240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288176160) (lf 16107044960) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196226605860044840) (lf 122608834625584) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309863) (lf 7748461254658811691028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 828753597881057318) (lf 13355901063)) (node (lf 57727112224777) (lf 136347495694360) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 12818186248) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681428) (lf 111057050501194) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 26940249612297) (lf 783718705078321192) (lf 1062947375842820146) (lf 26940249612297)) (node (lf 32439284424723) (lf 119858042454056) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120885333) (lf 1062972117002059788) (lf 8120885333) (lf 8120885333)) (node (lf 2072701) (lf 91265639432200) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 79171279847440) (lf 129749620686940) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 9150548926545760272430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 6376095780) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 1098955282677366796) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830105) (lf 85768349646872) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 7896161332227578953792) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 1004410480989077554) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195187) (lf 9002893894868871446548) (lf 3195187) (lf 3195187)))) (node (node (node (lf 5033517067) (lf 3285391) (lf 882803388063301680) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 100066027552796) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8043744303020015894674) (lf 115455096930312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982748884) (lf 1062972121699680338) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3422773267) (lf 1116988376039227438) (lf 101162049830968) (lf 3422773267)) (node (lf 65424767508503) (lf 7896071247040891846696) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608357357895706) (lf 860290892853379092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719085) (lf 846777889042399240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111123) (lf 9297915697060171284496) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 105565599039546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 1004410480183771174) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 909804096717406220) (lf 3326217) (lf 3326217))) (node (node (lf 352291) (lf 864786790262095896) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 954876377143345230) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 909832140437930040) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 91265639432228) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1098979471933243428) (lf 1204359)) (node (lf 127005338443943) (lf 1135007169977434136) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241738821) (lf 9150566962934502342742) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132188991536) (lf 107764958167108) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 9731940491) (lf 3408255) (lf 107759119401008) (lf 9731940491)) (node (lf 26941189349391) (lf 927827291588378652) (lf 26941189349391) (lf 26941189349391)) (node (lf 7852433429) (lf 1004393985764278284) (lf 7852433429) (lf 7852433429)) (node (lf 8658034805) (lf 76969035268104) (lf 8658034805) (lf 8658034805))) (node (node (lf 10182981044251920580612) (lf 1080963977066709046) (lf 891820484533469252) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 1080956277062631464) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 1062972117538930708) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 129749620686856) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638229) (lf 7896071233846752313360) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 122606955855914) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 882786895388868628) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3293529) (lf 134148203970596) (lf 4630814725)) (node (lf 22542605918217) (lf 1080980466318344216) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 105012755791880) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 122608834805830) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 548888) (lf 134148203970608) (lf 11745239183)) (node (lf 35737416622121) (lf 7084333443002902364200) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151175) (lf 1004413776973873164) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 91262015537160) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 119857706958938) (lf 1098987168514932806) (lf 3691175955)) (node (lf 1116998273120780456) (lf 7896071250339426730030) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843877) (lf 107758515421220) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 1098955282677268492) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 1134986279256850448) (lf 1564833) (lf 1564833)) (node (lf 869299194305118368) (lf 138554572243056) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742763) (lf 122609640030256) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 7231970434992514236436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 91266445180966) (lf 13745036271621)) (node (lf 57728185999369) (lf 1135043453861691416) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 97862910623752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028083) (lf 122609103339594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035244966473436872712) (lf 864783498371137576) (lf 8707709980683172020280) (lf 10035244966473436872712)) (node (lf 11289920815357025861650) (lf 138549740404776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120885273) (lf 105013292859412) (lf 8120885273) (lf 8120885273)) (node (lf 68727329366077) (lf 101158828245000) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825410057) (lf 85771570872336) (lf 3825410057) (lf 3825410057)) (node (lf 103916399648923) (lf 1116988373153349678) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 129755190755364) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 828739303424589836) (lf 3187075) (lf 3187075))) (node (node (lf 2214797329) (lf 11274616856) (lf 2214797329) (lf 2214797329)) (node (lf 14295801989) (lf 9298113881832055013440) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314408036) (lf 945860937054306354) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 8707773011286746021908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624254603) (lf 3506545) (lf 1098976173398310960) (lf 13624254603)) (node (lf 12550758539) (lf 117658213859356) (lf 12550758539) (lf 12550758539)) (node (lf 1744981) (lf 14966030344) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 12818645084) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403094675) (lf 12886237248) (lf 7453367414664683094076) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 9298023796645367906344) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126021967331868874) (lf 891817739512496148) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975724) (lf 882808885621522440) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8043618171440365453450) (lf 7895990169053459496976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 136351925076026) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 122606687322150) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 76972794019852) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 1080959575597105176) (lf 1466531) (lf 1466531)) (node (lf 1630405) (lf 9298122896727891165262) (lf 1630405) (lf 1630405)) (node (lf 16175194343) (lf 101162049855544) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 101158828245028) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 115454224236580) (lf 155653)) (node (lf 1315106069256880132) (lf 12885426200) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5302214667) (lf 1135020364117311566) (lf 5302214667) (lf 5302214667)) (node (lf 16040911055) (lf 891820484734795844) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3342709) (lf 101162049536048) (lf 13624500363)) (node (lf 15906349227) (lf 138548935098396) (lf 15906349227) (lf 15906349227)) (node (lf 51132995625029) (lf 129749620613128) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 134155384815708) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 786499) (lf 891816086486958140) (lf 12013756563)) (node (lf 135802102669491) (lf 954855486422417448) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321755) (lf 945860935041040404) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609204256956) (lf 1062952873400696840) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129237020685) (lf 100065222246416) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559227) (lf 119859653066816) (lf 12953559227) (lf 12953559227)) (node (lf 16443613413) (lf 860285396771553322) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 81367081975828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 909834881834975268) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 963875879145439256) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315480589) (lf 9150666042126304673878) (lf 7315480589) (lf 7315480589)) (node (lf 7986913395) (lf 1062972120760156228) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537246853) (lf 756694357259911184) (lf 108857825738800) (lf 10537246853)) (node (lf 91277957943850287122169894) (lf 8043744272225569259548) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470319301) (lf 801717705861644300) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554745) (lf 76971988058120) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85771907383428) (lf 963875884313002048) (lf 945863680062013508) (lf 85771907383428)) (node (lf 66524279136281) (lf 9298275998224501112872) (lf 66524279136281) (lf 66524279136281)) (node (lf 105181121531399715726983196) (lf 105014769303588) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2056383) (lf 6789068428839538032652) (lf 2056383) (lf 2056383))) (node (node (lf 846764701413228692) (lf 7896161305839299887120) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581247) (lf 131955757547606) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 105015708942384) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 1098959680723877908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3490139) (lf 801731996492890150) (lf 1105927)) (node (lf 57728185999399) (lf 1080981565829988376) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717255) (lf 122605478772744) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 1062972120894373958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 882803389674061874) (lf 13892706439)) (node (lf 62125695688721) (lf 9297942731852075089960) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211661586583) (lf 76972190040076) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 111055640756232) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 702640708586242064) (lf 1098989367538188362) (lf 14429642887)) (node (lf 1531963) (lf 927837187193028654) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 111063492804644) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 882782497342357516) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 10469212184) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 7822284280641524072506) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 14966128688) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 8707709960891962720276) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061028098481635332) (lf 3342691) (lf 93465468076074) (lf 9740061028098481635332)) (node (lf 12349415590) (lf 8043537106642709839900) (lf 12349415590) (lf 12349415590)) (node (lf 118211795902611) (lf 122608700391432) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641205973) (lf 1099000918181838922) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 1116985077504344104) (lf 8707746009480191049784) (lf 1204243)) (node (lf 1089971177395601554) (lf 9297978760649094119464) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1549304248956272724) (lf 860280997248581652) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792889672658288700) (lf 115454224236552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959644179) (lf 6862945479326081286160) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 105565330604086) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 1004396186532397094) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 7453367388276404027404) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 963862685005709336) (lf 6510092321) (lf 6510092321)) (node (lf 12027664488512300269574) (lf 9298140903429819285568) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177957) (lf 1098983324385181746) (lf 16175177957) (lf 16175177957)) (node (lf 3359035) (lf 1098959680724238356) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 134148203610148) (lf 286739)) (node (lf 56628540203047) (lf 14630469656) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 9298122900026426048596) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 1004413780731969604) (lf 1974385) (lf 1974385))) (node (node (lf 1140957195) (lf 3219847) (lf 103360267518000) (lf 1140957195)) (node (lf 15839232170) (lf 7822257242551085383708) (lf 15839232170) (lf 15839232170)) (node (lf 46734814781461) (lf 134155384815624) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 134148204068959) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 16643981379) (lf 8707773033276978577468) (lf 1220629)) (node (lf 135801968418983) (lf 8043744278822639026216) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 81370236551188) (lf 8389369947) (lf 8389369947)) (node (lf 1007727) (lf 1062957271447273480) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 117657408552976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091067) (lf 138551351017536) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 1004410480452206634) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 81370840072212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 108857825738788) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 1135012667535654936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628045) (lf 1135026961187078234) (lf 7315628045) (lf 7315628045)) (node (lf 7986896947) (lf 909835989198389318) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 111056849027120) (lf 1140973575)) (node (lf 96218744414351) (lf 9298140883638609985564) (lf 96218744414351) (lf 96218744414351)) (node (lf 134154714497220) (lf 882782499154460684) (lf 134154714497220) (lf 134154714497220)) (node (lf 1153058410315284664) (lf 81367081844744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954848892909928580) (lf 1116998271643877440) (lf 1098986069003305028) (lf 954848892909928580)) (node (lf 66524279021593) (lf 116559910174766) (lf 66524279021593) (lf 66524279021593)) (node (lf 778327) (lf 14965669924) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 76969035464716) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 963849491537641488) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 122608700391472) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 7231952420594004721684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 91266444820518) (lf 11208351879)) (node (lf 57727649128485) (lf 1117012562409111576) (lf 57727649128485) (lf 57727649128485)) (node (lf 16174932113) (lf 122606686879752) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867093) (lf 945866985240674378) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854093) (lf 89620667432988) (lf 9002920932959310135346) (lf 26939175854093)) (node (lf 62126769446929) (lf 113260972589096) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553853078) (lf 76972794044428) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 134148203511816) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759301641) (lf 864770297587499024) (lf 1062964968028864594) (lf 31337759301641)) (node (lf 67624059232299) (lf 8043744282121173909550) (lf 67624059232299) (lf 67624059232299)) (node (lf 942147) (lf 115455096930340) (lf 942147) (lf 942147)) (node (lf 17249050865) (lf 76971988353036) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 954848888546885656) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 9298276008120105762874) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 860288695843356722) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 882786896999645204) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885787659) (lf 3309929) (lf 93465468436522) (lf 2885787659)) (node (lf 58827831894059) (lf 95667980976156) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 111063492804616) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863572) (lf 115461539561554) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5570207763) (lf 11677491246) (lf 909828286778523704) (lf 5570207763)) (node (lf 31339772796967) (lf 8855274917277769089064) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 134148203610120) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550643867) (lf 756683908678221840) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 131953610063926) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 860288695038050342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 9002893890470824935436) (lf 3211529) (lf 3211529))) (node (node (lf 105563922071696) (lf 1116985074618007576) (lf 105563922071696) (lf 105563922071696)) (node (lf 14430101703) (lf 9150666030031676768320) (lf 14430101703) (lf 14430101703)) (node (lf 1957999) (lf 882806688410271800) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 91262686642212) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 882806686598234148) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 16912449560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 1135023662652194900) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577312605488510992432) (lf 107764958068804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1946296333) (lf 3539325) (lf 891820483057057840) (lf 1946296333)) (node (lf 15839232140) (lf 9150449837458353291292) (lf 15839232140) (lf 15839232140)) (node (lf 6241820693) (lf 105012755988492) (lf 6241820693) (lf 6241820693)) (node (lf 2039929) (lf 666609712007053320) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 16912449603) (lf 1098981670956793916) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 9298122875837170237480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057749) (lf 122605479460884) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 6980075528) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 138548129792016) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 117661971955796) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274535) (lf 1004413778987139114) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 6789167512429386874900) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 1098989367538040868) (lf 4630618117)) (node (lf 1384489) (lf 1135020364117164056) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 122606687084582) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1004418178912763974) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 89619862126608) (lf 1098993765584617520) (lf 5301985295)) (node (lf 1071961176664260750) (lf 9298275991627431346204) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098995421161226388) (lf 1004411577950584844) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 81370034634760) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 116559172075604) (lf 909835983359918150) (lf 1677910023)) (node (lf 136901614297257) (lf 136351119769646) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 101161445556260) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 76971988254732) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 9298140877041540218896) (lf 1319067) (lf 1319067)) (node (lf 96718788228421268019740704) (lf 16643981408) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860028456) (lf 111057050353712) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326247) (lf 828743701471100948) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 7231970444888118886438) (lf 13356032135)) (node (lf 31339370061833) (lf 138546787385368) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033618214931) (lf 6375735304) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316500) (lf 122609103241290) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035172900632860393480) (lf 11274616867) (lf 1098976173398655026) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 11275075624) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839167513) (lf 1098983321835044876) (lf 5839167513) (lf 5839167513)) (node (lf 68727732084845) (lf 91266444738568) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677893641) (lf 1080943082922508304) (lf 134148204068956) (lf 1677893641)) (node (lf 94905178124558541550600218) (lf 9298122879135705120814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 14966030372) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 801717706465624076) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 1116978477548142616) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 954868680561950784) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 891817741525762098) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227955) (lf 9002902902068126203924) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 891810587452260400) (lf 9597722763)) (node (lf 12550791339) (lf 102265050841116) (lf 12550791339) (lf 12550791339)) (node (lf 8929188018558074372242) (lf 122609640030216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1098993770618060882) (lf 2023543) (lf 2023543))) (node (node (lf 5570256915) (lf 12214255651) (lf 1062950674377703480) (lf 5570256915)) (node (lf 30239992635415) (lf 864783493874843688) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 882810540257738772) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 882806686598234120) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627467) (lf 95667175669776) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 116560715481146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1004411579695415334) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 909804097522712588) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 954858784151683096) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 8043744299713359953998) (lf 14430036103) (lf 14430036103)) (node (lf 7584210991) (lf 945860937456959544) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 91266444738596) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 882808885621522468) (lf 1335431)) (node (lf 100616656707719) (lf 864793387331960856) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315480645) (lf 9298140915524447191126) (lf 7315480645) (lf 7315480645)) (node (lf 16175194349) (lf 107759119622212) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537246859) (lf 3473791) (lf 1062957271447273520) (lf 10537246859)) (node (lf 26941189316623) (lf 8043735265026314502172) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 860280996711710732) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131113) (lf 801717702841434120) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981046450943836164) (lf 864793393975787578) (lf 909834883042984004) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 1116985074618466344) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 1098983322371915796) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 134148204068872) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638221) (lf 864770299735310352) (lf 103914654638221) (lf 103914654638221)) (node (lf 532543) (lf 136353669906516) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1098983323848310826) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 891794094777827348) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 129749620686884) (lf 10000375941)) (node (lf 57727112241189) (lf 1117009263874179096) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714443) (lf 76972189384712) (lf 16040714443) (lf 16040714443)) (node (lf 16577880243) (lf 108864469794886) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 105564055535640) (lf 129749620686896) (lf 13892722831)) (node (lf 26941189333009) (lf 7822203205952626606120) (lf 26941189333009) (lf 26941189333009)) (node (lf 7986667591) (lf 945860934504169484) (lf 7986667591) (lf 7986667591)) (node (lf 8255135803) (lf 3221520392) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 131952334995552) (lf 1062958370959196230) (lf 5838921751)) (node (lf 136352328261814) (lf 864786792409727022) (lf 136352328261814) (lf 136352328261814)) (node (lf 876645) (lf 122608700391460) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 747674510937079820) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 9150666003643397701648) (lf 1826977) (lf 1826977)) (node (lf 1153027620231151800) (lf 138555109113976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7181262891) (lf 12818546736) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 7305757411287486660628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 1062940778773053478) (lf 22541666230281)) (node (lf 89462576903014139050622984) (lf 92369446043676) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 102158438020455122562727954) (lf 122607492284424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641320661) (lf 1062960575552520266) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035244966473436856328) (lf 954855490918711336) (lf 9002857885863061717048) (lf 10035244966473436856328)) (node (lf 102816619585683) (lf 7084369471799921393704) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967253) (lf 81370236092436) (lf 8120967253) (lf 8120967253)) (node (lf 68727329235005) (lf 103358119936008) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84626873552489231146975240) (lf 702640713149677584) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393267) (lf 1135002771931267118) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 129749620613156) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 828739304229896204) (lf 3219847) (lf 3219847))) (node (node (lf 4362346521) (lf 819747494782369816) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276495052932) (lf 963875879816708160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091627) (lf 105015306584114) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 945837291782946836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476787339) (lf 3539313) (lf 846777889042399280) (lf 11476787339)) (node (lf 15772115115) (lf 119857237147676) (lf 15772115115) (lf 15772115115)) (node (lf 6241820755) (lf 12818645000) (lf 6241820755) (lf 6241820755)) (node (lf 7986798647) (lf 6980100188) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 14227767363) (lf 882808887232200764) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7822347321140702724136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999919527894007962) (lf 891794096455729172) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9445872513900345131196) (lf 891816085010481160) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 783705506442493968) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 122606687420454) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 1062926485121892364) (lf 3490065) (lf 3490065))) (node (node (lf 1315073083908046852) (lf 1116988373152940056) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1622212) (lf 981897974907617358) (lf 1622212) (lf 1622212)) (node (lf 16175194319) (lf 1098983324787834936) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 103358119936036) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 6174408740) (lf 90119)) (node (lf 1368103) (lf 13825064984) (lf 1368103) (lf 1368103)) (node (lf 7181393995) (lf 963886874932985940) (lf 7181393995) (lf 7181393995)) (node (lf 16040911023) (lf 1004411581708681284) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 1062950674377408560) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 7084369465202851627036) (lf 15906201741) (lf 15906201741)) (node (lf 64327672045651) (lf 129757338238984) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 129749620686943) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 16107462768) (lf 891816087292264508) (lf 14161240211)) (node (lf 101717107859607) (lf 8855392010868080934952) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 945837291984273428) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 909834881834975240) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 102264245534736) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 12885688384) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906676933) (lf 860288695306485802) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 828743699055018004) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3539279) (lf 107758314094628) (lf 1089541)) (node (lf 127005338427527) (lf 105559559241752) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315628101) (lf 9298276023513268551766) (lf 7315628101) (lf 7315628101)) (node (lf 8255348851) (lf 1098986074036666436) (lf 8255348851) (lf 8255348851))) (node (node (lf 702640716170477700) (lf 10939924496) (lf 108858631045168) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 963856088607408156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 1004400582834143244) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283577) (lf 76972793364488) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 954848892909928580) (lf 981890282822516800) (lf 9002956971651933814852) (lf 954848892909928580)) (node (lf 35737953443865) (lf 100067235512366) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 122606955348004) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 666609716838957068) (lf 2023663) (lf 2023663))) (node (node (lf 846764701413228684) (lf 954842292282884112) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564859) (lf 136353804124246) (lf 1564859) (lf 1564859)) (node (lf 1108016365720617126) (lf 105015977410608) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260709) (lf 6789203541226405904404) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 828753594659766310) (lf 2617319431)) (node (lf 57727112241161) (lf 1117010363385823256) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 12818087944) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1098987173548294214) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 864780749122306076) (lf 7748524321546269409330) (lf 13892968591)) (node (lf 35737416572945) (lf 100066832859176) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568553951430) (lf 122604942491660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 6174310408) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 756683904919994384) (lf 1062960569982451786) (lf 14429905047)) (node (lf 33539064487979) (lf 954858784957300782) (lf 33539064487979) (lf 33539064487979)) (node (lf 843843) (lf 111057050353700) (lf 843843) (lf 843843)) (node (lf 8657969217) (lf 891789696731316236) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 837755296490422296) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 9150449853951027707962) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 129755190755376) (lf 16040943819) (lf 16040943819)) (node (lf 3440943) (lf 9002857866071852417044) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740061028098951421958) (lf 3178857) (lf 1062942977795948586) (lf 9740061028098951421958)) (node (lf 1507497) (lf 756690505747988508) (lf 1507497) (lf 1507497)) (node (lf 133605361361107) (lf 108864469516296) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461525) (lf 115461539463250) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 9002893914660080746552) (lf 1543675923)) (node (lf 1089973376418857106) (lf 7084387486198430908456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1549291054145634328) (lf 105013292957716) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792889672121417788) (lf 6174408712) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 7084306408210998558736) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 113261912113206) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 105014500917286) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 882782498953134092) (lf 3326211) (lf 3326211))) (node (node (lf 10805813393) (lf 981877083783626776) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 1080969471202164800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980517101) (lf 1099000916571226162) (lf 16980517101) (lf 16980517101)) (node (lf 3506491) (lf 1062930883168501780) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 945853783786012708) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 786456) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768011) (lf 981901273442500692) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129856946225) (lf 945863686705791044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1946263563) (lf 3391869) (lf 103361072824368) (lf 1946263563)) (node (lf 15839084684) (lf 9150422815860589019164) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158293) (lf 860268902083624972) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 1099008064269221996) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496403) (lf 16644595832) (lf 945859282820808764) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 963862685677174824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 122605479362580) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 108857825738760) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 9664462864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 119860592590926) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449944167) (lf 891817740988891178) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 1098959680723779604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 111056849027108) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 963883575726948376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1495245658788495372) (lf 1117024657037197408) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 8255332403) (lf 1004413780866187334) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 954852740864573456) (lf 111057654333488) (lf 3154255887)) (node (lf 131403384971431) (lf 1080949679992864796) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112082825364) (lf 1004410478438940684) (lf 117112082825364) (lf 117112082825364)) (node (lf 136905708437688) (lf 828743699054886920) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 116558702747780) (lf 1135012670153392192) (lf 1062957271447568452) (lf 116558702747780)) (node (lf 11511308765289750265880) (lf 117659421818926) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778319) (lf 105015306240036) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 846753699786424332) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 8855401004873196158992) (lf 221199) (lf 221199)) (node (lf 35738222010417) (lf 136354072559706) (lf 35738222010417) (lf 35738222010417)) (node (lf 13282160193960349040680) (lf 108864469516336) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211559) (lf 7305739396888977145876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 6936777503711955402790) (lf 13355835527)) (node (lf 31338833158153) (lf 1135026961187029016) (lf 31338833158153) (lf 31338833158153)) (node (lf 1974417) (lf 105014769303560) (lf 1974417) (lf 1974417)) (node (lf 112434676557187077582389332) (lf 1004418179181199434) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 26939175854089) (lf 1080953531236483100) (lf 945853784457363506) (lf 26939175854089)) (node (lf 11216124835161333678120) (lf 116559507521576) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798001593970114710) (lf 122604942589964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 91262686642184) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910025) (lf 954842291477086224) (lf 1098993765584699474) (lf 1677910025)) (node (lf 32439015923739) (lf 963865984212058158) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 122609640030244) (lf 942115) (lf 942115)) (node (lf 17249050817) (lf 76972793659404) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 963856087935844376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 927847082797678656) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187)) (node (lf 3244337) (lf 882786897804951572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033271307) (lf 3342697) (lf 1062942977796309034) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 783712103512260636) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092909203) (lf 122609103093768) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 115455701016658) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3422740499) (lf 864786796906020910) (lf 8707773031077955321912) (lf 3422740499)) (node (lf 31339772698647) (lf 7600923341861002149928) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 860288693830090772) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 97862709297160) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698127515) (lf 8855193839290336739344) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 136351656640566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 1004403883113906214) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 891789698207891468) (lf 3260681) (lf 3260681))) (node (node (lf 303139) (lf 1134999473395925016) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 9298239982621621616704) (lf 15503843527) (lf 15503843527)) (node (lf 7584211051) (lf 891817741928415288) (lf 7584211051) (lf 7584211051)) (node (lf 3375425) (lf 828753594659684388) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 101161244229668) (lf 1335429)) (node (lf 100617059377319) (lf 864791188308672536) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 9150666041026793046100) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242032) (lf 107758515617860) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 909834881834975280) (lf 9887580933094851559428)) (node (lf 1433647) (lf 9298023790048298139676) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 76972189581324) (lf 7852433477) (lf 7852433477)) (node (lf 66528440295481) (lf 76968229961736) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 83418980732527781374738436) (lf 864791194952532022) (lf 1062952873401057340) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 981877084186689576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 1062954525352886292) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 129749620588552) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186381) (lf 9150404794865009737744) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 119860995244116) (lf 16980091037) (lf 16980091037)) (node (lf 7449927751) (lf 945860936517435434) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 828743699055116308) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 6980075556) (lf 2483200005)) (node (lf 26940786663461) (lf 963886874261880856) (lf 26940786663461) (lf 26940786663461)) (node (lf 12322920488879339945998) (lf 107764958093380) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662547) (lf 108864469696582) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 6980075568) (lf 9731956875)) (node (lf 1071961176664227982) (lf 95668786282536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154714382484) (lf 909832137485139980) (lf 134154714382484) (lf 134154714382484)) (node (lf 8389615731) (lf 81370839941128) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 117658683703382) (lf 108858631225414) (lf 3691192343)) (node (lf 136902151184553) (lf 138550143057966) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510321697) (lf 105015977410596) (lf 6510321697) (lf 6510321697)) (node (lf 8658067577) (lf 76972793561100) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 1080943082923098128) (lf 1319063) (lf 1319063)) (node (lf 106115557171361) (lf 16912449632) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 122609103093808) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 828743702276407316) (lf 3424553) (lf 3424553)))) (node (node (node (lf 891803995751956615) (lf 3490145) (lf 891803991859052582) (lf 891803995751956615)) (node (lf 57728186064937) (lf 1117024657037197336) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020456222141603906) (lf 14965669896) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 111063493050442) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035244958226898321416) (lf 11274838056) (lf 846777891189915704) (lf 10035244958226898321416)) (node (lf 11289668611578869858322) (lf 131952670539816) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8120967255) (lf 1098955282677751820) (lf 8120967255) (lf 8120967255)) (node (lf 70926889558125) (lf 93461709930504) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3825410069) (lf 1116971880478343184) (lf 1099008059235991644) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 9298140893534214635566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990885) (lf 12818645028) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 7231952416195958210572) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 4362346525) (lf 1134992876326060056) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 8855392024062220468288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584194661) (lf 1004411580500721714) (lf 7584194661) (lf 7584194661)) (node (lf 3277107) (lf 909808494763917332) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10403029131) (lf 3457393) (lf 97862709297200) (lf 10403029131)) (node (lf 11745452171) (lf 105563585773596) (lf 11745452171) (lf 11745452171)) (node (lf 8929206032956583854226) (lf 12818546696) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 1099000918718709842) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 12214362166) (lf 1062950674377801784) (lf 5570453523)) (node (lf 65424633258023) (lf 8855301938875533361192) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 882786897200971796) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 101161244229640) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 7084333429808762830864) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 12483035194) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 1004413778718703654) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 8707773006888699510796) (lf 3375377) (lf 3375377))) (node (node (lf 1368227) (lf 963865983540641816) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 963883576398102606) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 105015709237304) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 93461709930532) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 909830483788398628) (lf 1204363)) (node (lf 127005875314855) (lf 963872580610506776) (lf 127005875314855) (lf 127005875314855)) (node (lf 5033730061) (lf 1080981565830070358) (lf 5033730061) (lf 5033730061)) (node (lf 17248952557) (lf 122608700686404) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720901) (lf 3506559) (lf 1098986069003108400) (lf 86321394720901)) (node (lf 61026184060967) (lf 954848889352650780) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995510293) (lf 105012756086796) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 846753699786227720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981046451145187332) (lf 102265520914490) (lf 909834883848290372) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 1134999473396383784) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369941) (lf 1099000914557960212) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 1099008059235991560) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 8855301925681393827856) (lf 103914386137229) (lf 103914386137229)) (node (lf 516155) (lf 138552693194836) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1098971775352168490) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 81370034864148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 134148204068900) (lf 13221601413)) (node (lf 26940786663433) (lf 1135023662652096536) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893197967) (lf 122604941836296) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 108858631249990) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 756694358065217564) (lf 134148204068912) (lf 11745222795)) (node (lf 62125695688745) (lf 783718700582027304) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839052823) (lf 945832893937762316) (lf 5839052823) (lf 5839052823)) (node (lf 16980599027) (lf 101158828146696) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 136350381572192) (lf 945866979402203210) (lf 12282159251)) (node (lf 136351858475176) (lf 8855301942174068244526) (lf 136351858475176) (lf 136351858475176)) (node (lf 942181) (lf 108864469516324) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 765688909446594572) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 9298239956233342550032) (lf 1269911) (lf 1269911)) (node (lf 9445602264933595545760) (lf 9150449851752004452406) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 14966030384) (lf 16040960235) (lf 16040960235)) (node (lf 3260715) (lf 7748479269057321205780) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 1098969576328888358) (lf 79790579942186610048679940)) (node (lf 12349415590) (lf 7084306414808068325404) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020456222074355730) (lf 105015708942344) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576213) (lf 1062972121162809418) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956877) (lf 963862690173468712) (lf 7453367412465659838520) (lf 9731956877)) (node (lf 133603213631667) (lf 7896026211044618059816) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510256153) (lf 122605478903828) (lf 6510256153) (lf 6510256153)) (node (lf 68726792364093) (lf 107756703318024) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 9297861653864642740240) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 9150666020136072118318) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 134153237332004) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 8707691942095406694412) (lf 3260675) (lf 3260675))) (node (node (lf 6509830169) (lf 864783491727163416) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 8855401031261475225664) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 105015306682418) (lf 16175177963) (lf 16175177963)) (node (lf 3506487) (lf 9002956945263654748180) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624270987) (lf 3178869) (lf 882806686598234160) (lf 13624270987)) (node (lf 15771984011) (lf 10469769244) (lf 15771984011) (lf 15771984011)) (node (lf 5704933445) (lf 6980100104) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 14966128732) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 14631067738) (lf 882808888037507132) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 927833888658145320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331868826) (lf 1004411578487455764) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606975676) (lf 909830483788398600) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537051025421) (lf 8855220860888101011472) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311901) (lf 113262583201856) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 1062972118746890278) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 1098955282677727244) (lf 3522833) (lf 3522833))) (node (node (lf 1315106069458231330) (lf 1135002771930857496) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663051) (lf 9150566958536455831630) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 882810542942093372) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 107756703318052) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p34706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d41b6529f82da068294ec02f253719541eb880311054a668dc9297974e13645da529583d20f02949c78711054a460269287045d4a3e2c383dc8bbb17742f1856ca51b05dc097528b80aa0ff2944c0550b4a0fe2943c0c3017e00921ebc3c507ad4a167cf908d03063d328b5c17522d54a0e240849b092e3f2a23ac3d308e94a060eb837924ff05840c7527d891e449293dc1d910b6063c3cac7fb0f292b76362836e89a7138426e84d31485285e2fd85f90ad9277650b8add13be0c7c4ee4add86560c9456e4a17865a0c8c1948a169d2b49ec93e818703123a5293eceb503063a9293dceb11d3e061478052799fca44b4246914ea4ef1c5c38f86faa4d70f1401c811b22fa0f5a23ac64308e92b8e571926aa4eb05ac04e81a0a4e714cc34683f3099949c684f8fa5091a42d223ac10908e949be1fe843b07f149b61e885cf0ad90dc61d38370977f16ec036855104e221943e1c7ed0f852b8e5df8327063a2b8a5dfcaf906422efa935ca1913da0c6c515526981fe11da933c5310a6611c2932c5a30b3e1cca931c27506dd0b660fa82d896830b145a0526187a603fc23a525f8d8a0dc28f5c74d23d549763a783bea4b70f4c23a52598b2601242d8925780ca20464368771909a1dc23e2c8110f89495605782a886e70e9c1b95253874e1b141b942b787560ada928c3a503d20eea927c5750b6149361598f7d8c0e180c2b644e9897613a27b9c1f300da09ca7b5c3fd08820fe27b2cf651ed63d9c20e8f7c9ed73d947b9841b1ed53dde2ba83d69ee710847b2cf771ee6109c7b2524b9f2e055476d5249a492492c5b2832b16dd492e18e8325171549265098a01063e2812923c71f0e2a1ac2922c7390dc9490e1d386350c720dd2920c423083e44aa91fc3a70c6a18e41b7523d83e601cc1394803909a200a91dc0ed006e123c8dd9239a36a046a3c3c84d0f0d48de2c286f90cd545f640287898fda1e22430c55b0aba1b423dec5550aae1b423d8c5a522f91dee3a787008277078c3a285290bea0e8c0578345109e215444c88790f2e1f1444b877b10ee48d415480d901b6185c30c82690b2a011c03680290b7615c413987c10f7a2134443876310c21ec40078551042a04ec33d81b30e26057c35a8372a46b17d41d182c5015e0a9a919c39524631d3c1e0522f8e7a0ec2916c5290e8a14e2915c1eb078148a6051809d0e0a013401252278af200b48e052258f721e82911d2050e961cca910c3cf0a6a14cc1fc521f82aa126c08d521d80e609c23e8c88b0fa125de15f82c912ed486e084847885fb0e8417e52198eda1ffa8f7c39d23dd485e1e7804f018e0fe290ac30122f9484e26884d9147d484603d8412a41f05bc0b58412a41b14cc8c2802502d2073a905c8990f8948262948539031a481e428878f91221e3a902c6c10d7e15b2901c5c70c1508be0fb822ea40301ec20a517d83ee45f21e1c3a50ea60ccc1e151ff8b96105420880210d8e15b28fec3a5078547ee0d780d8a3f31b0c38051f78bea0afc30c51f580f6105a233c6c708ce13fa8f9c52903ca47bc29c87f710af216442b51f187261bf28f7c1e5076947b61d386cd23d717e439951e98a620e9c3678732a3cf198c37f51e58c86042417251e3817647860f580e2835718cc2b686830cdd06a60d481b50355477e25180eb0239080e2bb8202a3bb166c02583e8a3b708ec8ecc20123af018c8eac7a30edb22343b651d3807a04928e8c03d239f067c09246b383de1e8410146af8d661c5c35751cd8e9a1bea8e5c253040147263ad87fca38f093410051c58db2128432b51c383de00cc10251c183de0812438c88710e146fe3488147062546f632086cf05cd46ee2c08204a3731a440a384caa36f04748dac7a70f0b21cc3c251b3837206dc15b8727062946c62ff82b6825f1b0c27f4129825e005409451ad87a246b28d7d1a9024946b62e78085082946ae366836ea35303ec07c81cea33f1f44445887e8f5b467c3d651a787560ad28b2c5350c12111a382c193033202740e780f922c91c0e38187150e0945960fb80a7004a064c0cc9164a2eb07ec8ba47b590ce16c23b4c7690f692036426880ca34b1c4c30c88971023226443a4807911620423adc75b100d468e34e85b0a343201c8cfc88b10cd46661e691988f73222c3dc4765901a16c43b2886c905b108484c47618ec220b28cec59307cd21a62d8875d8eba21a23ebc7610fad20263ae8808a0c70fec831519b87f63d1a3e9c69d1ea51ebe3d7888d0fa546662c484ab07b90ac61d582b0a32f1ebc44687baa32b222c3d647e38f5a222c3f151938faa464644387bca31f16542d8518d83be14a402e8539231703748c4c855230f21e43bd5185828205140125183828604fc01243c1874a0f028c0c6c302de13fa8bfc0af0582036a8bec055046145ee1c381e907810ece1ce83b2a2f303f417246738e3a1c6413b82b48cdb19cc2ab866ca2ef137c26e84d1148d45d607e863905c945ce0db81bf034d45c68b890e1083e43aa8b8c4230852437a8b7c1b90382069a8b6c301067908060f7820085bf07dc2ae82df046545ae38e871504f60dca8b4c71d0e2a05b41b85167809a459602881cea2c70b0c1668980a2c300fc1ee515f807a04b2790d15d22be00a40168f20a2bf457475580331d2945760158031006e3a5a8adc1e50761) (ReplayFast.packedGroup 6 0x4ab456c52cb8322481c29c52ada55a4b0a964c6c30a014b1e3fc887ca58b0b24961c39317154b0642280db166a02a40588275234e18245c952bf8a724af642b887aa5770b2416382bb1772264c59a80bb04ea4ae62ff91a6a54318248d352998bee0aa2941c85111021e3c42787e506ee0e145bd81610d760d540c886e704d202242e8828ea4e34a0c93846498d7213c215aca13056a4a845c542b58722192494c8ad9177a192415a52b78dce4ad64408850a5634a748c480da9113091c8044649868619244445299a5322e2a950cbb5177a14641bb873d03ba2b6419392298762482690487f6911348a45c5888925311f0e3e1879ea533284c56c832725614a460b78baea453222491481e923f949be3b1879ca317462c94e52638366218a92ac0d90c2e1dfc43e522995b22ef444482b595064ad41d2837723fa07440dc81eb176a264c39d851d056a09a41c28b7b02c21aec914488991120d0a926c3ed0999490605880da91130e4444448938d2246e4231831702120b9a444c88915062ef41bb838511262dea91dc8770c2d48be2ff82b291130cfc4448bbca45314e41aa87e98fd2216a444ca8314264a64444521f8212190c173521d8022006c0964893912607645da48938d762ed439d851d23fe224c904c8570a7147fe37285790dcd04ee1d3813aa3e700f491451eb87a249ba5dfc1f3177d479e1d5924ca3bf076490451db805a476a8e3c1f725214716015921ea37715e48e251b3873a47ca8cec3a7254145fe21292409eef00bc7bb515b8d8247aa571c3a324a927761d5926292ef277457148a1859625da44fc39d245d22760f7923a913716f490e4899837646ca448c3c72339223e01b91ba911b16048e0420383de080a445c3d123fd221e01c91de90f31a0c35448598e96479a426c577238d0b5e0fa82d683fb07bc0fe43b5873a0ed2153c3a3054d09be0f9826e84e707cc139427183e609c2205c3c9081521160f0917e8a7314a429c43e3878e0f8a1f4c3c707d10bfe1d082fe842b07c410a421183e20842109c1f10425083e0f8820e85530e8c15442fb87420bea155c3a305550a961d182a483ff07bc0ff42db83ea0b6a3fdc39d22b50ec61ce83b088b70f2c22d43e5878e0f921f3c3c707cd0fae1e383ea88af0f2c22b445f8796117a22cc3cb08b113ce29584f2886f14bc21b47998ff61e623fcc7fb0ff11fa63fd87e88fc31fec3f047cd8ff61f323bfc7fb0efd06ce42c81b28f2721643c9481b90b2206a412c85910491fb642c88448efb21643be400f8fda003a3d5c7ed0f551dce3f687728ec721343b1483b909a20ea3bac84d0ee920be426882e90ef21e443b482390f2208a3e4c8790f912206448888e9083224442048199122206242fc89910bd1d9e44c8766907f226441f481f9132207a3f2c8990fc91f6e44c87da90e721cc440484990e6212241cc87310711fae43987ea8f9f221c3e74837911a20da42ec88b10b91d6644587589053222c4144713913a1c4a44bc8a10e25219644d871290c7227c389485f912e1c4a2a8c85f0aa1217642e85508f3f21942a8479d90c615420d9c79d03651e6e3cd81b28f331e7c0d947978f3206ca3b3c7970365003e3b3800e8ec71d8c007475f8ebe003a3acc759001d08160f7857904090d5e1cf835686a70e7c1a94355873e0d52278c52b09e1130629684c0887314bc21c445d87961172947c3cd251d4a36298928c95bb0e9c56e412f8a6204ba92ec3a524b945861e69160a4db07e4936525f874e497a934c3d324d148562d29214a53b078c91651ef8e9247ba91ec5bd2479483e1e8920ea4230f44908521b8c86486a8fac3d123e94a5e2be91c2a37b07ec8de520187a248028eec3c723b9119e2988466a3630eac8d851ab874e46aa159c3ab05650ae61d582b8888f14d4223528987a2458227dc53109f50f761e683dc88330f4420c441387a2104a208c3d1082145e60fd917886230ea4188431587520c5218bc3a9062d11c61e9847086eb0e9c1ba436f874e0dba1b6c3a706d908c60fb8230845b07dc116423383ee08ca170c1fb05c10b960fd82e488f30f4c23c447387a611ca115c1f70455133e29984ce899b14cc26644cb8a66132a187c3a9061d0c4e1d483128ce702fc339517b874e45ea174c1fb05d10b8e0fd82e285cf07ec173428183f20a021fcc3cf07f110561e88414882f0f4420b447787a611da263c533098d132629984c8877b0e941de43bf874a0efa1ddc3a50775140e298850289ff14c427f44fd8a6213f2280c5310a01499e1e79288a4670f4c93351e583d248ca8dcc533237146fe0fd91e4a3330ea48df46b780824662324c39114261adc5418bbd0cda2e7409481130c923e3a35bd297067e2a0c0e98bbd0d6e2ed439d851d255614a48dc846108a62ebc0b184f1107e226494e52a59f0a055475e529d909e14e2444c8890a463b1a444cbb50a3a05547c5478b91121e2a94bc533252d4a665098391150604a494c92a51d8d4a6694c85311aaa14445d75299a53212a42538bb50a3a40ec94e9026a56b4a9480352b38f620ff2958d2ad1ff54abe07f812c856b0af41658b35177217fc15a52ad85920b1c5dc844f13254aae26c8ba6a553157433547b791121eda953c04102491f7644487dca54b14745da519fa33e0b6294ec49725394a8e2ff8620a543)) (q (ReplayFast.packedGroup 6 0x7a43a282b525ee4aac94e52f7856a141c948d291034d4aae2fa884f10aa482c43b92350c2e09a42e88290a4ab1e848e051df815e17d492a48938c6619ba33ac16106f206422ebc37f0e7a0eca06aca83176a146c4c9809503aa035456c85d711262e2c16387490cea14e42ff8855166a461c2ee48938bae035456c8a83176a146c4c9809503aa0ad43aa83c1077a06d40db81b914260cfc4498b350bfe22545bd91b123be2ef28d8c1d5264646361be92f69127017415a82bd015e463406e87090e761ddc5de920b054e2b8c134820709be13649298b9d11262e9a2ebc0d515b22a0c5da851b132602545dc82cb0e8a463450940d595062ed428d8993012a07542eb80d517161d2429c8855230e177459a91b1177a47ee3a691df8bce4a8a8d8c8510f1e075415a837f25ee06445bd815f02c609d45d786cf06e519d60ea87490a7221548c385dd166a482406c83790152178e44a8b7a8bbb02bc16080d881ab2a0c4c982b5121e242c1d2875507820ef450981b9037a0c641988b6f01aa2cd42ff91b1040e086c95185d10cea2ef42f185dd240a1ccc34492aa8ceb04dc28d809503aa1cec991885310a21f7440c888108920bfc2188b930cea1c2c20087330dce2ebc367837d16f503563aa8a13056a0ef41988b6f026e0e841e081b50a36025405791df177a179c06a816302c22ebc5bd86c324be494c8df8503235a10f431040d58a5207543cd8767230e1e3406a81550319477e0578b6f026e0e8429481d5056a4c8c427881f0ece11240b1816117262ebc5bd85f7086e1b3c1ff930e8baf2a0c5da851b132602540ea8bb908a24a7442a91870bae2e2c16692f501b20de405480af16f62cd430488948baf47ec5de851b253a214c3ee85350e8a08d404a82b5121e242c1d2874f07820ef450981b906320cc45b781370bae0b1459a8609056e2254103821b16f60bfc0b0867523be1ccc0899205173a17a433392cf87b2162a2ebc1370a364a7442a8877230e214c3ee8745012a075448689092316036402d8059035e02ac05791df166a043c3048759056e219c10382ff0e1e19f430b86190bae16c28fdc51b253a215443b918710a21e3c42787e524161d1404a85d923f60b1459a80c70c1222545bd837d259d47ee0ea91fb01b2185c1be80a9015e17b45bd889516694c8e28e873b0a714c8613a87150e320dcc0e08894a3ef215443b9187109e482c16580af0bea47dc571824701b54c7e09791bf24bd04ee162813aa63b09d498dc8950e420dca967c51d02c21aec96792b70112174415a829104d248d459a827516f6058498cc6bb06a94c3e28191bf06e10ad6987844f05694c4e1d993118dce4bbe44087f0856b4bbc4c98bb526264c445c58397177a0e2c5bd86bb261e0b0459a874903c60ad41bb85190a72214442d88810ff24c5e37387fb0ba20c6498ac5ff0c421c5c9248217062a071c8d85313a62a4c4c5de5315872e4bba989d3111716078c1bb851924114c3e9778397177a2ed45dc8519261e4c461c892eea61f2e2c0f28745056a0ddc90485390586216c59a87f92602227a986c00f101e0fa295bc745256e4a72985c1af25854c263d58804a60f036491a9305a4161dda977cbb515064bbc1c683931716146c3a48b7b03ae0ddc29c885110b61e3c3fc92810ff6055c50953038d7a100427953018632492497fc21704bd4bf68c18314a5e302d421c52efa5e22ee422792eea5f717942b652f98142026c01252efa5e22ee45418bbd176a147439d81d9056a0ddc4c992f917160e6404a853925da216c59a87f90bfe09d444f92ef05654be628e873b03b20ddc1c28b7b0a724bde0b0851d03b221443c7809503214bc65418bbd25e22ed297ac2cd24114bce3e8885d05b219f42f8885ea5e3147439d81d9056a0ddc2ec853910a2215442d888110ee1fe4373870d0d76185c5bd838517161e5444f82cd166a264c13a80bb05624bbe10b9248a59b17cc96652ed858202bc96152e5807a029a961c3b3255a03623cac5f505861e5295dc0bb112b09d48d34795a5ba4b1c30b461b8dce11363ca8894856b113497292c3089a1d3415a8bb515b20ddc0ec851b0c362e2c3a492090a72092442d87f90ff5186e1c9844d976a186c5c581e5177a1cec9618ad906ee146429c920910a2216c15d82c711021fe459a8993113e4aec2ff80bb04ae09241cc8b7b234e028c35d827704f2113437384152062109479b52eb85020a3a30dc391176a186c5de52e9845e0c5a973d2b70a7147ee8fd81908c37146439d8a8303b2186a971c16f0a014b5e2f98436a58b058c28886b909e54b0e96b8bb915b22ed497192c525864b961cb8a82a5c72ee45da8735177a1d5c2ec851925c614e40ec839115054b8e1bb885111021b9c35d838516f54b3e0ec92cea5c3482c15352df82f21b3c28052838e4e133230dd2830a71185630d87090c294b760eb92d4a5af2ee415a8ad906ee2ed496b8bbd258a4b0c54183951716079490485050a262ebc5ce853125b746042308ba709b2284a961c37703b2146c90492c2a5af1d141bb85d90a324b5c29c92d983be284a96bc85110aa220443b86e70e1a185c1268612a5ab1d1c1d952ad8efa1fda15ac2b5072e4ab2969c0bb234d4b463a483b2a59f4a749038190a4131d2490483b2a59b02c421b52ad976a2a0c28d9007056a) (q (ReplayFast.packedGroup 6 0x4c22994d1bf26520b8a999c1d926454cc635c86e6a5430b1430b418fa542063a997c5d925cd4ca632084fea633145498c53219046215298ec0fd05c14c6e0a384cca633491495a929ca5cf1cec9735317856e0864111833ea62b4a1c15b5309818e0ada980c67f05f94b6e00d8124a5b31e6441352b7866247f48cec7170e324672226c44d03214a863c987e6a52317d41038ae28c37058435d861b032148ee42a870d247549be023859524dd482613b91a6a3f31d742a8516f842e0acc158872722dd467610b82b722df071c18a4bbd88c246e23ebc3850fad2ee613a8bb5818e4a825d7c7630f812e9e3928700971700fc9474b7b83ca48225b7c0fd02552cd62aa85630cdd0ad613d82b495b31cf42ec8794831b044c0c64a8390822142509c05d01b5264e1d9890f832224363c987f6921702c406c4909a6120f5a3ebd32104ea0f040da81b9263504d639088948127024c22781348ebf088c15ac2dd004905ae3aa922a826b2ee4049816b026a2e2c1618b3501760ad4541867583ce028c07142b582d62ee409a8b8b05862cd41648ad9176a07943a28093056a146c29c885110b61e3c3fc8675260205fc3fd81b506f20dfc5bd8bbd04ea494a33ac0bb056a243c48580890cea2dec95d82750e420ac41b9821902e24be20bfc0bb01c504d65da92d917722ed4049816b02fe2a0c0518908826704d409982d90fae1d7a484c2b503d620868b780e282ff1d1415a80930f362ef428c8539109e1f940f583c10e3205fc59a80bb2576469c5bd870584d2178e0b0890882ff1d1415a80930f362ef428c8539109e17640f583c10e2a0eec18c852907460afc56c833114262dbc09b817f121a1d9a0bfcb6f10a2220440c88530fba0ad40af816302c22ebc5bd837105a246fc17e85030e160ffc373817f086105ae5da92d901262ee45da8ba71506079c2f18b8b0e8a028c4c991b30e0a2cd4980882115b105a60b4816b00491c16049890d0e09264e15a89928e0b17d43a285392366213c42a920b10ee1c1430c4ba78bc62e2c3a2851b0a724824427885506f2482c43b8b7b0e8a024c15a8ba7166a4aec13a85ed0c2e17441464ba797161d148d980930bea1864382890d816a24325c9c20704c91c1618c82a9040e091438249938a0a4a422f1c0930bc62a0c3a291e5177a14642ec853910aa21dc30b85f3121b112c5c945e38e8a146c29c885110aa220443b81eb056a1e6c1e08bbd0e32176430b870d0be617d43738b93166a0df405e85e292130df498c4821864e284a3cdc1eb24611c3e0b781a686170c2c172467da30e1e6a309c84110410d260b481210349035638b871f0e01024e049899301aa0ad41a4835717160b0459a85ff25b62ed415a80d506920d5c5c5874913264ca404982c715b20b0459a91f90a72216c3fc88511102243c4858613014a19f45bd931d0372467233ecbb5056a03541a4835717161d244c9932901260b1c56c82c1166a47e429c885b0ff20dec3fd83190d76214444086e70ba24c52309cbb523f20ad41ab8b8b261e2dec3a483570d760dec98b4349976a14a404989932652035415a890f121624344848bb9059a1d1416582c517162b6459a83a503d249448f283c106320cc45de8719264219cc5b78a1316f60e8409b86bb08a214642ec80c7253a4adc15b8853109e214442a820704321f74440887705fe0bec370870f0cfe19f41a482d30c262e9c3b385730b62483405680ab10ce009c3ac532d8e7a0dec961519d82da467498e81a501fa4a1a995cf4d1e8a106c7a4530f84ea0a2a8fcc2b50a3214145de8baf0e9a179c8fc52db977a4b063a685e70c4149b620f909c8127024c15a926d177a1d342f387010e421882936c2b501aa264c5da809306ae2e2c3a493290a32423429c91b306f621545bd9187261e4b028c0c6890e652e76200887d8bee10da382c26515b118f631e873286af07a4153c755078109762fb82a68127024c4c9932910fa0eac5da8bb901aa0ad4487890b04ba2ef48f28b8b08a214d430480c7056e469c13b8357014a0a1c382870325b6144c2828b9d175e199c32f918102de1b0c280926d08d2089c01252db8e8a4ca48c591b31f3e054c5094357a5b63d3212ec093176a2ee44c9932910fa035415a84510a321764063929d23164c744288b7b103209740178432812702244c9932910fa2ee45da80d5056a024c22885350c12031c44a8b7b04ba2ef48f28b8b03520d5c96dc5130a0a2e7496d8bae86af024c3a2929d2366215443b83570c2e18542f8900704a21ede2bb81fd0b6217be3ae87a286af174421587030d6e426212ec0c70c120adc10391a704d21d1499482b5121a242428c85d90d764a7495b8853109e214442a837b0f6e1f743f28881230e21dc5c586e10c2e1854928870f0bde17c42b9831926562b64509805d01b609740d791c106ae1e84315885ca6570c64103821716de284c09b82fea63b05b498e532983c62ed243ec87d16694c9e99384290846425a993d099083e42b2992c5cd050121f65dc8993015e035415a8bb50e8a21f406c91df0eee17449059235255709a4146487d81124aac5c587450bea02bc15a9327246a09a414885d10c2e21ec43e877d0ff24c92993c7cb24161df43f7932581b647bc987c15b14254aae3a291e5177a4aac04492f78bb2477a955d1e5177a) (ReplayFast.packedGroup 6 0x15dc06891d88a8334441298cda811f15cc34e9258811b1cac6b393d7039213341d483a5011a319c63e808f02ae317c19c815718be4f5c633859300620ea41d28235188e15dc10087a30eba4eac2d8408f8112023c0c28c76811f31f40dd871d03861cac0478c71094a068c64486a913a9023e0dd81c30976068c4e7408d8062359c23d83a70752023c0aa808d046a153402480650ede1e142a08d8f01ca0b846974ddd8a5e02d40d94d8f8062046a2a0c0310a8115369eb8d3e8a8303ac032876f0f0a046a046d3d7074e0ea41d5822b045a011400c801b0ab6157414082e902aa00c423d808d1c7a363c6ea81f300da03ac08d87810f0e1d6444183cb0a82153471893c3094a391a046c155006211ec1e38ddd03ea03ac08d87810f061d643b6808d00c137761e3858d0062377c6c281f300da37746ed84bb01da4c326eec0890e3a06ec0e184a50346377443c8de5030a275634e89d4811f4f5c1d483ab27be08b41198235008a023c0aa857700624dd2047c0311c7a055404780650a764dca9efc3a9074a16349ef8e3d011e08d412793e1867237e2047c15500920f1c018847b00ca1dac3ad83e9097639b49e084a5011e377a9efc55d006211ec2bb82531bb24f7c3d48200a7bf01240188771275b05540324dd984a60e9c1d481551b260b8c6ea4d9381d64eb2658c62b2785023e0f780eb011e080c10085811d15023e3d087a90eb21e1c047811c934b4f5c0e483a707521cac1d583dd0022004c00a8027008200fc1158233046a156c2ae858d0502364c20a8417086a112c27684cd24b626946478cbd196230ec0aa84bb090628da4d2c72b0392133492d83a707520ba49ef83c7134a34446208cdb19ca33a46828577009207bc03680f727b608024d2c3c724b626940368dd927c2311a4d2c3c724b6313c6cb8dd90976120c04689a4a7c30f1c03681fd1bb21e84638875b09760f8a9efce3d19f634fc6ea8e310aee03ac3188483040211749eec82f0f51364e1d383a905d2072439593dd1b260f2403793e127be376471e8d8f1a7e37542bb81f30b7a080426687a124b621743188e30a7bf0f241d383a905d207243958c47189e31f462c81ef0b7a15dc266820124b61e849ef8c70a7c30f241d383a905d207243958d1119b63394674857703de16f4266820124b61e8468293df8c6221726ecc049074e0ea41748dd91a4a34bc0f980eb0eb205543b580649bb301241d383a905d207bc6ec875b0eb20fa407680eb1c5b12e492d8dda9bb31e849c04d939a0238b46c98c6d1a8a37641e381f300da012407593db27014f766658c8f1962328c65b8c3b192a32741e381f501d60124039820327b71d8c3d453d98e4a070c25284fea7af0ea41d593d58b4a015411953d3a7a61a8c3508e8aa7a737e434e8dfca7a30ea41d584110826156c00c8232a79f170c8fa53cd8d3a19529e5c019014d4f2621d91aca78f24248e053c58b260f8a9e1c69d093619529e0c3a70752042432182e8a77f170c2f5519390e2176a001c003000a09cc8c982da8fb318ac07593bf05b21f643e8878710fe046c1958654a77f0c7c18e811b252619529decb8905822cca9ddc63905c54ee61bc8b7ca76f007c0954f738b763dca9dac3a927670e9419e4d6784c6359a53aca7714ea0dec54253b18d524ebe34e8092a75b046c8da8202a7571a5419e53a98b2601241f453a7806e4e9608d91b504014e8e38e872b0d61493e2c9924ea74318c49cfc0f708b54e76254939b81fe04aa9ccca0d0a0e28529cbd1c10caa35b643987a69acf0ea46b683a516ca2b1c1d58d66a72b4e2c19d4d679ace2c9a6b6c3a9074a0ce46b653938c561952934c63724d135b61d28d6d27234e4418d832114094e464ed831d15954e3e1d4938d874a0ce29c5c71d0e561aa26b3c2bb1acd4a862fa92a0a7130e7c35d885e8fb71f6c3f752c38e8e078416692c2a70f07e40fb82b2a70b11bc26746418ea2188231ec6410c794e0e35d86e6a41300949439208a70300dc0fe537f812a07540c8537d8cbe199c7be537ba34e0adc13c821b0ad921f605a887ca6f31c5c3938620a6ef0f7c1fe537580ca4dce8ea8200a6e305e436784fea6df02dc05c8024a6db4ab41da536b82c21aec1a953698d1e0c5a9b3c73b0a0e14e29b2c39107814d8e33f813d05fd4d860f5935f866e4d429aec1d326b7148c30d53598f561e7a9abd0bd1e36092c81e5355849e40229a9c58307ad4ad695a86eaa6a31d4c8fe461b86fa186a9a7d34f26a240641259084a6a309641298ffaa69f3b6c77c824d1d7d4d3627184d9184d45668c284cca1f30c9409b867905fd43de87c90f70d42456287cc69d0d4643e29a5c4db09c2301a9a4c147099d4d1e28389d6a23b3d948bf911d0856450a081c1070206073a556c5190a361414556534588c2131a9a1c5190a36275a9a0c5190a36144c551533f8e7a1ae4286931286170b7c1855301827a4c0299ec19b23514b460f292d0a67705b492f53398c7219ba991c1e1246a1d1c90587ef076948ee29185d90e720764991923b25cd46260ea8739012a4bda3cbc09503aa4c8c3c8d18901b119f60618223056d062e33e80d8819f118426540cd82c20e7c0ea80cf0316033406887970f160572067c7910f1a1e2c3b380cf02b94ca6994817305c14cde2c2866aa66b011c10a53098c12)))) (q (q (ReplayFast.packedGroup 6 0x4f0470783cb195602342ca823d05a207c41d383a907560b8498e82e3143e039400f8cf50c46158c01b848f0502080c6c487a11052217422e85bb0b7a13b471093cf1c1137966c48de3853236a26efc3a7075617144ea4c3b987600bc0148caa9877318401a8c3a996f32744d28cb69bb7164c2d74dd9858a0b344f94dd58c6e496a6e6c3a7075636126e0c6370ad936e625183d69b3b00bc1eb921900c5364e2bf8d87807630aa6c2c2950516171414047c38b7a1f0c91e4d6787520e949244d5f8ee2320a638cc710aee15d469c4c719c36160c6ab408d811a31c46b34d3f8ab617aa67dc5850cd2158c2f54cef859a0b1459c4cb18b864802644d391158d320e024806498fb1a7c0494c77806e054c127937498e34f5c1fe4c6d8ac619aa633c47b07ad3166008801b0255313e11a83a9074a4f84126825318a531061d483a5272930ae4848200948f0b8c170855d003608ca50fc3a70752389c9dd8dce94330a0414649d580f20a024dcc5ef03fd26c62ad8232827b164c024802d027926961d383ab10d7173c042828085d318442d7413d84021e843d487a30eb61dc43ae83e900ca136c2d8408d9ace4f5c1d383a9075602342a9856f0aaa155c2c48587045a08cc11a80450032006c14082e910d60f6409e8e471d1637946af8e8f1b3a0f1c2c981f5005a16ec10087a10eb621741f486310972496c73a413d874e0ea417483ab050204f46ea8d2f1bbe36146f183c70b2607bc01685bb04021e843ad885d07d218a4716413d874e0ea417481c90e5607d431584cd24b626c44d2813d090238c24d2c69d074e0eac140859304d616c469289a510cd26c63158e3d1aae39b401684bb090203dc10093dd08b526962c983c70eb6217444885bd0b7610d420a8e5c90d732246418c6718fa311c6278c590b760f1c2c9869d03de1f8631587d9a3f216c233fc84d0bdf17bc2d7426b8b2616c443787ab275504f671e8d3f1baa391c016862b0d3a19546b68202811f05546c9408d9ace4f5c0e483a70e3a0ea439583ab074a2694266808d045608b49c780450032006c2ad855d0b1a1ac414082e912ee361c6e68def1bf2317c09e8df513aa18c4047413d894e12946778dfd01d613a494991c4811f0f1c23d83e9101e202c3b0808f19de129c9cf8df4811f07cc1d383ab005603ac0aa800f143e09ac4fb408d9ace2694046872b27ae0724266847b074e0ea411a89b1027a023c6208c7d0b2619fc64484a527b231c425d80ed0fb21a5432e82e318b2311c318857708b616c43ae882a8fb3310407684bb18ee164c3b78c590c62116c415880907c610d49e88c6d09de290460d878589c630623b7c3a707524eea33fc5930ae61a742d8886710d620a443984e918b24f0463884bb01da18a422d44e98ae632c2047c3c7134a26c411a847b0e4a070c024867f0fb2023c6888c8f1a3a164c2b9869d0b62219c3ad889107d210d425d8d05278233a468581f50c56363c42e85010b6e4802047c049046a11ec1d483a500560554032876f0f0a20e4047833d1d1605549e984e91cda47149e080eb1bbd023e11a802b02aa023c6e093c11bca364c6af47d98cfe08d423d84a527b21f64015804902aa01943b5875b10521f8473684bb01da20ce1f4854508b51f862c9889107d210d425d93d11cce3934260840109ae292a3ecc049046a1cac9eb81c9099a0ea41d28d111a0a164c25d83e90eb6219c4dc86a3067a33ba33fc049046a11ec1d3871d07521cac34a86a90cba1294171867f1a2234146748593097603dc31883e908b61d84405467f805601240aa80650ede20e42748e6d1bb6364c6a5413d88f6359c9eb8e3d18ce33ec015813d0cfe19746ec8d3e8cff4f5c71b93d902aa0ea41d284c10d460cf46f744c1949a1414529413d9ace4f5c67d8155005638f439581c9099a11ec38e83a9074a1aa472385730d3a291c50c8a2b0cfe04f46158453278213046ea88330fc21f649b14c2b99f605547238e31113a34fa4d8c9a508f64f5c392871d03861cac35b84a70d5213fc6dc89b11c7a391c71b8e310ae61a743148c2b046a4f5c44287ab1a7e4eae01682029b1f15cc2d8886b10e630ae32785190a1a30aa4d8c71d03861c9427f872b0d524f5c0e484cd275639ec73684bb1b1e1c7439586a907520e944d853ab80921c7439586a9046a4f5c0e484cd07520e942c993ab1cea12ec1f4875b10ce26c44dcc3ab074a16cc5a98be1058626e29d5c5930ae61a742d888670eb622441f4843509764f447268401261b29346fbc4d9185536e638e81c30e4a13fc39586a9039213346dc4df38b0208026e0c04900ca1dac3ad8593011e0fa425d8e748ecb16c443787ab03fd02366b3808d134a129c0e1872509fe1adc38e83a90e560eac1d286a90eca08ac11680190ab6105c4bb83411bee108c6f947658d6e2694253871d0e561aa40e1872509fe4f5c0e484cd0eca36e66338c7d191231dc638869d1b5f12ec6c7cc210a0a306a3b2c2350ec927566f784bb1be926e65238c2117c2306c0ad87490a0a46ca3b2c08927ae072c0dd80e3137203446d78dc11b72372c0248593097615cc34e876507d126e638e872b0d524f5c0e484cd07520e942a089b1867a4f4a2a6c4db09c626b22a0c9b112ae13644dc408d9ace26946b393d7011a344467d8c41005201242a08cdb19ce) (ReplayFast.packedGroup 6 0x18626eed37300d1356e66785751ab6378c71b8ddd07ae20143d58201193138de23d847f08e633026f1cde3199d38c629985310c4618a46608e0f81fe11e26adcc93199e12647078695007215d41eb87ff0eba378c6ad4e2786020ce2707c093192600e42ba849907ae20143c48c93194e14cc08d84e31bdf136c5d14ca78a6614c407280ed01d63304653864308f111ce299853108e537ae31b923288e703fc2394de587a6486a6f1cc99049a32826efccb524ce326a6eec03b1931365e29885351acf170c2084d5b8aea14cc29a924f196a499c8c78c9a9327148c04a81d50e720dfc166930b13253546367817906e528761bf837d1439351639e86b9262534de993932a9a5f27449a389d29a4b1d443584d1d8aea1a8c12285b085d30964174454d86020b7c17245418a9a150268bc5732785344602582129a1718240638301056d3406414878099e71a742724ce98d8613ea673c5c30829330e32785d90b5932f60f7888e996f173c20b4c9d84b24032647c35905cd30e62c983e780920f9a61bc301046126962ca933491e3164c2d847d586020b923e7d239252d1b5e34893488b6f00ec8e0439b806600b475042db84f605d41b6426d84da328a167c5830076080214ec237040109b614e8cc3059e32dc248826c859f330c39281c307fe14049348cbd090a3542137c03b26a5060614f826f03020a7623d8ce484df060423d829f091a02341d383a9074a373c6558cf5006e03ac4d282ed05ea0bdc6f5826f0faa0a2471091c10f521e1c08e817d053a389c1cc866306790a7601b848d1b9e03ac65582831b1247043d48787023a046c0e987a50f9e1e9c43987a10fa216ec1bb8c37011a07c41cd83ab074a18ac16d865723760d3c1a886d70b6e06446d4829d11e21e3411b92f3059d1f562be82891c4109be6e7808d19ea269407580371bfe30e48e0853d0a7e15f47108ddf1b120d1c9c082db04121f548c8826e987337fc6e78cf501d600dc61c49a5811a38c401b89a51bfe07f40758c3988f61ea43c3811d030e38524d2c03701d60234647848e830306044d28c388f5f1604315820105b21f443d0448f891e1e84100853f0a760b643d78210891f46543e8848e991f0a0c6f24c3999560eac61c8b2d050636246f1808c987333d424a8e14934b0a7c672849119ca1264685462d83ae264a2dbc2d905b60bb41a78191121a227a136c58300760f14136420d81ee0832136d1c104da1e82106c63108b9060614f81811bfe00ec2c1820d0f52200c1eb849919e50e066ee886285af1614338426d811a07c41d383a907562da45ba8b2d05aa09b2106c08d040208dc6d34181853e12340dd81c3030232ac6518c8f034200ec2c191c10f421eac07583c51a220b5c1c08347041a32721c0c3c5011a07c41d383ab1652082c3ac806b1b99083604681f1074e0eac1d282d506f22cac106820b0f3e1d642db806b05010b5e24c8a7883030a7c2468c3919ea12346e7808d074e0eac0c08d89068e378c594418181d600dc4d28ddf1bde382471085b70aaa158c1e4857d23821e843d587d105ae1b4c0c042d7811a07c41d586711c4e18ac36d879f05b2083459b4181806e30dc2be91c10f421e9c3d287b90fa21fac43881811b1237bc2db8da90bb6184470d418181d602341cd83470b7609bc13982db07020e0c16b85db05460a84038862d0c5e1d1c0c082f524c530e661c8ce58b0600ec9e34c39987212646744c399872126467289a51bbe340420e8d169873160c01d808d074e0eac1a391c116521e843d387a305321fac3ae8ce7068e0e9c1d48b63011a0eac59482f505da0a8414c820b078a07c4075875900e236941d383a916c602341d58b29041208341d28b7307360cf4501869503ba044c1c1873d076a1fdc2d88c390365313e1608d28853f0e9c68e8d37091a34bc69c8c951a8a34941a3808d0756313c594429d811a0e6c14e829f24c535164d28ddf1a8a10746ad4d1d9a3a34e26a8c4ef172d352e354833c9a3b32541448d51084e356a688c3a707520e945b18b6506f229ca682c1e12659336e3b48804891f08442a282d8891b123c2464c2b8eb21e02246d3c1074e0ea4170931d05c6007c31c83a70ac60eac1408d251a9634e466d848d011a30ac627c2991a5130ae1d584b51659287e8ca8212891f0b4424785830b02287a3b7c015003e029a247ce0f007637f49e0808d091e08e46158d050ede3474245862904021e9c4398c4e9857123c7078499011a00ec11c8c2a989f195434a8d66891f383c6fe8d97189e344401d93c10ede39b4745848f040138b61d483a506723692707cdfd278202347078cf5006e38b424782011c6308dc6d4448f8c52123c07687a10f521e9c414878710e6116c08d84db0ca938b61688a1e9bfb0e9c1d4931c84db0834136885c9beb08dc11c8da49bdf0e9c1d589d49b2f0e9c1d4931d1b2d36e634f86549b2f37bc9e08d971a0a11fc01d83d7100a1eac4268ce6921324241014d979bde00ec046823d04061ea44018db9074e0ea46cb93bb19a9365e01d808d047a080c3d488031bea365c1d383a9075601e4140856305c5365e9e08d97091a0f5a6fac03b011a08f410193c1074e0ea46fa93bb1ce937d60468595074e0ea4076848d05c6188c31c83c5011a07c43d0882910ba11742dd85bd09da3a3c9e78e609bdf)) (q (ReplayFast.packedGroup 6 0x16542c98ddf141a1e742ca87650b262fe42c8858f0a8a151c2c685430422174c07e8531007a4f3c6bb8287239e15dc0f780fd1cba1c8c0e2852706e64c741808c351af235d46b28d71244201cc0228d09189a07fc01687a10f521e9c3b187b90ee221cc07880f5247a09c40328063069a02bc0ed812b0f3211ec44b86990ca91e7650682110aee174c07e8e5d0eca102429889b919b239dc01e93cf1cca326c6c0823d024a04ac0cf847b1d0a13bc1438e5d1cee0f2c0f78723038a36841b985bd05ce188c42e879d0f4220bc100800508b9326e01e80fd0e46071418082871a064c724dcc7650e361ca44dc86a90ba60c0498e8723038a326c1b982890ba6102438d8d5b195e010498e80fd067a45ec0924c9b8ba60c0498e80fd081206f40e28359050e356c65781a7254d26e650682110aee174c07e8e5d0eca1c8c38d81c5193600f4092819f0dfe0a1c684837305ce158c2ab85eb0c1a26e264dc7650ba61024506871b0e5214c46608d0f1c62326c243823d0d524af2108c5d31cba1d942048a0d1932358c6a785730c5208423cfc5330a6a36ba108c531279e352472e8d4f07961c8c0e28289050e34b41b98d27263a07cc2de82eb0602348c2ca824105321e7c3b482108ecb174c20485310eca32649e786b71a9234f420d8d549a1f10246634d09849a08f46b44d03a39e0dca5c7c773101d1d962e98a0d171e340c34a85770d6e383c6d6824d0ec9340e5c78695081228342988d5b279e1ed401d857704021e8c3ae85b11aee106c73f4cdf808e4dd260dcc1b1bde283a60dc4d709c6282a5d0c4bb18352e3e66f8a0d0aee174c67f8585081214c40498ced19f24f3c5d083c5007608043d087a910060f5c23d866f0c462e3c20d84851c9d2e3e2bb81ef1cfe39545c7885c974314c49e78cff0a6638347098e1909de2eac26b8ba099ff12a42394cf99ab632ba676c6b70ba5337e50687b5849a094c62b45d3881228346498cdf0ba6346c3da8cec988b0c0417147b599f214c49e78d030aee11542998b8b094a343c68484ef07f6311467f8253009212ec1f48a410eb61e143da4ced8812324c2e98d1b19da33e667c8531279e340c20d8d0e971f14c429a840708062e3a676c4091926174c68d8d1f19da14c466f8a0d08aa1c6c3948b8b08f61aa4622869d04a6363c68745d38812324c2e98d0e99db14cc29886290c5634246f28cec998721fc661518b83c6462a96cce5f09de39ca2e9c5310a6a48442108d028b5b174c2d652bd8d3a363a94bc01f0259387e29985350b2a164c70f51db803e0492747c04723b510262048d9708123a3c044828ea52703f409251c38066213268acd15147939862ca8047048e084a72dc5772395392e29985350092011c70fce4524ce35fa6d7c5950b26338e69192671a8510262048e5a88ab14cc29a85950b26338c9338cfe8813115470f8409084628347328e4b0d3a36ba725c71b0e521aa26d7d2191c9e14cc29883fb1b5e38ba6bbc5330a6a16542c98d7724ce38ba715d2d9086d383e29985350b2a164c6e9cd7324ce381a204c4551c3e283438d87290d52383c7068e2b0d3a374c6b98e4b0b2a07c434e8573079213bc7098df70812188c2a8875d0b6208f469e4dd39c561a742498573079214cc298853524ce381c2c98e4b09de384c1e9921b1bee374c204862303ea217443f86549c9714cc298930d183538f693383fc9c1f10a422a4bf98a6614d46c092671c95102629985350812300c5fc84d91cc137de29985311c1d115670f8e5500de470c71e8a0d1d0a15cc38d8729243239ac354869d1cfe0f2429985310a6a4a3c25d8e3b24ce35ec63d81f1008e091c2d8886710da1d643b884551bee0192947c5330a6214d460d840117f1470e0148c7a9d1301049474e7f8a6614d42ca85931ce335ec9338e3a9c3f396c35b8e1f1c7a108c70fce1f1ca9396e68784231a0539062bb91c29c7b107c70c4e1f885238326f1c6391b8b03f41734d9b860245d22dbc5830b6d323e31c8c8e9afb004c00f817d024932062988535242128365068e7e980f1d6c414845b08b2151420083e2941b283470f841b1bc528366038c81141a12ac95e4d159a2a14cc60584d9182534562998ccf89c64d2a603cc81180e387c66786b71a29333e94b8a0c980f32046f58e7108fe333c2998c811bd639c460384bb190214d42998e4124ce35f42988c0f1bd639c439681cd1cfe13bc72d8e8f1b360ae46e28b46999f283426c8533172932066408e1f1c7a396c20d8e7e990314d42988e89199e484472d8c81252639fa744ce891cb6108c73f52bd9a2a4a5e0aa8c809d13365c744842d1cfd4a4e506929302aa13bc68a92191ce14a4e506871b0a661ca429886a90f0a37dc60d47858a6614c426d8784a46712946f55219894e11ca8c8c5330a6214d42098411003e158c23c4e8f8a6214d404285cf08313a2e31c82e6949714c473084011495398629a8e609ceb14c429a84130822004c736c55507b9398651884d714651b8e97786e29b8b0a646e24e5d8a6614c46f24a4b9496135c5264e4d93a614144e84e4782364a4c32b4d2f9a5e391c525851d149d391e284851114a9283673f8531141e14145064de39c7a396a12ec0b504b920de6f185388fff139c41b87fe9c7b14c429a92111b2e333c2158e889c6f1d1494e8de3a57a) (q (ReplayFast.packedGroup 6 0x71c07148119022018a72ac1eb23f9393e30484509c9b1c6439386a89c7710f48d64e359c6a409c21090249c6b1074213902e9c6302ec1584e1f855e182a70cce19204a10947984e19885610747994c2b98560472709c1b50382038a0d0c1e70341383e21e92009c0f079c0714e01858a16ba6fac1f723e51f3e01987ce8f870f243e14df1a70e48226f7cf7d26f537ae06193168ebf07ec3af4ddf858a477a2b4c6890ad109b6246826c85d315c4174430b80a20c2a3cac7470f29375e0f092ec9ba7125c6b54a4d89a629323c8c1e30f2136e601982009b5f00dc1004d1d8b2a34726d0c2cd26452e7605a8b9c9b1f059c98145dd83c217726c0c1e325e935fe3aa91fc99c7050c67149a5848e26921cdc03b073535ee34493849af30df49b545d783ae175a1e2c3c51eed226e0f9889a8ff71d243fd4d77895249a26bad34f0492095c7644d7380da35c62dd82709adf12641eb4d6b8afe0f5a2b4c56b0ad2461401283f5099935a6348931a9acb07a49b24d5b8cf20bf2693c2751aa1348e03c8075234d347e29c9321087134562308d089a1f1d142ec92b5266534260b784fe9a0706fc0db81a299ff1cbc3938533028a1334676c04f039d338e10e8314998f095412d93549937079c05c81ce990312742518fe098cf16541094c539bea0232136c26d19553136046823b046e314a61ac63d05cd308629a80bd039d2fe60fb83cf0b4a48125cacb95084e10748844b95a1fa108487d4aa594ee2e040898a0494a70de453f4a4da2ee294c8bb84d51841292e1c9879a8c0318042b64791858a02bc3c8929c94871d248d94a2f816217cc21c49b98e321c8437d49098e961aa2447c1e9077d151e0ec819088e71d6c42e840318711156239923308aa39ac22a808f0a8e11cc00184bb0a6606f40e286b70ba6068c4478c7b02aa273a447ccc70062025463d804902aa0fa45c78060905f05545214455811e151c2398533037a0714298845509761adc0d187850a36143c60c47858a6614c45528505154d11562a38473246606f40e28cc1081204340d181850a62115463a454788e6023c91986b70ba61e1463a802b02aa20bc4478c811c9e292c34a8d4f0a8e15dc92c488f8ba614cc298888f18e91e162c492330d6e20bc2e9803f07ba320425d85330a621e14637888f82aa29042828a428f0b14cc29884ef1832290428c8785183a198c947482f8ba6320429985310a6a39ac72a84bb18f605545208401145d1e7e25d93a08f3b18dc23c47838596036a3b6c6390cd5163e01b91b70401151e6a7824d1b75149e00083d688e74ddc047445582aa39320ffc0eb0c56467c27440f583de223c912889a811f023c299853519c5023e2a3802d0aee472c0478bf90a8e094c2bb80030f461d748d1408f8a4e023c2c783cb0a8e00b40ff85d301ea115425584731eee20143d58e5a8a4f14cc29a8db324ce35a222ac1ff0a8e094c2e980f50eca14cc29a845524ce1adc1fe44558e5a1c6c31082631afe184458341ff83fe151c1298527005a15dc0aa93a4811f151c01682530a6614c41e9921b08aa1db45fc8deb19fe11ec04785d28edb14cc29883d3243611542a3825327561e9c43984e90a8e094c299853107a6486c22a93ab0f4e21cc315857701ea4f32239c5330a6a374a07ac5d30a6614d423d84730b1e03d4933876d1c0e121471d476d8ba611ec239858f0d6e1db207ac5d308f611cc2c780f50edb12045fc40f58ba611ec239858f081203d43b68d73090a35ea3b6c47b0d3316248b0452781da03ac293858f0c8611522c8d1b5042107fe23d849b090607fa293c5330a62039407684790b1d1176180917888ab14cc29a869883ff2fe46f5858e800716542c981ff08ba164c2ca853b0b1a14cc29880030b1e33fc6f584a50c6e1154707847901ca006c935922102aa31aa001c45d0b26165429980030a4e16442e984ab0ec72e6426c8b948b2305542a345278006149c3cf45498eda1e0a293c5950b26151c22e853b005a094c10087a90f0e1dc4032800919da084601b811a8007149c70784530422164c2ca84af021a000a293ce0f08ba08442c985950a92000e204800301ea149c70f45498a761514076803924d60f5c3fe882908b613645cc445d8b2616542a4845d17f115262498e7e88bb11ec2c985951bd611742c742118b2616543b1858f0422117623e8e7e842316542c987630b1e08442c8879f04a2174c20480f50d461ca438d86b10a7615143ce8e0f190235dc4178bf90a9221fc44288290f560804002845d09de39fa417c4ab1a291e7601d89088ec716443cf85d30b2a164c10886a30a76151467f921908e62fe4707847b00764a6a34ccdd724ce35aa2c8c5930b2a08440ab87290e361ac43518a530a6229342828e7e8b1f14cc29a8d7924ce38d22a4c53b0a8a36e22a3c5330a6a31ac9338c4c8a4f14c429a841d242235da108c5330a6a37c49338d6e83ff2fe438d8729276103c612993aa800703c43b285d308122834298858d0a92151c29d85950b261e7c5fc80f5279e35dc0018d751ad648840228d09189a00b49d587a10f52200c1438d6500e61d6407b8d79243211cc6338e0e80072834299853524ce0a1c2c98dd70a624f3c6bb85450a86364403982891c020d1c13980030f721e8444640f58a6614d46ef40f18812283429985350f3a) (ReplayFast.packedGroup 6 0x1c12a17c55f2346024ca1784e3286151162ec9382a88727fc1608a2ca87b157c4c75401a87a2e1a3a1c7432801510605880af168950fe0db83c0a81b0cc4a06543d85822cc2a1cc267060e098a9fed3dd27fa19ba677ccef28722f5aa1dcdd905822d82a1cc2c1169150de4cc89a9058625e24d7c5bf0bd5268e4d789a2a6ff146c9bf54358bd215b2a19c8810dc150c659882c5176550be4f882c5142150b63b791d2a8570fb46b4497b89b625ea9dec32b058227c28f8c10908ed458e04989890656252a6eccbef058a2d0a5efc3930ef52d7e4ca837f12b52abe16081e1155e270c1bf89fe96832d044ba4b51a77a0b341628b2a968326441618988936f1c8438c91f0935f260c16189be933726744be84e3129125ee4d7899b12f525f64db897c935f26bc16282c117bd26de5a082cd285926be59d82cd16a125f64be89b69337266c16189ae96832f9c1608b58933b26745a08bed05822d7a5a0d16316812676a1589bc929326746ec894d05862522a16c2c5167926765148955058227ea4bec97d05862672a15d163134150a614683c100f206d4a0c4b53969e2d6c26c8b52969f138c26d8b4ea84f03fc2565425802e008405353cb80224f2aa0bc76f05cd0aae05a82aaa8031cdc5f553f58b0a17aa1c0ca7f16622edc5c88b6b07022dda86dd0db0c2243624a1c747076124b60408a928703074c1d181610d7619e4297838091e7250c49682c311e54f968dc833c955f1d0c1d8455f8abe18742af85bf08962abc30552098cde1bea617d209185e4f94528455f889e157c6124c2f89c6136c60f4c259836024a2afc44b27fa157c9ee872f0e421cb438c872704c607dc932856d0b920a3c050809b22b24614a0b4a57a802295c9fa93e5273d295ea008c2f184a295aa00d40127ea4e7c26b8a25058627da9fac4e309b64fd2a00cc2f14ae1364a0054238b3a0fe2a10c30104c52d761618b5ca83f46544d2541d8c720b922b2c5651711506e05c8056a7d71c84393846b27d55066390828306e22a4aa0bc05503ee16741e7872f0e5a1c9c225860b24ce1724265828f01be038408192f8a82b164c17451d9805a4762a09c57d18ed50460f281d903be2722549c5c9050129be5378a929cb706dc72d540b8172050c02b4a57a816295a9fec55327f9503e00e8019002208748c18056a81b4fb4131540b94560b0c4fe539f94a2289c16189f8a2b34e7c8ac4a5394a62ddaa04c28f052a0e2c1405407944e074c549540583f20a3aa01c7210e321c02a00cb5305862f829fad3f5169d3dae7b5859d07f94ffe1b88280955f167c1314a6f94de2aba9fec5550c1529be1618a6ea7f7199c4dc456595020de45bc455f8abe15929f6c72f0e421cb438c93eca7f3171c20a4c2f985e2fa41618b5aa7ef2ecc1618b30a7eb307c1618bdca7e701dc03a81cea7e3004400980c8a7df04141ad82e0a7db49941194a3789ae28da8dbc4af096e18dc33543d387a646da9f4c4e327d1249e0fc81fb124e47cc48e53eb8cbe19129f4c4e117a94f9e0898acea7cb135c52253e38632097a9f0c6f90ce14f7e41287f688db11b432253dd8aba158c30548418a5e363c35e8840a7b3108c43e53d186260c440a1822ea7834f0418b53cd88c6132a9e3c1bf025d4f0e26384a507f915962b2860aa78306fc1ba53b187da131a9d5c1f703f60c42432d21f237121064208864a3af00b48eb80f08c03181430053a5842e0cd494d53a1842e0cd4132539f87a60f3c2635395828e0c5c8dc92b783f60f4c321856c91330cc495b821711314e461fc8053062d4e161fc83fca6f7114c25a537783f207dc718537388c6131a9b5c56d26cb118c8dc4d759aea09549a75355802208ca9a9c0c9039d4c2e266930b098d4d2e2718b248c27363c3098b9ca693044c536464d8c9a2b3a9a3c5850d514cd612682371da94cc6763824d1e294cb60ef8d1ea657096411f824b1fe94c9e0a383169f1b092c7c6532389c6251a98eca8102262e6a98dc4db12d549ee93d853895bf04dc09c8adea62f0ccc355531383be076c4b6530d89c22e62589c4d91625442602493a9171e018a688d1091a214c2e0a084769e1740a41258f0a9ab704dc6ad53038a0213ec0b9925aa4531d2491452f584c6085c979c33d04cd4bbe9b9805e9813136460448119022376a6eec02d1bb94bb610b833ca57b3c6c78884251d4d4ad60bc817108ed39967328200a54f00b4078804923ad4a6e0a38314943f287c3d0528f871e1c028c9d1930f49399673287a09a23166c688526ba28e3e0420f912ea36704148d9526983ae0dfc44f525990821fc2226c163089a4cc2912c109095d486e9339217056148266178a57184b13646124241a4123be41208ed0a413096411f9052a067487c18b4f39a0563ce420f9032a36f11940124c17a36e295c60b84df185d2f665158be909be2f628f9c17906e938d671a90332056106c81c51df80aa08ba8e7cebb04823b223d6c5951cc21eb42d747db8e8607743ed51cb97ce28a426c8bdea36f46dc52884dd147546de27184e1182146ce1ad82e6a347252c8cfc98f232f138c0494fcf9f9e32047f4517b8e321c9c3585177a51608c2109d197042544263d9880d23b93dde21284369a971c643938d4a8fb743e43ed83b09d0b1d6c1f44e7f8ff20ec2735c5950b5d39963dc889a9cb7))))) (q (q (q (ReplayFast.packedGroup 6 0x794914545187521a1c39952fb8bbe4bea65bc085196d459e8b38232a72f1a342664fdb8c7a0b8a2f1c581272d063e0b0818f0bc53f467f18fd108363f6a061c0c30461513e291850d14f9513685c90ad084a3d3231dc63f0c761cca267c6890e6618fc267544b817e469aa24c6350c661ccaa23d1f50d9a173c1b95299816a4a62a21c5f704122b8aa20c6830d0215b2a1ac5e128694db60f0936ca0671a44819543d8d0a1aa2a1dc1e100ba0b1c9b6d36d01b550de1668bcca85f1d4c72a530b8d861afc38f89090cc6198498583f3240950463318908a80f1d2c37d4af783ce068a560c021082d01a632d890880cf1a14266400180d20004033496192c22b044b782c115ed482685d8491213d33be677943696a316843994b418aaa158c904496796a22d024b0c967059a0b0c4b0496795760b144b352098d824822a00caf912e20b3459042b983ee0ae23e2c1e122fd1e7625b879d095d0ece0f083b28c2f17d430b87c505514fa62fb887d08aa0aa29edd36d01b14f3601b8201236a04529dec39124554e962e58410a6e7198c3814ee39dce1084771486590ca4662819c1471ad246e48ef9032a67741fc8418427210d4cd638a871f0d514c0639087150c41115641287ca823f11545064119823e001408c4dd983de08ec02393db03f9204602486110ae209644084189830a06247cc4ae78b0e17aa52fca5f15f60df45734bef8e8a1cec5f74b5996b23762978c4a319c9462656182c315f135be0158d6e861704041854e1f858a46223a1c5c91c3d15ee2c1857a8e831d043a152cb8d124f32963c6872749356e1928d5aa57f1a249b9529b8bee4bc26e9c02f1ba536e62be8db8a51b1a4494d51df8b4a477a707c5c71c1d35ee0a08d7a871f0e3c99d4e2b8a5e38aa099c13702653dae1e68f6aa4071a8435190be946f28dc6094fed9fda125c24c8fa4a03f171c2084c1181020d94082817a961f2c7458784db13d128ee51d8c1083ff42dc85d907703fe3e7a77cc1bf09fd303e287851b181d302604184f702f52fa680f8f2e96930aec1648b48847b08f477c82530476416a5f3c59f045928ee5f38a3b09a229125f3c4df18112d665f382bb05922d625cecb9d17d13b463a292bf0c2d3b3e7688ece9bb3376457a51f193d6277c16189d896272c4c4f684d713c92c4e2718b12955f2abc5e651d589aa2c3a70fc59f1c3d473e76d9085048e411a8d1d357233f3bac129900aa31b1674220860aa2ff2abc96a505383ca076452f4aafa58e2aba80fd01d083e407a769d28d19cd08f67698ec7047a3c527facf3704763cf274cce99047a3a9a795cf37048e3caa77cd037048e3fca76ac1f905193b469959335239d3b2655e8af105862c1a2bfc57f207d23be15f82c911dd237e45c88df09b2238275dc02d00c247548e0424384863b447648ebb048a3afa768ced104a208e476a4ed19da23be2121d05304b6090c1278ff4a0a7414c7f782472031414e129823b20a515ee2bd8575207944862bb857d0b0644ba88ed0c109463e8a768c23d1da1413631586569fdb427c24d8f9a9d9f22247748ecf1d79222682688891fd94136129823b20993f7677482511d793d960aa8f9e9d9f094c11e8ece9d6718a432b49f3857e27ca5f3cbe7057e2cf26eccb1b05862afa316c3790c5920de3a28836999f15f48ec4445888a480a605c64323e12f6601b8eb2951f2a3c605462d82c218b2511cbd927d2288a605d411280d122e7ee848b1f992f363a383b4973b2f7426d8a269447288c5134ab581d61eba557c7470c2d288e26e8a22831b074c0c64a3d82aa3eaa51bcc0b09b228f2385d2c725a90d56385835489a7333c2698a3714710f361e783cd07f92a3ea0881dd03ae274a527c109096528d613a816d07160dca4e8c275071a0a324e7c089051513c635c81630a2213c23f4d3330fd2178a4e5c9cb06f60dfc54749cb956a0de45e649c38e5e1cb42e48281125a01f40e74737a8760b346ec455f83c61cda21ccf65223a45fc216842922410e061cb8294827304e438c8d65070104e6a1781390702179c3908bde8703157c21c838112951cde04a851b259510e621c809309c6500221cc55f233d0e064f882c114090b460fc828a8273270c50789c314fe50bc55789c3139617f4a208bb70126076c38c85ed0e4e0b4418c8325077a47f45c88b3116d60ddc1c281b70a5e0e8c09c42d1a85e2abc4e189cb176e17f4a20809303b62e4429787370e3217b43938b3107460e0419883bd23fa0ddc1c281b702732ddc18981610d760b4490f83530fce20940d9843902720f7c36b8ba287032cc41d1852f0e421c642f68b6b026e0e041c283c1036a0dc416891bf1ab61f7c41281b3086e058c1ff85031755272ea1e89c3955e50bc8cb91a3146a024c39d81e30bfa293c4e589c3016217f44e585ed0e4e135c26e89cf139a4d0c29c8d1f109e0f7c40f9345173a2742527d33310a61f7428e873b03c61c6439085ed0e4e281c8c680b11a3e280c1ef8385077a0f0418c8331036a06dc500837105a246fc98084cf141528d68d181e3285e296c4ff80af0e8217f451a85ed0e4e135c26e8a49147e4d0c68f853907be213c9a2881f173a293a8d1c55f12952abe2af91a32802157c8d18093232e510c5578a048097012c10a4aafa77a0b0455789c30fee215c99947058fca) (ReplayFast.packedGroup 6 0x11be1e783f30282132c237856ca5bb4c8c4b6501ba0321a7480d52ad813a4a5a953c5ff0271084614a80790519052e2f3828c81cf052c0738210a4eb09246c3c5831b0d460627189da970713641f68b82a1ab17f4a1150cf8d0a1ac2866c71f1211432e05d82b6a1931a1426550c78a363b42808ca050126138c5c34fa9a91a50f27a1c691264d3bbe13e8cc38d9a0dd25c7c27923cd083e1079266801f120c00747cfa35a0a3a1e5c3cb085610b4862464f996e2ed420945ada8ba202a2a8cb8f1905153e34e826a8797153c1e5842d1f51153e3e783df085a1adc02090d51dde43442bc800d219e129c07f83dd0aae431a006c4bb0b260f1c34e84810c52153c006800907d2202c3ad880910e6219c2a885ad0c9d1f3e2169180879710b41e591808a9f18a42c9857909761a7422d882b10521d7466143cb8f9e10b41e590d5094a3bbc2a790ce879710b4777842d0f9e11ec024901102aa15e47a1400f82aa03b41e58031001d153e0aa80ed079611ec01883fb2192003e02484bb2196153c2a283e9101e1e243b9800f022e022c03050cb82aa03b401880490976116c8658830a01f0f2c02484bb001e20c422d4f43997a3aec3d480950f0e04623e7c42d1e86403c00a80e507ba16240aa901121aa126c3e750cb8f121dcc08b809500c1403e8078f43085a432c86690cea197432c25d918187f64322863d25b0972431c80850cda4b612e4865d01107f64344863d0c928ae4ea26afcd5f0f51403e7a18425085a155c1ee80132302126c24183fb218e403c86850c7a19618dc866500f8ac6105421a900f0c6e4352807d00f218e475ea2b8c38a30310b48688f4302aa10b48088571006203c412987a91bba1e1c3b8809500ca002408b4f43885a3bba738c217056d1e3695680d68e0b075404a8dde8c37148c30d8e150ba21e34382828c9c430de496e4e1b863a0b0c5574e1582c20df40c8444d8a221132704c555290537fe166898a9bb3094c9534dcf8d6e00ca6c7c2991cc12a0e1c983c09087047ca2448238a66460235ec47b02523fb20d6c5570bd5059e20086bd02ce363c5418843035a208c21b4da98bfe36763a686209b1307a4a424d7d828e1a448cc8317188f085c1a140dd8b120f7206bc0d7035a03721d0c3a1026e1e62370c49509263e9211fc08d188e08fc694464b8c9617543704a838a722a0c279482d883a20b269cc75507791dee362877a99eb0e4ca2c4cab8e72511264ac0470aea3672638c7531ac931862a9855d0ce1223e3a9888e98770b2c10480af0bea2b8c98280da950f0ccc34386b08c9b193456d47758b86105a136c26d192915fe15c9404891f160c2bb90e2868f16042bb913085a715d42bf42b98ace15642f5421383f20ae2107d1b90f61082e6b491df251907f63a883350d61025e343831280df285c31040339b5201bc73880331c421cbc38e83ab1c3618843088b3280df00cc71083ab074e21ac70484211c2900ce1098da9074e0eac1078e710b8a0a1c1408cab1a7200cc00f808d046e07f43d087a90f461dd43ae8c3b1b9e082c6be8d3900660eac1d38e7110d63824037808d046e025c1628e1b18e239aa105c3ab074e39c44358e0900de0f241bb808d03e206ec1d483a519ea49d40c180eb012e1d64160820b150d083e69c8213074e0eac1a38d8910d617141438e09050232ac1e4806f195600cc00f8da9011a08dc61d8dcf05a607f424787a1001246541074c3b874e0ea417042d399560e9c1d58b29011a00cc1698dd918c10d1e1bb83a7075609a41458089091a373c1a38b28842736a40468dff050a36247388c61008e08fc1448cab1876084c69c4e71811a0a646c44d5583ba07844a9418983123c8c0c38f4298f731ec6aa4dbf83e601b43ac4c7b9b7e2834a4b853508a231ec0658e7123ad525ea4b860d1b7e283400185af10de1eac0788c7a8bdf17bc07854978aee2832738c5330a6a011c0248e70a92b12ec9d44dbf941a09346df4a1f8b0e4efa29ec03f014d084e0368a1f0a7a14ec1098270943f080450f87a10a86524e3dc827084d715dc129826a943f287c10054918eaa1882a47c685098d5236332865d0ad9522e1d586070e6552260f380a3034d19a631b84a50cd105ce0bb8172a90f1a143a986b0a90b0e4415354838ac619c2a40d47d07a214021ddc1eb0775223e199888e881b51f42b6840d0a0148e69c0803701d648e2a36c1790d9e0dc21e8c3d10b0a51b2a3fd4490c6e18cc0e484caa68b126c689531180820f720b9c17300494afe24b9476a3b7004c8ed440f88c24afc9a284c90e3e1a340df91850ada103c28143b1a6220ec2486c90d07612b06560856ca8fb1b1c365856ca8f7160424386dd1d65049e00b8023024d4a5e0099296a8f300fc03d80a6a8ef124c70b5475a78a31a25fbc52f0a5a14a45fb545fa78a517c6795461a8c25192a39c0f11aa551c60788d4ca8df126c621546d8b8615b2a35c52f0a5601cc2de840aa8d314bc295852d0a5230641f68bfc99e714b42948cf2a8cf094410054658a5614b43148456a8c714b429481550906139ca2d9461905220d2a2fc83910154f16297852d2789517641c84e6a8b714ac29680ed08b1059602483e480e31ee4038827302ca1d62a2cc74f07790a762c1829ca8af203ca2ac7ab01e1514e28e837f1b014fa605a93e8a453)) (q (ReplayFast.packedGroup 6 0x8e6a6e844d04260a5c0fc828d0ba2179c11c88c711b624a449581d911de17d48634239889a07e414685e70ba25374682821303ee418483581e506f2233c45288bf0bea3fdc8218239155d4186a6e8d0504260a5c0fc88cd16b20de483054dd9a0a113410981f929ba24a44668379051a41842f382c312795376682844d03f20a342f388fb0ba2084c0fb81e520d60de446785f505864f8c557506b842607e483082c3119e146c8354d0583f607e42268add118a247c0fd81f9089a2b74493c91d03b207ec0fc844d15ba084c14685d10bce248428d94e69197232c28e89269197232c28388cc924f144449d461b8d6a1ae435d8926889b544448982d1089a028ca6e8089042623e445380af05823412226c73d05a20224a9488c103ae113447f93270c3623e2a94c37f118153860fd81f7066a5382834c21303f607dc0fc906920e20a648275511aa2223eaa91c4211e11229610982970576229416880a3117d54460b581f92a4654426efc5d11bbd0efe0fd81f706620c441878717036e0efaa93c33707791c3e0f4870eaa4b06d415355238eaa35944b048eb8112548a109c8eb03ee07e471882129163174455744bd83ee3b3a17bc4bd1161084e47582132a4a114217ac35105ea0bdc931552583ee07e4917536d82c2157a492c929117b22f426c89249e5702c49b64e999e563a6474b543b864e50ea109c0c70c12084a226c1f9051a0a2c2e880890899548e2e89404aa43179ca129404aa3f07ec0fc838d15b953760fd81f907165372687c51d1a1d547628d8b7aaa37028c16855198726545e0fc814aaa2b07e40b594250515544e0fb904882d707e4525816b2a230ae4146415d83b601740ae53bd8ea64ef2993c179264d1c1ea7d86af0dd71a1c19c46e98dd61c1c374550f85ba0dd2866c6632199543603d92e4aa17187430f9448aa13160c2ba9008aa0f1b847cf48e391c6176447355058d06169a892c49709024492942c493092211f4893418983124a12a2ec37d17194c9e0fd81f90d9e0dd24b0d42505a1228645089609e932e7c1bf8a7893533d2484b842b216126664d49327133225a24aad45d12a9540e1e6865d0cca37baa80c1e31bbd53fe19b8cf4a9fb1d4495154fb8ea21aa2355c7510d5553e6422930515c553de39086fea9eb45c47ad50ada17220b4856510d8e3e1bfa880d1291ed2108c88f4841873e1cfc4204b95972a4434880841b222521062f9884082cf14140b354f3a34223c2a78c1e7014605faa77c32d012553b605d8e70a4ff0df493f5433a8662142541c74f150553ae14a828f070a0a02a74c7470586186261dc05d1875539e2fa82c31da1539604a8790a9c7071439954e18d0e0c42a6fc6af012553760b6836ca9b714b4295845ea9831d4c91553b9a9824ee209dd1f702750ef63a983bc83fb1a1c0fe51c9a3920f5aa6cc71f0e2a1ab2025c59b0095535e355871f0df9184e2828612a2d30e1c8b454d5950e35943a9833e8f07076c02e8782a9a70c24118535183d24d7a7fac05d1d353cae79582531fe949760f49350872b07a41ca925ca9a31aec57754cf8eaa4a8aa66c2690fd14e0e1be9382a99702548c554c9837e06dc0d25165818e45928b4d1692529531e745921f020a04baa62c5530aba01baa61c5d91da13ce63aa83429c33386479c54c186fe29d29dcd3b914e911de361941108ed52fe39984f527e152f621d8ce6a7e318ec23b529f87164a7a990c44327e146260ec850924f52c868c48b20953b141428d851315392bbe28e81d925cd2aee55d932115dd52ee2e6836105013946214841f1ca152e628c851316154c86990929aa96f2b5426f89da9b83370456548d391c6234c16188da9a3f077c68f4dc195ae0b0c55b43cf879e0fcc6e090c8a96b137c4b654b38b7e17043994d1f816a17dc68f48a591b6229416088d2a6a74fcc9a954b19596258c1608ab6a95327641628946964b2c9458f84e313dd2cfe59f83c09a7f154c69f539587e61a449ca49bda95226f2a2ed45d05960b244a654af8b0a52b631b8670937b2e244de8990a9572e6c56782cb131552a6a54898905962b2aa54c2c9059a258a98dd31b128d26661648998a94f3df42b685c5234d526e26e949aa63b4c74508495592aa27aa5f1cbeb145a13645f154a58de612daa51c68729431d2c358549f8b7e1714969549d93d22c742708b04a937278c2718b08a93324241a1534ba69627baa42d30927f25212636c55518d9525e7a18109237152168d682b297db09e41464b6d96da284418e8b88948b2fb452284df183d520e24c8d8692ab25541638a28a8bb251c4ef82cd13d55116232942382824322890c63708ed40ae4a4902989be25f22bdd1210af640ac2b89028a803196c330856c950f0e44928499d8ea62a1a4bdc99d12f625225f6cbb309b228424dec2c715ad2686a0089bd05960b244d049bd937a0b1c5f64bd78f620ada4d4c9a917ae2c1a7e3d4231f76125c7e354238932126c881536ba61246b25ebc2c717ad4c9e16582cd15e12c4e5338a6909c62702587cb13161d2e3e3428691067d2d267e984931f9916862d0868507f12ce65a48b39057e2f5a4bcc979057a0aec4cc497996720b1c4bc499f8ac62e3a4bfc3cf07e64daa450c8a1133e25fa59fc1b9056d267e15e82bb133d25fe4bf82c7167d4c8e05e80b70829) (q (ReplayFast.packedGroup 6 0xddc15088c70e8e1f1496183b30fee209421292cc85eb22d40a582f5072600a447d8213015e0b142fa814b06ee097217ac0291282387c109425d8f8a23ac961402980520bd4453890302960bdc1df825d070a23e212ec923123a547c12e43bf82960ddc10982c12a390bde0a583770426231448f9327070a234446388cb05822dea17ac8a705ea00a44838021002e240c17b95190c5a052c1bb85d1077e1de43c788810bee234435d873b0a321b9a2fbc14b06ee05849bf43bf83c6084c05780d9012a230217bc3450052052c1cc80292a42241a17ac0291182240c453890705ea54648d8891285eb084c45382c10052241ca9091b1125d00a60a583910d72052c1bb8213005222b445a88ab0a5e17dc3a492d116f61fdc3f7882510fa4a6c1ff82a1116e145428388af116605bc99384fd1152118417b93888053052c01482f5077e0e5c4a043bf82960efc1cb8932877f084c0a583770e92375c96887f7104a4f645bd42f582960e5c497402985ea00a41df891703ee07ec7a18924877f052c1bb834e8053052c1bb821303ee24a4498873d1bae0ecc3fb87ef0efa2094905884525364a6401483bf03ee07ec48c8f43126e238402594e10f6624fc3b8861b89b6320a17ac14b06ee084c17a892912621cf41d987ef241622f43f688e085eb052c1bb82f5069f14645bd42f58296248c17a838b12390bd610985f70c361cec0f18529015e0e8c0fd81f703f21fb446d8209117a410c822834f05e91fb60fb82628d73084c49088a7058223ea316c0a72809097610985f70a5e23040ea891302960ddc1d1839911f60d1499382c10e7a175c47f87f70fde1fc435c85111a8a1fb4412920b10be22043728579258a4a6c12e85990c4a18b2958c0951bad33b62c293e0946f134c5268a3680a7014c67652878a3248b293dd10b0842444292cc179263d488e103811f24c9486e0628024a41b11849e380ce8c93058c324925924d148160f192b0a3cf131c6b4868905c90d8e1b18398a38f03ec0c98124855717dc15551858a32530a8c1c3970351449602090c781fe129c095506b8b9a15b22dac02f27520124407875b0ee6219c03284e1249d16ce2da853b0b65056601593ac8003034c0ac800096a316745a8446b88d618e408543cd879a529a834c3cd280141861e69434a09f0f34a625049879a4c524cfc3cd133d3ea61e68fa8a03f0f34a464f7d879a5202560c3cd158110361e6840c9dab0f34a3e440f879a103a037c3cd00dd05ce1e6817282d30f340b44e71879a4c2a6fac3cd288137c61e692fc9bdf0f3497d42b5879a0ad26efc3cd281d18061e686009aaf0f349be4d55879a37c2682c3cd26dd31361e68dee981f0f347be475f879a1d7a5f7c3cd25f12b761e691c6942f0f3450b49cf879a479a4b0c3cd1be924f61e6922292770f3490641ab879a06aa49cc3cd240924d61e6918292570f348c24025879a00922b6c3cd0ad9193e8d6864f203e512a493c391024924861c8814a923f052ca8f83971189178e31585e2923702346ab82451a6523ce3428d2491df070ca7146778e7219da46fc4932249234e2fa94e8919f0eb49dc42398472234a421c08d10852336299947e91871b0c37d48bf8aee519a14ec03b053922f615e9442914b01e4a0c48a382e2543a11fcc4d047d22262ff8e7085a7160c16947db83ca35523e4c1e1286d01a634080688f871d245f74795879a0a5c10992868e27076493d4677858a4bda099c1f5026518b60f987c2889b148460743bfa65622221a8c31d0fb50be65da921a85a33c5c0aa8fe285430e5c0a5c2a12a36052a151c1e10eee461c90587f515c61c2415142a1917e0a82151c2c107690a860a5844d23ca0a8c10981f91206229c483862d05410a8e0fc8213115624ac168828d0112174449487452a010a860f282d1051a02246ef423984260aec15f892a82d706dc18b414baa2a23ec46081fb03f2113456e814b06f223e20a5c1f9089a0d441df816b118654540a58917042608e448d416b877e07ec0fc844d15ba05ac46282a12a2a2472150c1fb03f2113456e8213117e248411cc2c32a3905ae0fd81f70542413c11c834f077e07e4151828d0cee11342f3896105a205ac04488c711be24ac0c8920724590bd63e587c903660be438942a38542544c10982c3117e241a150c239077e19dc834821305420a8c294844d074607e41a782f5029618b233bc1e503c60764463816b114518b63a28906877f07e410988cd12c20a340b588bf0ba224a43ca893c86a308e40fd81f9089a2b7410983bf114a24a448f88cd117e24f42fa82c30e8e38843fc89cf03f607dc7a189370a5a07e42268add123e084c1d1862d0a42143c49a893b0d86216449f8677112e0d4483448a5877e229411c88bd069e41a245ec1fb03f2113456e88bc914b08e410981f7114a0a6c1509048917b249c46248a5877e07ec0fb8f43089a229476a85d10bce22f4a7083bf03f607dc7a188cf2a3a084c14b88f30586135c49c48cf83ca084c46785f5058645fa46fc51b118d22961df88a50a520efc0fd81f704260e8c45f8ed50ba2237c15d81e525a21fdc0d98131061e0c5c343834291bf084c463892b03b217d415f90c6914b084c14b88db117e234c45248bfaa2e11321dfc1fb03ee3d0c1df84bd11bd08e622682390f362582452d51d117d) (ReplayFast.packedGroup 6 0xc932472d80062582394c00312791c8e00191ec8e37000c8d7467f800646a22f7c0030e65073e00181ce8ba70c646638d751fb9075e0eb8379121a4a022a7ca2709a2289229ac5350a9e2c1426c8b028a9f137c8ea453593c6279426889e88a6737d435645318006064c8d744ef86fe48a2274c4df174500362b9800c89831e8c3ae8dda88e7058c8c44003800631ea11dc02d0476337a204ca0f09a2282a203c3910685101601a83d68807157497442cf92a6254426b8956839b004496d41c5852a0a3c13e8398837b0c0419f411f8a0e2992047c581209901ce3d582ce800707140398535037a108c20d8409000633e422880cb18ca28346d682871b1a023c69e4003881207140de842300e6000c506853508a20fec0658c6b196a36cc1438d91011e350a001c409038a06f4211872d039a14cc2988405187e315c001811f2466081c63a82b709de12ec1438b4d05323142001c3c9141a000c38d87290a6214d464686a90ae61a742398c75243239742e98c5d03ea18ac274887f10ba100c2038bfe88e714cc298854e880b10240e281bd084628340398473023e1d94919802b048e07c402483c90a6a114406580630ed61d6c8ca8c3918ce10143ac8ca701da0a1c6dd82991b3111ce20481c5037a2834039871b0e5214d423985d30ef222ac35484510196130429985311ac6353c34e854f89de2e82260c0490f6a00b403191090ee612ec4378e770d3a23c2239c1c5037a01cc015810d141a01241e4871b0a661ca429881550d5228dc61784c109621a742d58e5d02b2379c3b581f501d61d6c3ac8405187110260e281bd0836108450687230e3638941fd8c871c8a392c6e4825908121bec74988af0ae61a7473988f1243221b42e9877102b1102664385330a621adc91985d31ce64b640aa84bb1481071629885351b2e102420841bd80e614d40de88171c1a397c2148cbb08a2032c6378db7038a0a1c6ca41c5941a023c6a441bd941a01cc29a845107f638bc63780cb1bb23522039c0730a6a14c43c284110c1a36dc6378a0d04b2000c29a8531082235242bb802d0cfd023e016884d1bb21e84456808e80e706f42278072837b1cb438d862080e7106c211860d037a28340e280730f6a34b412c8c4a80e72834001807318ae34b42bb85ee80e72834396872900e6023c10385a707f60a1c6328d3d1b1a15dc14c87ac80e71574506800307921cc439687230e361ca41ef85a7244622ac2d7886710de1ee43d58473189632340f7828718a216f4039885d04e632f431583450ba6371462e4473941a000c45585af10da1dc4433875b00922834a4a81590ba637dc73b854f1a9d071650680030e621cb4391871b0e52328467c8c3f07f609642d38cb52446012466c85730b5e219c436875b0ee252540ac8cc12432174a0deca0d000600a421187850c1a06f46508cf90b0e0fec2b68c3f196a188c12c8c99079207bc2bb85af08e6219a0deca0d005206f404782070f0a14cc7678263038a1d942c284950ada2c3c034901f29722c120e2c5330e5253ec58741bd80521e141ef83fd0b0e15b4143862307be28342f38289037a22bc45941bd837a07142989219034a14465568511176d22ce00183c9116631d46a781f30b7a15dc9ac80f08f0b156c2b185671bde1e123bfc0490efd22be2998531115d22ce29985311b223664457c4ef0976307428c8c18915b46546c748ab8ae615dc6b1482f8a322d5a3c2c71b0f09205e21384211c191e162aa85670ac601ba204c55b0a6214d48c89211082622ac00c8e7524421e14204842d196a33646608579001a2832204ccd3081204342584785915606f40e284ab0346205c68d8e7319a6391425d81850f09205e0e281bd034614cc2168cb51926330425d8c3f102e20ba455c8ab1c4a10b465748ab884e10a466948178a361e12279c6830d021c9c6f78640886f058c200842f102e207c41f84370e1a13ca454c5191485229e629891a90eb28744e3837b139120ce28c9228904f209c4fa84e31695209e26e84df13f91fc6a4e949b1612137c4f647ed874a1d5431d47b3a3be35a23bfc4bb02aa03b427388350eb620a44194779894e3a223a4d1e702821322324c5190a1a2eaa288ca7f0a222eaa014c8a70052244c3a4890702960e4c47d83970c9223023a4c14b072e5482014c7490426229c1628029120d1d264538213015e052c1bb8903069e1e5c47d839111811b9e216909c8d731ce42ec92a08c931d1c0a583772562084a014c449005118b60f180d88aff1d1430c42f78bb22aba17ac5110c9109767a183f88053052c1bb8213005217d412e82f7058a02bc2bf82f50f8a4b0c2168b7a8aff078c05782c50e8a209c40f877f109e21d406c8539077f10b495042f585ee00a417a857f259a09741098745077e21ec9508421084a1e422fbc51b29c915fe2bf814a877f084c0a583bf0aff24cc1c98922877f078c05782c50efa03643a288570a72108c96642f785ea052c45b82f7072622aa1d9c46109910bde456825d042600a42fa814b06ee0b0c5bd92d103ca45fc3fb8825084221f217ac8a70052097410982a1858a17d40f1918484bb084c01485f502960ddc45382c5015e0a8412e892885430a84014814b07221834a12857e8543052c1c982f502960a841cb88c88543084c45380af00520b1417a85f50296)))) (q (q (ReplayFast.packedGroup 6 0x73a64fcdc70856327a9a9caad2451133e2678deea69f05c46cc53498bbe27929a3c4cd161d473e21290ea848309048e7533da6f21ac25e0cbc114592b9657289ee94a7294c5c3530b8a42148c60a489f82e22fba39ec33707310ec65c38a0f176e2ddc0ee837b0e7a0ec2371c73d0dc6227a93ed45d16e5331e6638f499e922e028add30b1e01413e9ea82629e2724ac2654ea98bce1d3482786210bf2456a751cf131d4610747544f138856107c789527981020a02237c02308dd128e93c84a324fa1212995c10317dd4c7e1b3828aa62f12bc081879ca62b0e9419d4a5f919e297a985d111204209ac88252fd849640da97dd4bb051d4be639d94330a714bde34294a0a5df0cac0494823904617ba974c751209d4b6e6fa9410a5b337d448452d19bea39cc37685eea58b020c2095013920608ba04fc099013e0092455c23506850d761ae88aa82db05bc0b643298652024a72ec6c30bdd05b60e188ef02da3972779d0d92026094c77952c3840e08b4398c08d0e614ac6681812324c91b5e7a191df0dad1ece3d98f42a53305cc27e5281a0423c041299110a4cb06fc0438934a467141428d8a6495a71464569492386e605c4491836e84db09b40c05223875224d401281cf020a0c5a46ec4bd11b92f0657d83211781488677b9219a1e6094c80b46eb8dd61aa28f9cb5b15e92c5658a89ef09b22c7a8f6c51b0a2629828f3cb170a1e299a2e9c5d3269d2b4e2918a66959b2b245668ad5156e184c56951d5899e4e5c2b651afa35e024a7edc1411fb52f563468bd4a35f0cb41948a04a3530e9c0e75191829641a437e518f805a4bba8c4c935068145f62109002a2cf146c521508f9ffa423c1298edc93af21d44eb515ba0d23932884cd051c0d437601c8f849ecb3d94773504d8852420a822c15702b63ab2821c1db12b93f962a083129fbf0e94001884d09693f762a083169fb711942644d7b926a0ce22b4c56908de35ea5adc9df09b22bca5a7c9f9169e2d6a7e5d34913e132be1ba86c9195d3c7664c8fe49d2701ec2234827904e2d1c4fc84e116b5334e157825e8e470e9c2f7872319a539de36483749ceb39ec20d8e569ce737d43544e5f8d9e47ca72ec8b50da139566fa94fa8ce3161446086709c9705c40e7810106e939164269336990f17e46434e2fa96a251a0a4c0190291389694582329a3f2dfc5958d1f140938365a18a2d1a3e2f426fbc1bb0396038a6f3cb030679375e2a988169b9321949334dbb8e3604940e68dba91d71d4c4754dbb803e03226dbc903045536ce5ff82629b5b1cc440b4d9981c2037c0e7491d914624726cbc5410bdd36561d582b3234e013469e4d91809a08c26c6d30908a1358e19c917a9a9f1d2c3da4d4989b2298a568c9db15aa136456846e991021ba26a2c9db232e2b526a1c2ad062d2b9618e8ae49a7b1cc41184d2d861217ba3a4d1bf0e91346e24f8484894712142519278886f143c21b4cf98216009266fc71f268e33662e08cd38d9215b2411c8230d1a15b24c2c98912960c744c24bd38a9e2f4a5eac3f30b4d2f4e5e98bd509b228222a7c54f09be13545ee4cc797022e7c4198b989983024c50a90f916e132ee1fe844924cd32d696987191ca932be366856c994f0fb41fe4ca18756231490b4c9b9ebe3d642108f5a88db3b5423649ab9356138c4d34c998932126c24a912c8a831a3c345856c859f15041674c9382e61402646c2970426181c3018c87a03e393263dc74b052e084c35288ad20d131d62e585ee98df024c50484e3173131ae35286a70bdd319e2e2856c98cb040c3224149803e052262ec10b0f292c262d086a88ecb1d940cd81951611315e063845098a71bc437b85ee983b056c60e4c4b80fa0322350cc4b0d461a8488c4c51a2f61902625d0dd0d3a4362623ce13034130fe0418ce6986b168ca694c1d82ae3ac251eca3d1de52ffe9ea83fc9747081c04681cf126a205a5d0c74b0df92d5e49a81ce96a307040dc81a4969b2ed42284b4b988e0cf2584c149039d2c0e6fa872894831d3c59f4a278de6213250ec44708a1283618093d493eb1cc411949e59a4a1abc2c28df4939303f401246df8db21b7c84949c78b121294a5649619316252c089895a92af24e437d45918b224e024a8c17309fd25060438024927f3b5427d493d8202052249bc2bd058e2caa499c28f06be0a52497c5811b5d24a649584c8924b20e427249238c7a0b92490ced50a010dae1b58280923f487c96f8de4923b05d4012491b8bde1bec1d38398923305d40b88024922f04fc08549138b0e0f32486c8d10496093478e490786b2487a481c051009a073a321c1090c861f5247fc573231d23ee1b281ce91274da409f8478910f128c443917d1ad5122e26680671125121e26581410255121624584851fbe12747e54485890a121c7e9448b89163f9247cd1df27aa0cd48cc48eb8d0e4c5a468d00d217e094c77648cb882a104c2e584fe91930abc54948c7839e05a438d47ed895252ba001c0030fd9014e0018052918b000c5a848c18006542a45ec0031fb522de0019352916b000ca5948b3800652fa457c00327e122b6001948a899f000c26748ab800630d242ec00327e518ee001863a909b000ca2448178006459a3dac00328a11e160018c9a8c7b000c31e476580064cf2081c00302051cce001915a8e63) (q (ReplayFast.packedGroup 6 0x26227adc51925f133661f98cd910453d5e7ab8f5b085210ac87a4f5b9ebe109c7ad493da4a6354496248fb927a23ea872c093170e0cac50750dfa1ca437c21390eaaa2b04840c980530049439687290f5083643ba4a9c1d512a525160f181d91289047e28e811ea6935454a8c844f00524d22a8cc26504863512a8ac2652a29545e5248a5509ae296a92bd2570b5d54562e993791a4a3512a89c65f0cce15b2a88ca6115e2459c58250e1814a02746f850dfa1c2108486f550f90ba029a7abd0e521c210b47ab50f1a1e2251a98dd31b12e1492e2ff867ca3272b5456d8a5d0fd22b22878c9df05822762561caf905822b0a876c1211aa932262ff904886370c6c6444a958126288626e84e1141d275e8c9820090eb21d44eb8a2d06f228824e5c9cb15292f0600d950295cb43b434e90f094372f0450d8ae4a08b41149254b11883642c2586d35905c911ce5888a63161a1d14239550b9d7a339476f55078a820c52a81c01902f6240aa80c5410621484e9098a48a773240c04f492590021a744924659a77230ca329c6590a7e194a2a4c549023153e61ed80248643112c1fc431b8642281418d8a0086430c9c1908b64a72f06544814c998ea21ed2611c20b0456477c1168145272d2f6e9ac82e6978f2ddc1bd8bb6952b2a545e3837d17e12f16353884d29f12d2664c8b489523308c5488bdb06fa2f12611ca9106fe0de45e54a9f9846135452a444d889a2a7a560c5c715820fbc20854f98da231aa17aca7f17562e1c17a8bb6a7834f04a25c30306b6073a60ad4510b3a480a606c5e128952c2e60a921318190d3e5858af1069e2c1254ac9cb152953d637986ed1b2d53a69fa8a2b8eae22d2512ca2509ae28aa093c14b033e049aa73c68724454aa63578685291e52844e351f19daa13fa8c5c19d032e073a4fdc55325510c8e049832301262b1c19289da830f061c8c549f3a3e227cc4fd82bb14515396012935982024d62845c1e10ced41c67cc908b2126221c838549d8cfe04aa590c1f7060e231a251c5550501128664690ca89132d648f884e3164112162518485094212224f9c2c913e545c60b78af69eb328544e287e914053206a4e8dc0948b500480f432da2e253d4640841b1eb10c8e19683229477291451d498d931e252c26c898c974b2ecc50884d91749538e1129504a9030a3ca408294a9c30e4c14a54dd849a361a826cf41209a41faa69cd69184952ce45a94b28823171c208526da83a18e48d4c105020246a41714f51a35e36927a6d21f09593d162e384168dcf3d347a286e721313d367a6842708523d427a6d0b908563d324d4d26d135153167fe8d872115530e2cf9202a97f124424c8f9ea9532584165931ca93b527416482bf165544c635789bf01253f3ea5489ea893f3f3c24f9130a96b161437c865b029618049014e5d8e9e3972a59c66327e952bea158a3698eb4f7442645c78b8e31d2a56c06721920fcc7d49120a94f31b49fa529f83ce4a7aa4ecb8905762ccaa4dce0927e952369778acaa917353c19c548586321abaa40c275073151fe33186aea8fb01a46079202a8cf292c2f54a4f81fa293aa2ed45d15ae258c1628ab6a8bb517415e82cb166551764c882bf12e913a626a84e88f174f1c173415d8f160572a00c5cd0b9231aa941d3c71d150c8e1918a00a3ab1a9ca0050e7a5064752640d1711ead127e7e78c81093e45526cbc3a91b2d286e193831b1435438e871869d21cd510ea4292d0a4db510c9368f50a8a301a4830544b8bd2480aa21c41d288551269fc841508261b2c63547058e7e1c12a21c4251e892b965728bc0a86b09e4a1a4ec98bde432ca5d4b3996723b22968ccb728da21aa927c75723d148269bb8238a1134224904454f96b214d459c84d109be153c15d89f6a4071d2c9685089892e124c84c4a91951a2a8c1bd8a908dc31b84a83849b21752d868d0924e937f480c842869d2111260e4df82bf0596260a4dfc9bf057a2d8223cc4790959510660782b68cfb19f46aa5131a2621284894543790c21cc2a1ac2250ad950ce1128d84a84b4fd4a0cc5c5051506b62b181aca05f1c9c18b50278b8a2b9a812d1df0b4a0be2603c3010c7a4fc23c0cc070f013cce58a86e323e53cc67999025204e108c79850258836107c79a4f339e664094214902ea81f05b41b154018d4a22d480f5387a1023d0420f907e92274ddc48946bfa6ee540a23bc6bf08ed0f369bb83cc9c37077470d4c878bf6321a443c039110d0a8e16082a2a0934e1c824499f8aaa267a626d3771899273e4e79377a6ee00a2398c2070e610f3e1e7806688ef1c7c23b4e1b8bea386a038c1f300e11f1616687c4a7e70b04a7c5395a72a35a2325c73f0c95063e1be818e8f5b091c3d642b583f60ad29f8c5e5089e00a46f78a170b4d4c2e9a0930b153d4f8606481ce9e3b06dc1534c9989223c725a4cc9916914f6604e80249e3b125c78e497992f22bc44b482c115794eae5db8b8706fe29fa893ca0f064e2b527f2c313275624d2187cfe503ee0c3a68dc28f278e0a02244c4891a36449a9e3c28f06b20a528d7d1af1a894ee626d8c22a0d741ac2f74df1a75637c29d6cb2b16e62e145c3861316fd4e0613d8374a6ff2e1c507831d16d54df69858ab10a3e2a7a9b7c38d050143ae20e90ea87a72c3c3f8915909960fd41e95359820a) (ReplayFast.packedGroup 6 0x5a457b847388e63fb430a44798686098c19e8217043a50e41d4819b032a40d40e78479264634dc413ca23182e0b0c413447981920fbe22183fc856700740d68d3f08f20a2c03481290732526c99a8e4d0566098c19a83ef1c264aec1ba823300361f521f7c1ed1fe22ffa159c31907de3b3c15991eb16722d6426f89f287df0ce445182eb00860c0456e837507de469c709847288f311e45f4c263068511e61a1828b00d2007419e8cfb040e02343ab812906ee0c6417583010612085c1cc8e5f07de04e42f786b508e617441fe844b07be499c8dc84530d9111ce8158cee87df3fb498581fe80d301a41f78263040e023400e82b908e634fc8ea84b688e701a41f78263003a0cf4103808d061253a425b406987de098c103808d05160074034833508e6066c0908123032a240c4a0847888e70fbc034828b003a0ae41cc81cd066a098c23984799a7e08ca239c33504c6081c0468c8d0436469c8ea81c1266a0dd40d6917880d30a2c1f78263040e023400e82b906320cf48b694390612085c239819b0242048c0ca81cf1a0a01a2239c28b06ee17441cc8e5f08e6384c73b8375246e1ad4256845301fe11e46b483df08961b2654786c905ea1f0c55692e71c191b269a982f488e70e643ab82b903da22d41fe901d231a1b24a0781cf08e601a25adcb5924522d6a1f7c3ef271e0d0c90e84b687df0a2c00e82b906860ce43438be91d9e49941f78e5b062e03f471386871cb60c5c949801307fa52f46408d3687df0d0c9328339271e007415c83ef024601a21f7c8a106721a1c08681ed07de071c18b929308e74c841fe43ef86721a1c1cc835b151e0ddc18c81cf2782051c38a86cf19be0ff41f78ad507be1f0c2398abb09b234ba1adc1bf06b60c5a932cc8d056544260908e27824644225f4cbe90242048c4a091df07f92fa671381cd07322fa469f822e97d34e3c64691a717d20704844521d8d4e52ca844d33506e90d3e7678377293642241a751eba112544288ac22f272e48726e9c90d1d9a096481f4941991a1e548d348dda00e42dc1298ee688f306b4a748478896752942f093dd1ba60ff483084b3231a18ea03fc07f19cd231e81a812b126a03f418b4239a43e378c2564069875211441fe843b08860fc493288c7128207b200ec5e10bd20a2c37c86f10dee0e5c00e911523d60cec48480691c9a39cc3428d95002e008c11c88dd24b604b49385115803a0a2c1cb86f70de21be42f085e9063249f4a8c8263042e07dc0948d9702723fb488a5519aa320a2a00ec28b0dee1bc437c85e10bd2553c00e91eb84c607dc739833c803b0ceca08943d1c9a39cc3418d95003a08e48f58d36aa9f0a2c37c84ad0dee1bc42f085e92a32098c0fb821d043e365c83084631ed5546637c86f10dee0d0c93ece4d0f69407679d83fc9fe305fc5a6436986060c141b488ef039d3a5e8ea933699b70e941d38a74880b0bac1cdcf2f0736408c7f8901d1d82269466d840487370e6c1a38e9697d3475419c85a529c52f9e8ef822b17ce01342234abb8a72290c55d45e397d20e6c2f14a75919e49f453a54f7a2ea46fc25751038f62430e4bf92669283048c09081691281178e5f48ce52206178c861541fa3ce111a90dc5f510c5247e48f83168c17182c2f751e78182486a82ac5192a313cee45a918d0bdd3a5e1008d870f4243fc82a941f1df5374e9ee951291071c64a7b42d385a6339479d86571106200c2028dd31d2d3d8691991e69e5f3cbc6c38f60a21b1c5c8864ed39b0e3cc26b3ced31acd55363989060aa87076c61d53b7a352132a586cb0d237140d600993b68c171cc43054087810e24aa4a0c3f1088610ec4a04f3ba06a3ceaaa0c64520c118564c58b81165a2e6c0f08614a95f52bc2284705812629e44c58b2d0e0a2e6a88ad5432a7d272e26e809290eb21d4aa0911490eb21d427089caaa97052c2f489390dfd55265c38b6b1662283c70d8bb286d3073c1b48bdaaa8f24d418b54379fc2060c7bd434785a60d1a87dc423085252f487d4a9195224c2c87e5285a86e08ba2dbcf31073616dc8e08577220143f694090211b0e43f2290c5210a3e29aa46fd28511bd46f68de8d088a0f2e7c2838b96aa8b14145cb55439732146c53c444d953a1132aa0c4910926440aa9fcb8114862e62a9ed1b9146d453e5018a1506f628125e3cbc7170d302e6a88c0b2a79237e46f912d08fe453a88ad115092e43f2a9ec36f06da18fc95a46158bea2aba2d5c5ab0c2954ee8948f7b083e4502a9cc50b0a422aaaa9bc649176d54d60b784fca7bb4f741fe55338a26142c5d553dd87de1142586cb0d18153026a158450961b354490f4923820e302206bc09501ad22f649182e327ba22f2491c373124607049ee8b0c880b0b4c20255318b0a17846ab94f4a06b107c81a552f95ae2b544b18ab70bee2972a59c6a5296546a638f87270e56208a172d1a905c954b6462856caa572a045dd837d16f154a604283670501172e2e5920084b7093c12d9036aa432b2452e83791595140e76a85028c9b19340495257808e165492b551f85822e1aa8dc09317020c7c5b455198a3629aa37ec9390df9510e02981cf00fa0092962c9771b4943ae0688f08a12721ac148508da126424436c908c9ebf171c8fa4e9380ea3a4a7a8c3a51ea11eb6042944285330a643d64b5f96be))) (q (ReplayFast.packedGroup 6 0x3512328d22b0e320cc4131917913ee0a1c05192d30ca127de8f189f694bf0fd451b49f7a4561c5414591e11c26171403e93fe91270cc48274875a35a0a2a3ded033161d1b26364801d06661144a158c248d931b241fe87b1003a0cfc3a98d6508a24c24767952e8d93114465386c88e6b0cc46d946c9803a0cdc61244a189ae138c4fb447194d202544b84405a42e0ada1cdc259049a3b0a17aceb501a23c9a169cbb5196e459208fc55d1bca224a00ec6c905ea00740fc8285050e11c43de81a108f60b4c2e2831908960ff49fa91ad07be477c767834306724cd4175927d07361cd456a8abb0a36047a17ac01d08e20b4c3de887504ea0a1414385c527ea112c0fc81a108f60bd476784a114be10141a042f587fa11ec18c820f24ce29d4229846121fa2ab417a48758bd217140fc92db06851ef63de82d3003a0a1c2388df70b8a07e41fe918d23be21d4767831915b62b2c56a8dc1115121d660683428f7b007413a847129e2171414286c927ea21d2364c471003a0a1c1fe82d31bee17140fc85e9182a0d0a328c1cd04650686709910903410b4e5488cfb05a61d5c5488471003a0a1c22591ad0b8a4fd42f5865108f6098c11a8df703f2174418c83fd2516337c1ef93d523722ef4261845308ca3cec35a87bd04f6009402191090d924eac7988aad1b0e54ec049869d22592a46238801d050e0b4c328847b046a0a14a78827504ee29d471383fc8ca31944169801d08e2171414293f507fa2bc4a78827510eb04a453a8fc71521194600e8285050e11c416985c527ea19441318e1307fa2834a448129104e3832328d4f104ea21d4548434783f2086c1578b0285a7007413181f90c8a0074238826308961d0c1a385e90b8a07e416983fd0b6f430c9ea42d3803a11c4131828708961d0c1a391ad0bd237dc0fc8a9d0da6098c1fe85a520c2188c1694347850e17a41318df70b8a07e410b821b1bcd0b4e79885b7068e1e9c43982d322021944896912308463db2328c69d0ca10b4e1698497092230c47bf447188e21c9c38c87210e5e4074727847095e3098c19a93d488e3007423893c907f9237e5c382cd176512ce7ff909b04a63b7a238cba308e212ca08fca5f14ce29ac96f811e89670ff48ef8ecf114212cc18c845107da237a55ecad71596258c6d08ab691bf2c548f988a915a9178e55e8af1160e36844b444719b1a0ff45d1801d25164854238847b04ea12cc2e28287050a4fd41a186950bc629d46ff84b688e32e8c1fe84b3003a171414381ad27ea11441f68343266a4c0c23888df133234da5d1c26307fa2e8c9ea833508a20fb46124ba3803a098c1fe85a525162e8c11a84b30b8a0a1c14281f904ea09dc10b833d203e0ff423d84b71bfe29d4713cf2f21f643f26ffc12321d92e8e00e84b30b8a0a1c5d183fd035a4fd4228933507da4c0c23888df1a6e33be5cd8dff17012e8e13183fd25da52bc9ea44b388a212cc1fe93dd07da00740fc9451146d291e103808d03f20ab410c827729c912ce00e85e908a20ff41f681f90b8a4b6c6124485835a34fc2c283d1135e111a239c09d014a0092220c301148d007600e84850146029404e828902961104239826307fa11447fa844307e20fb4012834306720ea449a868729ce3a5c7138199096e0b746774473803a12142208d3f0146029404e828902961744103808d1d2e0c641fe928b08a2110c0b48bb508e62e8a220c01d090a028c144814b27ba51445f480a5013a0a240a583fd014611441f8816908822ed49ee90610886174418c93d71746289c239c199096e11ca242c01d051212cc812826302963fd419c83a91d2e2fe481584b7090940ae76782631f8e3204a624abba0a6320455d5025803a12cc8124e97835a34fc74b949aa04b0a240a583fd25164094103808d0896038406f8bef24ce040ca1193e4a04b34fc5a6845123be08cc1f6833518492fe68e98b4ba85a03e407d8d98953b1bcc63a866e896712cc00e4645840e02342f085e9153912ce2f085e90512052c1fe84b304c60d0c19c83a9182912ce1fe85e10bd20a240a5928b16964f5c5fc85a5231a4f54506906129ea150432284b301c2037c99544b38512052c2e88319285a12cc2394ff5976a38c42284a9da9865142226ca9d2a7211325a5c3ab0bc217a4144814b28fa2d2a618c41f22892d765ae8c309e930c2419e4c0b92060c1c9f04abfa04a302a4fcc9f900ba2afa605c9cf0aba0be2242cf4914ea302c2424e278672409418b4e0d835206247f68f4920e134be83089390c89317604a8ff495bb0b6caa34615842e098a23cc233066a08ba1a7c28b0de217842f48343067a098c2a0821f06025502159cf43146d01a60e38c5c803b00741458069056611e41a7861515ba384c57b4add8ba234bc63086a519da1a9c31a8add04c60cd47124d2f863211ca677c33920660c0476785348c2b00741458069056611e4a4d8e4d234e06e47f8434f803a0a2c03482b308f20e2c0cd81950c2a0d3c6fb8e5b0f0a30846778cfb84c60cd45ff4cef867240cc66fcd3f27090d3e1a78c610d4a33b4353863515ba098c4518c8d840e023256ec339075240721a7d38b1a7e228c450834e9147098c19a8816869f34fc88a834e8c2b0a2c159819b1fe111e615c85d106321d5c1a1866d067a098c1d48309043a085c45a84790086) (q (ReplayFast.packedGroup 6 0x425622794668c0f181ca71507ba9de5232838d37728810d7638a835c988b1a3462250538b9e54a272ec3a51cb9413e051929e8ac31584974499fa6ee267a4e4c1fb1391319e0fc8c6682771d1409d503f838e4ac22b4c5570ad13f7e3aa8fde8a6306d42984f7d8b0a3df21aec72106b940ae3a591909c5f38bc4b4502589be251a283c5071731021e0df81c7010d403e6ec8f009ecf43ac7b34ff582d2069a7e3c12302420092192cb1d15c20c944f4494583be251276fd5332a8a2e62697c21725191a2e2ae868b27a12c8660791a6879b34bc590801d0b0e17ac2e289af079a287c76f472d840e02343964f2f9e5e024a590cb21012649444df826713793dfe38b91a89edf078c4c44b219a5e2c847b78f318ba63512697cf311a5e33d2290c52126153dbe1338d2f164300742c385eb0b8a26bc50f828b0ede00fc5904f6da7aa099279dc51b29953cc679d80c11e611cd68cc8c2484ef09dc39a4f319e62024a79dc0c104cd3a967b78f7b1e6a09ac7524f31937a26fa586cb0d23313cbe595832b13e13c9e9ac82e09d874e546b48a0d0f65393e1d283fb08a20b4c3048e5c9a5f030454181b70e9e3094939954a8f7b4c4c4a243cd818200a400e858700821de41e691e50bd617141c88c251aca0a2c38b809d1e250f3606083cd07720e9400e8587072617ac45a81ad070a34fc98880410052049469783310612267c76787bc9a5f1a4c1fd8fda988b0fcc26343cd803a01041e688838ede04921e6c01d0b0e0104092801f079a007406083a50bc24434441874f1cba105c53ec3c1037228720aec747076a50ec3f981b102b9118e282851b14f9030600e846301820ddc1428e4f1a5d01a64e791a7188a01a2697ca1f0052161c2e8831908a20fec4d78d3f176a4e2c2238d2f038206e40e380c51146019c1178ecf162a47cc49087db267e22a458b40c1803a161c76185eb0b8a26bc50f80c11dbf0a2c01f8a1d164207040dc81a50edd3b0e2318e858e964cd437f4e4f803a161c6aa84629c4f0cd413182af27d9355601485e125b134be2288a1d176a07040dc88a311410f36a0c85ea818717ac69f81ad133e030c1e64be78f6245945f34a2b92b6146c4c749a382aa08ea231c463068524768b5802488c7118c1314705923a3bba2a4c1550a91118e103808d0e0a00a400e8587067a0c04184821f134634bc830846318491c161a18705003a161c1ee8263040e02340098b8b067a0c0410b830913460e5c1c78d848e0b098c19e82170e09268e51585ea8e0b174454a870488bb0fec6b440c1803a117406089a306860ce43439411143e39340908041164300a41fd941f08a11f4e3e98f4e93472c84060801d08ba129c0208029271e393499a8c0d143e13ec19c8125252607b434380f9062e010409280fb2526161c2f58d3f285a17147778ff113452c860608342955b24fc27e822902e5169e76690b688bb3a2400e434f84323552060caad050a0a242d3801d0ef201042c383dd00520d3c50f85eb1a7e06b4131845d040e023423d80291d0a04840ca819b1d86240c19e802523722c8403580c107f2389c83d90b5201a42ac77681f50c6203dc016900e9c4f393c7134ecd9dce401c13590a49c9f024c34e90b708463d3a713d3af215d0d3e14282890bc24b6c1a74aad803a161c7278029003a01042c383dd0bc24b6c3bc8e2704c528761fd8a1c92f7355411945a78b4e0a1400e87790082161c1ee8029155a17ac69f81ad04c6081c046897b066a3b0c8bc8e849d8704840ca819b1282228a742c125073203ec661497b867a46e410b897a955b178437b839725b62ab4092929302724fac60745a7803a161c2d38e4f8bd601041ee85c504c6081c046828b285a048439645a780520074020858707ba178496d88830ef20cf48dc8e270b4e03f48248a568b4f0ea48868029062e169c0df81b7038e30c40d3871a9c4f0cf48b6821f1c1b443469745a7910644342d38d2e98a7314c69f4dff8faa157461b4de784ea259a6d9d0011b0e425266fd4d30679329e84d8d872011140e0b985028f2b09dc3ca4c9d952a31ba618c029285a02745a7436387320e9c1b14aad8bc217a43788aac97830e9c9a74ba387721d5a5a9c2c316592b16508894b058a27c24d1cbc1045d260e4c18ac516460b144b94363839e0d8c2f747378e6e268a3b5c53b1d0a1daa5a7c1992a292c261c89488960f0b2c5d244a1969e2d4c25089fc9607509c25b4abb8066361c14f4aad9b2e0cf2486c033047e361c69446c9a6d621aa2a4c54900c90976486903f193a3b3203ec1cd1b8a097200ec01d00fa0e4c15c86c90512478405e80b91c26478c1db83b9070a0e4c1d28d3f1d2e2a441178ecf0f7a2c241fe47bd8f7a0cfa548c3a50662205c1314a5f94ba2b5456d94d1159127de4e284e314fd1e563ca82b08e6b086401242f585ea3e7a15ad2811d2a062412c9436837b09641268ec680fb052c00e83a50d92292c74b922b0e321c5c0f594c1037a1cd419f807d050e026c05092d302960ff48ef80df244612dc52f407d8516010c8f191e113ee171403e80b9056a0a0239ac01d0d92292c91587191a7e0cc41318a91050e4b4c39a4a9d9406138c5bb4a9183d60e948f18e13102d06f600e86c9074a06f4328c0a317f106f600e86c92982292c69f81ad0ca227dc0de8a699d9e) (ReplayFast.packedGroup 6 0xef434a86630cb643ac3228b8b07ba1f6c0d4801304d237341318ecf0bc652d460a9449067222846b493030b4e06242858a64877b01cc1b385e7003a16141de833d080619bc31b953c88070d9c25283f1a37230921dec3bd00e60e942f3801d06ce1bcc37685e10b0a00a41f881ab07ba17bc008940c87e300a41b38073185a098a1dec34300520d9c2c280730bc20cfc2a094f50bce007437983c1036e0ef41ee866f2672004420143bd80e617842f383670052544c3028450838737d4a50407380e6070c133407380e60d9ca4d884306ce16141de865d00e612121dec1c300e60d9c1f8866d05ae31841de86390d162284116831b048641f485a8abd04d248fa1f8c1c300e60d9c23d83f1095620bc01e94a7077a22844868c3107f90fc60e1807306ce16140d68d3f294e319c1de828b01120fc2421c073294e0d9a417c073284a0d9a3f6c21b04c11f6e5c5828a87e3174c1f845b3835a121669f8c6716990fc6450904513de27644ef8947211627aa1e6c0c507e212120e1c07306ce00a400e949b138e287c2c284ab1a7e3a5c49f83a5038606ec1d381a5079901ce2d980730bbe0d9c01489e50cd918fe3ed86e28b6716cc03982668b6716cc1ed836700e61adc01485df13ca4cdc31985d30c7e06a4a64809d07a518fe69c93371bd223022d9c02906ce01cc9a48207011a0a8c4608dee854716941fe417182d233e2039c1710c7e11241b3869505461adc11a85df0c1a1fb481a8671082a00cc73a8e510b6621bc039829e8fdb0d9c31f82a30d6e1fb40b885df0052407c62291088c7f0d9c2ef8029266e18d42c2861f0c3a23046cb93b2879b29d42888e02854705c41b382a3079a1d4416b861d1086081c13143cd854619b41b342a382e2098c224861d0c3e05c418c85df06ce191c2e88029040e023442183cd1c8a37bc34a86a5066e31ac10d85a504420ff435a93c3094a0f6c94c8a7d02da06a40d2808903a20ad431f95370a3220bc151850517c91926324850517610ad62d38875131a0ad4a8f4a7d951e14448ad85a727562d7c7ad90fa8c272f245a18bd10c262f9215ad2f917c60b04521417186ce0b6c01483670bbe05c435b87ed0c3e187422483cd1e3a1a9480f8c45056a0d5c091953506724e3c5e287b519760ff456e8c31263d0ad662286b708f650b49c78cbb1d9e31ac48f86cf09fa549415a491f8a22258c69b8ed31ecd05c61b3817105b508a67b78b8682e300a41b385df02e20d5c1a187510cba11243528c8702da407c19c822927e22f541fd81a9299212bc658891e84531694180822907fa12941ed891727b206a20b8c17106ce0b6e16b86350cda1d4430e86710f6a4e3215aca7514d643f20b8c5df204e1d4401483670b0a11241e68c87203e1a942e8938f14fa0fec25283db2a0a4f0c15a83330c0e0c041148aad03da4a1416d8170856b1d4435285ef0d6a1a543238339054e07440da84fd178a14443eb85a704564f2c15a8ad525f22c5253ed0270ea200a464383670d4a4e3c2f785df203e11ec1fe85a507e63b3c53e8333095e047c3678a751d2a43f253ec6b50c8e174419c82a703a22b5482a8a7ca04f177c1b380291e3b4cdc31a85850c3e18744608d97262929ae569910114d53a565698b14856b263415a8f1c94fb2b5497c8ada90eb2cc497c8b3682e30e9c0148c0b197608a40b894f8879b480443a436794fa0d9c2f383cc9b0b361485d42a3854617726c2d0b71aab1a742d3497f961e1fc44bf8d6893f3237499889b5849609640688f3688df11bc92542b5856a3a540c4805d057a4d0c4fc463f936a18fc4d9482f8a0a20ba31fc50d13750d9e1b3902714fa35542f291231a7218fc19f91b7167f117461243679aaa448c1ab942d23b600a42f285df1a7229f431f833f0a820a9c0db8755204e18742248d9706ce440ca69436785162cfc18b83671b0918fe6aa91230eaa00a453e8d3904c618fc15381b7074a177c2f2918d87f6439c6124de98752336c4bb8de8a247448c53e916b86863cc28a2d159184944b628c852314fd448e8969027224635542ef85e514fa00a430f861d07f612c4133833d0752150431d8def043e4fc2896d0272246355453e912d285a29f46aa902722460f6c224912d03da476c0e6826305163734625871aa25b187c25385df0bca00a488a9173276e3092891cd55204e177c2f28a7d00520ff4884897f25e544566e48262a21332ec13151018a362c7a6e4c1210e5924de49b94b08577258c4c482bb12e926d628c8505136933669a4861f0c3a11241fe8cbb0f6233646e450fb966e0b045c64f1d857a29b231fc207011a187430f85df0bca0ff465d85a5104637bc31f91b9276e3c7419e44cf840e023410f8307099d409e53e8c9c9aab0f3453ec0291aaa395453e85e10bd24b6a53ec6af1c9a00740608a1f0ea629f26aad0270bd23552813c0291caa409a755c24d04b23aaa813c6af003a2e2c813828a9cab17942ef8e54a1db43b45cc851f176d43b62898519173d312e1568c4a8d5717942ef8df50d5543ae1d280290d4a3a5c45a94b508a1094612d8f1504a23b1a861cdf50d6142d65648adb06f62b2a4e9d34313a524763b8800900c91dd616e891c825f4a5c957812f0ee930b632f86ed0de65532283c5070a26142c28f8c2c8a63070c298477f89061dfa49ed1ad1279)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7441b3836307632ea426c8bb686c71b8c7ad8b86818300a474b80c0856b01cc03482db04c6081c046800304ce0cdc18c83fb0d2a174401485df1caa13cc3a8861d0ce2191c9e189c70bde407c1ed86b504424a645e2838b151e144415a42db85b601a400e826685b7000c01485df13ca000c16d8069066e0c643a885df046a01cc1448377005218741b18def203e230431b88cd04da00cc5e9842924520ec423f8e6687630eac6c389a7189e2d1a1b1c2a304c50b6e00182db003a1aba16dc00300523952001c06904ce000c034807305120a14014801d0b0e0fec57382630ab6158c2df8c6d040e03040468391070a0cc41db83b9116a1a4c0dd8ff1010d06ee103808d07b6103c7ed950312f502fe16084a0800701a41338c9d0052187c2f285df0c3a01cc0018391067a365c35a838b08920c6403483770ba2185413185b7043e133c76a80bf01871924a9b40bf859e0ec491481e325ce184a001c61d0c3e01a42ef85e500e600a4001833d07321504391821f04c5000e30e861f00d2177c2f28073050a00a41d28e45000648bc95c821b038e37bc31d918d0959000e30f861d074a391403983b7070a177c2f28069074a1124014889307fa0f6c6dd84b10006309420786d11045021e2428e2480d3030c03980bf072e0e44034808705120a1401481ad1a7e1abc2c2949b07a216cc22888a1079a08bc0dd831b0d0e40fc18a41bb9e8242042119082818701a479840bf80d201cc2e9808705120a1401480bf07261be42f085e90dee14cc8d781bb169a228205fc0bf00d201cc2e98087051200a40d68d3f01861abc2c283d10b660b6c45086b71a6d030e69f81ad051200a43a9845123fa06d40dc86af0b0a526c1e889af081a11ec50e891e817f021ca53808700d201cc2e98363235e0e641448285005206b469f81bb114226844aa83f3122613842c38ae7038202fc4cc80c3139e3bbc1ed875e87e726844aa901b09c2361c871436380d201cc2e983770ba205aa16dc5b3114241144ef89ef128e27044c989ea810f01a42e980870bbe00a44f280730722179c1bb91af15962b549148519269506ee4df84711e81021e03985df0bce01a4014861f0c3a021c4f292371c8a18cc1d281bb039607241b140878892187430f806900e6174c2ef85e70bca0a2414280290d560b6c1cc83a719b21fc458783fb07b6208c873840f274a021a16dc02900d21aac30f85d30bbe17941d28d7f19b206dc1fd90e7161d05b62f3816c8387490c1cc4151a5fa3c52034c06900e605440b6c3930df203020a8c06902a2070c1fd80730b0e26bc69f8a1f050a114450e8bb5038e0314033822f1d9e2b42034c07300d20e4419c83a9005205442c385df038637d43a885e706320a241bb85d10c3a0fec22e87b5180e395435a86350c8e1adc4e3867123aa05b423d86070346074479983f3131a0b6c1b3805d1d7a3b847728e9b1db21e7c41887ab1c823ba21b3ca0f142a20cc50242db858e0af45f18519167901a601481510b0e177c0e18df50ea2179c0398289050a174430e83fb1caa1adc4e382db291e0f6c9c7865d0bde01a41cc86cf0a220fcc5684069a91e0ddc1c2806914be0fcc1b3840308de317453f84d914f511be9a18a0e88070af42014069a5720704034440394da148c59b436786ce148c28d89ba87e727e44c6436792ba14644af41c382a22cfc19f415182a200740e180290bce0b6c72a41c380e60a2400e85df02a20d0c19f83910252010c01485e50a820a1400e85df0bca0ff40e1846f157d070e7618a3682a300742ef85e70bca01cc18c828906ee1744014847b02a21d446438df51caa4e3c1fe8647203e230463585a507e61ad476781c307222c5431f91f283873b3c1fe81c307321b3c560891e83870ddc0b5c38514bd054600e85e700e60a14014833f06860ea43aa81510bfe48bc72282251bde000c2564151803a01cc1a18391067e11ec0a881c3039a05aa0e1c55d0eaa01cc1c885df0bce17941448029045e18742248ecf1b2e222c363891e82d718747ef4151803a0cfc0148def0bca177c1518ecf12fd01ce014816b06ce161403985e10dda1bcc0a882b303860eac201866f144e18242f384508a17106c7d844038bc21fb4a8941c380520d9c2c280730bc21bb4379815103860ace8348df51159070e039816b02a20d9c2f085850052070c15994f50cde182431c950123320abc93387db07f90ef601e812a85670d9c03986ed0bce05440e1816b28b216144bb866f0c72277415986b71716174c0d489bd2a4241f2159c0730bce05aca2c85d3137a100a0e1c15100e6179c1b38029185a36320b5c07306ce179c00e86ed02a2178463d8585005205ac0e1833d2a62085c99c82b283870d9c03981510de6179c2c283c1037231343198e4e82d71bb42f08c7b0bce00743798585038653d42a0953126721f6c1a182af02d60f020e1c6ed0bc231ec19f415186ce01cc2f0858500520ef40e18150890b4d541ee4151877a099c03983bd28b20d9c37986ed0bc2179c2c285d10052174c45084850d6e142ca7a85ed235e3b6c7cb89db15ae2b2c0a88aae8a1725dc9618ffb210a3b6c7cb90470aee268a242c6ed0de6179c7a885850ba651642f084030a824072201c9771ff6420c83f84911b0d0ef61b380730de61bb42f085e70b0a00a418c801d0d6e) (ReplayFast.packedGroup 6 0x742c3828505120fc400d80b90f0a478419e8e4d181a17ac0d683990faa330a1f8d3ed0466168c62943b38c2a478c6a592d286430c04172427783ee113c00e8587050a0cf48b6821f061232bc1cc86f70de21784305405184c60c840f5805111260ecc1e087170e2a1c6496981eb02fe02ec05083f104ed0ece0288263064207ac449817f066202ec0f587d71e4e0ecc1f8c3fb0b150146190833103d6098c0288e1323c6038c14a890310620ee44fa4051864207ac9af82630142026c02883f084ef07dc523827718ca31321f8c1eb07821c5c0fb914487670a0c0fb82190c864b4c6268bef0e4e3192028c32103d6037c198838501464d7c13183f107e6006c0289503184a0ecc64e43f383ee2fbc1198103188a30921f8c2830136028406f826303ee08649698bef0e4e040c8ac84b1146d0c86309882701c2037c13180a30142026c1f8833507e601542d287490206508c19043f3851a098c1f9933517420a3413181f7019618fc13b8275020612c43de463fa66a2e8430e8695089e032c3228a7506e206fc2d3870700ce268c31f43f38da23c9c1f9890311f51916065861d0e450fc641380e101be098c0fb833d043a2fbc08183f08c871c8414192d28c27112c41380e101be098c0fb80a10136184c02a85a507f21d24495810321924f92309c8270506028c1bb80e101be098c0fb82350632113c06583fd19be1a5419a8e4d25a6257c1cc86130962190c0818e5f17de144402285a713761c1c30886448c27028c1cc80a106ee113c1ee85530aae205c95a81bf02f213242888bd30c2628ea413c295104e25ec45189c315e2268434a93350b4e501c30e49c3851e098c13c827507324b3c1a349a1851e396c709826303ee0c64578806706ee26841fe49bb971248a45d949a1889e032c22583d9235a2684484861d0c7e269e38389a38bb22e924d0c6831bea248413e8463275a48a49fb497b92f6265e59f833c92ff21ac65b838d249d25ee25b882791460a3c413897f04ea25ea4c0c685121125fe4138af111460ddc72d8319089e25ec1c6806717a628ec30e861292f70e644afd335280d209e1478263089e257c131833d061218544518827051e113c4bf838d06c225ea4bfc28f1c260e6443592c9089a5132451c28f1cb6384c131844f03ce381c1cb94f1209e02dc41889c310ea156c40b88a3061225ee5d185ee92bf112c3a1495d90d610e24a9c6111e2924fe22791ca926f148c5374613a452184a48fcb5d17d5209e22788269227113c00e46df8dba1b7c860490da1721b6c85d48ef8a225132466c44f17c648a45ae48c188964e12456c69114ad0f2e74e83cb1de1222e844833c910f2e6c2ec8b9e90eb413c97545078a0e08f2421c58b1ce51ef653a87bc906302dc97d46fd8296162c37e482fa622375c13147eda02e3bdc8748dd921e511c675184708f7b43b439144b3873612ca2e6d099225218448954417888e020c20b88ee86d71b145d04081810223bc2e6836a8f3f452c7bc842d22a11d8e5c08b5317351d260fb805500491c8e8829111201e4082322c6450af240dc8ec8f148e0f3c5c81c91391bb2454a128c2512441105e27c84168dc71d0c2f746d186ca3c9a363c71d174d1876896861c8d57007414746938d263da47c084271ef51a4e349912f0852454a349c42d085644a2345ca43275919262c091d882a306f40a846459e3240ec66791568c7f2cdc5dd82c3171918d62bb85730ae2410230eca850a362eda309cb87176e2cc456c8a7e8a1f2e245218bb283af075c575446388c6143a303c3a51c26478c6db460597de396a287ca7f0a1e2eaa2dfcbef01c516de84e90c120f2221c7d145b3a13a361c80545419636176458f45338f7a4c4c4f441d383a6254a1c3caed15720b144b2411f8006047c0b6c74d26021bea08fc5b3000612dc08f8a4f02da0e1c256838b243d0e1e8e88363a78e0e620b6c4b7023e293c2d980030a6605b43aa8dfd06ba47448ed85bf067e0c142f785f90bfe346a0b6c3871e99047e25b85b302da112458184ad000614cc014833d068616dc2a08363024606540cd937907520ff408f84c528860a3a1b1c3a903da476c1cc893306c51506001816d0a660d0c2568461221105b62d980030a6612dc0b694910b6e4a9c373416d800614cc19f875507fa52442a0830702d9178e13e828c8b67178c2d984b70bbe4454a1645e3896e000c3aa9295285a0a522a0c54125461eca2efc003052916fe3aa833129220edc95193ef0bf62a422dbc19f28590aee49b82ba8b671c1c1a14541a6f232ec18b436386c6098a104c9970412260208fc3fd1bca32ec08f93908a674de4a7d4209841225c2270c4f708250e6e1cd8f0a899f3c34a918f06890b109c20e8fd688e33c3478384251d4111bea848fff0aee426a201c01f08ca3c4a1f9cd690e910f363b18a0886cf085c98443638c2a302a16dd0991b0e401a15ac8cb09f9074645a952c824b0654092417799420ada0b6c7271e860c5c0a190d480d301a484f40c18d1e22b2034cf9b20e62ad47ff400380e6000c0b6826700d1000e00180690052099c1318337040e023406085df1caa19c480f821b000601cc16d806904ce0cdc1318207011a03043a8802909e618742f786b51caa19c41fd93c30c8e112419a831906ee174415a9449082201fc0bb8149039e)) (q (ReplayFast.packedGroup 6 0x396a519c2bb089e3702513cbb3089e263a286c44f0bd5123e282850d163d04960928ebf2032405464a8fee824b123c6c38ef51d1e414207dc0fb0249287e028834284ef0a2413b490980a2099a13bc9fd0f3644344848a1f04c6323413b4a1fa21a52624fed47f13f3099c798463d8ba62c3a172c63d05c927d68bd920293cb4f9c52e47798e3e1c5c398877893bb37bca4849d992c62b5456b8791156d04d609a89dc93af3bcc12b82551e050166004805927991fb62f4814b2a0e0a2c3f68cb724b221aa3f6ccf5235e33d411c85e70006032c4eb83fb13b21bb43f685011ec12766640913093af32049c3461b84964762022c0cb17de01148ec429d91e2186c9d442378b2a0a743d1875d0f4246542c182371cc23804747476b8196000a031c4bb009247643b58062898315dc12984c101e126862bb84c11b5d1fae2bb825300921ef23c6c36900391dd68da81188d8f29741bf8aca88ab1aec1be8aee87071efc3f58382872b3d1400f88ae847308e41cb89cf01a908e61ca809d014608e44e7897f072e1b1c86f832b08a91b06166878d0f911156228873308290e5611c89cf12fe3d5a155c9cf134108e61ca89cf072e08e4924874b0556535a195c43b07f90aae1cb83950472492415586c10e96273c38042ab939e0e5411c92490cc20e5c9b9814b035706aca504239872a273c4bf839702960aac381866701aa198c8d78ce30656087c49c87010472029404e8dc91fca48940124239872e273c06a897f0296460c8b9812306261dd411c432ba1c245cc18a42aba9460e541cb91af21ca0cac51b84dd09be50ac5868d2f251a35a451989fd04d2081c1ef82ab08aa4a6a195ca0901260cac5c049cf800618ee05183970c75268e0a581a092ff0e5c0398397134626841c0858912fe1294a6480d50996270e3318c24934f303c54949a38d6e26861cb870280e701cc4cbc0a30c7525fe05283dc92f7196c03749718afa275a4b5c6c5251d255e2ad8555166a255a242cfd1090a3f342108fc8924f0cf46ef83429227536437d48fb899a132438b871f0a0222ba375c8cd00a21bac1a148cd87524e2c19e4369889e000a172c36905c921d63578c7c906346fc9b89328823f113c08f46d78eee207c96643b585920c9c1da42f78c86181a13fc5f305ed04ae55787f70efa20947bb80d8817301f405c8927017207ac09580e3017a03fc70980b7056a07ac07180bd23c60e14566412b817201f40f583a5033e037c38d40b980fa07ac1d280b90cfe04ac13f871a8173052c03e81eb016e02e405d8d05139203fc1e08753067e1b5c587453181be14c46cc427f829601f40f583a510ea048419f8d050ea6038c38383c080fb07ac03e87530782244c01e83330c0e23ec1d291e30082004c008828f29d609fc2ad8685118101f648988fb119a0e9401e8e1303d6396c61080e323c6004c2278295051e53ac418833f07720e142ad856308e201f44b4c04107f9244e47d83a5007a478c009936104ee538463694ea91f7010448948cd807a010422788a291930e949b0866d04ed228e00e84ac9117005c011812a90eb048409181eb074a3414071853101322d5a417c3a5075225da139c5bb04e51c2e161870b11a509fe2e4827f1d91209e147821104f709ec1cc482187262902268c44f104213444b84821889e4b7240bc7e912e51346227896d09a225ac01487510ac218842fc8fa9204a25a2268c817089e1d44310802912da321c2688968902f113c25c931a8f7b00b49ba43f787ee13323bcc30904591c8e7968e9b04a63d3a371c903186916962d9911d213911c618486e2888b4c243048d2c87e3113c58784a1057e30ba1d9c47104a63862028c27700a211141d9814b07e2113c00e83f3051617142d285ea87e3037c0708bf9032619fc9dc826287670144222870704ee0cd41428e131cb6098c1d983f08e0f067c5fc463b83ce2082222c4450146384c02881e7280a396c31d94f104ee0cd44178cfa888b01445fc829504ee01445fc81cd02520cd49b0844b1c9a11141fe85a128220e6495d8af0888b4cd422583771cb6384c8ed8319224a01041fd90c925260ad4a0384450732144413a8d85119a113c06589a68b47168c50781dd170d19467e38a36895b0e4414a42778ca201442278e13095a007474487790082112c13b948923b64a4c0a5844f07e6384c14582630b8a17ac84a925f1c1a50cc19e42779cb6384c028828504c60ecc0fb83f10c760cc413b44ad8ca20a543288051089e12b4094903518b20e5c33a94f107162e8c131828f1062232436844ad8ca2501472d8e1300a212b431dc7850cea02dc7e344ad8ca20a3c1318051089e476c2568a4b071a0cf44648615061225fc59f8438895b113c5d180510ca20a3c13194051cb61c1c2c5844b0e8612b471e83fd0c7649cc261906a8e0f396c89283fb0de3132461246d18bde0c244fa46518ca20142322ce0729e202dc43a463f8e724d72309c44f17491116445839887e7161c00e41bb8b3a1112028c3f300a2113c00e81bb1496265c2d2c5e10b0e052c96c41bb84c6113c00e8587029634fc57381ad135e171414587db01be038405183fb064246ac2d2935f0662024c0dd8c1a8b4b46ac53a86448b47077c0f28a0487e70144144828504c6384c72d83b307e20cc419a844b15ee09da1f8c1f7089e) (q (ReplayFast.packedGroup 6 0x332466683e707d210d425c84bb097e46b47bc8f3f08ea1ef42dd8f55049603ac8e08ebb0f421ea405880710f0e062c0ea8114816700dc02f83fb1ee215f46648ccd0ba211ec08b8f83197a1e843d387a50f721d6c43988711ef61b648dd86530a96151431386250d36176c7a7860f10c6209405983e71d4d02ce1ff843525ae21f48d680b304e23cfa08bc47b094a3dec3cf80ed09763a9c0aa877f0a0a146c22c8d01022d012e07e91790faa0bac74c804b1e790466353875681eb00dc49793a7123a1ea2074cb4b22bd039e10880a680bf04b4210889d083a44a42128f7b007e39ec2be805f0d6e455478a870724f6489c36d87a710e60814863914a81a700fc25380ff07ba154c2ab92611ad21cb49e5823080bf04b420e8421225210947bd803f1fc2034c1ee8f150b1205548aa849b00bd034e09684211fc21074894847b01a6455425283fb22963c5430d913681a711ec09684211fc227b409684211fc2017e0968421113a00dc02f857d0f02434478a80d30012011c02493a720b644dc11a921504b5034e0968421113a10947bd8f1500be1074894803f01a615f407380371cf239f42dc8201231e1ea43d3878710e6046432b865302fa189c312869b014e01e4836897101ea17d416291a481cf032c37190b680bf2274096842508423dec36d86d5197a1ea43c380e7134e002c00480e901d627b402f8f1481a7092c85b405f997a1ea43b887a10f72444401b8e791cfa0a0c83680f504e642dc14d835304961f9c02f80d3036527b60aa8f14934f471478a489d825a108481b478181d618ac723477b837e06dc0e393590606494c170461b81da00ac0aa84bb0f02046a096c12d1eea10b48a0420589023aca096c12d223e109c8a0412d8c363f64818812d094e44fc8a084ab22923c4472b802d0e0e442c1028d6d28f51c969cc840f1491186e818861b1e211b8e125918f0012164230dc57d07f644d40aa80490dc61ef2096c03f07ba40c41fd85530ade155c2c48f11226a4524024861b2282124c0968155047641643bd876f27961c923bdc02d02fa1b8c2a4412da292450436c84930ba23f64096819f0e062e7a30dc0cb0c3642ba392c89d0f7a44fc11a925b1ad208c2371c24b215d15a62b185688bcb07e44d343b583ba0ed21d3c3a71c9515ae39586e28807005420144e183ee30b2236c56b08d90e261c4877a87ef1a341fb417582ea4e020e9c1d903a5020e04184e0809b0134625435d8e4a0d721f9c5e507e5068622781a093a708c42ae81f70aa62c84115413b83c604ea4bece2704cd0576164815c8e0b1b3438243a98752302a449c89304cd231e01e8b4e868f0eac1a3488b9116231a49bcaf104cd15a62b585689237052c7fa490d811e2fe2236c55d08d9096e12d921891f707e4a1a48e5a0d2501a466c663280d2166227829503420a2a2afc1af0abd20be980844f00521d3437d806f8cbe01ba2e2cea70e46092c79b4285867a18541a141ab80a20ce20d0c1ab019617141428287105e17ac57383f30ba61abc1dd8df712120ff40d089770f62049423d87f0834337dc48483bb0d5e174c0fc885929e206841058a3690b31abc3f68b250d422b4c57c89ed163a41ec914482f835620bc397844b0e863934534805104c120be0d58287105e37dc484482f8bd20a1c2e281f91bee480c525882f0686174a417c5e9050e396c58787f124e64b2c63347ed8d8e2b6a159c3f30bd506ae15985d304ce0a1c7098e5b050a16142e281f927ea06aca3f865f185a1fb42a7c0bb20e106ae15985d304ce1fc42e293f50b0a07e40d542b3850e384c72d8df7050a16142e281f9003a42549fa897f0dda1bcc41783dd08960fec008801319ce439c280844d146e134c63582b30b4e389c2a7482f8dda21646168be88def1bdc375476b83d60e9476791e31c26404a39bc0bb18991bfe8ed89c88ccb199435746df852a4dbc14746dd9fd23e9436e8fd31f1e2d24a6e440d88ce103236eceb91f4a3fa436e8feb0c220fec7ea84c11f1d1b763b583fb1faa37647c746898092186a09ec2530279093e0ad824f0f79140e21d8cb0893b004c03d850288db1a242364241804a014c4958cff11f508fe84686df121908de2138b10841302748ed412d8ede04b20e5cc870c81023e04481cb091a00cc11b823f053e00ec1048dcb1b4636f424e8df30f4e109c4398dc7011e0a2436e8da6841308240cf82370e4a1cbc38e872b074a0a2448d4209846e090410483ab074a259c0518e030e3a1c9437f8cda84831c7411b87250dfe08241d583a504821cdc48f80a3126d1cde0e58033084e0e941d582090e3a08dc39286ff04820ea428c851b0146274c5458a71152e386c559424192fa146439b41cb905e08dc01e81cb011a081c0e483a90e560e949c5834112ee09049e9809b11ca0f4a0e5c82f041208dc392871d07520eac1d288a11b96072c0cf8dbd1b4e1bfc36e8a1b1c59072e104872f039651e450e482f919a4ed441748cd846e4e2a104c237074a0824466882f97260232104c2371882229c38e844f011a0ea439583ab074a1aa49e9820915864b1211bc82f149e4e3c6fc8d33011a317c6d282371b9d20be527938f274620ba527c6b7011208d452780331576124423f803d2736399a527c47b09562aea4d8c9b10501291e5c6839714ed2906aa383170142) (ReplayFast.packedGroup 6 0x9d492182d7051d0ac64118219043602ec0508bef01ba038446081032845045659694f1008a2cb41588217040e113c08a42b1808a2cb41d682b10c2a0cf2158cb2d0176432c66982b0822b0eb4a8d8a8f182e250c3fb8857082204545e183511825045627181152459104651c89cd0a3648b2071c5db0d861042022cb2d170207ac504844f042602ec43184d126c21d4c1e183c101c602243eb8a4b18e20a241418e3113a6006c022931d14f22e7c5ba88870c7d1ce639c935a808b4c2c7cf8fe31d6a3e2c2be824b008921c6350871a90c7213401e80e289a32e0405d81eb0426038c2688cb505060eea268c1eb0176038c52588c9067e13445f781032a792176525844f0342527c1598cb48ca71a14304924d07da45940a08653291d1dee078802d1abd00ce019877a822f00cc08b424180660902426c0332939208e0198908903700cc4fa47e78066287a298c0330a610e56019839480a300cc028470780661c1a172c03305c91f7e019944a888b00cc2224471806611c2368c0330da11f460198a4483a300cc0e847af8066404a3d2c033118d182e019860a8f3f00cc45e479580663d7a3c2c03317b51e060198f448eeb00cca0047658066462a2e3c0330b8d104601984108ebf00cc63a475980665122399c033262d19c601986708e5f00cc411472b8066480a394c0330ec91c960198d988e3b00cc6d6471b806634f2371c03318d51b560198db68d4300cc48140538066014a34dc033118919fe01988b68caf00cc45a4653806622ca324c033115d18b6019885c8c5300cc426462780661e12081c0330205189601987288c3700cc49d460f80661c6a2f7c0330cfd176e01985ee839f00cc0e745c5819e118477c459b8066113c01491cd0e66544a2ccc39101460eec05c8c468b2f14740ec9333240e38522c0cf851f3a3e847568181027904ae0f082cd0be602c409587c88aaf303c96940c980663164064949c81d300cc074434f8026007c1a744ed802613b21aac7f30fde1f743f2835505fd1526330865b0e6d06ae01981aa85b302ec9bb82d88a87000c14744ef8d7e1aba276c01f0f290d3e1a7904889a307ac6f582230e3238c414183c0897f1474277448d8d0a033a23ac00329f9117e32d866111f60ce222dc5610c424c042fc902a87d3113c1f3c00304e10f86227800326f1072e227800303950f1e00a82dd1fc90eae7c68eb68003000402f83c68003402476781f70756426c1fd8003217a3ba41f0815511ba10b424a8001007e51e40be897f07ce23443ba8cbc87cf3ba40aa90a70b120f7425290b309761dfc28c872487c33e8485b83ab21361adc4688003217a4024767842d09261b64000947912fe37245cf43ab87560f1e00190bc8757109c85b43a5826a29d2038cfa100e21b721b6d3d52372499a023cfc3008e3f141d28eb11f120db47dd83fb09823ef21d2c6111f310dce34e86dc81b34c1406c436d808e3f142138fc080c71a84a6f4047800621640018eb10342113c0658f9902963e24125836d1f762e2c03185870dba09dc3248581135e011c024804508964b4c7c88fbd24ce4f54348840280c7000c0658eb106da3eec5c58f991f12092c2528fbf00c60fec7de4063805a018a1b6cf991f12092c1ea85830f1a37740ad8faa86a728541bf89c485db02ec13a82b10ebe028470942d984ea469c15882190e424c3c44f8372853f29cc5b2837f16e109b61d1921a826b09d41b681c10269098602f903c839300cc01f950e830315f42bb90bc81670b14057862c811b27944ed4033811a081c0198263271d00ce4538033011a081c0e4871d0e5609841fd86b1268d023e227826c80670234059829f03023694122808f006600d4059808d053e06046d282451a52080c3d1875d1a390606176844f003a060416c42ed8302000c16cc29f193e00ca14fc1811bee023410382630e5e1c741d583a5114209b600186208303022416c40b3806602cc2148e7a81670b64665408f811a1654019848d04da0a7c0c0803b0406023c3d08cd51946465417680b284db09b416cc08f03010a6e015854884e34a9ca48425b9b120d0a10ac44f13d50816268896e83df091c47f418b88764802096c11f08a1045e1838db6822b146c55040ef8bea0aa2059c7af00120852038c0711f36125c3238f850b1600ec13788050f5622fc1f98f9680e3162436e869d1f0a0fec7ce826b1d59012e79b800180be02cc79483fb1ee2045435b8f830afa012c00080491d4d012e2be847b094e3dec7bc86d90c52081443f888510521eac22d8005238100061fd8f71022a0f1c0f78cc907fe4c4475385550aae00b412791c11eba1e843d487b90eb646543b883e523ba0fa402584350a86165c7aa91ad082a3cfc03580710eb209c407793e9016a092c0008e2a822b12e425d8f79094e49842ab931081670fec7b88ea7009202cc40787730b8a0562059c57d00be0fec7b880b31d4e012463b815507aa0ffc08a85450b36166408b83e5097212ec25f8f7908ea3d54075812d0fa20b6417f87df103610bc24a85c5274d04b601b9254822f0fec7b8859b1d4e01240aa803707fe10d41f087bd046a092c9f49255235a3cfc1fd8f710b363cf42a2858d0a861ee44148271001601ac20a84130aaa158c27683dd08be004400a8f790462117492d411582aa012401b83c70afa)))) (q (q (ReplayFast.packedGroup 6 0x103c1ee41ef83de009c1fd820d1c1610ec2404493885a388a240c52f0a522e42120c6b71c0907be0f783fc841b108c70b41ef8d6e00d204cd3c5115e31fa013c0350132324401386b71959009e24081ef1966009c65f824107aa026464880350a5e14ac2968c9704de1ff44038829041a115c22c8ca50a96002c6f194f708164dc48dc8cb908762fd2240c027197e090404c8c91006a14ac2968529199a30f41e287fd100220a441c820d09ca329434a81fb22ea04a481a8c5923721942013c0350132324425482410a5614b4294939d0252009c0be8c970b060f5c40088391092139466286950a4a1b4c33641ef83de09062488cc483df07bc3ad87fd04de325a0f7d3c5199903de31880f729b503a62ba83d6813333142968529092a02646568039199a15d41eb88011072139c0aa8c3c81330fec61e915d199a325c6598253278a05542a84035806a026464b8c3d006a02646668253006a026424b8ccd0a06161c668857907f61a7465988f1234222ba04cc4970a06026407483fb28de4d1434e849b19ba09ac67e40e981d209040f7445387f633f2120c49707f6140c679883d0f5603c4a2f8d4083df140c074945f102a31a2074c099092e344c1fd8e3f18fe034e296852902aa16b44574099892e026423d84a703de124c639409981a6038406f85ef092e00fc09383dd01d2112c2aa809903262fdc20a824083df114c06984970a0614bc2948cf3106a1d6c414946503de129c45e445381a6032c24b85870a063a1c6e1857907f638fc3448d5881a7034c281881508a61204359481587f6125a249c503092e31fc240945f07f631a2069c49701a61d6c1fd849328ea31fa249c49701a61d6c1fd85870a0622bc7218e3f0a5a14a49e28d410d3a489c3d4883b09ca124c71c41ef892e14b46398e6f27520fec71940d38f42034c63994711cdd034e43387a1092e00fc2c38503094e0f741fd856f102a034c9138e871c861a7412988f081a7125c01f84a707ba15bc1fd85031ab2350434e81ef11e2348411a80d2902b31fc634945f092631e224bc503092e51dc43a8497892e33942c38d53084e357234fcd0d084e346224bc497006a161c281852b0a5232b47118e170db21084705869f0f42211c292817d2a1a22cc67b469f806a32b428185871c46385c2108e0b0db2125c29585290d3e14940be950d116d1a7e28185871c46205442587ab0d3d22de3ad85871c46385c2108e0b102a14bc29488af1c0a10ec25b8bf2892f125c40acc630b0e22da24bc8bf006a125c6568cf701c2037c01e86750c1d1a7e9138d3a892f20542818497005e140c34f84271cf920560178814917f04342978529169212dc45ec44b17e522de63c8427190922d670585b9081522ce65e8d3a916300bc01c8c4282cb14bc2948bf708c22fca01ac58702ca22c47118035102b161c28188151d0d22c62c3850307f6390c7438c850d3a09ac6ae41658a0614b429488b107f60594459869d09ca20d43ad93c5085a38e2459c52f0a5a38fc63f804907ca203c3d5842d11651ace297852d116a202c45b86b31c7d22de29685290d3a4f1427294611c6522d629685290ec220e4a3284e50d3a39ba0b2c49318f2124c297852d11661e843ad81651c7122cea398e7c916322c42158e1c9163140c4588035102922c66318503116203c469d48b18a5a14a43d4883b0d3a51dc272488d87f6387243ac4970a05205624b869e8d670f940248c7e8d3f14b4294888c8b0f1acc34f88150b860fec2c3852f0a52000c2258e5b12622fdc7bf84cc902b1a7c35985870a5e14ac29480030896396c709893117fa2fdc93989208d3f21d43c688b1102a1a7c69a94dd1bf51a7e43a881511621a7c93a8d588d3f21d445b8815083e1e3445885030a5e14a412b869f116622f46a38d41087622d245ec2571b2521d6281878d1bda21d470e48b78d661e3465485030a5e14a4666869f0006112c45ac6af180522ce5b093c491634afc2814815902a000a446c9251ad52056281844f1a56205400e8dab0ba64afc6c3481581960fec62a8db11bb2370a359c503050e1acc6c18d2b18aa00b444687a1100e51ac6da889d19611ace00183690a5e14a4411844b18022bfc15f82c9168a21745e745039916205473186b31d2222c4724850307f6335c71484291d0522c674688b11ac120567468c8b1ac222cc6cf946b28aa2052459c8b319ae1acc1438e909167358420f8e2907f6322c7248e8d1163515c9e246b38d663582457c52f0a5a0592359c6b31c52109c74148a784960802359cc8b005a15f474682530d663a34297875b18720fec724489fa5a6208c116489d8896000a442c31b012e46ba431cb8116ea0dec5cf463f8f924f7c517460383c24f6a022cb3913320a5c02245ed803a0a52208d16107f90d4618c8a8685af0114596411598463b3a060c14117dd01162278b9917360d4402280bb022a19d4504832705ae04a431f83ad04260b24208844d0d8641141a183390e961ed406085ed0c0622c4472463f817619d4431863f1731218e2278b9a8c7f4c2c1a880450592104451f89cd09a30dfca8e441186a20114164832714850d4608a8ace85af07940ee8a3885633c5c4a98ee6822b2cb4022811506ee0b64a788a7906f22dd208acb2d29e2098c08a8b2d008a0eb410988230a920ac470988590732) (q (ReplayFast.packedGroup 6 0x90c092400f9fc64534007913887030e3431c8039282d0aae398822e84df037400a8dd484db014c2d0424189d21022104c2970426303a0d9cb9d144a13642718be0800b00141364185800a498a0bbc005074105a60029388819b00140664165800a06ca097c0050ecd049e002879881ff001444b40f7800a217a074c6f50dde176a04cc26704c61b8c7a4406584c650e431683a880c3018486e8ffe80c300ec01b8f9a80b31a6c1fe4039807208e48f2804f17d100e611c82ab00724794027833d0686273c1cb8d9b052a085c1c78dc9051a2cd44ea404f855600e44e783970cc640d402780590519013e4e7839704721d2c22d82ab0c760a54146877512d636344ea40398472273c1cb8039013a0a34027874b00b225ac15587750cb619842f289d516a20ada02cc2ab0c7600a411c877520d219843a589cf23ca1cc44b59325068e117a027c239009e273c1cb828d0072027405282ab0c7600a48f28343067a45b497a821d071e05a401289d5122e2cd42328c24809f08e48f28be88073273c1c040358e96244a013d26702ed002e225920080133b7c11e400786d21d44330844f005225ea002c005000e3562002c00718fe0024002849902aa0612003c009000a126400381551892537462a40078012001424c80390a5a14a43ff80e8800b00240028027006a001c702803f01ba31a42528060800f0fec0048027006a14bc295888d18c600ac0aa800b0aaa16147118d3b04a603c43d087a9100e1dc4032818b000e22d2005c3fb0012318ca318e11004e002c0278e0b0876484470b849502c9002e01a800928c6384431b81550a5a14a4409883909ce13ac23d800a809f009ca358d8b009e0a1c711404f8842385a005c6950cdd002600280090016114c67b400b8016009c0cc804e8017002401382090016013e48680268017002c013803d006a14bc294819f0326052c3d2939d109a013c7088e17088611f45f9404f804e00d42c4928909fa51a2005c005048200d2004c0090016009c01a84a901fe013c04c819922bd013e0138035095218dc9308059005203fc6bb803d000a01d48f3802502ca013c2488e388133009c01a84a90c6e498402c803d013201dc0c980a68133009c01a84a90c6e498402c8029007a073c956892a80b303fc01e92af024e064c0cc809f1a0a05140e7400b8012001467e800b00b2112c0b294688017000c34f40098012344c0048c431162341c23f80990016056c678400b806a14ac29683c50ffa4654414845901ee0394675941d05d60c041fb4009825e0024013803d006a14bc295852d1cde11fc13791c70ffa201c414845908ae03dc00580e50a9637848e891d30816378c8de94471cb1061629685290ffe09ba04cc52d0a5211fc04c84e6825f00246ac40998a5614b441a88391052200422b853f07ad002601380350a5614b40048c7308fe312413787fd1052116407b80e5025e316a004c575005e00241eb87fd1052026401380350a5614b46a6845901ee0394698812f877a378c1e8941c813315d401783d728aa2012004c47f030900162968005001202643ad87fd025e31cc73783c50b6a094c6a6412f825e002445880990eb61ff41f2857500b20f5a1f2cd1318fe149473e412f806a04bc0134185892239a2004c009006a001470880271c2e318c2928cf7025f00f49ce40d381fe1cb49724009806a162400280270d6e458423d84a51a0e034c6394005800a00d4004847b08fa120c09786b71c2d0026004882b10120262004c0050a5e14ac296945b01ee116422b800901ca151431183eb101e202c3b48839006a14b429484e5030a0f946758d130d46310c678941d0faa0bac1fbc9a519c10f9601a84ab1ba245d41e88de2830b009c1de812f804e00d434c8cf6800b14bc295852d08fe061422c8457000a04ba0c2c52f0a5a20ac3b0880910020f8c1f2853b0a4d04be004853f23920f9202cc49909223432013c52b0a52107c02c8aab0a5e2ff4013844b030901661fb844b083e04bc02c80270a5e14a454d8a31090210a40898d0c87ef000c1fb4481825e01641ea852f0a5205942578bf2883f0fdc44e852f0a5214ac5fe816f025e0fdc57b836908a107be1f68446825f04bc02c8027083e10a4729412f87ee00d409784a906d200d42e193f5113a359a097c0350b86124c2c284810c6e49846bb81ef09ea13dc0a5872f087a285c9fc89af0026273c0974481806a227424044938b0a1bcc30f85ea8903170c2c28d670ce217aa1fbc059004e10ac2148e8087a300d4295852d0a5212a49b891b9183107be254863719d9061604a89b280b3016424084a7089600a401381ef030a00d470b8d03249a0fdc31984231c160f4424944a783de0164294852f19ee28c40aa8c62830b33dc2948a7f030a385a240c0270a5a14a42408aa717ee112c04a89ac890301640f78e1703520ddc01387110a5614b42948c1917ee05bc21684490896068c60f89ad03d21f145ee405983de0162030d4631c65016625383fb1e4212041fd80270a0615440308e3f02aa094c2bb87bd00b23772030c8af101e1dcc024815502b201844da82531b8515461fd8d4101a612546a94525892a034a281c3fb18fe312463493c5101e1eac8e18c54894f0fec0138481030a354c63c8e391cfa125e12981550ef512066218cfd1a2633742bb813c841b) (ReplayFast.packedGroup 6 0x7240da8fad1f6a2274658850a8393109c7dc41b59f6e06d436e869d07f63ebc7578fb704d63e1a0dacfb504623ec40f9803f0b12037425284fb19d254d427e86cb036a06fc21081c90a1a3ee20f9ceaf07923edc2108fb917160a1c7ca8f9703e616f412c8261101e1eac0788f8684c30fec7d785931d5e52549d48fb3097212946f286dd1f4e15cc34e87e084633edc1fd807b1f5e08c49e784131f7210d47578261187108c61fd8faf1f6e3abc024823100063ee417b8435112209863ad826085ef01ec01f823128f205bc4bf80031f720bdc1fd8fb71f6a4804465855522c2083425286dd0d5e1a7436c8a5b184e136461942319d5e0bdc1fd8faf1f6e00fc227844b1f2e32c490082591f7215542b8861122c2083461786950d5e51fc4e382311f650bde2b3800b0051098643394151f2d04f61fd8faf027a3eda118d4f3292908b635280e90cb6198460741bd837a0ccc6ba41bd9d9e06f411a875317ce08b4398823107260e1443084f90ba60edc36a82f7037a08d47678be7045a098411883930ea61cc41c2886109ea1ec4a478446846306f476782350f622f9c3a98d652456000c14a947907f908b611a8ecf037a08c41168bb506921d4c6b283ab24564f2c14a43ab8ea608d40de8ecf045a2ed42e982790fae18246b28231039a36443d88be704c20edc14186a10ed60eac20b892329521a9425843498342000a130c449037b1d4c22b81eb078235d41998349046a3b3c303843700320a0c22d875904c2117c1268ecb037a1084762445f80be4d5a130c24b04b2098222dc6a91c9a4b4c3bc44578ea60d246ba833308a208d42b092a308a708b47674447960e26321d5ceab075510de38d864304550d2611a83690006292ca608d3f05121daa091c31904ce0c64091875106d24c049518621001217e49a482ab003250220d4c0132811048e6c491ae813f079c1a4814b013e06a4091891a883f1d2c33190cd04ee1bea205c44f08e910262f38d9d27f620ba1cac4f507290fde2a985551f510fd684e882d212d0fae0d092d281eb15cc12980f486db1a7401b892f0f6e1e9c2a288731a2d030672d814501810d9628c8b16839725f4146400980120da40e542a786d231420e5c641089e00a47268c8700a9034e90788ca81930d94223405587fa1624208404d889e034c9e580c90006002402681cb00aa52441c28893067e40cc86a40558012113c00180551b3a17ec98093790b363272032d4bf092a3e6a02ac0d3009a032402a844907f6002422781ed0506072c0018319068608d413182a306da3894506839900ca397c0418511054e11ec2428e351b0e133c1c090c4854f19b45a48cc68397113c00194cf050901361fd844f0192000c069844900120a340e58263009a0a9c44494cf06790a9e131926726f20f7c1b68893098a0a9c1e9d40325810a9e64e847b019e144487e93ab01261d0427183531a3d072e0648009039606d415383428397113c06983fb0192000c14693c926024f2c0e58ecf054630dc8ef94cf1b52140428883a52501072e0048d4481a700240648d891156113c0648003014a02746c48449001200a4069826326f2499c3a484031939034e1a09189161e1a441e940c988924d2493380c908920fec9a492670012113c00193792602174c13391df299e034c20985c50fe1034e8d790de80ab11241fd844f005200f402a93492516499c0e592e51f8e034c0019379090d072e93380c980ea01e495c82671845015622483fb001201540cc819300a6072c04e8199007a113c0148fc7019247ec33641cb833200f4227811f206a362414280c880ab113ca164009889e002401e88830892113c3a88009007a0da401481990326014c02a81c703962132047c751011d015622792a30cfd0026004801b86d21d442278029190e1882004c00906d2006ca7e89368037113c3b783690ac2006c6c4875108924a8c31083f923be525c6b140098012113c014847306d21d44310844900121684a7d800718c20fe43a883eb06d24a8c02a83fb07ea3a2c47c8ecf04c6023424243f5a5be0a3449b9121070a46e46b1405586d21d44227802900f24f2495186210bf2393486a8a9325be4484a5691b9037e50744524009889e1d4402a93cb26920fd41fb8dd50d4a0faca9a8263001214d21fbc44f005213cca7d43eb8b8e062a1f2c295051e0e2c4ae43d188d619aa1e2c1550f790e8605884368703055491c43658f5a0a32190d1ad05190c360168bd8860b3cd4068900685cb46e4483919885c7198432d8c0f1a9d07ee0498a7f09ae29ea0e8c275051900ce080879b00661984082d16d17d102f62e485da806700cc0db81b502020c32019c101089e18e40fd82e505c61bcc37681a1017a1e7c019830503a20414186c72510b1041618081fb020a384ca058bee85c7040431c82e30f0a49b418181cf06ca0a32171c0df05c50b9e71a8485172a294c04984e30b210b962a780bb06410b8e0808858817b07ec30080bd05c90b7600f82dd05010406080838d277504061c981010cc60b8c173838d243e46e431e42e78202198c1a142e3a842099a080c639071a0b9c00a80dd0c720e34173801f298e0b8c37a86f90dde07ec1c087b501d2255c18681010dbe4c243278438870318e41c682e700360b8c90f91b91ed5040631c82e7020246cc3928380871f))) (q (ReplayFast.packedGroup 6 0xe4a088128803b033400e861504560d0c01e822b00fa000c00e8041002e53842568129017a17fc17b811e817b02f4393801d04560334184868f0d2210144b440bd845600f403e85df076e000c256801d051e09d40668041002a004c05e872106ba0a240f6817b09f210e2144c1c71a8507b615b8307039d02f6115807d000600f42ef80cd0772007414784450bb611c4115807d000600f425680cd025200741478275008200540098011017a4a0c7a18f6a817b000c1478ecf0b160a242f2401d8456010401e801303da00742f686ab29760b94188807d114253ac1dc80bc86230b94115803d008207b42f680130d5652ec06683310272176c18887e701d21d5a188c22b03da0334198899a85cb08ac066830904c608ac0f6945d00fb01f41a141ed845600f4009844f0006177c14794bb03da0f8414785db0b924a9ca75834283db004c01e822b089e000c2ef804107ca03341dc874d073224cc17281ed08920ea2172c2631e7108ae1b4822a85c3113c039422b845600f40668041002a1574347878b05460c42144d365161d08ae115803d019a099c1448d75051e0a541728b0e851300f400a828f052a323c357422b807a0a3c13380cd002e4664115868727a209e41448d7504ce14d2115cd75024b099c6a240cd819a0b84191812504560f9c19e4323807a01041708125045604342f6833d0d560e141c983dd04d20ddc18c809313ee2a7419184e31eb10c8e507898f07e62daa170c125045600f42a180cd00820b84182c93707f90b860668263024a010401e8275055a0b8409486bf081600742f6858b068e1cf2170c01504ea0b840668263055a09e4092830508160334020803d0026004400e85ed0b161ca4626843908da0cac20c43058072005c00980111f8e03344be8125066e08ac18c8041007a191c371840b0d6a17b41bb830511be33bc26f832314524c645164323859a48a428a8a58860b33bc4c784df12b2253428a922884570334020803d00260044227885900a201f4355833d0d4a25f437180e929760d84a78873c831f0c14763412584ce033601e83eb019a2a1c6ba8cf5024a0a54147838504d2464a092c3eb007a04948f18002824b0fac0668a87025211ec00880411aea063c191822b0006032c092418fa85e000a066c0410f1a00f414a83eb095a0cfc09481bd051e09a41dc838529c201f40208017021a4acc1fe80cd023e210ca1e899f13060e1c7e7853315a6063c20940cd825206f41348377063204343e8859d17aa276c56f8413019a259440b896c819b033457484d915d5104e6a48a6687e704dc06643eb86720c6c0208369007a3d5a1b4c36900e50f764518a86868f09e41a343bb970a2e342788a768757321c64c43758f6219f48ef436f88f60374370436589c628221a4c77520d10cb632386ae85f31c64a1442f78eaa18a44fd89dc857f0e444cb42b982aa3e8a07ac155093603d2159c129154a04f2145d2a907f90a2680f86ae850f01341fe417f97de05fa13bc209234d098602f8fe684a300e45dd423d8e96230a10ac301122d082e3169439029107c62478365163106b602f9152834352e458f851f1609027e0f8926e812f00e4094407fa9160d0a039c287047a027c0018277057206b444e80730512098472d81a10c4e0e2c57b8e071b8a02dc03f80971f8e099c18d8e89065906860398277047a0e6400182891cb609841438695013e34fc15c81ad034222748bd86af248e099c2e983eb19da3df41ba85110416432410a8a330b4d08561fd83f9039a12ba105cde5041646fa039c287047a027c001827700e645ec13383eb0c3a09443f68214850f027c4fc4215842a435c0ad8f00847b027c0018277113a50bc1dd885d03d647f4a538289070a098438a91e100fe14042e988231599027e00182771a7e22741f982b3135e4efc2e083eb013e08f4a60936105120e14130876b0a022b3211ec003013e09dc1598d3f035a08f41448ba3246e195c0288b8f0ed62c3a11ec003013e00741fd82770572068491587db0e2e0f6c145809b2289027e13b809f0eae529c3758002813f000c13b83f3135e0fac15985c1003a0fec9df831905721a543718051013e0ddc14482611cb61404033823d0a22189c7038af7016e3f1c744423d8b4e27cc5ac922909b224fc8f982bf1675027e00e800304ee0fcc4d782b30b821b8c028869507d60fec9df83191a7e0ae40d0889d0356027c180847906de00441ee823d0c3a028c4d1423da2b629d45e38c8125c61a2a04fc0030342502c3ed809f07b6324c288823d0fda456a13bc5e90bc20bdc00e827707ba005c17c872b050e393217cc2f70006292c3f38277050f1be4143427785ee00741fd85e10006292c2f4827700661be4270866302960cf47ee940b027f04fc302427785ee000c52582770dee216217bc9fd05ee1be413385d30d5e1fc2143c14b0692178400184930342227472d87db07fa0a1c83086370ebe18cc26582f88693178400184930342227404d80a11716015414390610ebe18cc2b482f885ef17a42f0814b103627e2143c4930dda0162130c2891c250856227821513de27044f9923b13d1029e01f80a700060842118c03d0332372442641f39422176450a41c993de17644f541b58c22017a09eceaf1f0e06d47928fb508523eb409e85771f6d06d67da81b51f5a) (q (ReplayFast.packedGroup 6 0x2f618c844f051a09dc1bb83d1070a4dc45478511035a105c1e38a6f123e0b4405e8611127d105e22787c3245214e45f1893f10a217643744415889e2d6a1e8c44f0e7a0e640de8a6b13b62c5456b85d905a10bde1fd800f094a1bc2137c2272835063e2278e13280a0a3c7908af7235a13f40c783d1050a295a0c7c6950cc607b4288858d02a206b43db818f2071003e20986b70b120fec22582e1089e45847098e5b051e46b4245826f146e28ec269877505ee13f422685a7056206b47528611001d0f4652591e107a23412209c2670ba603f42e982e1089e2b5c158840502b6276a202d0f32106184487a407980f24d5a1d9c3b30807017c935427f83ba09fa1fcc8fb21950ae615c8eea87ef1d1499643f582962fbc42c43f38f4216eca4943ef86d20a3a1d8c3b114290fae99285da846f01b411b43e780da2ebc6b943dd80e64b920c4c189047e2a121e6c0af058a48121e3c44f273d004e009939a8577320422782ba877b029c14a425b8252096a1d5ca77138a0c7453940ef82ca1f2c07743a194b21c2c4ff4113941e044c53f43838cb6082431242f59f463e7c2138f9a83a7004c307419586d20a320c3c5f50e7e18620c1c0cb032a27044f383a113c105de1e68b991316282463881d30ea62e6c1d581772a4e298417a805d03062cb43298a9924821ddc40f8a2f07be50fc03341838ea6433c19b833314c230ec544417782ee0eac4c58c7102522824a7f8acf17360bd402e83831dba060c0c34177875631c44c58a0903a62e6c1de8b2d0fae2e7c0bb837d16e90ef6a938745173e4ccc8fb8ace8757262c5048c7103a60e141bb8b9b07562a341c98aa3076b1aec0bd43ab973628241bb817707560e4c5e543ab97361d141bb936c82ef1d1434a851d2666213c428885b0fca1e3c44083ab16ea058435d927f0fd2165c6bc91ff248a23f45b48111021e4e4c0bb887f015a36fa1d5c33310c90e0e17a805d1d590dfe094931d02790d0619b948685eb06f402242df81d20e62139c21b261109b616f8e7684b7193404686dc82a3054446e41d383a62514821418f9d8e40b481b9007031e204211bc5d9070609ca118c8690f75083e2b887d8841707c490086e680cb52fc032909883e342b411b83f4839f073c00c808c839f2b5c00c8521089e002417a8e2e8033362456b4011802200641118df0834b113c64041a1983a28f20cfc44f1711012e0258f8083334d049be404183aa025402041939f962cb20b7d2a72581048614b82131aae03a207ec0c90072068407cc0f90a322b5207cc0c903e203e407e8121072204ae0f4816f0e1e01cc0d24121950e03f607e8b2313de2c7c58a84e3177a024c19c88f281fb25cc5928afb162a11845de868514364ec40958b0081f303240d081f101f2239c58f89ef09c62c5404984611a2a311438a83411da903e60f880c90a3205bc584844f163627a42a0816f15ea03e40ee844b15fe17cc8bf94f116b103e61bb9488819329ac001cad50a3648cc8f686c30006233458940039382000c36184d914c6118427f8ce9089630fa062c73b0abe1e5a05ec52324d20dfc4874079a33e09641268eca80e701cc06280f90332064c35080a3033e052c01e80791f8e213405e80c9067a315c49b82330aa61042064c199032603e4350819f029601e401e8fc7018a0cd406440bd8332064c07c86a1033e052c03c803d1f8e01cc00480fc80f301cc06280f90332064c35080a30c5a082ca1c807900120cf203cc07908a22ed41f693ed017901ce05180f9018a067c1ab83310332064c350819f007a027411889c908a2031c8b4807313620a3207ec0c9067903e613180c481934e6ca9e40c58146032412d809d0332067c0a5803d08a203141fe83ef0f4a2132062c451013a00f406481990326067c0a583fb018a0cfc49a81cf23ce031c09084111116154c3d740c581920cfc0c981990ad61c7c04e803d12fe11440cf814b126a03140e740c98332064c0cf800901f2114407e80730e3e1c9c01c86810d0e15ac8bc80c9018b067c0a5803d0112479c062843f018e0484649850703e2276207ec1990326002407c8451013a067c0a5803d07fa1adc99a86a90ea603f46bd81ce81fb00f40c98073033e052c8f380c7024203f41ae841106e2128a07cc09d033e052c0c98199007a1e940298b6f077a21349cd80f90886508c1fc820f04da4da419c87530d5200e463043879afa0cf21b0c6a301250d76146819f051d0d261fe8e6d08290b965c4837b16f10a6e024829a82bb0c9c0ae427d84fa0b921a3c1f906910d062ac83f6856f4ddc2ab4117837e045a010c021056d09be252826e847b198c11e430d805a229a01dc03b06190c8e00f83c686231d1c1da40238046100a034c06100d10bde051864482bb07740ae42e58ace1c1215bc01909390a2633290c2845700f429841ed83f21f420e6c0510681066e7c0804b0d2506564a38095138105ee28c932e819b073400986fe817b3a4c228407d8eee1c2497040418bb21ce200bc7810871004e00b8041007a004c3738d37113a339a00ec8590bbd005e020822b0f1a08ac0668041007a0a54147801707ca0e2c0ca819b08721b2418382ad039d005e03e803d051e0a5411580cd003a0cd434383330082005c009948106c604a4a5d83ab0f6622842258e3d148101f6066801d0d0e) (ReplayFast.packedGroup 6 0x1c9c38f8717017a112c00683fd004e0fc205ec26700ce005c086808d0e4e003422786910d1a45dc8658ecf091102361338067002e46bc07180bd26ee099c0338017235e08e400182e1089e02340908d57257635d456b952121b50236033844f02520dfc159813d0592023205ec267017a04361338067002e46bc071c2e1001a4cea05ec067034902ee227844b27f9005e001866304ce0034a5086870d0a1a0c29a91771d9d000e001831900ce005c13391ae802f5214001c44b05c202ec8d6828d072e0ddc05d8823002e019c17089b924ee038c38a807f0ba6000a05dc2e1001a07c41708067017a1f9c4118017001a113c38180bb0a2610e420f804481770ddc17080bb0e96005c033844f245226ec5bf8b730e8a17cc0b388c31709000e033800324522b2a05ec2e1001a437a05cc143027d005e00b810d0172003425b401780720b840068017027a24347ab4017817200e403382e1001a06ac3f38687017a08f43a584b70e0e476c00b40bd85c21c0a05dc38d06d502e601c806705c2113c05c80b500a21c0c1c680bb170e2ecc3a382c914ce000c0eb40bb801a2e6401c86bc817304a409e80b582262e62033c0b9016a019c09240b9801a0ff405c8a4b1192112c0f582bf04c6224c0fb9267251602ec0bf846503a612ba05cc0b500ce0cfc05e80b900ce292c33680b501fa024c2278ad705c2032c0988b0f028e4b2c33582d1056215bc6ee9038817b02d42cc80b91496019c00684b704b502d6170800d096601e4213815080cf4d840f583c3001a0ff43d88ecf07be112c03380b51d9e52da033c0670c8e4d8422781eb078600341fe87b11d9e2b5c3a983c106ee198c56d8ad5277a343c52e40b5889e2b5c16b89e315fa2c1407e85f5016a0fda033d42f26c207ac1e1800d07fa1ec476780b90ea61aa45c784b70a69008600681f0801f396c147854f1fba0b743c5400d801e208c05e8021001a0fec170811702c6019c0db81c7028a05040b5807911b616fa0b5c2e1001a058c22e83fb00ce06dc0b58141028a071c03c85bf0426236470d88b882d7113c03c8ad682c70b84007800d00421abc08b831907aa01e4225844f15ae47cc58a816301fa290c4f4827f15fd058e07e8b1523e60b840b1885906ee1054a78948082c7113c56b874701fa02240518433151e1b1c73f881c822f07ac3a9807907820ddc2cc816a8043003c05e86af1c9a4cd401040c1a016430485e836d1f4502f6049800d001e0fec170869521ee0cfc6b48079161d003600783fb0896113c00680bd0182117408b87f101262b5c1ed83d901fa04c40b1832511c22bfc5708a4b081e19e40e68b17080221045728aeb071a24f20b1c0fd01261fc4225844f09c622e44f0840f1496279c0e6897713be10045218ae50c9e27ca098c44f0a82138c0e44117801e208a060c0bd001a003c4118b0e817b0034007844f0d5e393499a805115ae02f42ec8021162902f600786af00a200341fd844f00ce26040db81c7028a050447185be801b3b3c1fd800d017a019c0fb80c0817b0fec05e400d801a309207dd517269a1962006c235001e113c3578e4d266a003451d85d90042020e5858a9f09be484a006c3d9046a003c99a8e4d001a23ac3a98ecf097a21e473992c304f2227a006c235001e1abc72693350042003418c844f01f62964528893f0a32020a07dc235001e1abc72693350042003418c85d917c629541648a4326864e640518d09224a45c2010ca4b00fd00361ed8235001e1abc99a8e4d004203ec03f800f00421abc1ed80fb0632112c30985d917c60b240ee8747179a1fdc3fa8857104a21dc00684d9245a2fec210851b10fa2aa4a788b54801b1764010800f07f6112c60285f30c3209748008ebd001a055480291251f0903ee99a823503d623ac0de94c10ea63b3c95280fb10e1020e52192290db6374a010c5d30042309411a845d067d00860078e4d0106008412682531dc5020e010824d04a6003c12e83fb1dc20034772869d1d9e174c11a844b235a020c9698ecd085a1c8c07081170e49008611a80211d9d02f62e9823529a60cfa010c05f001e0fec22582e1235a0a3c14680df01c200fc707807b24021c1c8d383490ab61ebc04184b0801f1adc007818f07f6032c05e81a30042198c30e40b7813602dc8f0882680430fec2c486b70826003c1ed84a5017a058c61284c9188a04c40108e5a82c7063c0b181730de1068e85b8ee7214a3764803418f83ce19d405181c10345058e0e3867502c605ce34a86630a22169a0b1ce5b01363094098d1b9026102f600784a507b6104c35b858907f6112c17083d502e606fc72d809b11960ad405e91b9291e04c649481f704c60cfa05ec1c70cea270c05e8c2529820e141e840bd838e19d45478e5b011206fc18c8647089e14440d6813106ee0a0c1cc8417248619ac13b80bd078e29bc0b182d10c2230a2098ce5b013602240e386750262052c1468935067a05445478319089e1a540f6915b067216349d5829f04c61f0c29c820710a621443ee881905fe0bec21784330cf607d41e485b9041d05ce00784a507b6104c35b85890c8e0fec22582e10992063c04480df0136028c392815f05ee198c32e86a50d4e1d6405e81f905061dd40f694c103964dc40b9826f24f1072e34a8c110a2205448ad87ed074a098c11081cb0101))))) (q (q (q (ReplayFast.packedGroup 6 0xc643518d25012501660aa925680ab0da414840518be22efa022c0af01fe06143e682ef15c500ce2378ca70b5e21b443788030f560f5c1018ffe804f401c77390b709824292010c07b07b900361c9819480172684023400380161c9c38f80670006026441140038016000c033800d019600cc010802708f601143438683063645dc1c740338016019c019804580ce45aa019c68703561aba013c7270e3e1a9404c834280431c9c38f866d0d4a1a1404c80178ba614d2007c39914ea011a005c00b05c2003421c8017001e4c8c33a400f801e0084170800d0b15008600b800b0006019c170844f10b20a3ca4080b7073252ec65b802104ce098c08c802723d1008600582e1051e019c001885906c602dca4094bb280a113c010834306721b8c520843d0e850086170800300ce21641b18e5b001a22147ab400f802e002c03380210066021465b800f008a014402a831b05c200347ab40558016396c00682a306290146001855d0cd632dc042800b1cb6019c00686a7067201442a7831720a60162028c59f044a47a414040458aba000c33580170e6e0a04367826704c6167c371400f9046008400682a305c2019c0108033010a01140d5855d002e002ca02800e808b002c03382e1001a011418d8f56808b005c0058e5b0006019c170830f062a0334112828106b20aec0c4403380160b841474021802e0b8400594051c26000c033856d004218dc8f88cb703860a42010c01705c2002ca02856d1c26000c033800d0042119c65b8291073232bc95b80cd09690086005800300ce0b84006844f025221641b19481004201445a480450dcd009e21e860a8043002c72d800d06262d24033800d089e1d8c5c08a0916d20c74826401785c2002c0018067001a0714a7883e48017000c03380df0146002c1cc8283002e15542b1827700661444010802700aa0c6c0d2908280ab099c013c0210146019c00580df01c2005c1bb81d3004e0cf40d586a70b8d008600180a300ce002c1cc828301be038400b85670d9a0e9c04d80a1001a24d4392835b0e920ff200bc00b0506019c00180a307320ddc06f80e103a60b84006844f006647d400b80270fbe00840fb831703e250e490440278632000c03382e1001a0cf40d5833904c62ffc24286bf004d008600180a300ce002c1cc82830066037c07081d30136028400689350fbe1c945e0954712321d24111821d0f66008439980548043019c006844f096e2d240228020806705e49938e5f0e4a02e44184017a3ea028c06f80e103a60b8400681f105c200342428e3521be09240ab826713b5002e019800b002e028c001808100ce144453a808d02a21fb2046c00d05b20c12040c0a300ce000c53a80e101be02d40bc946d0e4a0c0c93640178066000c336844f00ce1d5c00b800b0296037c05180e103a60b8400684af02062fbc04680bb051a0a144938053068604e404040bb811a028c001806701be03840e982e1001a02d428891f521be12140d683af04ae02f40cf815305610236170800d0896082a005c01705c200340058b948067005c06f80a301c2074c019808d0176275c0d080bd8146000c033844f13b6283c5028a1503e6271450882c308aa27c416c8a028177011c00182e1089e3b74848907d02a607ca046c03301be028c07081d30006019c170800d089e4eac3e180b523ea023424240b58146019c0018a7502f2349ca3687250616097c12187ec811b4eac547851123ea14e486f81f1109e0ebc41f8aa526f60eea019c14b0146026c050800300ce0b840068051035624d4392803314ea05e48fa81f1034a0bb409a40338142052c04d8067035624d4392831901be028c07081d300060b840068047004e00cc28884b502f2248c5ca4033814602840a5809b00ce06ac49a872502be014418c8a8f0112000c170844f0066067c5c387c30a7221443c78547152e176488940338146019c547808900060b8422792291766250c3fb879303222ac453385d905924242013c1990169005e051800300ce0b84006828d0bc6173c53a8b948007019c170800d0006005c013833d068600cc05d80bd01c603a4183821d052a0fd41158725011a041c2578b34817b000c00b80270176019c05e83428177019c00b802706860cf439380e3043a087c0fb8003001a113c05d95130b921aac7b5802317dd02ee01380330176000a071c017004e019c5f44033802e009c0338343067a000c01980e2804f005c00180670cc2196c08680270042045c00180170d4a03a4006844f03760ff208bc01700061a943a582e1022e1c0436186c50f2a424a08bc02700430b840104027802e019c0068027022e0ff40908937067102d605a92291549048603380170006009c006811707fa1a94019844f066a48248ef80b9062d045e00180270cb6198400b8067021b152415b820907f20ce2013c003002e00cc033833d0686009c071d37729da085c05c902e804f000c0138b3500ce005c1a1833d05c204e405e80e9011a0a5205ec71f0131023604d80a10006005c01982e101d2052c05c8a410e4a087448c8a18804f019c00b8343046a0cf401c800300660b84006847b0cbe199c39b8139004e03a40a580b9062e0a5410f821d014208ac1fa828d2a2609f407285cf05cd009e03380170686000c333865f0e6e0cf422788ac802f04341338017011a) (ReplayFast.packedGroup 6 0x14042888026805b1834030802d0cda11ec65380330b2636ca016c3690c1a047c0cc82f5216e0524803402b80ea008411a890d0506041c08c836900d204dc0e6803f00d600ac13180c5005a41e47d1900b01b23baa016c119020e0a0c486802100ea04dc0e6806b0056098c062823506d200b40748079030236ba074c23501d21ea43b88ebd02b2012408240e9826e08d40c083fb1dc600dc3d4877102aa03a464190a681d300dc3d1875d0f521dc43d0875b007e0a7483a80d986de0e02016c3691f0a3e8406c8ead03021e843d487a3005a1d6c3b8875d07f60a747ce40d99f0a3e840788eac805708d41b4829701b200ac7c28ead1f263e841f980f0805703a47fb90091d7a35c42b8802b0f821eec40687710eba0a74082c3fb200103a60c0803704021e843d487a30f721d6c3b8875d1ae23b5c832829d20c503668338fa3201642c40c080371cc901a60348283007503162a6844080d301d40108235121a0da4034909d1f4612642d9406980d201d41bb85d91502028c0628bb280d301a403a80210112098c1038bbb166e2a1406580af0bea0aa40ea80d880d300841318bff004201d44868263071a0e4c11a836905d60cd4082830903e203a403481750b4903a670780e882eb109c70782df1fda0b6a064c2830076049203ac3690506008403a80c9066e09c41fe803b112505264d0911b25e244ea09cce35090a268488d9133083a44e2064c07500420a0c131828702720cd40644139a5ea0492064c03b17fd01d601082830232073401f807501920edc1dc8393070a0cc419b862d029200ec09c826327aa08cc368855303562182064c107004207340648673069e0a0c393817525da13b20bac03f12821a6435440c9824a01d60108369001209c403181cd00ee0da40109301050601d495c81070232098c1cc817504da1f5202cc28300c60e4c640803b976a0262010c90d004200ec02c813701920da407a825308bd03d67718eea81930da48058079a2fa401a02cc36902a2016480584271ffd0166259806519c900ee010890d0076019406482da807703244868021007e0dbc083811906d23e7c80390b91dce15f41c0815520ee37fc11d904a80432434141836900f200ec0f38137039a01d40a881ad0c6a008456b80092572024c34e86dd1e3240ec01b80590982417c8ef913a804318441588021207203d47f141e7807601e44868151096e2d24567403b80f20a0c1b48151121a079c2bd803b207240dc30881f4807700ec10087a9100607ac0f68fe11ade44a20f6c1ed03eb0a1c56b41ed8c2217346b78fe283d73c24a418eb483cf24340a8811906d204dc0e68699035a01d423d81e703d60ac475a8ad71342013478741eb8aee0da418687a10f461ee48ca875d03d6450c8378fe30702226c91e8d8f21a60a5c1a2844120b907ae30882e9282a2b5c735858d25720134117905683cf40e47fc8ec70ae2184414c8ad71fe6002403192b913f608ba03cc369019201e42138421073604dc02f8259049a3b12010d15720823c7c12580c88007000c010402980520e0a0b8c02902e1077600189aa83af000c1de40e78006039a0e9c00320510736001853c82ef000c0bb41cb80063022053c003014d0726014822c838b000c6f341c380520b8a0ddc02908e506ae014820c8003000c00041a580060812096c0030259068e0018228834300a4144419f805225420cac003145506460018ac4831f000c677418980060ea20c2c0032a1905fe00190f082f300a4a89417380062d7a0b6c003295505ae001945c82cf000c4bc416380060b3a0afc0031309055e001896082a700a41e7414b805241a20a1c00312a9050600189bc827f00a480f4137800651e209ac0291ce104c60148df4824b000c4b341218006458a08cc0032795045e0018948821b00a48ac410780061dba081c0290c3503fe014893881ef00a449a40e38006253a070c0031315037e00189868197000c4ca40bd8006262205dc003131d02e6001894a816f000c4b140b5800625d2051c00313210286001895a8053000c014409b86d24cf2046cc9b085a473a005c08d004a15c404d8efb00163a7c76e86111d8209348e187a30eba0fec6ed8efc8137002c74f842b0119002e78083691e0a009476e86111d820934001809b1df6108407e8eff04ce0fec010800b1df9026e1b484271e0902660018450811b0da478240198c1a021400c8129039d0216031808186d25382037c44f00523aa2031c36907a60204004874d06d210246ce8b410bfa4a9c0428063007e01ba042c369041502061c9808100120d0a040c44f00724f2c040934880df1d34227802906d203742c4806e81031d341b480630dde4a8c155406386d205b202bc05f1e35011e09b867b01ee18bc17e4025804a0da40469116804b000c03190d91ec6020401080470132446424d80851e060554a3c897f07f600fc1b4911722221b6451f83d9096229549cc8461004253245a8807b029614dc9cc80fb09ee11a40958009004a2f8c22880570742089c20640998006018c86c8f630102008402380851e060554a3c897f07f6441c01f80dd2222532425284c9221e1dfc25d8519149102061b4805f222d018e04280811e060fec883804900c6011ca099022811b10b488840638632021435b8062810b43fc0408427222102061b4911680cf)) (q (ReplayFast.packedGroup 6 0x36402f407380420da41478d89071638ec435808f25e9015e010844906d201cc06c805680e700841fe803f0012112411a836907c2084405380d9021a05f40398a4d00be098414d913c817b174c13380fd1ded025e02f804b035a108c8a3408b800e1aba035c36912bd014e0298435012e0262029cb7f2022025c5c480bd170e068c0298b2b024a17d42fb9185171a291c00b405380d629dc063860903462e1c04b8b89112a00e45b98b8d0d76014c044817b06ee0072029c039171a281404b81a3170e2e24943851910a220645c1805280d7025c5c4806b012e2e2405e8b8d0082022a04bcb87140a404400d84df1701022e5dc8b7280d72e1c3a280bd002e0ddc1c6936d16e5019628e929d10a222043c7884f0fca216c39d839f270635e40b08e150d761fa404586e50c5604cc016812f015a0f9a01ac0070069005e742800786d203843a580070e0204d412040078726025c0708369002e1bbc003801f052a032403240078cc2005c07f86ef06d2025c00380e10cc6098c10d81090229005e1b486610cc61d2c380810b002e099c131873122c20d1c147401780d60da43a587010202025c0708663003e005c1b483390f6614d40a88ecf23be12542c040178cc64bdc00b406b86d21d2c380866103860724133806a8217025c00380e100ca007c08581c904cd0456032810b83a6045a084d1610529041e00f8a1315ad025e331809681c303843a5810706ee0da438041078cc6041c5c0803914f22e64003818f2a3903863318b990cc6041c5c0803914f21b145ba83790d862e5c07085091b0203945cd4107810a05da082c8df017503e61b484ac81ef162433440f180e62432077c36917bd03a61b489b681cb0da498040e386d2158206cccb10641032601f836e80d301a484740c5859616aa060c28f125a1882041c3a305e20bcc077407f86d2533a03cc685021901c60b5836900f201c4143829480f30aec1b48071052a05ac6c480a680e301c400f8d4480e3007c0b580930c1a01c415e80b909c6289a038c2bb003e024c4f884db165e0e14819833f0229007e00f816b00f201fc1fe807106661ec4984808281370084053407f80e201fc199807880ff01fc0de87d718e20fec1b48083176a4594134813729c2464a041c01f013101fe19c807080f3007c0a04071803e0504038875323fa06e48bd899d17ad01c692386af003e45ec1fe92a90ba62b5c03886870022353c4e3853507b602640cf82d280e316242e9836900d61d4c18d80fd080901ae8bd86b11b2a09e4098401f8ea20da43108e4d0ea20da431085f929fa00242b0813f003e40d4a048128803f007c1b485610ea218842fc814b027e53f4038860d039e05fa00fc369001253f43a886210bf201ac68d801f250501ae3a8809b06d215843a886210bf2052c09f807100d653f430681cf0672059c3d984d515e501d61b4856129fa114a038c1bd08160aea035c40b075a28ca034c00b04b20092029d16507fe1764218403b85ca09442b2402d874602bc093402983ba038a013c0270d8a018c01083690072046408389d1051a00a413180c506e24b440e0940303de0262014c36900520084a014029804e0da41c486c500fd009e0108369007204640838e8b004e00a40168211051a4c9454982810dc6156c19d822f1e8500b601380390232018c0108369039600b2014c0270072041c745811900420da43a78029066200b6108828d1362098a014c369171e084414682f907d5009e0138039020e3a2c016838706721a94330865b005231342ad81c702a500b60138039020e00841b4874f246206dc01680a7051a2fb413182af043605e40109231036e041c1b483fd00760354265403ba242130c72e402d971e0cfc86484770cc2133434d8028804f00e40838e8b0d223d0c0a38225004e1d3c0068279055e05e472e86490995009e0a38387219211dc0e14021804e00b401d8021032e067404e8068804f009c016c03b019200b201dc391004100b6016802b050d00b6016802100e600ac25b803906d207c403d832b0eb231b4105402d80560084039806500720ddc1b48b9b03e2383c0168e090cda1a9c35286e302ee062c5cc86b5072a168c263817b010500b61b48021005601cc03281f100f6065c0ce802d1196082c2aa803b0822014c0dd403b807205f408488870b6d00b61b4802b065607c2015c02100e600fc1b78039032e06740be8369005608d413186a107220e2c04e81bb01ca01a401686470d32129410a833d27761a9ca22810b07f6071c2c086bf0e3a1ad42d183b1174a00ec7ad9548807707cc2ea81550b1e3af2016c021033a065c0158391013a098c350806903760a0c016833d0d2a00ec010803900e64f542d390ed018611a4258402d86d20084039802b046a03040ce81970722027413186a100d206ec01f836f00720bac180821503fe00b4443406984c60024224828503120cf2030c3731f4100ce0248181078900ae010802b00660fec01c84070d2a03e42d34033804200e40cb8073033a054476786a1072206ec19c8ecf042a00b623480c280570fec0108073007e0dbc34c916100e2154c0138197033a0da404c802b007e01ec21f83910eca03dc19c402ba2ca03d43d781551d9e278a013c009080e008603a8021046a24341b4802b0c1a018c0049301009a00b409b81cd00ee) (q (ReplayFast.packedGroup 6 0x76c05e90e526fe02b48c3877d0fea21ec96a8377002e2edc9d086b9166102b602980a3017a4dfc03480bb03b621149208b3106ce2e42051c0bb15aa449c02e80bc813b118424681bf09f9026e1bb801681330e4c00b409780fa0022041c5d9007901162fa80af058a0e8c0418044811f0cdc132408d86d2023400081f0811b0064000832a810f00e418c8087011a2a1c5f8408da5de021e043831924ba014a043c08700720c745b8815b06320c9c01c808d00ea2c52046c68700721ac48ce802307622cdc94685f5040e4fca043c039019502161ef863e8097012c011403b8bb20022001c003007501fe001810680fb000c0f9407b800605da03cc003173501de0018ad680eb000c0e5407380060712037c0030a1d01a6001810480cf000c0c84063800654aa030c00302d9017e0018ba480b3000c5b6405780060502026c003024900fe0018a80806f000c5bc403380062cca017c003014500ae0018a10804b000c5d9402380062eea010c0031759000601e802500421adc2e883fb00463ba47d09009000200cc8534023804a008401f83fb01ba129423d86b70ae2008c8008ee11f3a428c129815501da4e9a011c025004200fc06e84a508f61adc0118ebd200e3e1480280ed292a1dfc25d880b0a0a1d8422c40238ba20094010803f0d6e037423d84a5005603d404480231bb21fac26091d70842076c36b890a8057164c03d813701a605f421a91d71d5a3b9401b80ed09760f8c4078789023900962e880251e5a066c1fd8f4700561adc79184971d3500ae01283fb1e8e17440cd8e9b0fa609ac7964025885a401c85b83fb214a008c6aa804c80471adc7738f650fd50086898836907f603c401080230032029c01c803f0056393474980790761008e0048023004a015c756806104d63e72015d1310042029c01c8369001200ac001802e80af0024011802500ae3bb424b90aa80af1b6c034836c804b42fc36d8024805744c41b4802b047d01367a9842d217500f61b48008802b0054383801500b20e4c01e8021011500f61a190450ba6276a00ac369002e005406a920d1849005602680a5007a005467a8003002e46bc05e813d02aa050c4e2805322ce283a00ac003009a00f401f8015002e0cfc0e5879c809b0da401c80e680970b34065404980062edc2ec8bb2805f024c0f984e3176d006e001943101750066001809880133bac00c80090d6e430480590bd0d3a0fec13590a8803300640048eea80330ae480590bd1dd61fac1fd90a880134274805858300123e8c6b788050f56402c2c1802f23460802004d00b0dce002485481f1030a4f241ae4009a13a160c02480f1049e421a001c04b0012000c1b483e101ca0134147829500ae1d4400f840b0032006c354806f01ba1dd40d4806280af00241b4804b0006013414a80e500ae017c19f845d06861d54042838500fe0304280851100060544587406380ae00241b4839906be1404477405f80120da414a8003080d013602b800900060da44d48071003e01fc026804a8033000c199801b00ea0062025c05700960da40048097011a43d2025c2a706c2018c02b800900060da4306806700be012c85e825501a20692033c00906d2100a031c3e10012015c1b480672579015e22491ad00120fba021c0ad01b5008e8058ffd0db64032004c2870012000c01183430086008c0108356809b000c1a140438136008e0048287193a000c01f804300e217fc03f8d2307c20134011810d06ea3222026c1b302c60b1c58740438086048c00185d301fa420a021c5d301ca073403b813707aa000c1b4860d012606944df85010d6e4114224818280530e2c0e84013942a032c02e8ada8007099c1b4801301e200840148063000608d43068449009a010c0cc80a7051a46b409c4043802601340788021005200241f094c9099a28da014c013005203c41334029802600a401f826700420da4073804d00860f84a6484cd002600241f492f5010d010e1338013005200840538013005201341ec801307c20084a6484cd06ae0c6401f800900c602241b48263013a0a3413481b302c603ec03e823f094203dc3b6821902e100a61438013802601fc20592f48027000c1b4860d002600a40218eeb07f642a4260900a8087010c01480130006015c2c9919b0006164c1fd84252141015e11a80030ae218342d7886d0ee2219c3ad802907f6004c02b8e9b1e8e52540248f4b02b244947914057846a000c2b8860d0b5e21bc3d58043002636e42129002805300a4021c44906d21f3a014cd370027099c02b808f07d2021c021833d23720ff41b48439087604b4511801316922cb4160802880870fa419e91b9254e4b041fe83e106d219b4254802304c60a54147843900861d24039827a811f0c1402bc3fb00ae0fa40478d69010d025e0468c9b084643ba047c26700ae0fa419e405783fa015a043c1b3017e058a03ec0af0bba01f4301406b800e01aa001c26700060cd402b800901b1015e071801b0816023c72682630b12021a001c44906d2015c3e7800306d2025c02bc00307f6015c133400386d2032489780d90006451c20d81ac81b30da422487cf08050326224836900be46b41478003889246b406483e902de099c01092112402000c0128d5118da047c24f8862819311241b480c9217a1f3c02f40c986d242f422482670042) (ReplayFast.packedGroup 6 0x21c18e837b16c5004600780010006006402981e5245a216c3fc87c91b020ddc003804f06d2004485a8327229d004618c8a3504ea0c6c38f8323002206ec1494007801e0004001801900a60794916885b0ff2002c00380a114da36043e483770632006c00b835307560c4497f8a5c80370c640498329063e297497f8a7280330004003801909be271200ccc711529002e005800f80021374049847b00d643b2005c0030bea0a5c003800106d2002c029804d03ca290c5bd8837245a0ddc427920b000a003c95582a4801f081c12293e3016d0016916884f2416215c42d85f51da220dc3a28791079a47dc91a8ae3046e0d2c1a6802d000a01140a68697065e1f8c4d2400b8002272c00185f5000e000404c800b019602841c880b9003e077c8c2400b800617d41d180010e8a078c94e82c523ee214c4278e371da21f749058571246a2b8c2dd82070b2a002c0478a5c80171a541c8925d2a4e223c18c89db0032011c56340078002145c5108093000e002c04c80070002000c2fb800f0002145c0ec8003245a21443c7817d08f6032c06f815724fd003e000800f068a000428b8a21000e000c2fa81d9245a215443b9187109e482c3a282c5246a02cc57191f7254215fc7b985950ae208c2005c29700020764001922d02fa014c0268b7b09a20ddc00b8173122a244409d88ce800f00040ec80030a2e48b442d87f906d2001c00d8053097e47bc3fd87c90016012a003c0070037000428b817d08f6000c1b481290042006c0c98b370bb23f8a010ca210132024a00dc01b02fa11ec094800103b2000c28b922d10a220643c78095004228543eb818d02c22df2010c369012a176421984991fc5006e000800f89be02e2003c3191442024c00085170006014c00d800f002e1d2c00383770d5a3604343815e8037000c00080b51326360404d8b36801f014c00081d90006145c916885b0ff205f423d800f1b02137c1a9400f82fa04a402983190196055c0af85d7001e00c402b400b804a0de406f40038002000c029800b072600dc011400b800200d40018053005e549c04c807700560174005801b015e00cc3eb8c7100c5006e000800300a60264011802b2a4e00bc0f1807f230e215426f9367266601e402f8021003600fa01bc02f070a0e4401b91b1007d007ea93801e806b024c271802a804b0e34012403180e645ba001c02b00be000400184df00f1000e0138093075a00041b49445000608f42468bbd004606fc0db814500b212fc01f81bb034e0ddc419400380020eb40108505000601bc03a80588007009c04983ad00020da400f804d258e01640019228804f138c000400386ee000c012c0730519006e34280cf08c2171404e91732762172a00cc5b111aa235c8fc4009800228541d884e3219e024a000c0010632002400c8cf5176d0066004801914fe009405d8e1f00822cc43eb8b76801301a41b4800900020c641b4803521c90026024800880330d44000c001011200f405d809501f229fa000c01906d200f4021801b00920e4c14682690176283c0ed8025004e00040188b31015e4c1a018c369006200f41c9828d0e9e016c19b8093141e09e413986fd02f24c32013c03d003601241c9802506d20a540da80a70655006e53f805b006200f419b802501760da4004801b0fae2ddc0208bb70e9e0e4c02a8b9104e60a5405386fd004e309202ac4350031010e02d8031007a283c19b80250176076c0f483911aca00e438c8bb70cee2cc43398deb00320da40638295014a040c612403d8062009405d805300d21d1c3e4803d00862cc402a8603035e06c40588b9126122ed45dc8367040e09a45bb8b6b06aa012401c8a5280ab00f405d8049012a00e453f4043807a02ec01280530f921fdc3be8da10bba09a404480550176012404a839714fd00f6034803c8063009405d8ad5059600c4507805d00b60da400480010092542c0408039022603c47564031804a02ec56a836900a61f243fb882500620f7c1fd8a2f172210ec1d980890d82017450740318176009456a80530f921fdc3be87ef24161fd443b806d166207843a382cb00b624044828369141e0ce402e815d287635a43608f2b008600c427480ab01122e4406b8c2b01d6342c1e5406d859617d442288d3048e2b8a02dc09f141e01b402d8025010a02ec54387d719ea29fc5bb8041176d01b604280bd0176283c02e8ad500da014c9a8935f0252028e0dc84ee810b02f405d8a0f00ba2b540518053015a0d04042899d1ed902b605680250126028c02980bb166217d400d8a0f15c61f1c3ee90f916d62a1c0668734815b02ec05e8a0f00ba2e4c56a40a3941e0eb4036805a813f04f405e8155141d01b650780bb004a1f243fb882500da02f41b480850482055435783df173204f451784ab17220cac86f40858d5e02f41fe8a0f048205545cc84ab027901b6145802501760f7c1f680be80b7014c612806d067a016a036c025017650ac6b480851721016e04984db184a02ec01280530f921fbc9058069014602b40a7805b16d634bc94692911661016e05d805b004a01a402987c90fea21dc3fb88250efa1fcc3ee87ef0e8e0e740ed890521f2356c06085f5015e061c70d8da10bba011c0b285a90b7601b4079809e8183081c11a802501762cc46889309017f28bc5c840ad80a6028c01280690176)))) (q (q (ReplayFast.packedGroup 5 0x216c3fc800d001e07440298003216a0c448a7400b80162674006800101264604049800f0002000c94e885510ee138c03e80c4801f00340038001001e0184567801301320d940494013800e000c00080532a7e360404d8328801f00340008003253a216c3fc800f19ea014c6c087c906ee005c8d7400f801a00540008003253a216c3fc83190f920204029400d8016000c000889900a60b34521831925fd002e003836900162da40068b710072003c04c83930e9e33d4918833f0372004c074882104360062009c6670cbe3132007c00b0002000c94e885b0ff200345b8803914e60da402982cd1b0238841bb81d116c500360058a01001a28048cb8000801b0004001929d001600340098a7326a2014c166800e80270004001929d0016003447b88f510a21e3c0f1945300a61f5ca938b6306ee49fc0878010801b216c3fc8855230e00040f18003158e0b2c50084e300ba1e0c1888093248202a40298b670fae31c43048b63234e5334539400b8002000c0058053059a3604521831d063e0034007c083000500361bb8093002e2852005c00b001a003c04c833f19e9003e0018adb05965354542800100263cea006c00b29aa000c1b4800d001e2972006c00b0fae00040018297000e0da40068ac9001f0b2c01d400da53a2144440878f109e1f940f187450d7638549c1927f0fd235e41be91ff248a02440758d7305aa1f043df878710e6046c271865480170004001929d10a222043c788530fba213c0f18007001e002c006809326be01ec19b80a280234a74428878f03c60194088927e801b086400083690cf2138c45d800d03d20e445438d65051a0c6400e8673055a4d8c05281031415003600180070d2a31bc3eb8a9d04360a5c000836913ee004466083930e9e003413c81790033075c37e40118fca1d1470a86bb1af24e0c0b4837d0fd2192c922862b00a1002e0008003253a213c003800b0126004403d400b80160002008c99f0ea60042007c007040e267c007875300f6004619b81a0801f081c0008003253a213c049800b8cf2138c98487d70002000c3a283691406281c2f98169142a0e4ca018820800f2a54003804f0022032c00780010006006402981e5245a2144440800b06ee0e2c65580de8017002c00880b5000e013c065800f0002000c00c805303ca48b4428888106d20a3413a80df06f632aa008c007009e003c00080030032014c0f2922d10b61fe40058d810f92004459b837b165227c4188831d156e2c9c1b483770d0e0c641918ce303760a52008c00f0002000c00c805303ca48b442d87f90f920c646c08377000e013c34a836900224bfc1468275229e) (q (ReplayFast.packedGroup 4 0x134029800111522cda006c00b001200040f180030632003438685f51e5e2cdc00785d9065a4be2007c51900010036003800b00120004001800d14da2a144e283ab02b613641e68a7b177a513a006c00d0016002402680530002078c00192d50fee1df400782a1108a056c50a400f80160024026800103c6003c001400d80160024026800103c6000c006800fa30a2cda006c00b0012013400081e30006001428c8a1509c6021a003c00b0012013400081e3000e000c59685f5001a46145cf400d800e31bc0048053000e000c0008017009e0ddc53c800d1b010026007800100220e4c50a80090762138c1a080928023003c0008013142a0024a9391968013003c50a80110006000456d84e32a86024c5b8875306660022009c011000600041b48a8303d20a34134923500261f2a008c00f0016000459b80990126138c4f8400f80060da4005800f00e200ea007c00b0002000c3a2800f012631c4a938377070a005447488ed13e229b4594851d02c200440878712802b003c049833718e2000c00a82c50bea1f2c5c98ae2802b000c000801390ae004c94e400f8da6002c1b4802700ce025a005c00b001e004c5438391007204ac06140138c3a118c36180ee801f014c00182cd0119003628d800080170da400080030016014c6c08377253a) (ReplayFast.packedGroup 3 0xda4014400b800a0004638805303ca013c065800306f60ed2004c093000a0004003c4e30171001600680390002000c0048053001601340038093000a004400780af0bea078c3a285f7085a185c557820703f60c6494692488023146c536400f8e8a17d405780b30c061df4351887b0afd0016001800b0002001c04984e3000a02543c889f0800b002c004804d00a6000c0008a431b02078c0028a6c800f0034003800900a6000c0008369002e013c11e837708c63602006c00b0012014c0008003001a514c2fb8b36801b003400780030012014c3e487f510ee1fdc3be800b009a00045218745077e02ca007c00b0012))) (q (ReplayFast.packedGroup 2 0x400187d7070a01c4a938007800e024a001c0050196000c00080a103b2037c35d837d02f500266388008801f00140008053009a003c06584bf0142002c004400f80a6001400083690072009405080df06f20654914400d800a00041d684d1097e015c0268073063245bc0af400b800a003400580de801b) (q (ReplayFast.packedGroup 1 0x1400480cb000e0134029800b014200340014009800e000418c800501160482003c001063233d40044001800a000400780090132001a004c0050012) (ReplayFast.packedGroup 0 0x11a001400080070242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34706 : (runProg 6 (evenMask 217) (s34706,get4 s34706 0) p34706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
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
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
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
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 51] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h44 h68 h76 h82 h86 h88 h90 h100 h102 h104 h108 h110 h112 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34706 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R (R Z7206 u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1873 38),(R Z5832 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2846 127),Z6500,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R Z7504 u88 88),(R u65 Z237 65)⟩,⟨Z1075,(R (R Z5112 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u44 Z2139 44),(R (R Z6020 u68 68) u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3045 127),(R Z6695 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4405 u26 26) u90 90) u112 112),Z7695,(R u65 Z446 65)⟩,⟨Z1369,Z5291,Z1369,Z1369⟩,⟨(R Z2345 u110 110),Z6138,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3227 u110 110),(R (R Z6835 u68 68) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z683,Z4811,Z683,Z683⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5535 u26 26) u90 90),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2550 49),Z6292,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R Z7034 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R (R Z7244 u82 82) u110 110),(R u65 Z29 65)⟩,⟨Z953,(R Z5001 u76 76),Z953,Z953⟩,⟨(R u38 Z1932 38),(R Z5858 u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6562,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u86 Z285 86),Z3886,(R Z7531 u88 88),(R u86 Z285 86)⟩,⟨Z1141,Z5176,Z1141,Z1141⟩,⟨Z2155,(R Z6048 u88 88),Z2155,Z2155⟩,⟨(R u44 Z3087 44),(R Z6721 u68 68),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z492,Z4502,Z7746,Z492⟩,⟨Z1402,Z5310,Z1402,Z1402⟩,⟨(R u38 Z2366 38),(R Z6171 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3254 127),(R Z6884 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z718,Z4857,Z718,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5572 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6348,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R (R Z7092 u88 88) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7292 u82 82),(R u65 Z70 65)⟩,⟨Z977,(R Z5042 u76 76),Z977,Z977⟩,⟨(R u104 Z2009 104),(R Z5958 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2956 113),(R Z6592 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4134 u26 26) u90 90),(R Z7566 u88 88),(R u79 Z341 79)⟩,⟨Z1190,Z5219,Z1190,Z1190⟩,⟨Z2215,Z6080,Z2215,Z2215⟩,⟨(R u127 Z3152 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4718 u112 112),(R (R Z7812 u110 110) u116 116),(R u79 Z551 79)⟩,⟨(R Z1445 u76 76),Z5462,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2512 49),(R Z6199 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3270 63),(R Z6947 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4904 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1656 u88 88),Z5607,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2731 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,(R Z7124 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3769,(R Z7400 u88 88),(R Z163 u36 36)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5066,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2110,(R Z5990 u68 68),Z2110,Z2110⟩,⟨Z3002,Z6626,Z3002,Z3002⟩⟩,⟨⟨(R u104 Z394 104),(R Z4238 u112 112),(R Z7648 u110 110),(R u104 Z394 104)⟩,⟨(R Z1282 u90 90),(R Z5243 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2258 44),Z6107,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3198,(R (R Z6797 u68 68) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z621 15),Z4769,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z5507,Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R Z6231 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z6982,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R Z4929 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1782,Z5741,Z1782,Z1782⟩,⟨(R u86 Z2788 86),(R Z6439 u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3579,(R (R Z7167 u110 110) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z9 1)⟩,⟨Z922,(R (R (R Z4972 u26 26) u76 76) u90 90),Z922,Z922⟩,⟨Z1885,Z5840,Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z6538,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3861,(R Z7511 u88 88),Z247⟩,⟨(R u86 Z1122 86),Z5120,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2143,(R Z6026 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z6704 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4413 u26 26) u90 90),(R Z7708 u110 110),(R u65 Z452 65)⟩,⟨Z1376,Z5296,Z1376,Z1376⟩,⟨Z2352,Z6148,Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R (R Z6844 u68 68) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,(R (R Z4815 u26 26) u90 90),Z691,Z691⟩,⟨Z1530,(R (R Z5539 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2575 113),Z6310,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3420,(R Z7042 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R (R Z7254 u82 82) u116 116),(R u1 Z36 1)⟩,⟨Z963,(R Z5009 u76 76),Z963,Z963⟩,⟨(R u38 Z1942 38),(R Z5863 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2920 49),Z6567,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z4002,(R Z7537 u88 88),Z300⟩,⟨Z1154,Z5182,Z1154,Z1154⟩,⟨Z2172,Z6055,Z2172,Z2172⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6729 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4538 u112 112),(R (R Z7763 u110 110) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨Z1412,(R (R Z5419 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6178 u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6898 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4886,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5576 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,(R Z6362 u88 88),Z2658,Z2658⟩,⟨Z3495,(R Z7103 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R Z7309 u88 88),(R u1 Z92 1)⟩,⟨Z981,(R Z5046 u76 76),Z981,Z981⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5963 u68 68) u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2971,Z6599,Z2971,Z2971⟩⟩,⟨⟨Z349,Z4158,(R Z7601 u110 110),Z349⟩,⟨Z1200,(R (R Z5223 u26 26) u90 90),Z1200,Z1200⟩,⟨(R Z2237 u108 108),(R Z6089 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4736 u76 76),(R Z7816 u116 116),(R Z562 u76 76)⟩,⟨Z1453,Z5491,Z1453,Z1453⟩,⟨(R u49 Z2517 49),(R Z6204 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3274 63),(R Z6951 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4910 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5662,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6396 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,Z7129,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3794,Z7412,(R Z167 u36 36)⟩,⟨Z1023,Z5071,Z1023,Z1023⟩,⟨Z2116,(R Z5995 u68 68),Z2116,Z2116⟩,⟨Z3012,(R Z6659 u110 110),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4313 u26 26) u90 90),(R Z7656 u110 110),(R u1 Z411 1)⟩,⟨Z1287,Z5252,Z1287,Z1287⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6118,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3202,(R (R (R Z6803 u68 68) u88 88) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z645 79),Z4777,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z5514 u26 26) u90 90),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z6240 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z6998 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4933 u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1789 u36 36),(R Z5748 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2797 86),Z6450,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3596,(R Z7171 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R (R Z7223 u82 82) u110 110),(R u65 Z19 65)⟩,⟨Z939,(R (R (R Z4976 u26 26) u76 76) u90 90),Z939,Z939⟩,⟨(R Z1918 u102 102),(R Z5847 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2872,Z6547,Z2872,Z2872⟩⟩,⟨⟨Z258,Z3875,(R Z7520 u88 88),Z258⟩,⟨(R (R u86 Z1126 86) u88 88),Z5141,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2147 44),Z6031,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3063 127),Z6711,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z470,(R (R Z4417 u26 26) u90 90),(R (R Z7727 u110 110) u116 116),Z470⟩,⟨Z1389,Z5300,Z1389,Z1389⟩,⟨Z2358,(R Z6158 u116 116),Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,(R (R Z4823 u26 26) u90 90),Z695,Z695⟩,⟨(R u86 Z1540 86),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2596 49),Z6316,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3454,Z7057,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3706,(R (R Z7269 u82 82) u116 116),(R u1 Z40 1)⟩,⟨Z967,(R (R Z5032 u76 76) u112 112),Z967,Z967⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5870 u112 112),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2932 49),Z6578,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4026,(R Z7544 u88 88),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R Z5189 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6066,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6737 u68 68),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z512,(R Z4634 u112 112),(R Z7767 u116 116),Z512⟩,⟨Z1425,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6183 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),(R Z6907 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4892,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,(R (R Z5580 u26 26) u90 90),Z1629,Z1629⟩,⟨(R Z2671 u36 36),(R Z6367 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3501,Z7110,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7333,(R u65 Z128 65)⟩,⟨Z985,(R (R Z5051 u76 76) u112 112),Z985,Z985⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5972 u68 68),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z2987 u26 26),(R Z6614 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z365,Z4186,(R (R Z7627 u110 110) u116 116),Z365⟩,⟨Z1235,(R (R Z5229 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u44 Z2243 44),Z6095,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3175,(R Z6767 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z576,(R Z4745 u76 76),(R Z7840 u116 116),Z576⟩,⟨Z1465,Z5496,Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z6957 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z758,(R Z4916 u76 76),Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5731,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6411,Z2753,Z2753⟩,⟨Z3553,Z7135,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3813,(R Z7490 u88 88),(R u1 Z211 1)⟩,⟨(R Z1046 u22 22),Z5101,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2130,(R Z6006 u68 68),Z2130,Z2130⟩,⟨(R Z3016 u90 90),(R Z6664 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z421 1),Z4327,Z7666,(R u1 Z421 1)⟩,⟨Z1350,Z5261,Z1350,Z1350⟩,⟨Z2318,Z6123,Z2318,Z2318⟩,⟨Z3212,(R Z6816 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z656 79),Z4782,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R (R Z5520 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6252,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R Z7006 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1798 100),Z5752,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2811 63),Z6460,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3615,(R Z7177 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R (R Z7235 u82 82) u116 116),(R u65 Z24 65)⟩,⟨Z949,(R Z4989 u76 76),Z949,Z949⟩,⟨Z1923,(R Z5853 u112 112),Z1923,Z1923⟩,⟨(R Z2884 u40 40),(R Z6556 u110 110),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z275,Z3881,(R (R Z7527 u88 88) u110 110),Z275⟩,⟨Z1130,Z5165,Z1130,Z1130⟩,⟨(R u44 Z2151 44),(R Z6036 u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3082,(R Z6715 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R Z482 u26 26),(R Z4454 u112 112),(R Z7731 u116 116),(R Z482 u26 26)⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨(R u38 Z2362 38),Z6163,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3250 127),(R (R Z6880 u68 68) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,Z4852,Z708,Z708⟩,⟨(R Z1549 u90 90),(R (R (R Z5568 u26 26) u90 90) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2608 49),Z6328,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3463,(R Z7084 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R (R Z7288 u82 82) u110 110),(R u1 Z44 1)⟩,⟨Z972,(R (R Z5038 u76 76) u112 112),Z972,Z972⟩,⟨(R Z2002 u40 40),(R Z5943 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2947 113),(R Z6587 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4054 u76 76),(R (R Z7562 u88 88) u110 110),(R u79 Z331 79)⟩,⟨Z1181,Z5210,Z1181,Z1181⟩,⟨Z2189,Z6071,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6747 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4682,(R Z7792 u110 110),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5457,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),(R Z6194 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R Z6915 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4899 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1645,(R (R Z5584 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u49 Z2706 49),(R Z6378 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7116,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R Z7374 u116 116),Z146⟩,⟨Z989,(R Z5055 u76 76),Z989,Z989⟩,⟨Z2105,(R Z5978 u68 68),Z2105,Z2105⟩,⟨(R Z2991 u26 26),(R Z6619 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z377 u40 40),Z4202,(R Z7640 u116 116),(R Z377 u40 40)⟩,⟨(R Z1259 u26 26),(R (R Z5233 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2249 44),Z6100,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3194,(R (R Z6793 u68 68) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z583 44),(R Z4750 u76 76),(R Z7852 u116 116),(R u44 Z583 44)⟩,⟨Z1478,(R Z5503 u112 112),Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R (R Z6223 u82 82) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z6974,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),(R Z4922 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1752 100),Z5736,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u38 Z2767 38),Z6418,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3560,(R Z7149 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3830,(R Z7499 u88 88),(R u65 Z226 65)⟩,⟨(R u86 Z1053 86),(R (R Z5108 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2135,(R (R Z6015 u68 68) u110 110),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R (R Z6689 u110 110) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4374 u26 26) u90 90),Z7687,(R u65 Z434 65)⟩,⟨Z1357,Z5266,Z1357,Z1357⟩,⟨Z2341,Z6132,Z2341,Z2341⟩,⟨Z3221,(R (R Z6826 u68 68) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z660 79),Z4806,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5529 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2546 49),Z6272,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R Z7024 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4962 u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z6482 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,(R (R Z7198 u82 82) u110 110),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R (R Z7207 u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1874 38),(R Z5833 u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2847 127),(R Z6518 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R (R Z7508 u88 88) u110 110),(R u65 Z238 65)⟩,⟨(R u86 Z1110 86),(R (R Z5113 u26 26) u90 90),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 Z2140 44),(R Z6022 u68 68),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3049 127),(R Z6699 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4406 u26 26) u90 90) u112 112),Z7696,(R u65 Z447 65)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨Z2347,Z6140,Z2347,Z2347⟩,⟨(R Z3228 u110 110),(R (R Z6836 u68 68) u116 116),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z688,Z4812,Z688,Z688⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5536 u26 26) u90 90),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),(R Z6295 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3413,(R Z7035 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R (R Z7245 u82 82) u116 116),(R u65 Z31 65)⟩,⟨Z960,(R Z5005 u76 76),Z960,Z960⟩,⟨(R u38 Z1933 38),(R Z5859 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2912,Z6563,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z287 86),Z3978,(R Z7533 u88 88),(R u86 Z287 86)⟩,⟨Z1142,Z5177,Z1142,Z1142⟩,⟨Z2156,Z6050,Z2156,Z2156⟩,⟨(R u44 Z3091 44),(R Z6723 u68 68),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z503,Z4522,Z7747,Z503⟩,⟨Z1403,Z5311,Z1403,Z1403⟩,⟨(R u38 Z2368 38),(R Z6172 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3255 127),(R Z6887 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4858,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6350 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,(R Z7093 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3738,(R Z7293 u88 88),(R (R Z87 u68 68) u82 82)⟩,⟨Z978,(R (R Z5043 u76 76) u112 112),Z978,Z978⟩,⟨(R u104 Z2010 104),(R Z5959 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2958 113),Z6595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4138,Z7578,(R u79 Z343 79)⟩,⟨Z1191,Z5220,Z1191,Z1191⟩,⟨Z2229,(R Z6086 u110 110),Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4722,(R Z7813 u110 110),(R u79 Z555 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5463,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6200 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R Z6948 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4906 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1657 u88 88),(R Z5634 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2732 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3525,(R Z7125 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3773,(R Z7402 u88 88),(R Z164 u36 36)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5067,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2112,(R Z5991 u68 68),Z2112,Z2112⟩,⟨Z3003,Z6627,Z3003,Z3003⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4242,(R Z7649 u116 116),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1283 u90 90),Z5245,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2261 44),Z6108,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3199,(R (R Z6798 u68 68) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4770 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,(R (R Z5509 u26 26) u90 90),Z1483,Z1483⟩,⟨(R u113 Z2534 113),(R Z6232 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z6989 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),(R Z4930 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1786 u36 36),Z5742,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2790,Z6442,Z2790,Z2790⟩,⟨Z3581,(R Z7168 u110 110),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R (R Z7213 u82 82) u88 88),(R u1 Z12 1)⟩,⟨Z934,(R (R (R Z4973 u26 26) u76 76) u90 90),Z934,Z934⟩,⟨Z1897,Z5841,Z1897,Z1897⟩,⟨Z2855,Z6539,Z2855,Z2855⟩⟩,⟨⟨Z249,Z3866,(R Z7512 u88 88),Z249⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5126,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2144,(R Z6027 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z6706 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,(R (R Z4414 u26 26) u90 90),(R Z7709 u116 116),Z455⟩,⟨Z1381,Z5297,Z1381,Z1381⟩,⟨(R u38 Z2353 38),(R Z6154 u110 110),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3237 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R (R Z4819 u26 26) u90 90),Z692,Z692⟩,⟨(R u86 Z1534 86),(R (R Z5540 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6311,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3434,(R (R Z7049 u82 82) u110 110),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R Z7255 u82 82),(R u1 Z37 1)⟩,⟨Z964,(R Z5010 u76 76),Z964,Z964⟩,⟨(R u38 Z1943 38),(R Z5864 u112 112),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2921 49),Z6568,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4006,(R Z7538 u88 88),(R u15 Z302 15)⟩,⟨Z1155,(R Z5183 u112 112),Z1155,Z1155⟩,⟨Z2182,Z6062,Z2182,Z2182⟩,⟨(R Z3119 u116 116),(R (R Z6731 u68 68) u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4542,(R Z7764 u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨Z1413,(R (R Z5420 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6179 u82 82) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6901 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4887,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R Z6363 u88 88),Z2665,Z2665⟩,⟨Z3496,Z7107,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3749,(R (R Z7316 u88 88) u110 110),(R u1 Z104 1)⟩,⟨Z982,(R (R Z5047 u76 76) u112 112),Z982,Z982⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5964 u68 68) u82 82),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2976,Z6600,Z2976,Z2976⟩⟩,⟨⟨Z353,Z4170,Z7606,Z353⟩,⟨Z1201,(R (R Z5224 u26 26) u90 90),Z1201,Z1201⟩,⟨(R Z2238 u108 108),(R Z6090 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4737 u26 26) u76 76) u90 90),(R (R Z7837 u110 110) u116 116),(R u44 Z569 44)⟩,⟨Z1455,Z5492,Z1455,Z1455⟩,⟨(R u49 Z2518 49),(R Z6210 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R Z6953 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4913 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5692,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6398 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,Z7131,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z194,Z3797,(R Z7440 u110 110),Z194⟩,⟨Z1037,Z5072,Z1037,Z1037⟩,⟨Z2119,(R Z5996 u68 68),Z2119,Z2119⟩,⟨(R Z3013 u90 90),(R Z6660 u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4314 u26 26) u90 90),(R Z7663 u110 110),(R u1 Z414 1)⟩,⟨Z1341,(R Z5254 u112 112),Z1341,Z1341⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6119,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3203,(R (R Z6804 u68 68) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z646 79),Z4778,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3351,Z6999,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z792 79),(R Z4934 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1791,(R Z5749 u112 112),Z1791,Z1791⟩,⟨(R Z2800 u102 102),Z6454,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3602,Z7172,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R Z7227 u82 82),(R u65 Z20 65)⟩,⟨Z940,(R (R (R Z4977 u26 26) u76 76) u90 90),Z940,Z940⟩,⟨(R Z1919 u102 102),(R Z5848 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2880 u40 40),Z6548,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u38 Z260 38),Z3878,(R Z7521 u88 88),(R u38 Z260 38)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5144 u112 112),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u44 Z2148 44),Z6032,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3068,Z6712,Z3068,Z3068⟩⟩,⟨⟨Z472,(R (R Z4418 u26 26) u90 90),(R Z7728 u110 110),Z472⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨(R u38 Z2359 38),(R Z6159 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3247 63),(R Z6861 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,(R (R Z4824 u26 26) u90 90),Z702,Z702⟩,⟨(R u86 Z1541 86),(R (R Z5564 u26 26) u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2597 49),Z6318,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7068 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R Z7270 u82 82),(R u1 Z41 1)⟩,⟨Z969,(R Z5034 u76 76),Z969,Z969⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5871 u112 112),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2940 113),Z6579,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4030,(R (R Z7554 u88 88) u116 116),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),Z5191,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2186 u108 108),Z6067,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6738 u68 68),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z513 15),Z4646,(R Z7772 u110 110),(R u15 Z513 15)⟩,⟨Z1427,(R (R Z5428 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6909 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4894 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1630,(R (R (R Z5581 u26 26) u90 90) u112 112),Z1630,Z1630⟩,⟨(R Z2672 u36 36),(R Z6368 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3505,Z7112,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R Z7340 u116 116),(R u65 Z129 65)⟩,⟨Z986,(R (R Z5052 u76 76) u112 112),Z986,Z986⟩,⟨Z2083,(R (R Z5974 u68 68) u88 88),Z2083,Z2083⟩,⟨(R Z2988 u26 26),(R Z6615 u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z370,Z4194,(R Z7628 u110 110),Z370⟩,⟨Z1247,(R (R Z5230 u26 26) u90 90),Z1247,Z1247⟩,⟨(R u44 Z2245 44),Z6096,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3177,(R (R Z6775 u68 68) u110 110),Z3177,Z3177⟩⟩,⟨⟨Z579,(R (R Z4747 u76 76) u112 112),(R (R Z7849 u110 110) u116 116),Z579⟩,⟨Z1470,Z5497,Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z6958 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4917 u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5732,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z6412,Z2755,Z2755⟩,⟨Z3555,Z7136,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3823,(R Z7491 u88 88),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R (R Z5102 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2131,(R Z6007 u68 68),Z2131,Z2131⟩,⟨(R Z3017 u90 90),Z6668,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4362,(R (R Z7682 u110 110) u116 116),(R u1 Z423 1)⟩,⟨Z1351,Z5262,Z1351,Z1351⟩,⟨Z2319,Z6126,Z2319,Z2319⟩,⟨Z3214,(R Z6818 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z657 79),Z4783,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,(R (R Z5521 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6256,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R Z7012 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4955 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1799 100),(R Z5819 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),Z6462,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,(R (R Z7184 u82 82) u110 110),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R Z7237 u82 82),(R u65 Z25 65)⟩,⟨Z950,(R Z4990 u76 76),Z950,Z950⟩,⟨(R u38 Z1929 38),Z5855,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2885 u40 40),(R Z6558 u116 116),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u86 Z276 86),Z3882,(R (R Z7528 u88 88) u116 116),(R u86 Z276 86)⟩,⟨Z1132,(R Z5168 u112 112),Z1132,Z1132⟩,⟨(R u44 Z2152 44),Z6040,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3083 44),(R (R Z6717 u68 68) u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R Z483 u26 26),Z4458,(R Z7737 u110 110),(R Z483 u26 26)⟩,⟨Z1399,(R Z5307 u112 112),Z1399,Z1399⟩,⟨(R u38 Z2363 38),Z6164,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3251 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z709,Z4853,Z709,Z709⟩,⟨Z1553,(R (R Z5569 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u49 Z2610 49),(R Z6340 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7085 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3730,(R (R Z7289 u82 82) u110 110),(R u1 Z45 1)⟩,⟨Z973,(R Z5039 u76 76),Z973,Z973⟩,⟨(R u104 Z2004 104),(R Z5954 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),(R Z6588 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4067 u26 26) u76 76) u90 90),(R (R Z7563 u88 88) u110 110),(R u79 Z334 79)⟩,⟨Z1187,Z5211,Z1187,Z1187⟩,⟨(R u44 Z2191 44),Z6072,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4694 u112 112),(R Z7793 u110 110),(R u15 Z524 15)⟩,⟨(R Z1442 u90 90),Z5458,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2509 49),(R Z6195 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z6916 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4900 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1653 u88 88),(R (R Z5585 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2707 49),(R Z6380 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,Z7118,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z152,Z3764,(R (R Z7392 u110 110) u116 116),Z152⟩,⟨Z990,(R Z5056 u76 76),Z990,Z990⟩,⟨Z2107,(R Z5979 u68 68),Z2107,Z2107⟩,⟨Z2992,(R Z6620 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R Z378 u40 40),Z4210,Z7641,(R Z378 u40 40)⟩,⟨(R Z1260 u26 26),(R (R Z5234 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2252 44),(R Z6102 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3195,(R (R Z6794 u68 68) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4754 u26 26) u90 90),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1479,(R Z5504 u112 112),Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R Z6226 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z6978 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1753 100),Z5737,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2775 u22 22),Z6426,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,Z7150,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3831,(R Z7500 u88 88),(R u65 Z227 65)⟩,⟨(R u86 Z1057 86),(R (R Z5109 u26 26) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2136,(R (R Z6016 u68 68) u110 110),Z2136,Z2136⟩,⟨(R u63 Z3031 63),(R (R Z6690 u110 110) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4378 u26 26) u90 90),Z7689,(R u65 Z437 65)⟩,⟨Z1362,Z5267,Z1362,Z1362⟩,⟨(R Z2342 u110 110),Z6134,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3224 u110 110),(R Z6829 u68 68),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z669,Z4807,Z669,Z669⟩,⟨Z1504,(R (R Z5530 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R Z6280 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R (R Z7031 u110 110) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4963 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5827,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2837 127),(R Z6483 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,(R (R Z7203 u82 82) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R (R Z7209 u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4968 u26 26) u76 76) u90 90),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1875 38),(R Z5834 u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u127 Z2849 127),Z6535,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R (R Z7509 u88 88) u116 116),(R u65 Z239 65)⟩,⟨(R u86 Z1111 86),(R (R Z5114 u26 26) u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2141,(R Z6023 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R Z6700 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4407 u26 26) u90 90) u112 112),(R Z7701 u110 110),(R u65 Z449 65)⟩,⟨Z1371,(R Z5294 u112 112),Z1371,Z1371⟩,⟨(R u38 Z2350 38),Z6146,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3229 u110 110),(R Z6837 u68 68),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z689,(R (R Z4813 u26 26) u90 90),Z689,Z689⟩,⟨(R u86 Z1528 86),(R (R Z5537 u26 26) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2572 113),Z6298,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R (R Z7039 u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R Z7249 u82 82),(R u65 Z34 65)⟩,⟨Z961,(R Z5006 u76 76),Z961,Z961⟩,⟨(R u38 Z1934 38),Z5860,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2914 49),Z6564,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3982,(R (R Z7535 u88 88) u110 110),(R u86 Z290 86)⟩,⟨Z1151,Z5178,Z1151,Z1151⟩,⟨Z2170,Z6051,Z2170,Z2170⟩,⟨Z3101,(R (R Z6727 u68 68) u110 110),Z3101,Z3101⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4530,(R Z7755 u110 110),(R (R Z506 u76 76) u90 90)⟩,⟨Z1404,Z5312,Z1404,Z1404⟩,⟨Z2371,(R Z6174 u82 82),Z2371,Z2371⟩,⟨(R u127 Z3256 127),Z6889,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4883,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5574 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6354 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z7094 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7307 u88 88),Z88⟩,⟨Z979,(R Z5044 u76 76),Z979,Z979⟩,⟨Z2015,(R Z5960 u68 68),Z2015,Z2015⟩,⟨Z2961,Z6596,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R Z7593 u110 110),(R u79 Z344 79)⟩,⟨Z1192,Z5221,Z1192,Z1192⟩,⟨Z2230,(R Z6087 u110 110),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4733 u76 76),(R Z7814 u110 110),(R u79 Z556 79)⟩,⟨Z1447,(R Z5484 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6202 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z6949 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4907 u26 26) u76 76) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z6392 u88 88) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,Z7126,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3774,(R (R Z7408 u88 88) u116 116),(R Z165 u36 36)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5068,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2113,(R Z5992 u68 68),Z2113,Z2113⟩,⟨Z3005,Z6628,Z3005,Z3005⟩⟩,⟨⟨Z406,Z4246,Z7650,Z406⟩,⟨(R Z1285 u90 90),Z5246,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6110,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3200,(R (R Z6800 u68 68) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z630 15),Z4772,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,(R (R Z5510 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6236,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z6993,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),(R Z4931 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1787 u36 36),Z5746,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2792 86),Z6446,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3589,(R Z7169 u110 110),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R (R Z7214 u82 82) u88 88),(R u1 Z15 1)⟩,⟨Z935,(R (R (R Z4974 u26 26) u76 76) u90 90),Z935,Z935⟩,⟨Z1911,Z5842,Z1911,Z1911⟩,⟨Z2859,Z6540,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z251 38),Z3868,(R (R Z7518 u88 88) u110 110),(R u38 Z251 38)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5131,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2145,(R Z6028 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z6707 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R (R Z4415 u26 26) u90 90),Z7710,Z459⟩,⟨Z1382,Z5298,Z1382,Z1382⟩,⟨(R u38 Z2356 38),(R Z6155 u110 110),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3238 63),(R Z6846 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R (R Z4820 u26 26) u90 90),Z693,Z693⟩,⟨(R u86 Z1535 86),(R (R Z5541 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2594,Z6312,Z2594,Z2594⟩,⟨Z3451,(R (R Z7050 u82 82) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R (R Z7261 u82 82) u110 110),(R u1 Z38 1)⟩,⟨Z965,(R Z5011 u76 76),Z965,Z965⟩,⟨(R u38 Z1944 38),(R Z5865 u112 112),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2927 49),Z6570,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R (R Z7542 u88 88) u110 110),(R u15 Z305 15)⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨(R (R Z2183 u108 108) u110 110),Z6063,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3120 u108 108),(R (R Z6734 u68 68) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z510 u90 90),Z4546,(R Z7765 u110 110),(R Z510 u90 90)⟩,⟨Z1414,(R (R Z5424 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6180 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4890 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R (R Z5578 u26 26) u90 90),Z1606,Z1606⟩,⟨(R Z2668 u36 36),(R Z6364 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,Z7108,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R (R Z7317 u88 88) u116 116),(R u65 Z126 65)⟩,⟨Z983,(R Z5049 u76 76),Z983,Z983⟩,⟨(R u104 Z2066 104),(R Z5968 u68 68),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2977,Z6606,Z2977,Z2977⟩⟩,⟨⟨Z356,(R Z4174 u112 112),Z7611,Z356⟩,⟨Z1202,(R (R Z5227 u26 26) u90 90),Z1202,Z1202⟩,⟨(R Z2240 u108 108),(R Z6091 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z573,(R Z4740 u76 76),(R Z7838 u110 110),Z573⟩,⟨Z1456,Z5494,Z1456,Z1456⟩,⟨(R u49 Z2521 49),(R Z6211 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3292 127),(R (R Z6955 u88 88) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4914 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5707,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z6402,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,(R Z7133 u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3799,(R (R Z7483 u110 110) u116 116),(R u1 Z200 1)⟩,⟨Z1038,(R (R Z5088 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2121,(R Z5998 u68 68),Z2121,Z2121⟩,⟨(R Z3014 u90 90),(R Z6662 u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4315 u26 26) u90 90),(R Z7664 u116 116),(R u1 Z415 1)⟩,⟨Z1343,Z5255,Z1343,Z1343⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨Z3208,(R (R Z6805 u68 68) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z647 79),(R Z4780 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R (R Z5518 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6246,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,Z7000,Z3352,Z3352⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4935 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u100 Z1796 100),Z5750,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2806,Z6455,Z2806,Z2806⟩,⟨Z3613,(R (R Z7174 u82 82) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R Z7228 u82 82),(R u65 Z21 65)⟩,⟨Z941,(R (R (R Z4978 u26 26) u76 76) u90 90),Z941,Z941⟩,⟨(R Z1920 u102 102),(R Z5849 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2882 u40 40),(R Z6554 u110 110),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z3879,(R Z7522 u88 88),(R u38 Z262 38)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5146,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u44 Z2149 44),(R Z6034 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3071,(R Z6713 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4419 u26 26) u90 90),(R Z7729 u110 110),(R Z480 u26 26)⟩,⟨Z1392,Z5302,Z1392,Z1392⟩,⟨Z2360,(R Z6160 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,(R (R Z4825 u26 26) u90 90),Z703,Z703⟩,⟨Z1542,(R (R Z5566 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u49 Z2598 49),Z6320,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z7070,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R Z7271 u82 82),(R u1 Z42 1)⟩,⟨Z970,(R Z5035 u76 76),Z970,Z970⟩,⟨Z1977,Z5890,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6580,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4034 u112 112),(R Z7556 u88 88),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z5192,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2187 u110 110),Z6068,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3124,(R (R Z6744 u68 68) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),(R Z4658 u112 112),(R Z7773 u116 116),(R u15 Z517 15)⟩,⟨Z1429,(R (R Z5429 u26 26) u90 90),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6187 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R (R Z6913 u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),Z4897,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1631,(R (R (R Z5582 u26 26) u90 90) u112 112),Z1631,Z1631⟩,⟨(R Z2673 u36 36),(R Z6371 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3506,(R Z7114 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7343,(R u65 Z130 65)⟩,⟨Z987,(R (R Z5053 u76 76) u112 112),Z987,Z987⟩,⟨Z2096,(R (R Z5975 u68 68) u88 88),Z2096,Z2096⟩,⟨(R Z2989 u26 26),(R Z6616 u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4197 u26 26) u90 90),(R Z7629 u110 110),(R Z375 u40 40)⟩,⟨Z1248,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1248,Z1248⟩,⟨(R u44 Z2246 44),Z6098,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3182,(R (R Z6776 u68 68) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u44 Z580 44),(R Z4748 u76 76),(R (R Z7850 u110 110) u116 116),(R u44 Z580 44)⟩,⟨Z1471,Z5498,Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z6968 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4919 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,(R Z5734 u112 112),Z1712,Z1712⟩,⟨Z2764,Z6414,Z2764,Z2764⟩,⟨Z3557,Z7144,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,(R Z7492 u88 88),(R u65 Z221 65)⟩,⟨(R u86 Z1051 86),(R (R Z5103 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2133,(R Z6008 u68 68),Z2133,Z2133⟩,⟨Z3018,Z6670,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4369 u26 26) u90 90),(R Z7683 u110 110),(R u1 Z424 1)⟩,⟨Z1355,(R Z5264 u112 112),Z1355,Z1355⟩,⟨Z2338,Z6130,Z2338,Z2338⟩,⟨Z3216,(R Z6819 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4799 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R (R Z5525 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6260,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z7013 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4959 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),Z5823,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2815 63),Z6470,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,(R (R Z7185 u82 82) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R Z7238 u82 82),(R u65 Z26 65)⟩,⟨Z951,(R Z4991 u76 76),Z951,Z951⟩,⟨(R u38 Z1930 38),Z5856,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u104 Z2888 104),(R Z6559 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u86 Z281 86),Z3884,(R Z7529 u88 88),(R u86 Z281 86)⟩,⟨Z1135,Z5173,Z1135,Z1135⟩,⟨Z2153,Z6042,Z2153,Z2153⟩,⟨(R u44 Z3085 44),(R Z6718 u68 68),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4470,(R Z7744 u110 110),(R Z484 u26 26)⟩,⟨Z1400,(R Z5308 u112 112),Z1400,Z1400⟩,⟨Z2364,Z6166,Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z711,(R Z4855 u112 112),Z711,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5570 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6346,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z7086 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R (R Z7290 u82 82) u116 116),(R u65 Z66 65)⟩,⟨Z974,(R Z5040 u76 76),Z974,Z974⟩,⟨(R u104 Z2006 104),(R Z5955 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2953 113),(R Z6590 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4078 u76 76),(R (R Z7564 u88 88) u116 116),(R u79 Z335 79)⟩,⟨Z1188,Z5215,Z1188,Z1188⟩,⟨(R u44 Z2197 44),Z6078,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3140 63),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4710 u112 112),(R Z7794 u116 116),(R u15 Z531 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5460 u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),(R Z6196 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),(R Z6929 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4901,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1654 u88 88),(R (R Z5586 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2719 49),(R (R Z6386 u88 88) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,Z7119,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3765,(R Z7393 u110 110),Z158⟩,⟨Z991,(R (R Z5059 u26 26) u90 90),Z991,Z991⟩,⟨Z2108,(R Z5980 u68 68),Z2108,Z2108⟩,⟨Z2994,Z6622,Z2994,Z2994⟩⟩,⟨⟨(R Z379 u40 40),Z4226,Z7642,(R Z379 u40 40)⟩,⟨Z1273,Z5236,Z1273,Z1273⟩,⟨(R u44 Z2254 44),(R Z6103 u82 82),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3196,(R (R Z6795 u68 68) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z586,(R Z4764 u112 112),Z586,Z586⟩,⟨Z1480,(R Z5505 u112 112),Z1480,Z1480⟩,⟨(R u113 Z2531 113),(R Z6227 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z6979 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z764 15),(R Z4924 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1763 u102 102),(R Z5739 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2781,(R Z6434 u110 110),Z2781,Z2781⟩,⟨Z3575,(R Z7159 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3832,(R Z7501 u88 88),(R u65 Z232 65)⟩,⟨(R u86 Z1058 86),(R (R Z5110 u26 26) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 Z2137 44),(R (R Z6018 u68 68) u116 116),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3036 63),(R (R Z6691 u110 110) u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4395 u26 26) u90 90),(R Z7693 u110 110),(R u65 Z440 65)⟩,⟨Z1364,Z5285,Z1364,Z1364⟩,⟨(R Z2343 u110 110),Z6135,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3225,(R Z6830 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z671,(R Z4809 u112 112),Z671,Z671⟩,⟨Z1510,(R (R Z5531 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R Z6284 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,(R Z7032 u110 110),Z3397,Z3397⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4964 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R Z5828 u112 112),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u68 68) 100) u108 108) u116 116)⟩,⟨(R u127 Z2840 127),Z6490,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R (R Z7204 u82 82) u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R (R (R Z7211 u82 82) u88 88) u110 110),(R u1 Z8 1)⟩,⟨Z917,(R (R (R Z4971 u26 26) u76 76) u90 90),Z917,Z917⟩,⟨(R u38 Z1879 38),(R Z5839 u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2850 127),Z6536,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3854,(R Z7510 u88 88),Z244⟩,⟨(R u86 Z1112 86),Z5116,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2142,(R Z6024 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z6703 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4410 u26 26) u90 90),(R Z7702 u116 116),(R u65 Z450 65)⟩,⟨Z1375,Z5295,Z1375,Z1375⟩,⟨Z2351,Z6147,Z2351,Z2351⟩,⟨(R u63 Z3232 63),(R Z6840 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,(R (R Z4814 u26 26) u90 90),Z690,Z690⟩,⟨Z1529,(R (R (R Z5538 u26 26) u90 90) u112 112),Z1529,Z1529⟩,⟨(R u113 Z2573 113),Z6302,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3418,(R Z7041 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R (R Z7253 u82 82) u110 110),Z35⟩,⟨Z962,(R (R Z5008 u76 76) u112 112),Z962,Z962⟩,⟨(R u38 Z1941 38),Z5862,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2917 49),Z6566,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z3994 u26 26) u90 90),(R (R Z7536 u88 88) u116 116),(R Z295 u102 102)⟩,⟨Z1153,(R Z5179 u112 112),Z1153,Z1153⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨Z3110,(R (R Z6728 u68 68) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z507 u76 76),Z4534,Z7758,(R Z507 u76 76)⟩,⟨Z1411,(R (R Z5418 u26 26) u90 90),Z1411,Z1411⟩,⟨Z2401,(R Z6176 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z6897 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4885 u112 112),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5575 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2645 u116 116),(R Z6358 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3493,Z7095,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R Z7308 u88 88),(R u1 Z91 1)⟩,⟨Z980,(R Z5045 u76 76),Z980,Z980⟩,⟨Z2029,(R (R Z5962 u68 68) u82 82),Z2029,Z2029⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4146,Z7599,(R u79 Z346 79)⟩,⟨Z1199,(R (R Z5222 u26 26) u90 90),Z1199,Z1199⟩,⟨(R Z2236 u108 108),(R Z6088 u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4734 u76 76),(R Z7815 u116 116),(R u79 Z557 79)⟩,⟨Z1452,(R Z5490 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2516 49),(R Z6203 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3273 63),(R Z6950 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4909 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5661,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6394 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3539,Z7127,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3793,(R Z7409 u88 88),(R Z166 u36 36)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5069 u112 112),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2115,(R Z5994 u68 68),Z2115,Z2115⟩,⟨Z3008,(R Z6658 u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z408 1),Z4250,Z7651,(R u1 Z408 1)⟩,⟨(R Z1286 u90 90),Z5247,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6114 u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3201,(R (R (R Z6802 u68 68) u88 88) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),Z4773,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R (R Z5513 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R Z6238 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R Z6997 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z786 79),(R Z4932 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u36 36),(R Z5747 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2794 86),Z6448,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3595,(R Z7170 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7221 u82 82),(R u1 Z18 1)⟩,⟨Z938,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),Z938,Z938⟩,⟨Z1917,(R Z5843 u112 112),Z1917,Z1917⟩,⟨Z2863,Z6546,Z2863,Z2863⟩⟩,⟨⟨(R u38 Z256 38),Z3874,(R (R Z7519 u88 88) u116 116),(R u38 Z256 38)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5136,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2146,Z6030,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z6710,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z460,(R (R Z4416 u26 26) u90 90),(R Z7720 u116 116),Z460⟩,⟨Z1388,(R Z5299 u112 112),Z1388,Z1388⟩,⟨(R u38 Z2357 38),(R Z6156 u110 110),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3241 63),(R (R Z6852 u68 68) u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R (R (R Z4822 u26 26) u90 90) u112 112),Z694,Z694⟩,⟨Z1536,(R (R Z5561 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2595 49),Z6314,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3452,(R Z7052 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,(R (R Z7268 u82 82) u110 110),(R u1 Z39 1)⟩,⟨Z966,(R Z5030 u76 76),Z966,Z966⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5869 u112 112),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u49 Z2930 49),Z6572,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4022,(R (R Z7543 u88 88) u116 116),(R u15 Z308 15)⟩,⟨Z1168,(R Z5187 u112 112),Z1168,Z1168⟩,⟨(R (R Z2184 u108 108) u110 110),Z6064,(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6736 u68 68),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4550,(R Z7766 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1418 u26 26),(R (R Z5425 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6906 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4891,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1617,(R (R Z5579 u26 26) u90 90),Z1617,Z1617⟩,⟨(R Z2670 u36 36),(R Z6366 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3500,Z7109,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7321,(R u65 Z127 65)⟩,⟨Z984,(R Z5050 u76 76),Z984,Z984⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5970 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2986,Z6608,Z2986,Z2986⟩⟩,⟨⟨Z359,Z4178,(R Z7619 u110 110),Z359⟩,⟨(R Z1204 u22 22),(R (R Z5228 u26 26) u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2241,(R Z6092 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4744 u76 76),(R Z7839 u110 110),(R u44 Z574 44)⟩,⟨Z1464,(R Z5495 u112 112),Z1464,Z1464⟩,⟨(R u49 Z2522 49),(R Z6212 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3294 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4915 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5728 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3547,(R Z7134 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3800,(R Z7484 u110 110),(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),(R Z5098 u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2125,(R Z6000 u68 68),Z2125,Z2125⟩,⟨(R Z3015 u90 90),(R Z6663 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z420 1),Z4326,Z7665,(R u1 Z420 1)⟩,⟨Z1349,Z5260,Z1349,Z1349⟩,⟨Z2300,Z6122,Z2300,Z2300⟩,⟨Z3210,(R (R Z6814 u68 68) u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z648 79),Z4781,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R (R Z5519 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2541,Z6248,Z2541,Z2541⟩,⟨Z3355,(R Z7005 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1797 100),Z5751,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2808 63),Z6458,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3614,(R Z7176 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R (R Z7234 u82 82) u110 110),(R u65 Z22 65)⟩,⟨Z948,(R Z4980 u76 76),Z948,Z948⟩,⟨(R Z1922 u102 102),Z5850,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2883 u40 40),(R Z6555 u110 110),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3880,(R Z7523 u88 88),(R Z268 u22 22)⟩,⟨Z1129,Z5147,Z1129,Z1129⟩,⟨(R u44 Z2150 44),(R Z6035 u82 82),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3080,(R (R Z6714 u68 68) u82 82),Z3080,Z3080⟩⟩,⟨⟨Z481,Z4426,(R Z7730 u116 116),Z481⟩,⟨Z1393,(R Z5303 u112 112),Z1393,Z1393⟩,⟨Z2361,Z6162,Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R (R Z6879 u68 68) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z705,Z4836,Z705,Z705⟩,⟨(R u86 Z1546 86),(R (R Z5567 u26 26) u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2606 49),Z6326,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3460,(R Z7083 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R (R (R Z7287 u82 82) u110 110) u116 116),(R u1 Z43 1)⟩,⟨Z971,(R Z5036 u76 76),Z971,Z971⟩,⟨(R Z2001 u40 40),Z5915,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2946 113),(R Z6586 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4046,(R (R (R Z7561 u88 88) u110 110) u116 116),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R (R Z5208 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6070,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u63 Z3125 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4678 u112 112),(R (R Z7791 u110 110) u116 116),(R u15 Z518 15)⟩,⟨Z1438,(R (R Z5430 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u44 Z2467 44),(R Z6190 u82 82),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3265 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4898 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1644,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1644,Z1644⟩,⟨Z2700,(R Z6372 u88 88),Z2700,Z2700⟩,⟨Z3510,(R Z7115 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3762,(R Z7366 u110 110),(R Z139 u68 68)⟩,⟨Z988,(R Z5054 u76 76),Z988,Z988⟩,⟨Z2104,(R (R Z5976 u68 68) u88 88),Z2104,Z2104⟩,⟨(R Z2990 u26 26),(R Z6618 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4199 u26 26) u90 90),(R Z7639 u110 110),(R Z376 u40 40)⟩,⟨(R Z1256 u26 26),(R (R Z5232 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2248 44),Z6099,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3188,(R (R Z6779 u68 68) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u44 Z581 44),(R Z4749 u76 76),(R Z7851 u110 110),(R u44 Z581 44)⟩,⟨Z1473,Z5502,Z1473,Z1473⟩,⟨(R u113 Z2527 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),Z6972,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4920 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1736 u36 36),Z5735,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u38 Z2765 38),Z6416,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3559,(R Z7148 u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3829,(R (R Z7497 u88 88) u110 110),(R u65 Z225 65)⟩,⟨(R u86 Z1052 86),(R (R Z5104 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2134,(R (R Z6014 u68 68) u110 110),Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z6672,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4371 u26 26) u90 90),(R Z7685 u116 116),(R u1 Z426 1)⟩,⟨Z1356,Z5265,Z1356,Z1356⟩,⟨Z2339,Z6131,Z2339,Z2339⟩,⟨Z3218,(R (R Z6825 u68 68) u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z659 79),Z4802,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2545 49),Z6264,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,Z7014,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4960 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,(R Z5824 u112 112),Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z6478 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,(R (R Z7188 u82 82) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7240 u82 82),(R u65 Z28 65)⟩,⟨Z952,(R Z4996 u76 76),Z952,Z952⟩,⟨(R u38 Z1931 38),(R Z5857 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u104 Z2899 104),(R Z6560 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z284,Z3885,(R Z7530 u88 88),Z284⟩,⟨Z1136,(R Z5174 u112 112),Z1136,Z1136⟩,⟨Z2154,(R Z6046 u88 88),Z2154,Z2154⟩,⟨Z3086,(R Z6720 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R Z485 u26 26),(R Z4498 u112 112),(R Z7745 u116 116),(R Z485 u26 26)⟩,⟨Z1401,(R Z5309 u112 112),Z1401,Z1401⟩,⟨(R u38 Z2365 38),Z6168,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3253 127),(R Z6883 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,Z4856,Z714,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5571 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6347,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R (R Z7091 u88 88) u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R (R Z7291 u82 82) u116 116),(R u65 Z68 65)⟩,⟨Z976,(R Z5041 u76 76),Z976,Z976⟩,⟨(R u104 Z2007 104),(R Z5956 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2955 113),(R Z6591 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4122,(R (R Z7565 u88 88) u116 116),(R u79 Z340 79)⟩,⟨Z1189,(R Z5218 u112 112),Z1189,Z1189⟩,⟨(R u44 Z2198 44),Z6079,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3151 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4714 u112 112),(R Z7805 u116 116),(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5461,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),(R Z6198 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z6943 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4902,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1655,Z5606,Z1655,Z1655⟩,⟨(R u113 Z2727 113),(R (R Z6388 u88 88) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3522,Z7122,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z162,Z3767,(R Z7394 u110 110),Z162⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5062,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2109,(R Z5982 u68 68),Z2109,Z2109⟩,⟨Z2997,Z6624,Z2997,Z2997⟩⟩,⟨⟨(R u104 Z383 104),Z4230,Z7644,(R u104 Z383 104)⟩,⟨Z1274,Z5241,Z1274,Z1274⟩,⟨(R u44 Z2255 44),(R Z6104 u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3197,(R (R Z6796 u68 68) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z618,Z4767,Z618,Z618⟩,⟨Z1481,Z5506,Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R Z6230 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,Z6980,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z765 15),(R Z4926 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨(R u86 Z2783 86),(R Z6438 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3578,Z7162,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3842,(R Z7502 u88 88),(R u65 Z233 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z5111 u26 26) u90 90) u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 Z2138 44),(R (R Z6019 u68 68) u116 116),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3037 63),(R (R Z6692 u110 110) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4402 u26 26) u90 90),(R Z7694 u116 116),(R u65 Z441 65)⟩,⟨Z1366,(R Z5288 u112 112),Z1366,Z1366⟩,⟨(R Z2344 u110 110),Z6136,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3226 u110 110),(R Z6831 u68 68),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z679,Z4810,Z679,Z679⟩,⟨Z1516,(R (R Z5534 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z6288,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R Z7033 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z4965 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6494,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,(R (R Z7205 u82 82) u88 88),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34706 ok34706)
