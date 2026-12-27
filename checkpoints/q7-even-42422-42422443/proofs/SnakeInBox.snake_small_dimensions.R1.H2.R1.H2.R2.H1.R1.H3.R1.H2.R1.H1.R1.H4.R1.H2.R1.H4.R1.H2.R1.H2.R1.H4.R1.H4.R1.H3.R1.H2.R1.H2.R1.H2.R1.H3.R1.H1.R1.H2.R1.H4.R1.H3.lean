import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s28280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971125435793466) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 8265069182209072152622) (lf 127005875364007) (lf 127005875364007)) (node (lf 7584096337) (lf 1062924286098538504) (lf 7584096337) (lf 7584096337)) (node (lf 14020088513050675216444) (lf 1062968266563715120) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1138699) (lf 8855220860888101011472) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 8855446067257749012544) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101272279) (lf 1044912086343876620) (lf 15101272279) (lf 15101272279)) (node (lf 3391789) (lf 1098997064119550008) (lf 3391789) (lf 3391789))) (node (node (lf 12013723795) (lf 981884780365135896) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 882796792805621798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 1062940778772693030) (lf 1990851) (lf 1990851)) (node (lf 3391835) (lf 8707854103567829532742) (lf 3391835) (lf 3391835))) (node (node (lf 85837127663781805736280084) (lf 9150449837458353291292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047012421) (lf 7453151213295266594824) (lf 7047012421) (lf 7047012421)) (node (lf 7584211023) (lf 8707836073776157229098) (lf 7584211023) (lf 7584211023)) (lf 878307490117713936))) (node (node (node (lf 873778601320824964) (lf 981902379597906006) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15637749927) (lf 8855274924974350483510) (lf 15637749927) (lf 15637749927)) (node (lf 133605361377491) (lf 765688906225369100) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072817) (lf 7969840214434912895026) (lf 2072817) (lf 2072817))) (node (node (lf 86321394720907) (lf 9150449830861283524624) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920813158002606098) (lf 9150593980134220103758) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 81367618945044) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178809) (lf 8560181066288524214332) (lf 3178809) (lf 3178809))) (node (node (lf 10537312389) (lf 1135012667535654936) (lf 10537312389) (lf 10537312389)) (node (lf 8389140541) (lf 945863680263340100) (lf 8389140541) (lf 8389140541)) (node (lf 16443547845) (lf 8707836071577133973542) (lf 16443547845) (lf 16443547845)) (node (lf 3162467) (lf 8560262143176444936274) (lf 3162467) (lf 3162467))) (node (node (lf 270351) (lf 9298275991627431346204) (lf 270351) (lf 270351)) (node (lf 7047094281) (lf 801715503818473480) (lf 7047094281) (lf 7047094281)) (node (lf 7852679251) (lf 111055640920112) (lf 7852679251) (lf 7852679251)) (lf 123158389325848))) (node (node (node (lf 13221666949) (lf 756683904919994384) (lf 13221666949) (lf 13221666949)) (node (lf 4094042155) (lf 9150593966940080570422) (lf 4094042155) (lf 4094042155)) (node (lf 16443449493) (lf 1044912086343614476) (lf 16443449493) (lf 16443449493)) (node (lf 3211529) (lf 1098981670956531768) (lf 3211529) (lf 3211529))) (node (node (lf 11745222795) (lf 8855446040869469945872) (lf 11745222795) (lf 11745222795)) (node (lf 2007219) (lf 9150666044325327929434) (lf 2007219) (lf 2007219)) (node (lf 15101304989) (lf 909808493555810324) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 8117540273311982485564) (lf 3178821) (lf 3178821))) (node (node (lf 31338296188949) (lf 1117015860944044056) (lf 31338296188949) (lf 31338296188949)) (node (lf 1581121) (lf 1098989367538212938) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 990885382684344362) (lf 66528037642281) (lf 66528037642281)) (lf 3178869)) (node (node (lf 2214830105) (lf 8855301938875533361192) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 891787497708126216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980582645) (lf 1062952873400696880) (lf 16980582645) (lf 16980582645)) (lf 878297596123529256))) (node (node (node (lf 1122313) (lf 8855139796094808195088) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 9298167921729048674362) (lf 61026184060967) (lf 61026184060967)) (node (lf 118211661586583) (lf 7969840193544191967244) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490073) (lf 1098987168514752568) (lf 3490073) (lf 3490073))) (node (node (lf 82209907429036952849055752) (lf 819747494782369816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 35737953558569) (lf 846753699987947532) (lf 35737953558569) (lf 35737953558569)) (node (lf 12986944728738332016672) (lf 7748524305053594992660) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490127) (lf 972885277557784644) (lf 3490127) (lf 3490127))) (node (node (lf 10537361555) (lf 6863008536317934354460) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1099008059235991647) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7969876238833885413418) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 319523) (lf 9150666016837537234984) (lf 319523) (lf 319523)) (node (lf 129757137633420) (lf 9002857859474782650376) (lf 129757137633420) (lf 129757137633420)) (node (lf 16712114409) (lf 990902974870536240) (lf 16712114409) (lf 16712114409)) (lf 1080971124630487086)))) (node (node (node (node (lf 155659) (lf 963877535526600768) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 8855419035764380090414) (lf 1384489) (lf 1384489)) (node (lf 12396716473473078771728) (lf 8707836055084459556872) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980484317) (lf 1098999263142838320) (lf 16980484317) (lf 16980484317))) (node (node (lf 9597722763) (lf 8264961079325340647440) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 9298239982621621616704) (lf 4362477609) (lf 4362477609)) (node (lf 136354476007638) (lf 8560262104693537964044) (lf 136354476007638) (lf 136354476007638)) (node (lf 3359023) (lf 1062977062656868408) (lf 3359023) (lf 3359023))) (node (node (lf 14161436819) (lf 1135007169977434136) (lf 14161436819) (lf 14161436819)) (node (lf 103366643826858) (lf 118753631862832) (lf 103366643826858) (lf 103366643826858)) (node (lf 7852597349) (lf 990883183661088806) (lf 7852597349) (lf 7852597349)) (node (lf 3195229) (lf 990902974870585418) (lf 3195229) (lf 3195229))) (node (node (lf 103914654638221) (lf 8855364982673246896156) (lf 103914654638221) (lf 103914654638221)) (node (lf 5436399625) (lf 747672308155727880) (lf 5436399625) (lf 5436399625)) (node (lf 1974385) (lf 9003056036550084984874) (lf 1974385) (lf 1974385)) (lf 1008913528579162128))) (node (node (node (lf 4630585349) (lf 1135024766928781398) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8265006136212335362102) (lf 1400875) (lf 1400875)) (node (lf 14564352197) (lf 765688907835981836) (lf 14564352197) (lf 14564352197)) (node (lf 2040033) (lf 972875381953134642) (lf 2040033) (lf 2040033))) (node (node (lf 9731940485) (lf 8265069165716397735952) (lf 9731940485) (lf 9731940485)) (node (lf 16308953267) (lf 9298276019115222040654) (lf 16308953267) (lf 16308953267)) (node (lf 1567320846489067610) (lf 909808493555744788) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3391803) (lf 8117477222917199183932) (lf 3391803) (lf 3391803))) (node (node (lf 1677910035) (lf 1080977167783411736) (lf 1677910035) (lf 1677910035)) (node (lf 106115557187741) (lf 1044942872669577284) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449944167) (lf 846770192460939306) (lf 7449944167) (lf 7449944167)) (node (lf 3260777) (lf 8707908156658962727000) (lf 3260777) (lf 3260777))) (node (node (lf 778263) (lf 8855220874082240544808) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 891787497708060680) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 120952453529648) (lf 7718199347) (lf 7718199347)) (lf 878294296783290396))) (node (node (node (lf 4764803079) (lf 864770297587499024) (lf 4764803079) (lf 4764803079)) (node (lf 7315365931) (lf 7600923351756606799930) (lf 7315365931) (lf 7315365931)) (node (lf 1098999269854691524) (lf 882782497342423052) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3375377) (lf 972885277557686328) (lf 3375377) (lf 3375377))) (node (node (lf 13892968591) (lf 9298239956233342550032) (lf 13892968591) (lf 13892968591)) (node (lf 134153036513428) (lf 9298240000213807661152) (lf 134153036513428) (lf 134153036513428)) (node (lf 16980353181) (lf 990873288056438804) (lf 16980353181) (lf 16980353181)) (node (lf 3293509) (lf 8560280145480326545468) (lf 3293509) (lf 3293509))) (node (node (lf 48932092846089) (lf 1135043453861691416) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779502624) (lf 1044950569250971730) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 136905372803303) (lf 7231970447087142141994) (lf 136905372803303) (lf 136905372803303)) (lf 3342709)) (node (node (lf 2214797329) (lf 8855364989270316662824) (lf 2214797329) (lf 2214797329)) (node (lf 15906611403) (lf 990866690986672136) (lf 15906611403) (lf 15906611403)) (node (lf 8121147447) (lf 972885277557686320) (lf 8121147447) (lf 8121147447)) (lf 927848736896958504))) (node (node (node (lf 1677860873) (lf 7084306408210998558736) (lf 1677860873) (lf 1677860873)) (node (lf 91277957943850287122137102) (lf 7896134310629814681664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211594469526) (lf 9002857861673805905932) (lf 118211594469526) (lf 118211594469526)) (node (lf 3490077) (lf 115454224498744) (lf 3490077) (lf 3490077))) (node (node (lf 720655664502898824) (lf 1080956277062172696) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136297) (lf 945832893937762316) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 1062930883168305172) (lf 942183) (lf 942183)) (node (lf 3260753) (lf 8560262135479863541828) (lf 3260753) (lf 3260753))) (node (node (lf 12550627475) (lf 9150404801462079504412) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 630578718380752904) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 891806190077001770) (lf 15906726059) (lf 15906726059)) (lf 3383707)) (node (node (lf 15302197380) (lf 8264961095818015064110) (lf 15302197380) (lf 15302197380)) (node (lf 113813078204559) (lf 8560172030501967134728) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905574121688) (lf 118753162035248) (lf 136905574121688) (lf 136905574121688)) (lf 878307492667850806)))) (node (node (node (node (lf 1204357) (lf 1116999922857476160) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 9150593962542034059310) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512451469747699730) (lf 666609713886167052) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1139544861982818492) (lf 882803388063350834) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 11476787339) (lf 7084387473004291375120) (lf 11476787339) (lf 11476787339)) (node (lf 7583834161) (lf 8855401038958056620110) (lf 7583834161) (lf 7583834161)) (node (lf 104576584825608357357961242) (lf 8707908114877520871436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227955) (lf 7748515319844572790844) (lf 3227955) (lf 3227955))) (node (node (lf 10182728842672787832836) (lf 1116994970222805016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 118753631862840) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 7969840207837843128358) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 1044953867785797712) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 8265123215508996046876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5973352517) (lf 765686706665242632) (lf 5973352517) (lf 5973352517)) (node (lf 62129454063665) (lf 972875381952888880) (lf 62129454063665) (lf 62129454063665)) (lf 107212852920344))) (node (node (node (lf 9463472261) (lf 1135026965952036954) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 8265069186607118663734) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832787605) (lf 8707628891700623392780) (lf 14832787605) (lf 14832787605)) (node (lf 1843393) (lf 891816085010481208) (lf 1843393) (lf 1843393))) (node (node (lf 1171471) (lf 8043744265628499492880) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 9298140915524447191126) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890977949) (lf 990873288056373268) (lf 123709890977949) (lf 123709890977949)) (node (lf 3350935) (lf 990895278289190972) (lf 3350935) (lf 3350935))) (node (node (lf 5838921751) (lf 1008923970718318616) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 972886377539240006) (lf 12953559197) (lf 12953559197)) (node (lf 15638257863) (lf 1062942977795948586) (lf 15638257863) (lf 15638257863)) (node (lf 3260781) (lf 9003074085033454960744) (lf 3260781) (lf 3260781))) (node (node (lf 1319067) (lf 7600878305864728363048) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 972852292208689160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727597867123) (lf 882808885621522480) (lf 68727597867123) (lf 68727597867123)) (lf 878307490923020316))) (node (node (node (lf 11208302727) (lf 1116971880478343184) (lf 11208302727) (lf 11208302727)) (node (lf 7315267597) (lf 9298023806540972556346) (lf 7315267597) (lf 7315267597)) (node (lf 1098999269451923604) (lf 990868890009927692) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3178773) (lf 1098986069003108408) (lf 3178773) (lf 3178773))) (node (node (lf 44533509398541) (lf 837755296490422296) (lf 44533509398541) (lf 44533509398541)) (node (lf 30239992635415) (lf 765686709819359240) (lf 30239992635415) (lf 30239992635415)) (node (lf 778319) (lf 7231970434992514236436) (lf 778319) (lf 778319)) (node (lf 3457353) (lf 9003056046445689634876) (lf 3457353) (lf 3457353))) (node (node (lf 84628054252200188107210760) (lf 9150341751067296202780) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 1044953867785855064) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 7748479281151949111338) (lf 136904835899561) (lf 136904835899561)) (lf 3424633)) (node (node (lf 6509830161) (lf 8855401018067335692328) (lf 6509830161) (lf 6509830161)) (node (lf 14832672909) (lf 7231970428395444469768) (lf 14832672909) (lf 14832672909)) (node (lf 66528306077785) (lf 108857020432432) (lf 66528306077785) (lf 66528306077785)) (lf 1116999921246863400))) (node (node (node (lf 92918464454791) (lf 9150341744470226436112) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745443982) (lf 9150512907644345892928) (lf 11745443982) (lf 11745443982)) (node (lf 53332287348761) (lf 8707745985290935238668) (lf 53332287348761) (lf 53332287348761)) (node (lf 3440927) (lf 129749620490296) (lf 3440927) (lf 3440927))) (node (node (lf 87970662154376) (lf 864786790262095896) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023577) (lf 1098955282677751820) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 6936741474914936373286) (lf 1925349) (lf 1925349)) (node (lf 3227987) (lf 8707908145663846449220) (lf 3227987) (lf 3227987))) (node (node (lf 14698373275) (lf 8264979100320919928860) (lf 14698373275) (lf 14698373275)) (node (lf 127007486173319) (lf 7969624018563054534664) (lf 127007486173319) (lf 127007486173319)) (node (lf 8389533805) (lf 9002902914162754109482) (lf 8389533805) (lf 8389533805)) (lf 107212852977692)) (node (node (lf 88859811084653856798556166) (lf 8855274920576303972398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893157006) (lf 8560181037701221892104) (lf 13893157006) (lf 13893157006)) (node (lf 8255135803) (lf 134148203872304) (lf 8255135803) (lf 8255135803)) (lf 1008913531129298998)))) (node (node (node (node (lf 1597575) (lf 1008919579315667022) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 9298276001523035996206) (lf 57728186064937) (lf 57728186064937)) (node (lf 14430134419) (lf 7969660049559096819724) (lf 14430134419) (lf 14430134419)) (node (lf 974943) (lf 990889780730855474) (lf 974943) (lf 974943))) (node (node (lf 7453250302387237781643) (lf 7896071233846752313360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695639569) (lf 8855419053356566134862) (lf 62125695639569) (lf 62125695639569)) (node (lf 120960977617050) (lf 765693304271880212) (lf 120960977617050) (lf 120960977617050)) (node (lf 3359031) (lf 8707746011679214305340) (lf 3359031) (lf 3359031))) (node (node (lf 1243008891927830532) (lf 981890277923356696) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 4094124061) (lf 882808887433527356) (lf 4094124061) (lf 4094124061)) (node (lf 1908965) (lf 9002857875967457067046) (lf 1908965) (lf 1908965)) (node (lf 3473761) (lf 1062970465587003472) (lf 3473761) (lf 3473761))) (node (node (lf 8117414155484147122316) (lf 9150593952646429409308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973254153) (lf 7305676339897124077576) (lf 5973254153) (lf 5973254153)) (node (lf 13577312605488242360368) (lf 1098976173398310960) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 107215269134360))) (node (node (node (lf 10000375941) (lf 1117024662070427760) (lf 10000375941) (lf 10000375941)) (node (lf 128655344124075) (lf 8265123229802647207990) (lf 128655344124075) (lf 128655344124075)) (node (lf 16443482329) (lf 882782497342357516) (lf 16443482329) (lf 16443482329)) (node (lf 3260675) (lf 972880879511109688) (lf 3260675) (lf 3260675))) (node (node (lf 9731956875) (lf 9298122862643030704144) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322962) (lf 9298239994716249522262) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16980353243) (lf 801722101290909716) (lf 16980353243) (lf 16980353243)) (node (lf 3473729) (lf 7969939299124273365052) (lf 3473729) (lf 3473729))) (node (node (lf 14429642887) (lf 1080983764853276696) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 945866978798223434) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 882798990016839722) (lf 1908841) (lf 1908841)) (lf 3457393)) (node (node (lf 1269903) (lf 8855274917277769089064) (lf 1269903) (lf 1269903)) (node (lf 15772377291) (lf 1098953083654111240) (lf 15772377291) (lf 15772377291)) (node (lf 1675405039932162148) (lf 945859281344233520) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 1008913529384468508))) (node (node (node (lf 11208417415) (lf 6862891436130552741904) (lf 11208417415) (lf 11208417415)) (node (lf 1351139265865924620) (lf 8855419042361449857082) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 103367511432038939215052822) (lf 7231970430594467725324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293461) (lf 972886377069330488) (lf 3293461) (lf 3293461))) (node (node (lf 82209907356971112272592904) (lf 1008892084880637976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12282380454) (lf 1044909887320743944) (lf 12282380454) (lf 12282380454)) (node (lf 12986944728738600517712) (lf 8560136008302017871892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260747) (lf 7969885260326791331908) (lf 3260747) (lf 3260747))) (node (node (lf 6107144219) (lf 7600842270470639566876) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 1062970465587028060) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461608) (lf 8707709972986590625834) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3187075)) (node (node (lf 15100813469) (lf 9150566937645734903848) (lf 15100813469) (lf 15100813469)) (node (lf 120959836651660) (lf 7969840191345168711688) (lf 120959836651660) (lf 120959836651660)) (node (lf 13872496543863466164280) (lf 1062958370958917680) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 878307492130979886))) (node (node (node (lf 756683911430455428) (lf 7084333429808762830864) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362477615) (lf 8265123235300205346880) (lf 4362477615) (lf 4362477615)) (node (lf 8120967257) (lf 8707754992490189996044) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 1098993765584617528) (lf 3211559) (lf 3211559))) (node (node (lf 5570207763) (lf 1135002771930857496) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 972858889748545556) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 91264834207782) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 1044943972181082182) (lf 3359063) (lf 3359063))) (node (node (lf 51129237020685) (lf 7600923335263932383260) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 9002641686692668473352) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 1062942977796210730) (lf 16175177957) (lf 16175177957)) (lf 878294295977984016)) (node (node (lf 127005338443943) (lf 8265006131814288850990) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465169) (lf 945830694042075144) (lf 5436465169) (lf 5436465169)) (node (lf 68727329235005) (lf 1062964968028782640) (lf 68727329235005) (lf 68727329235005)) (lf 878307492936286266))))) (node (node (node (node (node (lf 90117) (lf 1116999922454822970) (lf 90117) (lf 90117)) (node (lf 1035923583082487942) (lf 8855364992568851546158) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6510223377) (lf 1098953083654373384) (lf 6510223377) (lf 6510223377)) (node (lf 14020088513050138345532) (lf 1098997064119550000) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2885787659) (lf 9150368766067990708240) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622097) (lf 9150593972437638709312) (lf 35737416622097) (lf 35737416622097)) (node (lf 16711885015) (lf 1062926485121794060) (lf 16711885015) (lf 16711885015)) (node (lf 3440941) (lf 1044956066809086008) (lf 3440941) (lf 3440941))) (node (node (lf 14161207443) (lf 1008906378532012056) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 1044928579018416170) (lf 103916399648939) (lf 103916399648939)) (node (lf 1089999768121016514) (lf 1098969576328527910) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490139) (lf 8707908146763358076998) (lf 3490139) (lf 3490139))) (node (node (lf 85837127663781805736280076) (lf 9298023790048298139676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4765294601) (lf 666607517010395144) (lf 4765294601) (lf 4765294601)) (node (lf 7584210991) (lf 9002983978956046925866) (lf 7584210991) (lf 7584210991)) (lf 927848735286345744))) (node (node (node (lf 1089541) (lf 1008923977362178134) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 9150422830154240180278) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953375891) (lf 6936741460621285212172) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072801) (lf 8560136024794692288562) (lf 2072801) (lf 2072801))) (node (node (lf 9731940491) (lf 9298023783451228373008) (lf 9731940491) (lf 9731940491)) (node (lf 11289920815357025861650) (lf 9298167932724164952142) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 846758097833033748) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211577) (lf 8707755018878469062716) (lf 3211577) (lf 3211577))) (node (node (lf 1286293) (lf 963883575726948376) (lf 1286293) (lf 1286293)) (node (lf 68723839311901) (lf 972885278027612228) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 8707908129171172032550) (lf 2007269) (lf 2007269)) (node (lf 3228003) (lf 8707836095766389784658) (lf 3228003) (lf 3228003))) (node (node (lf 778273) (lf 6862972514117985091624) (lf 778273) (lf 778273)) (node (lf 7047159817) (lf 74770549178376) (lf 7047159817) (lf 7047159817)) (node (lf 7852679219) (lf 5369167920) (lf 7852679219) (lf 7852679219)) (lf 131954482479128))) (node (node (node (lf 1613957) (lf 783705503086870544) (lf 1613957) (lf 1613957)) (node (lf 3288686605) (lf 9150666024534118629430) (lf 3288686605) (lf 3288686605)) (node (lf 16443482309) (lf 1062926485121531916) (lf 16443482309) (lf 16443482309)) (node (lf 3260681) (lf 891820483057057848) (lf 3260681) (lf 3260681))) (node (node (lf 13892706443) (lf 9150593946049359642640) (lf 13892706443) (lf 13892706443)) (node (lf 1548437) (lf 9298239996915272777818) (lf 1548437) (lf 1548437)) (node (lf 2072797) (lf 81369229623316) (lf 2072797) (lf 2072797)) (node (lf 3195205) (lf 8560262131081817030716) (lf 3195205) (lf 3195205))) (node (node (lf 31337759285257) (lf 1135030259721961496) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222010417) (lf 118753631862864) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584161833) (lf 1044928579018096682) (lf 7584161833) (lf 7584161833)) (lf 3228021)) (node (node (lf 2214830097) (lf 9150449844055423057960) (lf 2214830097) (lf 2214830097)) (node (lf 14832722117) (lf 74772159856648) (lf 14832722117) (lf 14832722117)) (node (lf 2040053) (lf 1098981670956531760) (lf 2040053) (lf 2040053)) (lf 878301994170105896))) (node (node (node (lf 1677795335) (lf 9297861653864642740240) (lf 1677795335) (lf 1677795335)) (node (lf 61026049777679) (lf 9150666026733141884986) (lf 61026049777679) (lf 61026049777679)) (node (lf 118761685926086) (lf 8117414146134136815628) (lf 118761685926086) (lf 118761685926086)) (node (lf 3522841) (lf 111056043720760) (lf 3522841) (lf 3522841))) (node (node (lf 79724190736521) (lf 864783491727163416) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558553) (lf 846753702135431180) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305049) (lf 972858889278717972) (lf 15101305049) (lf 15101305049)) (node (lf 3539279) (lf 1044942872669454404) (lf 3539279) (lf 3539279))) (node (node (lf 10537361547) (lf 7084369465202851627036) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 5460866824533992112136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 8560172049193664806954) (lf 7315742795) (lf 7315742795)) (lf 3506557)) (node (node (lf 417827) (lf 9298239969427482083368) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 7305793433487435923464) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114393) (lf 1062960569982206000) (lf 16712114393) (lf 16712114393)) (lf 1116999921649516590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981891934036115520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061863) (lf 9150566940944269787182) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 8707854069482969071624) (lf 1728595) (lf 1728595)) (node (lf 16980484285) (lf 1062977062656868400) (lf 16980484285) (lf 16980484285))) (node (node (lf 10403029131) (lf 8855256889685120040976) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 9298276011418640646208) (lf 3288670225) (lf 3288670225)) (node (lf 1794139) (lf 8707836057283482812428) (lf 1794139) (lf 1794139)) (node (lf 3457327) (lf 1099008059235991608) (lf 3457327) (lf 3457327))) (node (node (lf 7748434236364146507923) (lf 864793387331960856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366643826842) (lf 134148203995184) (lf 103366643826842) (lf 103366643826842)) (node (lf 7047258181) (lf 1044926379994841126) (lf 7047258181) (lf 7047258181)) (node (lf 3244381) (lf 1044946171204337738) (lf 3244381) (lf 3244381))) (node (node (lf 121506840682637) (lf 9298086840443081441308) (lf 121506840682637) (lf 121506840682637)) (node (lf 7047159879) (lf 747672308692598792) (lf 7047159879) (lf 7047159879)) (node (lf 62129722695761) (lf 97860293378096) (lf 62129722695761) (lf 62129722695761)) (lf 1080971122617221136))) (node (node (node (lf 1409392645) (lf 1008926176385433690) (lf 1409392645) (lf 1409392645)) (node (lf 3959808043) (lf 8855301946572114755638) (lf 3959808043) (lf 3959808043)) (node (lf 16443449555) (lf 7969759128750899150860) (lf 16443449555) (lf 16443449555)) (node (lf 2040001) (lf 8707836078174203740210) (lf 2040001) (lf 2040001))) (node (node (lf 10537279629) (lf 8855364976076177129488) (lf 10537279629) (lf 10537279629)) (node (lf 12550824083) (lf 8265123247394833252438) (lf 12550824083) (lf 12550824083)) (node (lf 1567305453124927516) (lf 81369229557780) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3473723) (lf 8707773033276978577468) (lf 3473723) (lf 3473723))) (node (node (lf 1677910023) (lf 1117005965339246616) (lf 1677910023) (lf 1677910023)) (node (lf 12685107357) (lf 1062957271447494724) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 882798990016774186) (lf 7047274567) (lf 7047274567)) (node (lf 3309929) (lf 9003056061838852423768) (lf 3309929) (lf 3309929))) (node (node (lf 516111) (lf 9150368779262130241576) (lf 516111) (lf 516111)) (node (lf 12175328519692063694914) (lf 909801896485978120) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 127550328602672) (lf 16309182643) (lf 16309182643)) (lf 878297595318222876))) (node (node (node (lf 4765048839) (lf 963849490866044944) (lf 4765048839) (lf 4765048839)) (node (lf 7315218445) (lf 8265006138411358617658) (lf 7315218445) (lf 7315218445)) (node (lf 990910679371776148) (lf 891789696731381772) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3457297) (lf 990899676335603768) (lf 3457297) (lf 3457297))) (node (node (lf 1187857) (lf 9298275985030361579536) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9298276029010826690656) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 1044916484390191124) (lf 794719) (lf 794719)) (node (lf 3342661) (lf 8707854098070271393852) (lf 3342661) (lf 3342661))) (node (node (lf 84628054144109948558278664) (lf 6420223628153316507676) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11806208975238511067168) (lf 1062964968028889170) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 132506789404841) (lf 7305757423382114566186) (lf 132506789404841) (lf 132506789404841)) (lf 3252619)) (node (node (lf 4362346521) (lf 9150512894450206359592) (lf 4362346521) (lf 4362346521)) (node (lf 14832722061) (lf 1044909887320424456) (lf 14832722061) (lf 14832722061)) (node (lf 7986667575) (lf 1044942872669356080) (lf 7986667575) (lf 7986667575)) (lf 963877533915988008))) (node (node (node (lf 2751602697) (lf 7600815242275805528080) (lf 2751602697) (lf 2751602697)) (node (lf 96218744414351) (lf 8043708263219759530048) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 7305793435686459179020) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 118753162035256) (lf 3522845) (lf 3522845))) (node (node (lf 79724123619464) (lf 1116985074618007576) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279136281) (lf 972854491702034444) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 8117513229723985657876) (lf 942187) (lf 942187)) (node (lf 3293521) (lf 8707836088069808390212) (lf 3293521) (lf 3293521))) (node (node (lf 14698111123) (lf 9297978754052024352796) (lf 14698111123) (lf 14698111123)) (node (lf 5839118407) (lf 6936606350433440595976) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 7969885246033140170794) (lf 15772246187) (lf 15772246187)) (lf 3408255)) (node (node (lf 1368103) (lf 8855256906177794457646) (lf 1368103) (lf 1368103)) (node (lf 13893189830) (lf 8707745983091911983112) (lf 13893189830) (lf 13893189830)) (node (lf 8389615731) (lf 120952453726256) (lf 8389615731) (lf 8389615731)) (lf 927848737836482614)))) (node (node (node (node (lf 1597573) (lf 1135014321366990912) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 9298167915131978907694) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668770955282) (lf 666609714423037964) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1007735) (lf 97861904039986) (lf 1007735) (lf 1007735))) (node (node (lf 11476885643) (lf 8855274904083629555728) (lf 11476885643) (lf 11476885643)) (node (lf 7583703057) (lf 9150548944137946316878) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825608357357895706) (lf 9003056020057410568204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277107) (lf 7969876248729490063420) (lf 3277107) (lf 3277107))) (node (node (lf 1243008891927830546) (lf 1135009369000722456) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 4362575931) (lf 120952655151160) (lf 4362575931) (lf 4362575931)) (node (lf 15906709733) (lf 8117414160427787976742) (lf 15906709733) (lf 15906709733)) (node (lf 3375457) (lf 1062968266563715152) (lf 3375457) (lf 3375457))) (node (node (lf 8117288054694580748428) (lf 8855419025868775440412) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047094341) (lf 765686707202113544) (lf 7047094341) (lf 7047094341)) (node (lf 13577312605488510992464) (lf 990889780730806320) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107213658325016))) (node (node (node (lf 10000343173) (lf 1080987068958376032) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715851) (lf 8855364996966898057270) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443400389) (lf 9002776796880513089548) (lf 16443400389) (lf 16443400389)) (node (lf 1135043461647171776) (lf 909830483788398648) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 3154255887) (lf 8265105194513416765456) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 8855446079352376918102) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810651) (lf 1044916484390125588) (lf 1810651) (lf 1810651)) (node (lf 3375425) (lf 1044938474622943292) (lf 3375425) (lf 3375425))) (node (node (lf 12282159251) (lf 1117010363385823256) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 990900776048754758) (lf 16980123837) (lf 16980123837)) (node (lf 15638257831) (lf 1098971775351783466) (lf 15638257831) (lf 15638257831)) (lf 3309933)) (node (node (lf 1319063) (lf 8264961092519480180776) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 990866690986606600) (lf 14698537163) (lf 14698537163)) (node (lf 68727597867109) (lf 891816085010481200) (lf 68727597867109) (lf 68727597867109)) (lf 927848736091652124))) (node (node (node (lf 13355786375) (lf 1134986279256260624) (lf 13355786375) (lf 13355786375)) (node (lf 7315365901) (lf 7896134307331279798330) (lf 7315365901) (lf 7315365901)) (node (lf 1098999269854576788) (lf 1044912086343680012) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3195157) (lf 909835981346619448) (lf 3195157) (lf 3195157))) (node (node (lf 26940249612297) (lf 864776894657298456) (lf 26940249612297) (lf 26940249612297)) (node (lf 93696104730989123407855638) (lf 74773166424072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 846758099175309332) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 9003074060844199149628) (lf 3162443) (lf 3162443))) (node (node (lf 84628054252200188107194376) (lf 9297915703657241051164) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 581699) (lf 1062968266563772504) (lf 581699) (lf 581699)) (node (lf 136905372803241) (lf 7969840210036866383914) (lf 136905372803241) (lf 136905372803241)) (lf 3449251)) (node (node (lf 6510092321) (lf 9150548923247225389096) (lf 6510092321) (lf 6510092321)) (node (lf 15906414733) (lf 7305757404690416893960) (lf 15906414733) (lf 15906414733)) (node (lf 66528306077753) (lf 972886377069330480) (lf 66528306077753) (lf 66528306077753)) (lf 1135014319756378152))) (node (node (node (lf 92918464454789) (lf 9297915697060171284496) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745411214) (lf 9298086860234290741312) (lf 11745411214) (lf 11745411214)) (node (lf 8120901719) (lf 9002893890470824935436) (lf 8120901719) (lf 8120901719)) (node (lf 3490079) (lf 134148203872312) (lf 3490079) (lf 3490079))) (node (node (lf 1204243) (lf 1008901980485435416) (lf 1204243) (lf 1204243)) (node (lf 66524279021593) (lf 882786897200971796) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 7969759143044550311974) (lf 1990885) (lf 1990885)) (node (lf 3277139) (lf 9003056050843736145988) (lf 3277139) (lf 3277139))) (node (node (lf 8043618171440365453450) (lf 8855274910680699322396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865442498) (lf 8117197971152999383048) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 972870983906623530) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 107214597963811)) (node (node (lf 88859811120682653817520134) (lf 7600923345159537033262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813011087502) (lf 8707754990291166740488) (lf 113813011087502) (lf 113813011087502)) (node (lf 2072701) (lf 972892974139195440) (lf 2072701) (lf 2072701)) (lf 1080971125167358006)))) (node (node (node (node (lf 1204363) (lf 1080977173353726030) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 7084387493895012302902) (lf 57727649128457) (lf 57727649128457)) (node (lf 16309248211) (lf 8559955859918876213260) (lf 16309248211) (lf 16309248211)) (node (lf 909407) (lf 1062947375842525234) (lf 909407) (lf 909407))) (node (node (lf 1155085) (lf 8043645186436697161744) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 9150566958536455831630) (lf 62126769446929) (lf 62126769446929)) (node (lf 120960977551514) (lf 6936741465019331723284) (lf 120960977551514) (lf 120960977551514)) (node (lf 3424567) (lf 9002893916859104002108) (lf 3424567) (lf 3424567))) (node (node (lf 10537312403) (lf 1008911876090232856) (lf 10537312403) (lf 10537312403)) (node (lf 8389107771) (lf 103360469008444) (lf 8389107771) (lf 8389107771)) (node (lf 16443613413) (lf 7969876236634862157862) (lf 16443613413) (lf 16443613413)) (node (lf 3490145) (lf 1062977062656868432) (lf 3490145) (lf 3490145))) (node (node (lf 8117414157133615890572) (lf 9298167905236374257692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7046995977) (lf 765686708812726280) (lf 7046995977) (lf 7046995977)) (node (lf 16175177961) (lf 103358120001584) (lf 16175177961) (lf 16175177961)) (lf 113262784528408))) (node (node (node (lf 1155205) (lf 1135039060579942512) (lf 1155205) (lf 1155205)) (node (lf 128654538793098) (lf 9150566945342316298294) (lf 128654538793098) (lf 128654538793098)) (node (lf 14832836757) (lf 76971183046668) (lf 14832836757) (lf 14832836757)) (node (lf 3285391) (lf 990895278289027128) (lf 3285391) (lf 3285391))) (node (node (lf 9731956871) (lf 8265123208911926280208) (lf 9731956871) (lf 9731956871)) (node (lf 1548467) (lf 8855446081551400173658) (lf 1548467) (lf 1548467)) (node (lf 14832853149) (lf 8117369114535909539860) (lf 14832853149) (lf 14832853149)) (node (lf 3506497) (lf 8117513251714218213436) (lf 3506497) (lf 3506497))) (node (node (lf 14429905047) (lf 1117012562409111576) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 972888576562495562) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 891806189405798442) (lf 66528037642343) (lf 66528037642343)) (lf 3482023)) (node (node (lf 1237135) (lf 9150422822457658785832) (lf 1237135) (lf 1237135)) (node (lf 14698504331) (lf 801715504221143048) (lf 14698504331) (lf 14698504331)) (node (lf 1675407238955417700) (lf 972880879511109680) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 1080971123422527516))) (node (node (node (lf 13355901063) (lf 7084252365015470014480) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265865973772) (lf 9150566947541339553850) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 119311441748167) (lf 7305757406889440149516) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326229) (lf 990900775847247928) (lf 3326229) (lf 3326229))) (node (node (lf 82209907429028706310520840) (lf 1080949679992307736) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12282380438) (lf 1098953083654496264) (lf 12282380438) (lf 12282380438)) (node (lf 106389051217826615441096736) (lf 8707709960891962720276) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3359055) (lf 8117459212916736180292) (lf 3359055) (lf 3359055))) (node (node (lf 3959644171) (lf 8264925057125391384604) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 1098999263142862940) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 9002857878166480322602) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3219847)) (node (node (lf 12953329809) (lf 8855446054063609479208) (lf 12953329809) (lf 12953329809)) (node (lf 129755929673868) (lf 8117414143935113560072) (lf 129755929673868) (lf 129755929673868)) (node (lf 13872496543863466033208) (lf 1098987168514752560) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 927848737299611694))) (node (node (node (lf 92368171745412) (lf 7600842263873569800208) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288719377) (lf 8855419045659984740416) (lf 3288719377) (lf 3288719377)) (node (lf 6510288921) (lf 9002902897670079692812) (lf 6510288921) (lf 6510288921)) (node (lf 3260711) (lf 990910671452045368) (lf 3260711) (lf 3260711))) (node (node (lf 5570453523) (lf 837769590141796376) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1044916484390510612) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 972868784883105830) (lf 1892547) (lf 1892547)) (node (lf 3424599) (lf 1062958370958999622) (lf 3424599) (lf 3424599))) (node (node (lf 51131384569877) (lf 8043645193033766928412) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 666607514862911496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 7969939289228668715050) (lf 16980517101) (lf 16980517101)) (lf 878297594512916496)) (node (node (lf 100616656707719) (lf 8855301942174068244526) (lf 100616656707719) (lf 100616656707719)) (node (lf 62128917192783) (lf 972852292208951304) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792364093) (lf 1098993765584617520) (lf 68726792364093) (lf 68726792364093)) (lf 963877535123947578))))) (node (node (node (node (node (lf 155653) (lf 1135014320964337722) (lf 155653) (lf 155653)) (node (lf 1035927981128999046) (lf 8265105211006091182126) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965201) (lf 9002956938666584981512) (lf 7583965201) (lf 7583965201)) (node (lf 14020088509751603462204) (lf 1044956066809086000) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5033271307) (lf 9297942718657935556624) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446959) (lf 9298167925027583557696) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930391) (lf 1098955282677628940) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457325) (lf 1062970465587003448) (lf 3457325) (lf 3457325))) (node (node (lf 12013756563) (lf 1080963973643681816) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 107758515421232) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 846767993437749286) (lf 1876069) (lf 1876069)) (node (lf 3539291) (lf 9003074066341757288518) (lf 3539291) (lf 3539291))) (node (node (lf 85837127663781805736230924) (lf 8043708243428550230044) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5973352519) (lf 7748299118475156291592) (lf 5973352519) (lf 5973352519)) (node (lf 7449960495) (lf 8707854088174666743850) (lf 7449960495) (lf 7449960495)) (lf 963877532305375248))) (node (node (node (lf 872488965) (lf 1080981571400237142) (lf 872488965) (lf 872488965)) (node (lf 15637749897) (lf 7600923349557583544374) (lf 15637749897) (lf 15637749897)) (node (lf 8929206034056095482002) (lf 7231889365801174908940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072769) (lf 7969876243231931924530) (lf 2072769) (lf 2072769))) (node (node (lf 10537246859) (lf 7896134284241535614992) (lf 10537246859) (lf 10537246859)) (node (lf 12550856883) (lf 9150666037728258162766) (lf 12550856883) (lf 12550856883)) (node (lf 68725718605853) (lf 882786895388868628) (lf 68725718605853) (lf 68725718605853)) (node (lf 3309881) (lf 909830484191166524) (lf 3309881) (lf 3309881))) (node (node (lf 1220741) (lf 981897974504865816) (lf 1220741) (lf 1220741)) (node (lf 8389107741) (lf 990899676335603775) (lf 8389107741) (lf 8389107741)) (node (lf 1876165) (lf 9003074048749571244070) (lf 1876165) (lf 1876165)) (node (lf 3260771) (lf 8707908153360427843666) (lf 3260771) (lf 3260771))) (node (node (lf 221199) (lf 7084333443002902364200) (lf 221199) (lf 221199)) (node (lf 12101460473105837752328) (lf 846751500763267080) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 7986896979) (lf 115454224302128) (lf 7986896979) (lf 7986896979)) (lf 136352529055768))) (node (node (node (lf 1006706695) (lf 819734300642705424) (lf 1006706695) (lf 1006706695)) (node (lf 7315267627) (lf 9298239977124063477814) (lf 7315267627) (lf 7315267627)) (node (lf 14832672917) (lf 1098955282677366796) (lf 14832672917) (lf 14832672917)) (node (lf 3293449) (lf 107757508788280) (lf 3293449) (lf 3293449))) (node (node (lf 11745222791) (lf 9298167898639304491024) (lf 11745222791) (lf 11745222791)) (node (lf 2007229) (lf 9298276025712291807322) (lf 2007229) (lf 2007229)) (node (lf 1810589) (lf 945837291111645204) (lf 1810589) (lf 1810589)) (node (lf 3227973) (lf 8707836083671761879100) (lf 3227973) (lf 3227973))) (node (node (lf 48929945329673) (lf 1117024657037197336) (lf 48929945329673) (lf 48929945329673)) (node (lf 96716463925156082222497824) (lf 972892974609006674) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8121032745) (lf 1062942977796014122) (lf 8121032745) (lf 8121032745)) (lf 3277173)) (node (node (lf 4362346525) (lf 9298023796645367906344) (lf 4362346525) (lf 4362346525)) (node (lf 15906463941) (lf 945830694041878536) (lf 15906463941) (lf 15906463941)) (node (lf 2072821) (lf 891820483057057840) (lf 2072821) (lf 2072821)) (lf 878304193193394216))) (node (node (node (lf 1677795333) (lf 6420223621556246741008) (lf 1677795333) (lf 1677795333)) (node (lf 91277957943850287122169894) (lf 9298239979323086733370) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118761685926038) (lf 8560136003903971360780) (lf 118761685926038) (lf 118761685926038)) (node (lf 3391773) (lf 972888576092618808) (lf 3391773) (lf 3391773))) (node (node (lf 88520417976457) (lf 927833887449874456) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023607) (lf 882782499154460684) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709823844512) (lf 990873288056635412) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211601) (lf 1062957271447371844) (lf 3211601) (lf 3211601))) (node (node (lf 12550643867) (lf 8264961085922410414108) (lf 12550643867) (lf 12550643867)) (node (lf 1876165) (lf 6272523563778688778248) (lf 1876165) (lf 1876165)) (node (lf 7181262891) (lf 8707746001783609655338) (lf 7181262891) (lf 7181262891)) (lf 3539325)) (node (node (lf 1384581) (lf 9298275998224501112872) (lf 1384581) (lf 1384581)) (node (lf 43435743043599) (lf 882780299124572168) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641238745) (lf 1098989367538040880) (lf 136905641238745) (lf 136905641238745)) (lf 1135014320159031342)))) (node (node (node (node (lf 1106053) (lf 1008913531800387648) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 9298140893534214635566) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470512453668972421186) (lf 8707908112678497615880) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980353213) (lf 1099005860212703280) (lf 16980353213) (lf 16980353213))) (node (node (lf 11476770955) (lf 9150404794865009737744) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 8043744299713359953998) (lf 7583703081) (lf 7583703081)) (node (lf 51133398278219) (lf 9002983962463372509196) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162419) (lf 7305793462074738245692) (lf 3162419) (lf 3162419))) (node (node (lf 1220629) (lf 981886979388424216) (lf 1220629) (lf 1220629)) (node (lf 103366643761306) (lf 107758515421240) (lf 103366643761306) (lf 103366643761306)) (node (lf 7852630117) (lf 7231970444888118886438) (lf 7852630117) (lf 7852630117)) (node (lf 3277149) (lf 1044950569250865232) (lf 3277149) (lf 3277149))) (node (node (lf 103914386137229) (lf 8043744272225569259548) (lf 103914386137229) (lf 103914386137229)) (node (lf 5973270537) (lf 6936723444023752441864) (lf 5973270537) (lf 5973270537)) (node (lf 62129722695729) (lf 882803388063301680) (lf 62129722695729) (lf 62129722695729)) (lf 1116999919636250640))) (node (node (node (lf 4630618117) (lf 1080983770423492698) (lf 4630618117) (lf 4630618117)) (node (lf 7181033515) (lf 9150449851752004452406) (lf 7181033515) (lf 7181033515)) (node (lf 14564352149) (lf 8117333081340843999244) (lf 14564352149) (lf 14564352149)) (node (lf 1974497) (lf 8707908135768241799218) (lf 1974497) (lf 1974497))) (node (node (lf 10537246853) (lf 9150512881256066826256) (lf 10537246853) (lf 10537246853)) (node (lf 16308986035) (lf 8855419057754612645974) (lf 16308986035) (lf 16308986035)) (node (lf 15101305051) (lf 945837291111579668) (lf 15101305051) (lf 15101305051)) (node (lf 3506491) (lf 945859281344397372) (lf 3506491) (lf 3506491))) (node (node (lf 3691192343) (lf 1135020364117164056) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 1098986069003329604) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 93463857463338) (lf 7047274535) (lf 7047274535)) (node (lf 3178861) (lf 9003074076237361938520) (lf 3178861) (lf 3178861))) (node (node (lf 778255) (lf 9297942731852075089960) (lf 778255) (lf 778255)) (node (lf 12175256455500754599946) (lf 74772159791112) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 134156727763122) (lf 129749620293680) (lf 134156727763122) (lf 134156727763122)) (lf 878301993364799516))) (node (node (node (lf 9597689991) (lf 1008885487810838544) (lf 9597689991) (lf 9597689991)) (node (lf 4094042125) (lf 8855301948771138011194) (lf 4094042125) (lf 4094042125)) (node (lf 1098999269854691476) (lf 76971183112204) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3490065) (lf 1044942872669356088) (lf 3490065) (lf 3490065))) (node (node (lf 26939175837705) (lf 756690501989793816) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772796967) (lf 9298276037806919712880) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 1062930883168108564) (lf 778331) (lf 778331)) (node (lf 3375433) (lf 9003002003250161090620) (lf 3375433) (lf 3375433))) (node (node (lf 84628054252200188107210772) (lf 7084306414808068325404) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953551008) (lf 1098993765584724050) (lf 12953551008) (lf 12953551008)) (node (lf 136904835915945) (lf 7453331375972059414570) (lf 136904835915945) (lf 136904835915945)) (lf 3375481)) (node (node (lf 6509830169) (lf 9298086847040151207976) (lf 6509830169) (lf 6509830169)) (node (lf 15906463885) (lf 1062924286098341896) (lf 15906463885) (lf 15906463885)) (node (lf 2039929) (lf 1062957271447273520) (lf 2039929) (lf 2039929)) (lf 1008913530189774888))) (node (node (node (lf 2751668233) (lf 8264898028930557345808) (lf 2751668233) (lf 2751668233)) (node (lf 96218677297294) (lf 8265069192104676802624) (lf 96218677297294) (lf 96218677297294)) (node (lf 6510288983) (lf 7969876222341210996748) (lf 6510288983) (lf 6510288983)) (node (lf 3359007) (lf 120952453726264) (lf 3359007) (lf 3359007))) (node (node (lf 87970662170764) (lf 1134999473395925016) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953443865) (lf 1044912086343999500) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 8707836061681529323540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162451) (lf 9002983993249698086980) (lf 3162451) (lf 3162451))) (node (node (lf 12550627467) (lf 7084387479601361141788) (lf 12550627467) (lf 12550627467)) (node (lf 127008023109831) (lf 7231754255613330292744) (lf 127008023109831) (lf 127008023109831)) (node (lf 129758144315562) (lf 8560181056392919564330) (lf 129758144315562) (lf 129758144315562)) (lf 3506559)) (node (node (lf 56628540203047) (lf 9150404811357684154414) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813011087502) (lf 891787498379329544) (lf 113813011087502) (lf 113813011087502)) (node (lf 8389615707) (lf 127550328799280) (lf 8389615707) (lf 8389615707)) (lf 963877534855512118)))) (node (node (node (node (lf 1138823) (lf 963883583041880142) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 9150666020136072118318) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698602707) (lf 6936642381429482881036) (lf 14698602707) (lf 14698602707)) (node (lf 1007727) (lf 945853783786061874) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 9297996761853464100880) (lf 13624369291) (lf 13624369291)) (node (lf 35737416572945) (lf 9298122896727891165262) (lf 35737416572945) (lf 35737416572945)) (node (lf 120960977617098) (lf 747678905762365460) (lf 120960977617098) (lf 120960977617098)) (node (lf 3309875) (lf 8117450201319434911804) (lf 3309875) (lf 3309875))) (node (node (lf 1243006692703223812) (lf 927847081589604376) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738222026781) (lf 127550328922168) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 8560136018197622521894) (lf 16443580645) (lf 16443580645)) (node (lf 3408225) (lf 1098997064119550032) (lf 3408225) (lf 3408225))) (node (node (lf 8117414157133615939732) (lf 9150566931048665137180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436383241) (lf 6936741458422261956616) (lf 5436383241) (lf 5436383241)) (node (lf 13577312605488510992432) (lf 1044932977064558640) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 107214597963800))) (node (node (node (lf 1122437) (lf 1117015865977405536) (lf 1122437) (lf 1122437)) (node (lf 129205167022219) (lf 9150512902146787754038) (lf 129205167022219) (lf 129205167022219)) (node (lf 14161584277) (lf 76969572433932) (lf 14161584277) (lf 14161584277)) (node (lf 3162371) (lf 103359462211640) (lf 3162371) (lf 3162371))) (node (node (lf 5301739535) (lf 8855401004873196158992) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 9150593984532266614870) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353243) (lf 1062930883168043028) (lf 16980353243) (lf 16980353243)) (node (lf 3408193) (lf 1062952873400860732) (lf 3408193) (lf 3408193))) (node (node (lf 14429642899) (lf 1135024762163740696) (lf 14429642899) (lf 14429642899)) (node (lf 16980091037) (lf 1044943972181205062) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 7969795174040592597034) (lf 15503777959) (lf 15503777959)) (lf 3285391)) (node (node (lf 1319055) (lf 8855256902879259574312) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 1044909887320358920) (lf 15772278987) (lf 15772278987)) (node (lf 13724936103172250681444) (lf 909830483788398640) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 963877533110681628))) (node (node (node (lf 11208351879) (lf 6198808649475800924176) (lf 11208351879) (lf 11208351879)) (node (lf 1351112876781551628) (lf 8265105217603160948794) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 1761367) (lf 1062926485121597452) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 108857020432440) (lf 3227925) (lf 3227925))) (node (node (lf 44533509398537) (lf 963856087935844376) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 882780300131205128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555800657) (lf 7969840197942238478356) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195211) (lf 891820483728162884) (lf 3195211) (lf 3195211))) (node (node (lf 1269787) (lf 6715398554930970476572) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 1098997064119607384) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 8117414162626811232298) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506553)) (node (node (lf 10805813393) (lf 8265123222106065813544) (lf 10805813393) (lf 10805813393)) (node (lf 15906611341) (lf 846751502105542664) (lf 15906611341) (lf 15906611341)) (node (lf 66528305946681) (lf 990900775847247920) (lf 66528305946681) (lf 66528305946681)) (lf 878301994572759086))) (node (node (node (lf 756683911430455428) (lf 6715398548333900709904) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218677297294) (lf 8043744292016778559552) (lf 96218677297294) (lf 96218677297294)) (node (lf 5973401625) (lf 7969885229540465754124) (lf 5973401625) (lf 5973401625)) (node (lf 3522847) (lf 990907372917112888) (lf 3522847) (lf 3522847))) (node (node (lf 1812111379) (lf 1080959575597105176) (lf 1812111379) (lf 1812111379)) (node (lf 11511056563710617518104) (lf 909808494965243924) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1876163) (lf 91263223595046) (lf 1876163) (lf 1876163)) (node (lf 3293523) (lf 972886377069412422) (lf 3293523) (lf 3293523))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 963883583311200390) (lf 8559919828922833928200) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177963) (lf 990885382684540970) (lf 16175177963) (lf 16175177963)) (lf 107212047581200)) (node (node (lf 100617059377319) (lf 7896071250339426730030) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510223439) (lf 909801896888844296) (lf 6510223439) (lf 6510223439)) (node (lf 68727329366109) (lf 990907372917112880) (lf 68727329366109) (lf 68727329366109)) (lf 1116999922186387510)))) (node (node (node (node (lf 1597579) (lf 1117005970372755534) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 8043618185729653817398) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698569875) (lf 6936723446222775697420) (lf 14698569875) (lf 14698569875)) (node (lf 14093861976347205419070) (lf 1098976173398360114) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 1946296333) (lf 8265006115321614434320) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 9298140911126400680014) (lf 1466419) (lf 1466419)) (node (lf 120410617757850) (lf 8117333085738890510356) (lf 120410617757850) (lf 120410617757850)) (node (lf 3506487) (lf 891816085681651772) (lf 3506487) (lf 3506487))) (node (node (lf 1220755) (lf 1080969471201902616) (lf 1220755) (lf 1220755)) (node (lf 68723570860061) (lf 891820484734795844) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676933) (lf 972868784883367974) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 1099005860212703312) (lf 3514795) (lf 3514795))) (node (node (lf 270363) (lf 9150666010240467468316) (lf 270363) (lf 270363)) (node (lf 7047159889) (lf 8560054936911655288840) (lf 7047159889) (lf 7047159889)) (node (lf 16175169768) (lf 107756703383600) (lf 16175169768) (lf 16175169768)) (lf 117660831105048))) (node (node (node (lf 13221601413) (lf 1135043458626453624) (lf 13221601413) (lf 13221601413)) (node (lf 128655344099466) (lf 9298140897932261146678) (lf 128655344099466) (lf 128655344099466)) (node (lf 16443449541) (lf 972854491231944716) (lf 16443449541) (lf 16443449541)) (node (lf 3293443) (lf 1044938474622779448) (lf 3293443) (lf 3293443))) (node (node (lf 11745239183) (lf 9150566924451595370512) (lf 11745239183) (lf 11745239183)) (node (lf 16443220147) (lf 9150593986731289870426) (lf 16443220147) (lf 16443220147)) (node (lf 1843421) (lf 846758097833099284) (lf 1843421) (lf 1843421)) (node (lf 3522881) (lf 8560235109484052758588) (lf 3522881) (lf 3522881))) (node (node (lf 963870385950048390) (lf 1135026961187029016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 990902975072010314) (lf 516151) (lf 516151)) (node (lf 8121032805) (lf 93463857528874) (lf 8121032805) (lf 8121032805)) (lf 3506545)) (node (node (lf 87971266216078) (lf 7600923341861002149928) (lf 87971266216078) (lf 87971266216078)) (node (lf 129207314800843) (lf 846751500763332616) (lf 129207314800843) (lf 129207314800843)) (node (lf 1675407239156768868) (lf 990895278289027120) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 1116999920441557020))) (node (node (node (lf 13356032135) (lf 8043483056850111528976) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 8855446063959214129210) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 846753701128798220) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375385) (lf 1044943972181000248) (lf 3375385) (lf 3375385))) (node (node (lf 82209907429036952849072140) (lf 1116978477548142616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12282282134) (lf 666609717040283660) (lf 12282282134) (lf 12282282134)) (node (lf 12986944728738600517664) (lf 7748515297854340235284) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440975) (lf 8560181070686570725444) (lf 3440975) (lf 3440975))) (node (node (lf 6107127819) (lf 8855220867485170778140) (lf 6107127819) (lf 6107127819)) (node (lf 1663171) (lf 1062977062656868447) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465768) (lf 7305793452179133595690) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375485)) (node (node (lf 15100813457) (lf 9150593959243499175976) (lf 15100813457) (lf 15100813457)) (node (lf 129757137682572) (lf 8560136001704948105224) (lf 129757137682572) (lf 129757137682572)) (node (lf 13872496543862660726840) (lf 111056043720752) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 981891932828155950))) (node (node (node (lf 92368641532038) (lf 8043564121643404345360) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583703087) (lf 9150566950839874437184) (lf 7583703087) (lf 7583703087)) (node (lf 66526963769369) (lf 972854491232206860) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309863) (lf 1044953867785797688) (lf 3309863) (lf 3309863))) (node (node (lf 10134659219) (lf 864791188308672536) (lf 10134659219) (lf 10134659219)) (node (lf 94902964506261946789871642) (lf 1062930883168428052) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 990883183661023270) (lf 1990891) (lf 1990891)) (node (lf 3539287) (lf 8560262136579375169606) (lf 3539287) (lf 3539287))) (node (node (lf 51131384569869) (lf 8265006121918684200988) (lf 51131384569869) (lf 51131384569869)) (node (lf 5436399685) (lf 666607515399782408) (lf 5436399685) (lf 5436399685)) (node (lf 16980484325) (lf 8117540263416377835562) (lf 16980484325) (lf 16980484325)) (lf 878301992559493136)) (node (node (lf 127005875314855) (lf 9150449847353957941294) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750412305) (lf 990866690986868744) (lf 53331750412305) (lf 53331750412305)) (node (lf 14020088513050675347548) (lf 990910671452045360) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 981891933633462330))))) (node (node (node (node (node (lf 155655) (lf 927848738507571264) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 8265123225404600696878) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192721) (lf 8560262102494514708488) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549869) (lf 1062970465587003440) (lf 16980549869) (lf 16980549869))) (node (node (lf 5033517067) (lf 7084369458605781860368) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 9150666030031676768320) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711950553) (lf 8560235083095773691916) (lf 16711950553) (lf 16711950553)) (node (lf 3506477) (lf 1098999263142838328) (lf 3506477) (lf 3506477))) (node (node (lf 14161240211) (lf 1116992771199516696) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 6375997488) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315726437) (lf 882796790993584166) (lf 7315726437) (lf 7315726437)) (node (lf 3178845) (lf 945866977925791818) (lf 3178845) (lf 3178845))) (node (node (lf 103914386186381) (lf 8265069172313467502620) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047094343) (lf 8707529810309797806088) (lf 7047094343) (lf 7047094343)) (node (lf 7449731119) (lf 8707908131370195288106) (lf 7449731119) (lf 7449731119)) (lf 981891930814890000))) (node (node (node (lf 1409359877) (lf 1117010368419266646) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 8043645207327418089526) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832836819) (lf 7305676342096147333132) (lf 14832836819) (lf 14832836819)) (node (lf 2040049) (lf 8560181060790966075442) (lf 2040049) (lf 2040049))) (node (node (lf 86321394720901) (lf 8043708236831480463376) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388627) (lf 9298239990318203011150) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057693) (lf 891794094777827348) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359035) (lf 7969903270327254335548) (lf 3359035) (lf 3359035))) (node (node (lf 1237015) (lf 1008919572671741976) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 990899676537126980) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 93462246850602) (lf 1892455) (lf 1892455)) (node (lf 3309923) (lf 8707854113463434182744) (lf 3309923) (lf 3309923))) (node (node (lf 778267) (lf 8264925063722461151272) (lf 778267) (lf 778267)) (node (lf 12101532535098593296392) (lf 882780298319101960) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 8255332403) (lf 118753161838640) (lf 8255332403) (lf 8255332403)) (lf 138551552344088))) (node (node (node (lf 2617319431) (lf 837748699420622864) (lf 2617319431) (lf 2617319431)) (node (lf 4093992973) (lf 9298276005921082507318) (lf 4093992973) (lf 4093992973)) (node (lf 16443285653) (lf 846753699786588172) (lf 16443285653) (lf 16443285653)) (node (lf 3244301) (lf 945863679390810168) (lf 3244301) (lf 3244301))) (node (node (lf 13892706439) (lf 9150666003643397701648) (lf 13892706439) (lf 13892706439)) (node (lf 2007189) (lf 9150666047623862812768) (lf 2007189) (lf 2007189)) (node (lf 16980353181) (lf 972858889278521364) (lf 16980353181) (lf 16980353181)) (node (lf 3260741) (lf 9002983988851651575868) (lf 3260741) (lf 3260741))) (node (node (lf 48932092846101) (lf 1135039055815114776) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 990907373118521426) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807751488355205487820840) (lf 1098971775351849002) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309941)) (node (node (lf 6509830173) (lf 8265069178910537269288) (lf 6509830173) (lf 6509830173)) (node (lf 13624713357) (lf 972852292208754696) (lf 13624713357) (lf 13624713357)) (node (lf 8121147479) (lf 107757508788272) (lf 8121147479) (lf 8121147479)) (lf 878307491728326696))) (node (node (node (lf 22541666230281) (lf 6862945479326081286160) (lf 22541666230281) (lf 22541666230281)) (node (lf 91277957943850287122169870) (lf 9298276008120105762874) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118761685827734) (lf 8707709956493916209164) (lf 118761685827734) (lf 118761685827734)) (node (lf 3473693) (lf 1098989367538040888) (lf 3473693) (lf 3473693))) (node (node (lf 720655664502898824) (lf 1008898681950502936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772715033) (lf 909804096918732812) (lf 31339772715033) (lf 31339772715033)) (node (lf 942181) (lf 1044916484390387732) (lf 942181) (lf 942181)) (node (lf 3244369) (lf 7969939303522319876164) (lf 3244369) (lf 3244369))) (node (node (lf 14698127515) (lf 8855256896282189807644) (lf 14698127515) (lf 14698127515)) (node (lf 1613957) (lf 630578717843881992) (lf 1613957) (lf 1613957)) (node (lf 15906726091) (lf 9002893906963499352106) (lf 15906726091) (lf 15906726091)) (lf 3359103)) (node (node (lf 1876137) (lf 7084369475098456277038) (lf 1876137) (lf 1876137)) (node (lf 100949364644900102929432590) (lf 7969876220142187741192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712016089) (lf 115454224498736) (lf 16712016089) (lf 16712016089)) (lf 878304194132918326)))) (node (node (node (node (lf 1138821) (lf 1080971125838446656) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 8855446057362144362542) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470404365078690807826) (lf 6272559594774731063308) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104127525053) (lf 1099008059235991600) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13624254603) (lf 9297978747454954586128) (lf 13624254603) (lf 13624254603)) (node (lf 4362477585) (lf 8265105228598277226574) (lf 4362477585) (lf 4362477585)) (node (lf 67626072694859) (lf 8707854071681992327180) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195187) (lf 882808886426894396) (lf 3195187) (lf 3195187))) (node (node (lf 15944596496403) (lf 1080966172666970136) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816283967642) (lf 6375997496) (lf 102816283967642) (lf 102816283967642)) (node (lf 7315693637) (lf 846767994779959334) (lf 7315693637) (lf 7315693637)) (node (lf 3293533) (lf 990910671452045392) (lf 3293533) (lf 3293533))) (node (node (lf 121508719730829) (lf 9150548916650155622428) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047012361) (lf 8560036922513145774088) (lf 7047012361) (lf 7047012361)) (node (lf 62129722499121) (lf 97861903990832) (lf 62129722499121) (lf 62129722499121)) (lf 1135014318145765392))) (node (node (node (lf 4630683653) (lf 1117012567442522202) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 9298023804341949300790) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832787653) (lf 8560054939110678544396) (lf 14832787653) (lf 14832787653)) (node (lf 1974465) (lf 882808885621522488) (lf 1974465) (lf 1974465))) (node (node (lf 702640716170477700) (lf 9298086833846011674640) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308920467) (lf 9150566962934502342742) (lf 16308920467) (lf 16308920467)) (node (lf 15101305051) (lf 972858889278455828) (lf 15101305051) (lf 15101305051)) (node (lf 3522875) (lf 972880879511273532) (lf 3522875) (lf 3522875))) (node (node (lf 5838675991) (lf 981902372551442456) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 945864779774967878) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 1044928579018031146) (lf 6912794663) (lf 6912794663)) (node (lf 3244397) (lf 9003074078436385194076) (lf 3244397) (lf 3244397))) (node (node (lf 86441664369572614215221262) (lf 7084369471799921393704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 945830694041813000) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2007157) (lf 134148203675696) (lf 2007157) (lf 2007157)) (lf 878304192388087836))) (node (node (node (lf 10134560903) (lf 1080943082922508304) (lf 10134560903) (lf 10134560903)) (node (lf 7315365937) (lf 9150449853951027707962) (lf 7315365937) (lf 7315365937)) (node (lf 1098997070428668052) (lf 972854491232010252) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3522833) (lf 1062957271447273528) (lf 3522833) (lf 3522833))) (node (node (lf 44531361882121) (lf 819740897712504856) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 747672311309844488) (lf 31339772698647) (lf 31339772698647)) (node (lf 778327) (lf 1098959680723943444) (lf 778327) (lf 778327)) (node (lf 3408201) (lf 8707908141265799938108) (lf 3408201) (lf 3408201))) (node (node (lf 84628054252196339615170568) (lf 8855193845887406506012) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1597507) (lf 990910671653404760) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 846770193803214890) (lf 132506789388457) (lf 132506789388457)) (lf 3408249)) (node (node (lf 4362346513) (lf 8265105207707556298792) (lf 4362346513) (lf 4362346513)) (node (lf 15906611397) (lf 1098953083654176776) (lf 15906611397) (lf 15906611397)) (node (lf 66528440295481) (lf 1098986069003108400) (lf 66528440295481) (lf 66528440295481)) (lf 1080971124227833896))) (node (node (node (lf 79790579942186610048679940) (lf 8855193839290336739344) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745444006) (lf 8855365002464456196160) (lf 11745444006) (lf 11745444006)) (node (lf 66526963769431) (lf 8560172032700990390284) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408159) (lf 127550328799288) (lf 3408159) (lf 3408159))) (node (node (lf 87970662170760) (lf 819750793317302296) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524816023593) (lf 1062926485121916940) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 8707908119275567382548) (lf 1892581) (lf 1892581)) (node (lf 3195219) (lf 8707854102468317904964) (lf 3195219) (lf 3195219))) (node (node (lf 14698111115) (lf 7600896313666168111132) (lf 14698111115) (lf 14698111115)) (node (lf 118211393151111) (lf 7305541231908302716936) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 8707755008982864412714) (lf 1941613) (lf 1941613)) (lf 3539327)) (node (node (lf 88859811120685952419553314) (lf 7084387489496965791790) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893189774) (lf 7969885227341442498568) (lf 13893189774) (lf 13893189774)) (node (lf 8389615675) (lf 129749620490288) (lf 8389615675) (lf 8389615675)) (lf 981891933365026870)))) (node (node (node (node (lf 1204359) (lf 981897981551394894) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 9298239972726016966702) (lf 31339370061833) (lf 31339370061833)) (node (lf 16309215443) (lf 666609716033650700) (lf 16309215443) (lf 16309215443)) (node (lf 1007711) (lf 972875381952938034) (lf 1007711) (lf 1007711))) (node (node (lf 13624500363) (lf 7600923328666862616592) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 8265123242996786741326) (lf 62126769446953) (lf 62126769446953)) (node (lf 990912328639266970) (lf 765693303735009300) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326259) (lf 8560172059089269456956) (lf 3326259) (lf 3326259))) (node (node (lf 1243008891726479364) (lf 963875879145439256) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723839311931) (lf 129749620613176) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 8707709970787567370278) (lf 15638241477) (lf 15638241477)) (node (lf 3440993) (lf 1044956066809086032) (lf 3440993) (lf 3440993))) (node (node (lf 8117414157133615939724) (lf 8855446047466539712540) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047159877) (lf 7231889363602151653384) (lf 7047159877) (lf 7047159877)) (node (lf 13577312605488510795824) (lf 1062947375842476080) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 107214866432024))) (node (node (node (lf 13221568645) (lf 1135030264486920288) (lf 13221568645) (lf 13221568645)) (node (lf 102266259726474) (lf 8855401025763917086774) (lf 102266259726474) (lf 102266259726474)) (node (lf 14832836805) (lf 846753699786522636) (lf 14832836805) (lf 14832836805)) (node (lf 3195139) (lf 945859281344233528) (lf 3195139) (lf 3195139))) (node (node (lf 5301985295) (lf 9150548910053085855760) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 9298167937122211463254) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832853149) (lf 1098959680723877908) (lf 14832853149) (lf 14832853149)) (node (lf 3440961) (lf 1098981670956695612) (lf 3440961) (lf 3440961))) (node (node (lf 12282159239) (lf 1008926169741606936) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898730652) (lf 1098987168514957382) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 127558852591782) (lf 846770192461004842) (lf 127558852591782) (lf 127558852591782)) (lf 3375473)) (node (node (lf 1269911) (lf 9150404808059149271080) (lf 1269911) (lf 1269911)) (node (lf 13893197963) (lf 1062924286098276360) (lf 13893197963) (lf 13893197963)) (node (lf 1675407239156768882) (lf 103359462211632) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 981891931620196380))) (node (node (node (lf 13355835527) (lf 6420169578360718196752) (lf 13355835527) (lf 13355835527)) (node (lf 1351139265865973802) (lf 8265123232001670463546) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 65426915254355) (lf 1098955282677432332) (lf 65426915254355) (lf 65426915254355)) (node (lf 3277077) (lf 945864778902454328) (lf 3277077) (lf 3277077))) (node (node (lf 82208726765350394861289480) (lf 981870486713761816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 100617260679318) (lf 972852292678778888) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332555735073) (lf 8117414150532183326740) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244363) (lf 7748524331441874059332) (lf 3244363) (lf 3244363))) (node (node (lf 3959660571) (lf 7084333436405832597532) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 1044956066809110620) (lf 680003) (lf 680003)) (node (lf 9150666052579048063144) (lf 8560136020396645777450) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539321)) (node (node (lf 12953329821) (lf 8855419032465845207080) (lf 12953329821) (lf 12953329821)) (node (lf 129757137682628) (lf 7748479262460251439112) (lf 129757137682628) (lf 129757137682628)) (node (lf 66527500640313) (lf 1044943972181000240) (lf 66527500640313) (lf 66527500640313)) (lf 878304193596047406))) (node (node (node (lf 79174032212100) (lf 6862972500923845558288) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719401) (lf 8855401031261475225664) (lf 3288719401) (lf 3288719401)) (node (lf 66526426882073) (lf 8560181039900245147660) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162407) (lf 1062964968028782648) (lf 3162407) (lf 3162407))) (node (node (lf 3422724115) (lf 1116988373152940056) (lf 3422724115) (lf 3422724115)) (node (lf 11511308765289750265880) (lf 945837291984273428) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925351) (lf 882796790993518630) (lf 1925351) (lf 1925351)) (node (lf 3342675) (lf 990900775847329862) (lf 3342675) (lf 3342675))) (node (node (lf 33537050976269) (lf 9297996768450533867548) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035941177349128326) (lf 8707493781512778776584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484331) (lf 1044928579018293290) (lf 16980484331) (lf 16980484331)) (lf 878287698908119056)) (node (node (lf 96218610196615) (lf 8043645202929371578414) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965263) (lf 9002920909869565952008) (lf 7583965263) (lf 7583965263)) (node (lf 68727329366077) (lf 1044950569250865200) (lf 68727329366077) (lf 68727329366077)) (lf 1135014320695902262)))) (node (node (node (node (lf 1597587) (lf 1135020368882270286) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 8264979114614571089974) (lf 11342766217) (lf 11342766217)) (node (lf 16309182611) (lf 765688905688498188) (lf 16309182611) (lf 16309182611)) (node (lf 2072825) (lf 7231970451485188653106) (lf 2072825) (lf 2072825))) (node (node (lf 9887580933094851559428) (lf 8855301925681393827856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289668611578869858322) (lf 8855446074954330406990) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 8707628896098669903892) (lf 1810525) (lf 1810525)) (node (lf 3522871) (lf 8117459208518689669180) (lf 3522871) (lf 3522871))) (node (node (lf 10537312389) (lf 1116998268757737496) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 909834883244310596) (lf 4362575901) (lf 4362575901)) (node (lf 1941733) (lf 8560262118987189125158) (lf 1941733) (lf 1941733)) (node (lf 3539297) (lf 1099008059235991632) (lf 3539297) (lf 3539297))) (node (node (lf 270359) (lf 9298239962830412316700) (lf 270359) (lf 270359)) (node (lf 5973352457) (lf 8707628889501600137224) (lf 5973352457) (lf 5973352457)) (node (lf 1990771) (lf 108856349229104) (lf 1990771) (lf 1990771)) (lf 119859854393368))) (node (node (node (lf 1220741) (lf 702640708586242064) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422538) (lf 8855446061760190873654) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14564237461) (lf 990868890009862156) (lf 14564237461) (lf 14564237461)) (node (lf 3178761) (lf 1062952873400696888) (lf 3178761) (lf 3178761))) (node (node (lf 13892722831) (lf 9298140877041540218896) (lf 13892722831) (lf 13892722831)) (node (lf 1466517) (lf 9298167939321234718810) (lf 1466517) (lf 1466517)) (node (lf 16980386013) (lf 882786895388934164) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 8707809062073997606972) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301653) (lf 1080987063388209176) (lf 31337759301653) (lf 31337759301653)) (node (lf 516143) (lf 1062960569982378058) (lf 516143) (lf 516143)) (node (lf 8121098345) (lf 972870983906426922) (lf 8121098345) (lf 8121098345)) (lf 3539313)) (node (node (lf 1318945) (lf 8265006128515753967656) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 882780298319167496) (lf 129206509461643) (lf 129206509461643)) (node (lf 2007283) (lf 1044938474622779440) (lf 2007283) (lf 2007283)) (lf 1135014318951071772))) (node (node (node (lf 7305658333200028598407) (lf 8264843985735028801552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 9150593969139103825978) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441649815) (lf 7748479264659274694668) (lf 119311441649815) (lf 119311441649815)) (node (lf 3424537) (lf 1062958370958917688) (lf 3424537) (lf 3424537))) (node (node (lf 82209907429036952849072136) (lf 1134992876326060056) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 100617260679318) (lf 765688908842614796) (lf 100617260679318) (lf 100617260679318)) (node (lf 12986944728738600452128) (lf 8707745989688981749780) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457359) (lf 8707755023276515573828) (lf 3457359) (lf 3457359))) (node (node (lf 6107389979) (lf 9297942725255005323292) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1099005860212703327) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449384) (lf 882798990822244394) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3391869)) (node (node (lf 1008911880453062800) (lf 9298167911833444024360) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1062970471896088716) (lf 8707709954294892953608) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13872496542763149099064) (lf 972888576092618800) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 1008913530592428078))) (node (node (node (lf 92368641532036) (lf 8264925050528321617936) (lf 92368641532036) (lf 92368641532036)) (node (lf 35737416622121) (lf 9298140903429819285568) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120901657) (lf 990868890010124300) (lf 8120901657) (lf 8120901657)) (node (lf 3375405) (lf 1062968266563715128) (lf 3375405) (lf 3375405))) (node (node (lf 10403094675) (lf 927841584031383576) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1098959680724262932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 1044926379994775590) (lf 1925315) (lf 1925315)) (node (lf 3359067) (lf 8707836089169320017990) (lf 3359067) (lf 3359067))) (node (node (lf 85835946946058649289785356) (lf 8855301932278463594524) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5973270597) (lf 6936642379230459625480) (lf 5973270597) (lf 5973270597)) (node (lf 1135039063399416036) (lf 8560262121186212380714) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 878304191582781456)) (node (node (lf 100617059360903) (lf 9298023799943902789678) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843434513) (lf 1044909887320621064) (lf 62127843434513) (lf 62127843434513)) (node (lf 14020088513050675347516) (lf 1044953867785797680) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1008913531397734458))))))
set_option maxRecDepth 524288 in
private def p28280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae6208e0b049634ba3b4c07f015e030413647678e72165a357c6af0e3d1d863a286048ebf132c7b7475b83c63e9a3acc4771ed51d4e1268c308e970bac7b0473b8a1a3e0a38ec2891fcd0d8e7e987d085d30ba44db435186a20d8a388c4cd1f1d1c0e0188f7a853f078c14f434b86720d2a133c33f04cd0ec61aa83b08d7f073c7a744df8996137a16ac33d05a907ce0f081f283df07840f741f183c207c2134c33f04d1099619f82648547078c151441186723cca1a3c339068d0d1619c834486af0d5c208440d86ae1032207c357081d124e26684928ce31afc33846bd8d7e1af2357c6bf0d5d1a7e35f869e8cc71afc331464f8d7e193a0d7c71d035d19a638e86688dc31c7437046b18e3a1c0a326c71d0c99198638e86608d2f1ac434b400b8e22002a387c7110e1d1bae38886ea8deb1c4437a47398e761ce236fc73b0dbd1b4639d86d08d171cec34546858e761a1237dc7530df51d163b0875e8e031d8438046a98ec21aa2340c7610d011c8e3b487228c7b1da431e46ff8ed21bfa37cc7690df11b6e3b486da8d4f1da435346998ed21a6239ac7350e891c3639a870c8e171d2c38546e78e961b9a36bc74b0dad191e3a586468dcb1d6c37246a38eb61a8a33ac7590ce918d63ac86348ddb1d64376461d8ede1872393c76b0c391c963b6861c8e471d9c30e44ed8e4a13b2390c72309d919d639084ec8ce71c9c27641af8ce606ba338c675035d19b633881ae8c7b19b40d7400b8c7a002a31cc639001518de31b800a8c6b18d400542fd86760bf217fc33b05fd0c0619d8300892313342484459899e11621f3c4d107cd0eb61aa83ac875f0d541d743ab86aa0eaa209c3570825136626584d889b7132c26d4ffb83a613727f1c21f1fc528b610f8a2c9f8702ac7e14fa983a23ea27d7c1db1f5d3e862d58fa09eeb0d447ba43c186ba0f02212c35f08490de61ad837886ef0d6c1bb437386b60dca1bac35b06e90dee1ad837a9ff3147c7cc4ff781ee0a847d281169feb1d042dc4ff38e2e197e3a9865e80eb02f403a466f8cde06ba34dc7530d353fc632c874686f7017429a837a9fdf031406080209fdb004c27a81e89fd713ec00c820289bb132c26e4fe9996236f40bb8c3e9fcf0a2c146889e9fcb02f41394fe3806a3f3c27781e89fc3071418a8fdf82ae0602335c6bf0cd53f6e0e98fda89c3132c27049af8a66156a470c7170ea31d4c3a842e985d226bc47182e511c126be17882eb135d0ba617982e905de23f27e9cfd30f260bc43e34fd385e60bbc3cc4fb58a4a3ed24dbc9b71fa53f761af8359089d3f2e7e58981062625d23e8c7d110220bb43d24fdb899613747eccf8b1e8d3f5e1ae856b0a053f5627d8019040928b601a805100e926de51682ed05c626da516c9c305ce28b27e9c90711d60b8448f4fd18026006403a4fcf80a20812150c1e305413f3614389fc9f970c6418f8a4e8c8b1c443224fc98f921e6c17688069f8f00cc03d4fc586b614c41bb4fc383aa0cbc2648fc182ca065a7dfc56b012e08f2611c1d70699307e60f8c31184609146334c319e6a09046184c1f983e30dc1248c429e8709347a14c19983205240a28c129833313c0a18c189f7b0b6c1034fbb9f762e8c0678c349f77034406a8b689f7332845d181451b4d3ede5c98c99028a34fa1b1c50f06c51b2638886c88cb31c4432c465b8d62196a7dac04303d13d3629a8f4c9f6702fc1f74fb18b060cfc14380b304cd3ebe05e80ec86930ce40e9832106913eb62c18fab8ae2165a7d4c4cb080e137a7d3c5a301ee04541508fa581e21942346c1dd1f2103c63ac868c81d703c40da80ea9f4702fc0744fa182121092169c33d05a51b0e32086c29f3f14640f44f8786723e1a7cec35b00ae03241bd42b580423d4415a82da9f3714647ccc03b03d13e5e7a9802102c206f2344c7690d113e5638a86658ec219927c9c1db1f2302f40774f8f82b2124a7c6c0c907dd106e20d84989f171aec38dc71d0e353e260ed80ee9f0f074c1a5419b817a076c0734199833206c40cd46418eb619027c2c57309d616ea32ec6f90ed219727c1c5f50b753e0606580769eff0d441b14f7d87023922397c74b0e5d3dee0c480e5015d18ee31d87450b753de609d82da8da71b4c3ac86c09eef005400780769eeb144401783629ee703e408b4f71827611927b7c1c7035e137433687690e253db61ab85a101f2104a32bc7350cad3dae09785c71ed305447b3c5dd1ecb198438e87549ec706d41394f61867a04b42e482d50bba1a643b4874c80ff0234057407d80fe003403e4ccf997a0b1466740fd81fe03f40de4f5f8d1a1d643a04f5d8eb21b4a379c63b0de51a4e31d86929eb71b5c3a586f08cf319e43ad868e8e5b1b4c3ac872c9eb30afc6554f578eb619e233bc7590ced3d5638c864b8e76192a7a9c135027200827a8c137026600827a7c0b30506037a7a6c05d04093d2e1d983ee835706ac0d285ef0602180c7a4c6a70ed21d727a3c33906913d16038807300413d0e12882431ab13d062c8858f1d113cfe1ad835d07e53cf60b2830a9e733ce44078781050e1f6279ccf390fc20a0c3c54f3b9e76163c2c58dbe9e7737042c88ece9c5b3cec6cb85911c593cee2c7858b1b293ce6142829b0ef5016602a805903793cde142829b11053cd6129824f0492307a799c1d3068d) (q (ReplayFast.packedGroup 6 0x44f6898913b8dea1a5231bcf570c6d44e637b91378cb6045289ac47f133144ce831863d0d6518e60e28638a26303ec2d48412a25f1af43ab512d891a104a7d2c0f7005e04547d282a089d313a4150512b8ba63f2a894c6c71ee9449e023814300dd23be17282f111dd44962e985b8a247021424683ae860309e4180512184f60a3c4fd511f913e09e4440511d8bca155288ac239222a08da336c69b0cd9446e09790cb22333d940a6510b8e6a16e2833c56b012e08fa461d0670d3922de284910a916711dc23e88b288e322dc42884711185211642282e51091442e2d1910aa22f14d402e8206a22b13dc00a8206a2270f2c076511188b6443e0298378a21b021c2b283ae8d931b247bf510b8ba216e2884c9e705d623c2883c1090b560ae2882ca2f05d62482881ca8705d628aa880c5a301ee4404150869501e219643a0811505e216e2880c2e505c643fe08a8ff10b7143f60468236a1f714c41bc50f98b5203ec1ab50f7867617bc39150f58d321aca879c5ef0c0543c60da83eea1df18d43288114832f02ac0ea8196a1db05c424c50eb817202ec01050e98942137a0b1c1d107fa058a873c1d10806138282ec325045641727c9c0bd1f2609c2871c4a7030542ee2528182a143375c1c18dca9f5f02ac7d7469f8d3e1c7a7c9c1db1f5e02347c990a1069a0c9c11e84ff01523f567a88021054e0b6a7c9d0e31f5e023405e90bb04e63f547c9803100a23f3c01084f7047a05a4872c2ab061542ee8718faf011a02f41938273047a13dc85d50e39f263f8e05e827320a23f8a859c4012165438620083f51311437e2008ac2a1bb071c0ac84a32023404426e455f838e157a85ec2eb21790b56175812d0b920b5286dd0db1d12175479850db8ba2175c7454931956a25042398930956b11d423f8ab4a1b311ec23c88dca1af3efc24e809302d608f427f8020a19b11ec8664f7d9cfa3df472c50d5827611a27f9c1cd1fe5434e25088dea1a317b481550cf839a0542866c47908da24ca865c5c70bb542f609690bca19305840c850c7820e040c0de50c59372278c82e894ea18700dc03d50c1882a118a85fc00f002a01ea85ec1cd08fa3fca52cc5ef0bda296285dcfcf1f2537665db83831bb12a962a7859c915b22b41fc8405154922b646383f7115942e60b383b9093541be034906ea0eb41d411d50b787ee2a8285ac0ab01d542ce1fa8aa4a16303241f8430184560c4c2f8815f1e8e0c0435486b4a15f0234856c569047542ae197906ca153074c7a350a78be2057c35383009e9f3d3c46183f915413d3e20183f51159157e0ab85f109460c047a781828abb1574277855ea14b417c851cf5501b9428606281ff04e5427e01880aea13b10542324c31899611c40978c3109c1426e02381f285bf06ec16f509980d2054284bc5ed0c05425609982d68dbf1b7c38c509389ba3ccc30041ab845606aa848cfef04e5423e1af835d092d42360648272a117105424b846507763d4a844cf8d1f7e41f2842c3bb02de126a7c7c5810c92193436d873d1f1d41261d990848dbb412436e46e38ce21b8a843c16b03793f4e7e980dea10b126c0dc83eea05f40bc0c14f4f8cd21ab23b3c5710526101c7d48f4f0e3218543b35083807202ba840c1f504dd41fe29a805d06f141f60648270a0f701840f58539044d3e8e0558fa281af192c06b50799e66137283bc1b901dd41d62b583eea017074c80550738df61c5a31ccf47030619a435d4163816a0372095c16102c63d12053c0a71f2d04a6095812905421a4c31c505b82ae416a838c16102c6008282dc31d20b541be09681509f1f0f9c1c5859880d7150c0358f8ea0db0594186506b8b0602cc38987190d12192c39c8fb120d60372133c58704cd3f060eb8fc0a0d7092c2cb50698d76419e38d84e0a0cb014c03b47d18166160c3e8506386463d1a830c71b09b5417e25384dea0bb055c82dc5ef060141662b48238a0af3d1c30190558e8a1ad2829c6d10e3141460fa82dd037609ca827c22b060141367a583b3018e030c24b904b883a0082824c6fb08b1406605881a52031400680085969fe713847f98150824302b409081929e9f3d3c7d4504780d211ec07090459eaa1382821c6890c9141061a38fff02a140fe7a882dca07b02dc1f3503b88da0dac2e590398262116281bc0b507ce0e3c2cc5035817603ba819d01720631cfc2cb502f8cd61d92816c2b105ad40ae7a784dea05314cc1015027825e0542812c167093503a60dc80e8a047056425284938bda124a810c6b10ec53ff605581d520291cde2f78fad0b0608ac39b86890d4e3ff4133501f815603b20d5c5ef0c0606ac3ae868904cd40761d9901b82e2126a80cc301045209c280bc1c51e8d405605f80eca0273d1c12d86850d7140467ca8182a01f05640c1500d817a09c2805cf471f16137a804c5150ab5401e39c8598a00b055c0c150038b020dac1f3473f8d7a1cfa800cfe709c13ffe33086ba9ffb06941804ff589be3f9e38d873c8c9f193c06f4fd38db619227d3c5170a62156a7c7c0df0c9e16627c1c6f30d8d3dee3768ff49edf17b42484f6b8e8a1c9a7b0c4dd1e9f180c799c7450e2930c631e87128ce7013402781bc8017002c33945578a26155a4dbc1af0e491f4606e85970c9f193c39f4711875217b4388476f816a037a3b6c4a709b9) (ReplayFast.packedGroup 6 0x23d291ec3f523c548ee23c8592a4730e5474c523781fa04f291ac38f1add48ce1fb8a6ca46302a47a8522f87ee2892916c5c905d617722c9c59309c11d863b086b4a45717ec2fb8e86a45311ec8205227882a1222912c1511eca176a8f0cb7701a24782911c13b05b9309e5b28c27071e30ba63cc38318f148861ca8c0ca43f100c817521d88f6439a781cc0d1de20e0c7814f1b91563bee6008f1b071e3bea90dcd87173e0e6c6b2502f83a211e42708eff9eaa036276fc1c506460d1a380c7010d69067e0ac902f212d054e0a98edf071a3baa0a9c38307323bfa0a7c153033e053a0c2c4a720be3e540c25219851a0a4c42a5217898a0f7a90ac489084e11a2909c29105262282908c1691e89483e50a827b118d4836438829313c1482e179884ea4130aec16d51d398ae09447454e899d12094488fcb6918a60e6c6244fa584a209146104f419ce2091469e4d0b859a168c7d24b8ba23e0a44149827d10f129ee7a08e710b1a39ba10dca8112fe437453d420f85e62472106c20d1796083c5c5420d8436083468549b591d2270417189b49d13474c74450418396410255ad0cd156a24fa903ca1704f623228f7c08b23dd47f60278468a37314fc4d54ee5a3fa0a4c13e828d10c91c76772871d052246e2902c419004147668ec829104fa0a344d251d9a3b2270413c89a8a4070174101506f94de0fd45404f678b923d9c837426d818209b287ac1cb21e948061a3912f0bb928de097812d146d47fe0dc8272a3fb47f44378277110147f613d828b135147ee427827b11e947e602d845f06f144865408279141d447e890911ea3b30a2413b89fa9dcb476438e886e99df16347724ce799de339a8fbc47d21b947d6788858d1e2533be2c8858f19dd339e674858d19cd26de2e4812d136d47ce0e691f188fa13828a9c00d22a547be0c380aea3db11ec7f951e383a6478a8f5c1df037943d616a90f5068d414e82984e0a3d3072c8f4426d811a09b28f4c47d23c5479e0dd80e6a3cb0e3c1cd8ede88233fec7c58410a3c741a42084f2d8ba63cb28f0cc83019a30028efc01b015d47762e485dca3b7014c7e251d9851e0a2c4e045938e321ce42c951d79382278417888e8a3ab38bc1c98e34a3a7393c1cd8bcca3a32a1c13c8a14a39f075407751cd83aa06428e5c05306ed47261c98c58a38f2714192894ca38b0e6c63851c383aa039a8e0c0f7227d46fe62e82511d6946f6049823aa37746ec12782411af146ee75a82451a9d46e61498868a06f101481b511b88ee446a618c1cd18613e3e1fb8f8e8fa30a1c3e8506b852641aa823c1c9208d0ad628082b4a24b142489251278422449a8a1c4732285434625090d0a1c7071c871506f839241ba39bc31b0e6d463e0e3918ea1470744851517d894645f28dbc02d1efd04862628120a0070fdc8014fad84fa3eb28cbc137232d461e18f9186a17312ec85c5063838a418a82fc1c720bd46ae01a91aaa36b02fc1f851b3836206e407651b1876e030c1f651ad896e46b2169c5c905a546be046808904e146b620a91a8a35708947cf51a982ce12628d3c1d909c946968d2840307f22a5a8d2c8bb07ea229a8d1c03700ed468627d84f50aa9467e02d837497cf2f9c1ca83891db12f9e5f7837d17cd46760db81b3032510860b3842109761262455c8ab233a0fe42028a9ea33b22ac45483f7118122ae201840107ea22aa8cdc0570379465e0fd82dca32b0fe45364bf183aa02ec0de4be9a3362fa48cb838f23292fa68cd8bf117ca0e1c5f4519ba33a465c8cd9194a33b2fc45f1519ba32e0e8476a5195a32a3b8a8cbc395232d466629681f0a32f0e6c1c18ef8a32b0e841c48edc97e32fc45ff838117d92fc61c9837d17e1464e05f81bca323435409d842b08cd463e25184dc8f3b1e74281483f838a073c0e5883ea19711bc865518d8e161bc28c5c1d30396250281bc581016a1aec35c864d0dc21ce481b80dea31312bc82450a3850e02cc20390a31f51461e1489016a30b02d41ff858107cd460e046823ca30307740764fa383aa3e8a8bfc5c30bd145f60ac9178a2f7071c0c05179838e060a8bbc2e505c625028bac71f0d7a3e1a89fc5a3054144b607c912c8caf1bb41ab409f82f2027a321c6430cae0452891c48d227e448a8b9c18d210545c6028821f22df00d403d516d93b60fd44e4516b82f617e48a75169806a451a8b3c08d04751ca62dc87290a8d2b0e561899ea2cb123456251638b4216e2561cac309462b228b0c0fb0545457e2b4823ca2bb074c1a58f8b1ff541161fe80b503a2411406f4fc780a63f1a8adc5690afd44c62469130a29f16848a78f728eb3437c55f435185e61d62001c5630de21bcc36b86c7075e000c1a8515989e208f28abc0470c6918ee31d86c6a2ab025c2b583c0a26f00bc89b8f74a2a700540575055a0aa17fa8a8c115229f3fc42dd514d85b60b74154914b83fa140a459c8b3229624dc253893ca297128c2528942a26f44dc3654267816e099a7f3c4df1fce1662559ca8f07ee2aca8a4c3f51521401e80386b8a28f014403d47298e6a1ca27d0c35f1f4145160298374a287171c09782f106961adc32f86fb0ea205448a0c459071e1772869c323063a242a82bc5ed20ad169e2d385ef0545235e196830a9167235c86988d881d306c40744471916611c289fc4eb0825))) (q (q (ReplayFast.packedGroup 6 0x490c1c983871c8525a69968968a5931aac34582669deb3bd496445df8bbe0d2a997c31f062625ca996c2f1119d495e17282f1120945de29f8598948345dc52082f112051fd692b87f4a4670564251917aa0df41bc2009232a657119c4988dff1bd20e1c6e9532984f24c9e17189eaa64b0e4c6e4532388ce24c296ecc410ba6311292bd2dd05e2495a50ec15902ae2872895cdb71be237b48958da2a6430e1c1c98dc4a63f28fc171893ea0d341a47c3531d9b4e37fc2e98e0298ef0e0c63b531b872a358a98ccd49172a0e546a7531783a64c562708f8b21514c4e39c859492e30c7c1898970a463028c918514b8276488c154914aa6233bd40e581c511b129865308317064625c2530ca61062a266a85bc419091125a64b482e311b91abe82f86af20b529068bb8a40a16742cc85b8ac6944724441718a22a5ff11ac97f47f58fea1e92987d30f062e0c8c4ba530f93420c54533530d90b2228a985c38318d9177e89785dea61331340668bc2986305646185307809607ca982c12303314c0e09192868edb11f43b65301897a0f7242cc85910b60c7444852ffa4ea24c242cc3170646216297ec5910b1e3cc297dc1cb0382216a97cce6f0ba239ca97bce6b1e2a174c788497b894225ea97ac1d309c14bce3a285fc9dff3bfc26f51958806465295ac2a5256a0c2a978c32325df17241729200911b00c403b4845911a2114973c2f105d6221a446c8a110a20b8c4464fcd86de017a79bd2e71e6e2a1c1418a149e6f3cdc7e652e7a5ce231a976c3f5115d4bae8ca889ca5d311f44fc52e79e6e2282965c1b305b92fee5fd92cb1cd54b965e38e6b07123962971c4350b5945862d19160a5c30d641f048cf91a60b9446752df92160b9447d52dda4ae0b943ca47f590220b8c3fa52db86ba0d641ed52d988020fdc4935079894e41e2908c16d24214b5e0ee9014a0a7087c16e43a7a0a60e9a96ac1051e894b4e4be8a4b063a2a12606ceb50b1a3aca5ffcbff0b2216346004bff97fe163c60652d1817e0fb2966c0bb00bd440e48282e51239290e5219102980f10642324befa59a301c1d0838717dd301e60383891df947d68fa85910b1e3ca277ac1d31de94b3e54090f5147d3bd60e381cd11a53b868cb8fd482a7054c6044be797ce2fec77083831de94b365fd8f11071e3bd2963d2c712f94b2e0a18ce2a3cf06cc8f350cd951225fc18e8a4c9263433449842b5a32e0ad293ad27d24e947c60d991f0a593246c0e0897c830b071c0c252c7932e0a144ad52c5811602240de4d83991a090c6c1486b90da0fd443552c380ae0dda4e9c9dd08da274a960c09303794afe15d830ea4e749cc4fc52bd87ea201a957c0ab098a048c95752bb9ae6091478952b9a35603aa77bc3811ded41de0d89076a56f0a9446b92b5836e0b6a959c97925630fd44be52af83aa46cc0c952ad8966125283dc1b320f5450617891409e93129c82e8f490d5a09443349004a4bf497c13d828f11e13d26192905d1e9243ca955c01506ed220e9558883051e27f2955c27b04f2228217ec1af0d5a0bf23afc4a302b21d7a954c4b321d94a9e1af90ed10614a960d982da9f2b129c7ca90e2a547091461752a1818a09ca94fca81051e230288cd1190bb94a76148891ea5370bac1788a2aa53300ec03f4d45a532093c1208d44a53334dc1228e3e9e873d0c60f5297863e253a92cc32b055a3cf2470c2eb11c1495e3cc82eb0fd1486690c9258a41b483492b525ba4b60a3414988728dbf0fd41b586df09c14a561ae83d68dbf1b7c81e46dd816e0fd436e529387a61672948c1d107fa13828a0c12f0b8e11fc0e58323068e410435b86fb0ea245024d2c12d0b922692947cf9903d200d407551bd861246f418551f1837603ba83dc1bb01d923860e691f111c211f483d528d882e119220dc16708354a2e09384688c8b191434a528982ca0cac152830aa50f13140cc52858cc21d5429f85dca5070ab4185528183ea089a93fc46508c604e41bb527d86be0d6c23145ab86be16ac281527b81360f6a93cc35f217b105c281507b918642f483d91dc85530aa416d46e18dc2400a93bc03100f549d67a98466a4c7498c13d89f8a4e70fd44f952718972126a8bcd17909b549be048823aa4db3c4477083811de91b7609886dc8ec30c840e5876124d119be354866ea4d715e428c859ca4d30c841788346a0f341e487951e985e247a236ec36b0b961b72933d267051209dc4fe5267935609e44e152439cde490c72a5265885211a2931c89d24c309e443f525f908609e442449a5a232176a43cc303047121964d28865051209dc43c4865934a219413c8868934b0a2c147827b134949761528f789abf35dc1cd8d5e8c0b0704253847d20f2181292cd259129d496e4f1828b119149661458860a41b0a349064f959f2a13728bccf9522f1495e4f0828b118d495664085d31909494e02983eca4a309f41498882a49f09f41498874a477100491d501f83aa407a926d24d12391b7636e83e6a49b0a3c427524b825a4102924c47b08fe2b1a521c2f105c6290a32ec65d02a1491e25383230821491608684509ad335a41c08d5ea4870e047225241825a0b4a802c1c70632401249cc93f11b6437449c48c3839a230a91dc53f2475230e16a847d11851d2e29f847f0e9548fe91f827d052223c291fc91d04f2) (ReplayFast.packedGroup 6 0x2bd21d5c39d00f213342658b5307562bbc2758505167e0f0c5ac843f08522bf45a5817927621032275c39d16a613ac03c43ab873a2d4c03c83ab09d71b64379840d08522d2a1d5c3d116b20f1c59f839d16a601e426884cd075613ac21f842915fa2d2c57f912c8deb1bd43a343b189a21334043856507612c0601a80530a5a2c0410f807a86cb168420686ed0e824494586402386ca008a57fc6ed0e82449458b472d8ac62b6c39685728ddf10a459746e987962c7a011c02300f1141626884cd0dd1103626684cf0b421032011c4f50a0a13bc26684cf0a321bbc1ca839307220df456c8b51166a472c8fc8053221e116c5a485a1081a1bcc3638b5f017e3dfc7ba8023005a2bec5768b4115fd2d7e03b80231efd1bbe28c8b29070e0e8458e8ad500a61bbc5adc03500ed1bbe28c8b29070e2c741d08ad5073a2c8c277910f08b62c842d084d10996032c582859116b61bbc372840896b71334267840c96ab03445824b4d899a133c2d08b0b231a1032585c4cd09962c2a5a0d2c501ca223259bc58f160912a638784a8965b077403b4b0b8bea12a257fc02101ca03f2578c089011e0fba56dc4d1099a158c1d546e9810a0eb203cc079165a0e541c9837d15b62d7c59b8053081f08948b740799f8e2bfc03c8adb073e2d5426684cb081e10a421b8b5b15e101e67e38aff0dd22bc403c8b55081f41cc5b084d1099a0f1c2148b41169a158c1d58f5b081d01e63748af11f8e2bfc01b907316c2134426684cb073a0e145af8b3716160f1c5a0856307561b5437284090196089403c46e99f8e2bfc9d586e927592d6e5ad8b4d02f2103c9d8d18d09554eb67e38aff20e62d8426884cb27594eae26684cb0de61c342078b4d085e2d6c9abc1790955103e26684cf01f2103a839c4d1099a132c1e98af1079e0f145ad8b4102f2021425583ad1eba1c1a7e3cfc7165a01048398b5f087e2d549d5838515b62cdc1129356a0e73f1c596839d20e54ebe1f88a8ca75b2c2c9d684089617163c58553ad81a22c2a7e3d3ab15b60e4c1be8b5f166e08947e353ab872a0e7c5969073887e2d52150c5a905410ebe2b183ae88b313848398458a753419c1f74f6788fe3d9a1a8c1c900ce0d429d3c47f245911862309192a74301749d053a5a1e213926aec3350c21016602c8206972f35746b1838f172d31b66368c75070232229d1c179229d4e8629a8376a73f0d7c20c8feea73b13dc278855a8dcf3f1429892c300ba09ca362c6e70d894e6e0e18325013a060a89fc5a301f644fc89d8356a7330c847a353978236047c7f75395839e0a3c1898f46a7270c8c91953918a261552834c1d3080241a29c7c1bb07e142660e49098a71b074420384e09f0f0bc47c3538b865641b299cd339176237fc1cd8dc8a6734ce41d18397174d4e262b383c0a70f36a49c2cdad0bea36ba9c1d07f04e54e060108fef00a209ca9bfc9c310e20a6c4f05037839e40dc7a3537d86ba0d6427f84f50afe0f5a9bdc05707d54de62988554a6ef0a3c4635375a4262a1a9b9c4ef09ee15fa9b8c37300af0de402b83eea6df0e1c5d4407980a601e29b6c1c3064a02740cf4fe18986184208ccf3b1b6d044e0868fe0800b04640028112a6d714c42ac4fe7838e3f9a9b4c17902fa328a481c2ed05c2240a969c97914920c74539499f862e267a530ca6125a54d9e2528a78a65b2aec56484a5132d490e921932d1c9a0df472e5127804e449a180c1d306011cde13e8736a5f7072497d524185d6490281ec5872079480e29a9202a117423c845406b880a01aa094c12d02514136847904ca6cb36ac9b28d9ca3fb014c8fe53658702367a9b1c46909114d866d583931b394d7e98e85d50bae38329aec011002e01ea9adc03526a14d661be8dd2a6af014c03d4ef99df23b541c58ee29df30e5c1bf8ef8a187014c861535586fe0e5c1c88ef8a6a70df41c98ea09fff38141c38dd4868b05447ff8344a6a3147c0f4534f85de25022cac595069545b651482e712353fd651582e71239165e7fa859685730b7415c4a4b974636ac10a8cf492e3116c085473f92e2292a2cac73f0b2940c68188f46a28745b41fb8401138d2dbe5b7838116e9027e0e591428017012c00540838106027a9a6c5a10b754cee99d8dc7269a2e9a99dd33b269a0df45d4533ba6762eb29a6c389072a37128bcd179073e0e445d35179975a0e646e347c79ba62ec41c78dfe8503071c8bc427f8f8e09fc40782810fb109fe14b827f0fc11f1e3e787c1050a1f1a9a5d0d509114d269a48bad1bda0e6c6e35349a6920e4c1d08ba6a6932ed41ca8dcaa14347c483b80ef23264b0a4e9c9d3176a2ea41c08ba693a742841c7839b1b89273e4e9847308f2273a98dce4517860e6c7374d5f9abe11e423d88ea9abf239c23f89dc9737357c5cb8b9d07262e6a6afcd5f07424c6a9a3d34717ba2f441c98bd4a68f4d1c1d0839b1d1d4d1e74b83951d654c969928dfea68b0b9447f53439bd22ec41d08dfea68337a45d883951b914cfe1258c34a67b3b3c1cd8e989497292c4be533b870637426eccdd91b994ce65da83991b954c8699c93211b960df46eb53399b8e37441c08deca62334a41258dc09e6b091c79a8d309deb4c4477a5337849234b280bd007202d292e18c8a4aa66b0794010533385d62892998d29b123949969328488a65b)) (q (ReplayFast.packedGroup 6 0x1d041d68b230a2216e21d6c4d1099a0d9c7a98081076e0eb459d43e988fe152206bc0d7004700b401184d1099a133c1f484bd09ca18a431681b303ba1b142aa853108ce4eba362c02d06ca2d44333839f070a0d9c56c90651669199e016836516a20e4459443e9805a06d425e84e481af0d7c01184d1099a069c0d181ad099e132c5558a970d8a0dbc1b686e9037206d405f80c307d2032445d8a07080a2aec37586ef0dca140c2ba862102420f6c1eb8abf1322026c24f827b273624dc333806901ad1bbe26584cd099e2aac1af92048dd7132c26684cf15560d7c1b392048dd3134426684cb152e0fbc2678aab0d8a0db41af8023076a42f2372c4cd0996133c20b8aaa8d8b132c26684d1152e0fc426584cd099e2aac01681bb08cd151e1da8502896b06ec234440982e212721d8c4b5092900b61d8802d08d60d9426684cb0812151c2418937157a1b9426584cd09a22a5c05f88bb080a01a43628aba8dcb132c26684d107de2a5a2a3c02d0812105495644258c0615bc1ed4409899e132c1d8802d09a22a3c7c68a05099a2aac1b283ef07d6030c063837909ee14c4259901b14aa08fc1158b028763121c25e8481084a4124016901b0c62120423583650c3213440d184cf1526294c534892305e2480418b8623152900b626884cf0762151c1d98365005a1b943748a9309962a3c3188a6908d601e430c81a30c462a5449182f1081248041ca85f7164e0f145ac46e9899e132c2688629151d1b9626784cb09a2151c1d983b1151e0d9403c8487099e13442658a8f0c6229a4235861903462a4c3118923152a0bc42fc9200876312041d8854707661344265848315410ec60118547090200b41b284cb076613441ae83b908d6105449383b1138e452c51882eb1ece10242a488a900c2043422883c701d5152630c81a3035244622a3c425090200b41b2854716ae10942a48b4908b610a459a837d165115261b28079169a10345ae86f3078a0f343638b2915da14448db454789a213342658a970a8e10942358365004624dc2a484cb099a2af41d889d506ba134454b83b50346188455f914b14720bac7b38409117601843178fa314f24bc44c843b180da0ec22a4cabb0aaa101429891b51175151e2418425899a133c2658aab084a18b45564425899e13342658aab0c6229d42688a8d08d60d9430c81a3084a2abc202892f11620bc4311920108122ac403083231f462632212c4cd0996133c3148aaa805b133426784cb005a10942718aaa884b134426784cb095e0ecc54743b185e61022016c3c3005a0f2459584b3099a132c21283b106ca2ca401184850aaa15742988b1d0712089456a4425805a0f0c1e483cb0966138c1b28b2908d6008c03c84d1099a132c54b86e50a8e14c42a484248dcb13342658b2b15ca06a42a9862f157a29e458280d10c4222ec55f80eb0bee24dc03086d585e241022a3c5e70ab513ae2aa853107e10ec659b8aba805b12041ca84b3076200b404a83c1037213ac22d83f089d7133426584b3126e0ec40168095078211ac1b280230876120c2a38abd09d61b16204862f05e229e2204c619034606a47b4402d884e10ec03c85110796102420686f30d8e3dd47bf802d15b91026259854700f214440118af7005e0eac25e84c50906102427543ab89a2133426583aa8a8f0d9403c8b4915f6103437991288a0b0e5456c44eb8aaa14c421244098812032c27584248813162426884cb1efe1b1420444eb8c5e117c1f491ea884b4e3c90a43b18772134426684cb076a0eae2408a9686cb0eac21283b106ca0e4c2758ae50dd20e4c2c584d109962b6c36a83a10dca2b54204805300623e02275c3ab076201e41b283930b16142426884cb07422b545808b0d0ba614142a384eb0e55141610c8b0489d71bac5aa84088757109421b83aa884b0eac212807909d610a45a385a1081a1bb43a09125162513ae03c850906ca162c2fa8b0b0e1a1c3c39887471f0910961d883ab00f20d941c9858b0a122c9c5a685f516421cb458f83a1084a2b521d8c3b1075601e41b28393070e2c745998b4d0ddd0ec61d58393070e10dc58e43ab80f20d941c983ab0a0a13ac1d88b4d073a2d12282c39d164513ae1d5836500f20e745a283c3167610347ad8ada87630e745a743ab873a0e4c59183ab15d60ec41e88b4e876301e41b283931646162c28485f50e5a0f1c59d43ab80f20d941c98b230b161344265842f169e2c2c38486e509d610221b2c3ab06ca0e4c5954365875601e41d88505079a0e4c1c383a1163a2b54018805306ca2c8422d8ae7a28a1c2e1f780bf00ed1b6601d80ae8a0b0eac38583d9076201e41c98ae5163e141436c86f3081a109c590470b872601e41d583b115ca0e1c58e870b15bf0e8456a470b87922c9c26684cb084a2c8420686f10e1612ac0be817916320b0c579442580a6133426784cb08b644448a284f907660fa45558425218e004459643b187560e741d844eb81a22c221d8c39316450eae03c84cd09960e741d583d3079e0f141d88aeb169e2cec28286d90de61c34255840d02f22d1421a8af8876301e426684cb087e10a41d886f1081a2ba45a38b3915ee14140bc86d90e1a12aa1d8c4d1099a133c26586d709d62b9c1d683b101022b7c856915f1f1a406c54b8481151913ae38586d7099a132c2828b3d26ae) (ReplayFast.packedGroup 6 0x1cc61fa8f4b12551c4625390d1212e0fd43b1892b0d621c447c646ad92921cb448f83230e1e250425380bd04e208a4139918b0f4a1ab4488822f05220a244a288eb01de3d141118731127603b404d859d0ade067a356d05b02ae1ab433480ed0136438a398d0c721da444c204472d8e5a3e4c428472d852618bc4a2472b882a4aa2387c62d128a18c494e470587ee24aa335c5710b2d124e35384a702ae416c18e90f30496438a0c1c1dd1282075446e84a703b6247c18f81bf017e0fbc1d483b3127605642f684930e0a1bfc33586bd0eba060c831870d84a2180a384c5a101f243fa0b5c16b083a125a378c08f1f650386521894481b7036c0d080e08dd30cf409686708c7305642528638839f073c14d80b51fa64612373c27b01660372372c1592735155e9b985568d570cc4611468b846e0244960466788f6138231bd38d080e41aa30dc27926410a8607d82a08c333a5c74783871d1915462a685510a05185e91b81bc8bc70f649c483e08bb324541fb891c8a1f143c28585111e61165628585111e55083e177820e8a8f25141768a868a4313dc27885548a0b13048d344af854e0b5a256c4870bd1103631b81f087d30784023814321dd0eb62f2900886e3072c0e7884c85ff4da4608817b186d06a601f8f9e8017078400541a38b42104a06bc16b021501e625381c7212500b60e390108047035c318802d08d6035c03c80230b5e186426881a30352133c240843d090e2a4c534892305e2489403085210a0a06b62988372805b035c011802d035a12bc27281b1086612620d6c023005a110c2688079099a035c3188a6b004616bc30b81a309ca469c0ee8925130a18a43168623114e2a6c54c8a9d05360bc4191834b035a41520b7c16f06e1035e06b84cf0996134403c8a8f004616bc30c81a303524e8417f802d08d6116c21c8483124e2a841d6850500c24894175922314610eb626884cd09962a5c87693a123b6126424a90770dce22a4500906700d22b44567825f15a50bfe265807909a2133c54784cd152e008c21e844306ce0fa206bc4d1099601e42678a8f099a2a5c860846b099601e426884cf151e008c2d78619034606a449380d7154210f48c88521095a28c206bc4cb00f213442678483151d00b603c80d7005a476c1d64269858a0b04185407980f2069e259904880f3008c26681a70b9a01e417f862d0c62103437282690dd600b406b922304461572206c4810dc90bfe26584cd034e01e42678aab004624dc17882eb14f228e43178f7915760af420288bb05a7076c1a6407980f2069c26684cb05fe0b4c55f86250c4229e40d68aba85a70bfc0d385470eae1af43a6869900f213340d181a90996103453c82d3068d103626684cb0c5e15c455d42ff834e151c3a7874500f2008c2d78617099a06a4265840d1576101417f88bb0c4a2afc7fe85ff064a2642206c6210c5e2afc2068a788a8f008c2d786190bb60e742ec440d8e9a1d3c34c87450bfe0b4e1888323062e264452b8f3d25120a741698a3885ff133426584cf1556069c2e680230b12101429f86331176181c05f8b5d06ca14542aa4079834e186c26681a3099e18b4318807914ea2ab40d6853f05221652134c4810866110c206846480f3120403c41ad804616bc30c81a30b16163c3334079a4fa1ba403c84bd274a13941da81b506ca140a0d3c1ad0c62069c37841ad8e121ba401184cd099620ac55e85e30c4e2aec03c8405117602fc1b2854707dd069e384861b0c2e13340d381ad0c5218b43118ac514fa2b0449d82e305da28ec4ec8f792446497414e81eb03ea296c505831705fe0a14355868b04d11bc63788709899a133c2658aab0c522aba378c6f1004613342658abd0bc6178458a839d16211bc626686290c5a2b042408405117a1bbe25e81dd09c91bae37582f105ca2402375c91905d6289a25ac4b507e11ba62df80228dcb13342678a7505e224ba362c171061514861ca83891639141629085051651199e1a5912f0bb1152698f8a808a430e4c56f44ad85d648921b2c36d07e101e601185210a2a00b60168b23073a2ca2016c39307222d42011c02d00460d9403c844f895a4274206c1b309c901e60168365004613442678079095a139431681dd15221014452437182d600821b2c02d0996134403c8365099e2a3c860802286cb132c2688079099e2a3c016836506e249fa1b2c023005a0d942988b510cce0e7c56c803709660fa684e81b721150dc620a802280f301e4011841506e10eb61d68b2306fa2cc21d6c38507222c721b8c023005a0ecc1f583710cce14c488780d686e3008c1d983eb005a0d941b88b510a62015a1b8c02307660e7c1f58023076601e41b2805706be14c41b883ef15b2030c01b904a80f3008c1d9807881af035c591839515ad035e1cf839115a901e69568023805a035c01184cd09960d942678aab1ee228e403c8abd075a00b406b844f089a0f0c20643ad899a132c086893705d60fa203cc02d01ae133426584cf00462aac23284d1152e20ac03c83ad081a15241e1844c8a9301041db8f52881b133426584cf00462aac2688a9701ae00b423281bb07dd0eb62658023099a0e4406b802d099e2aac49b8f71147218ac53c82e3161901e601184cd0996035c01684cf155611942e684d1152e20ac03c8b450b42103437886ed0dae)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc3c092d1100d067e1ae835f2559058e24384bd157d01ae1ad835d07d5019e1f1806702c63e4c409819f0b2611dc4078aa1100e13d427f835b06ba0cdc2bf857100d5067e2c983e300ce058c7c9881308ee203c3d884f509fe0d641ae835f0812202c252857f0ae20f6c04d819f0d5f07043cc459380ce058c1f18f9310260c943d8447787c6019c0b18f9310261ec4192816300ce0f8c7c987b10c5a20340e3900d0452204c1ac835d06be11dc82f86af0e2a1fe43328409101643448be856f24f511de0338f930c5a203455092bc87cb170455687be87c7189455784c302c61ec4311880d06a22a8440381590946071c2b784d106b20d6c1af83f51582136c38f83e30af6203c2c0859308ee2c9476d83e506d619c4249d28b101111de1fa84a306b63bda1f1c4a306ba3c221a8c35906ba0a6626183d682c7157c033406b9d463aac1f18eb480cf058c55d874f00ce18bc2498aa105321aac3d987bb06a201ac3d4435195421ecc1ff86310f72238431587bc85331aac3c840678e9e058c55d84930eee2a841ad835f0efe4354828862f05321f3c412862b00ce04bc41c863108ee0bcc4198ab11fe50a665508299102a1f24315835110390a6603586ab0f5101ae0e48299016a1604035477f8d561eb23bbc74f0f221aac0b1474f82c61d3c3178175003a004c05784f509fe15fc96d474f8c4a058a2f8c35b06be04b409785418fe212e686a88228927124c31887888927124c317878a8927124c315878c89271d3c3bf833b093e1aac3bb81c715421e0c1fd84df0e2a1d14332871b0e26160426885410ef241443be84930b921e3c39284b90be21e1a3a7c49f0d561ddc0e38aa10f060fec26f871b0b02134456e85410ef241443a7877c8a8315041468fe695bb0d7c1ae84090f0e17b4312878e95b700641ac801306b601dc5f44ad98eee2a343c34abb82c61aac55d4acf890649f2556caad106d20b641984a310592afe1ac835f0b861122558c3fd080e206a3dac7ad21aa1ed2556c4a310610d462a08350954b0d741af849494eb18942bf45c18b821294253882a8b831ee425087b687bf0d6c1af85c90b8e1fa486a880882c72ab4316880d06ba0d6455f87811542201c1fe8acf07be007400980af02c6204c04d8aa1100e02d41ac835f1562487c40885c10c2206342284163951a202c560809b1542201c1fe81d1016a0d641af8aa5094217b477f871900c2192c56c816314ea424c0c685af08a12b661ac835b1e020e0c7774acf83a20d641af856f0af6204c55287150e8a2b3c3d88a8d101612842f685fd15af16bc56ac12308a12b3e2538ace954b417c8748aa495a72a344054abf9542201c3c08aad0c5a20341fe849f157e15bc2bd8813159e2b4626287b0959f074426f87150cca0d741af939b26da055424e880a957f131455f416384a6093c0b14abf893e2afa560c47b0f312afe3d88aa1100e1e04556862d101a0ff40e880b5003a0d64009835b06ba0d7c057809d0c4e204481784df0e2a1c64332864b200a058c3fc8409101645f41278c7918e12aee00e835900260d7405783d8955b203c3c08293155912c62588a8c955b1e045568ab180d21e62556c781101e2a8440383ff016a2ab440681d101be192c38c8f8f27192ab655088070b020ffc05a8aad01be192432686db0e7a400c8bb880910221216242927c955f0ec44054aad83921e621d8c35d06be0ec225dc4bb15192aae3fc85ed0812202a552c80b151a1ec2550c35b06ba03241f94a9d836e06cc0ca4a9781560662549c57b06b24a52547d0e71f164e52546c167211d29d61ac835b1d2a3a7c1c18bda94d71e0413d87d894d30a3c13c877a94cb074c18b90d094b7058c821826694af18b49be416182c2046c0ca41d783ae0cc40ca469f839a1db434f924094ab0bcc177892094a7130c2284a3b8a36263251cc2a505b5289e0e681d31239282e25381c72055025604a83c0940b014c8b74a018966422a4eac47d025a0bac8674855a48e21524cfc31f10c526464e189bb062e27924c6c5030ad209c24b9c1dd09ca0f5407649458ad2403249bd0cd126e25cc1918a64926f0c544cf465d8b9604bc32e9038926712e424c43bf81860efa497c1b504e1249e493859119dd249e771858f1de122867968f28852f4dfc4938299052e2282493c8c7052a2a1a491d37524264dda488cf3b181924261858236920f0b142f449019e5222f61288c88914b15a445248b1a2760a8a454c21f03d1229e2d182a2914b457c11c809104e50efe1df83ee8ea715a48c1474f867a172439247318622307c3a98f348e5b383c622824b1a6513e629181e889e713e427985548e231964002466d825a19b4920470f894a067a356c23701864ea2211ca2f05e224220c1c183084625120c1c6210e5a247c0c1828f10a1060e0c188dd0abf02f480f41838846060c4a244238e5a4a720c1c6ad03662524396891f06461c3c4a084a7017a09c4114827323161e9421181f9030603ac04d87110e6224ec0cf855f21ba15bc488846b154a08c4281928d12611c4648f8323030603ac04d80bd04e208a482f87150d02096405e82730ade08842ce44238e5a247c14488ea830706cc05e8271045209cc3d281f50446241c2ce856f0e2224ec398905f0d5e1c5c48881830df608bc49593a11e8a40ec499842308d1) (ReplayFast.packedGroup 6 0x18062ed90cb0b920f8a07dc44b0eaa1d5c38d86bd231e0d1c95383151009000e07d86010b4e000a309c53f0fe517ae1ad835f0f9643543e1449186b60d7c2e385c90f69000e2d7801d09fe17ac248806702c60b14160823b00060c243a445eb89a60d741af85c080070d641ae835f0f5217bc2f685eb092a1ff441787b70f3e0c9c302810f1d2a3aa475d800308251246225835d06be074c1908ffb21261c5438f85ed0e8a1af424a84910f3d180607d85af098a0434225835906ba2a3430084a1105e1e7c0e68781064249a417886b70d6a1d443a283d70bb615bc30985fe8f032a34250806702c61f7419881d7033206e40b2809b01561ff41ef822b04f6296c79f88168c03043422586011ff613740b181d1039a0cc454b87748c032a3438a871f0e8a1af43cc81cd0922058c0eb81650f0e15c43c08601063618bc4004491864249a4248882e8f332a343cf85ed0c020c6c190879702c605940eb40fb8b4e03ec0918799151a16bc00e84ff0f621284417879f039a1f3c178806702c61f7419881d702ca1ff4115823b19351f3e225835b06be446c4d2882121aa1fba3d8c2c519ad1e6654685af0896007427f831b0642019c0b1823b03ae05943fe87970bda12840e68c9d09ba092497987148b4f112c21c804a81f716bc269835f0b2e11043cc8311057a2a941f28ceb197603ec3d485ed227a169a3d4c44b00f2424c0e687908f33134c1ae835f0f32335c2e0c4950b811e662d784d308962a941f283250f221edc0e685ed09ba1c543a285fd049e32c23a4c32506361eba2cbc04b0897165c235835906be1124163844a8cf31f7c14288328b2f165c23685970e9219e22cbc4bd0e92165c41147878bfa1e062f785ed0ff91dde1ce8edc8ec70ce419f80670fbd1d762c085830e9f206455087de8e9311ac93e46798a0213d427f84fb0cf11a3e26284c30f7d19e623d879c8b2f11d43d045958b06206a295c7fb08122082248c5ed0c0108b628885a305421a5c3a485b88097124433c868f00963f7416185970e9e14aa025c68f0cf2012c35491ab092216547f6821f06b60d7c7908efd1a3e14bc116468f89221a3c1618fdc8d1f1d7434787628ebb12443ae8d908ec71244710875d857e3f72347c67909ea007427f824f04820d0c0338163047618bc312857f1b0119e635491ab06b20d6c7be449180961aa48d5835b092239f41c08e5889230b147f682090d5246ac1ad85970cf214ac166874f05423bf43478f57092114ae3548fed043e007467d8d11049e09041a18d210a5633ca3a7c04b0a1614b41164679858a0b0400e8d911c42093c12083431c5614ac69a422d859a08b22cbc01d06be37cc75c824f04820d0c7918d7b0a57019c856422d83c23fb4104801d09fe0d3c1ad85a905421a3c3498f5709da12440f7822d04ba08ec6b5404b8d523fb410f820923560d641ad835f1db23b9c7748e491a3614ac02585970582389416682a10cf207ca2cbc6a906b239248d58ee91b920d6c77685e90ba63f74161859710721644936472781364b6a357d26d06fa0e4c77e459786b2165c74946a986b20d6c5f3461d8686178e31581628b2f18bc1a181628b271f2c1b587c889a3088410244c1854a0b6225fc4951061124e246910c892314bc98343e7858a0b1c0cc43e38fee435441443df893e129c2508ad882c71304406835b07be0d74968880707ea019c3ec80b70b0e2b04265816310260cfc1af83b107c6115c40587b10946071c26d87130db618f41f3836b0925115e1d8801d06b2132405585e287c7058c40983b110160f7c0aa815902be1ec43fc84c9065e065a1efc4d102c6204c25f8aa51016115c04d806707c63ce440787d90f0202cc00e84ff03a20f7c85180dd094619243d886891f6208ec1158490897f115c04d83e3101e1e0403387d9093e12fc851880c88af115c268c80d0983058c3118812897f058c25f881288af115c3c0806707c6203c1ef81d10fb2127c8358fa8892342ac3fc44578f020f7c0e880670fb20f8c40785831e724b842b78ac120010f8e0b1881306b20d742bd83db02c6204c009801d07c6132405743e382c62a4c40943518af60d420cec5c50c21058e260819d07c620340b187b1093e128456943df87fa01ac403419d87c6203403387d907be1e0405981d109be1c64325819d0136115a1efc3df033b06742b792da88af29ac06e43df82c602ac3d8419d87c620340b187b10eee019c3ec833f0b2613042688a8d101612842cb83df10222b3c404861d0bfa1d8c38d86b109be13640ce84570921187626881630f620d641af8ad68b2f132c1ac835f0e4a1c8c38d875d09b217f423585af089113460b18ad089830f8c406806b257906ae18d81aa88ef0744203859687c7058c3d885f30982295a0b1c77700ce1f6419f816310220f7c2c9874f101a0f8c23b87270d52417223bc4cd09a2202c8c4880687c71abc3bb835f06ba1fe4204880b02b2058c40883df00ce1f6419f8593099a18741f186710f0e11dc404478786b60d7c86a87e9025a1e623bbc35d06be17bc555474f8b26058c40883df00ce1f6419f835d06be132c0e384a715821374389871b0e4a43dc555459380ce1f641ad835d0b0e0fac403416387c6058c406819f10162b04567880900ce1f6419f875f08ef04bc3cc43e380ce1f641ad835d0166)) (q (ReplayFast.packedGroup 6 0xe00180fb00c6188c41a406381f60d443c6844b00c64a44035406381f601ac38c864b01f6057403387e30f4a0d443c681c90006112c1fe815b0dce027441c809b0f7a15ec031415d83e203ec0ae806b80d620720aec0fb06a21e3405a81af106a0ff419c834101f61e9400183b1105e112c1ad835f23c61fd486a815d104e30c43de435181f6112c0d7883506a20f8c3f18067068211248f1842506c5112607d81af106a0f8c3f181f100cd109607d81af106a0f8c3f1806706821fd40fa8fe487c70d4407d87a5039a112c1f1816325ea07c413c8fd886a303ec001835b06ba4b4440e83fb06a220e21f1c625000507c607d8003063e05743de411380d21df207dc0fb06a2000a07dc35b06be07c486a81af01f6000c1ae91a107d62b6c13183b10896044c8f984d90f3e128c22b87908227132c1d8835906b60d741af87170e26197c5f4806107c61e7c3ca81130f461e6c19e853f0b023c34785848f0e450f8e1d8835d06be27543f786131e1a3c2c24684c31e2d08568ba92f481f70854001844b06b60d7c07d882321aa1fc43d082eb0c4220cc0ae87b9250a1e840e0835b06be43543f8812d0006112c1ac814d021a1714529426387ea100440d421588aa07c600185c5035e000c1ac835f0986122422441af8c46000a0cfc6ed0e824d320c0c33b067e1f5a0aec4c706b20d7c2e28ad482b7074431b414b80f62fa2089c50109ea13fc27d835b06be171c2e4879d21aa1e52031c35906ba485a025c35906b64c82022c5870dbd000e0018063008a1ee402584bb1055012e00180450f4220d403187b9024620dc1ac835d06be13140358451103216bc1ec804b01561e243d0801900260d741af807700d20fe45fa848d17f1012e2f684cd0be21d8c1ac835d07b20f5c055856f0f1217f402581c90ec21d94338816302aa075a07dc35b06be171c2e4854081eb133c266882080c7000c0318045106d018e00180450f4220d407d878901ea1f7c0878819016e161c031410f86b60d7496840f581f61e240e085f10896019c19182f101ea410435d86b300c219a43538067064605d41ae835f201a08a4075905b01361ffc20483e5201e20aa07dc5f10896012c031806b1032161c3ef806706460bc4034904081eb0bc476f406386ba0d7c03192ad1055018e0e085f10ec60d6c1af84cd0bda05640d789b70e4a1fc42e384b8809702d4059874e808b12f452b4003809603ec022800300c603d403381630896129c0e384dd0e261a9c0cf882f0fba043c086811320ba1ff2089c32702261fbc34f829d0591044e19382a50591043e22584a7038e137438a8665021e1ff4193801d09fe0d3411d81b10619043e18e8fde81eb112c25381c709ba1c54332835906ba0d7c92382f1105e1024259880302261142031c44b094e071c26e871f0d7a1c543a285ed02b2018c0b1832320c61c347ca406380c60c44253844b038e137438a87450bda180c2b781590e4e3e52031c34100ce05642f6844b094e071c26e87150e8a007427f832504763e543018251049634a2025c44b01f6011425381c709ba1c54332800301ea1e7c2f6815900961dd403193932466058c18882d280c70c9422581c700c63e5207ac35906ba0d7c20484b30f2e114418e8157021a0602031c09b0896129c0e384dd0e2a1d141ac835d02ee1092025c4a70896071c26e87150cca1b92022c00306b20d7c02280f50f210116001835906be011407a87bc808b073407d800309a6112c1ac835d06be011432f871709ba127c22881230b81011607d8003008a0d6c1af90d509a6112c244804a808b0114175877f0fe901160e6844b06b20d7c0318451093e137438b8751008a275426287ac80c7112c0868123029a04b43d64045839a132c225834f06b20d7c34d804500c6043c09685c9248248b416a814d0bb6078c07b8509042a14b4023810d004e3dcc2288651093e19dc078867509ba46640ad87130b0a43da087c35906be1eb407ac123098a1142031c5a50b62176a022c69b089607341ac835b06be01140a6812d0f5a048c66e838319c1011622581cd09960d3c1ac835f021a009c228849f09ba1c4c38f804501ea045c32880f10296043c0af815d02b61dcc031863482b7172492088a70bb5052e1a7835d06be102425b87af0ee21eb40ad915705a9011637f849f004e112c1ae835f1ede043c20484b70f5e12443d690f70bba490437482d504c614a407b8045042a07c408b86590cf9043e225835906b60d7c3f7922d071e0e6c76b40fb81f61a3c1ae835f021e05640ab883108122012087c44b0f4e073441e80fb093e137438b87510d36197c001835906b60d7c0a5810d021e3f741f1845521aa1fdc175924113aa4e9c29e86010b460e3c1cd85bb1dae195c3a043e389a612220a5c44b039a127c26e87150cca1c5c32f83e3029a052c8bd82eb00c20c443fb86a908760b241528319100903ee3d383e3107a073400184d308960d641ad835f0892114408681230f7e03ec38b865f029a0bac9a587f687c70d6c1af812f025a0f8a07dc44b06ba0d7c25f400388960d641ae85af00061e9c41e80fb098a169c1ec80ab0f1e01ac948881e8b4f1c5c3a8860105e21aac0b140fb800620f43d385af0f7e169c07d81630c5e4df225fd18f097d1806225835b06be180207dc1cd08960d6c1af82f101f6) (ReplayFast.packedGroup 6 0x2a84025406783763cfc1ad835f21aa012e7e8800b06b6019c02587930ef2164c035404b80160d6c14a87850eea012c3c140679fa2056a009c01f0032004c03d80eb09ea3e62025c06d0095007e001801f00cd021e1ac924280d701a45e0406783e21e8c0e5800b08960d6c1ae84491066019c40d8aa10fc209e41a586bb0e36138496884030f15019e1fa81f10016112c97a91e306260c7c22b880080970dac5e0401f8aa6002c1ac835b2485002e1ef84f5001613ec2ac801906b2004c1ad814a801707c4005804b00ce01ac04380b506421e840f8801f08960d6c1ae81d3262a4b4413140b580161e9a043c06b0169019e001801906b2004c1ad808700ce021c05ac04b09ea13fc2bf801f001600641ac801306b601dc3d387a30ae23762043c003090a012c0f8801f0016140427a84ff09f6043c3cd879d0f4e0c8403587a307ee16042b88fab20621cf40d086e080d7007c001835906b6154c990406780ee03ea025c61f0005007e00185e30006002c14886270f45002e00186290896007c00180670016037c0e684010c56058c17187e7052201aa005c0670b12112c005801f00060b2c0d7816303960bb402587cd0bd61f14200861f09c21f4c38983170bde043c35386db262a3f2413f90192005012e033800b035e058c0e5800300960d6c00f8359010e1004089861f250203d405a861d13a5044e0058067003e012c0d781630396021c29c80f58896100427087190e72007427f823d21020a4498a85990626160c3eb4087835e058c3ff875d010e03d429c83130522401c7a340f58b120d641ad92810cf2274a033c003035e019c313883280cf07341ad80670596002c00f844b003a13fc0b182ed01ea17ac8da8fc9008a1f0411e900c81eb0734001862706b60d7c86a88250896007427f835d047a42043f0804525a2206a033c04b00060d641ad81af02c60b8c07a806681f7154c5f440df80061fc417185e2816b112c98a82850fae1f942f7844b262a0a142c6902b14ca41e424f87dd151a1eaa043c35b06ba0fdc20092d11031012e009801900f6000c315816305c6007c1ef8225009501ae18993148097004c00c807b003a13fc11e80030c56058c025829104f21fcc84087e080cf0b8c17687c280173fb400f800b00ce0b8c0359051022501ae03590510fcd01ae03381cb06722a8482887eb0efa02d41fc806b051e037a005c15f01f6006400980770302007400f84ff047e112c35480030bca154c1a7835906b60d741af822105b20afc3158f3917222ea45d78ba717562ee45c48b7b0b42144401780870aca14bc07c800a8303000c00c801300ee0d641ad89d314d2178a0afc15f00d21dea0afc019002601dc03483df0f1609f40adc35906b64cea097c39b1ad903ee0f8801f03020064009807700060d641ad82e30fce044c3be87d506a201ac35f840501eb2fa42a987f280d7072c001844b0c92192c38c90e70fe212143f684cf025e18f40af81570fde12c43d6401f83e20b8c03580f5003e1df407d87d502b61fc40898403243a3d5435f415b8006007c00c844b002601dc24386a881f7000c55087eb01f6189c3f940fb8efa072c225829b07fe03ec3f892910e32192c08980de81f71df41ff8003090a1fb4089836b039d007e1af835d081207c417180f50fde1334176806b03960ce4001801f0032043c3f580fb017a0f7c3f9815b0fe212140ee813d0fda06f4097900302aa1b8a0adc1f105c603d408787eb05da03ec1ef87f303960f8a07dc7c300060d641ad87d501f60d8c3f940fb821e1fac0e58003089603ec31487f081f70a142c383fb20021384389871f0d121af413382491e8d03d603581f106720d7c1ae840906b628e41528127036e06ec16c8fed03ea03d422483f304ca112c40b88190ebe1eca07ac00303e201ac7f68629054a0b640fa835b06be43540e5835d08120be422580f50fba20ac022815a81eb4adc15282d903ea28e40db812706be0d74204835b21aa03d40e580fb0fbe20dc13287b904f21092132c01d09fe099207dd2b71472049c0e5833906be0d74204844b0ebe115c97a84dd093e128407d83e488af0a9416c81f5147206dc38f86bd003a13fc11d830706220cac85482790f5509961958264884b0ce40ac913284cb08ec183406b83e20bb4171806b1542099405a87eb0f9207d4260426584ca07c417184250fe211263148002884b09940f882e3039601ac3be83df0fe62a843f583e387ee199c38f86bd0abe461c3d643df8c4e000a132c1f105c60bb4035801314720a9416c81f50ef2451c8f8406b86a2099495b806a84cb02c41ad835d016602d41f987da80d7000c132862700d50d8e2a9861a80d702c41ad835d00d60f7c3bd83f306c50f7e001810f06c618a43ef4363800602dc314881884cb1f943c780b7021e207a035c35104ca01ac3f080b7021e206a132c34108963ce41ef8fdb06224ad2035c35106be0d7420482650fba1284087806b0fb60fec148844b1ff61c6439c8faa84cb02dc142858306be0d74204844b14720a940db82d903d6043c40b84a11ff63f6c38983110d120c1c114826486a31f5405980b70efa043c3f541f182c606be315800282bb160491d415b86ba0d7c29540fb86b20d741ec80ab14ae1e3c201883680d701ac2ca87da80d716042c387e080c70c847fd8f33212d))) (q (q (ReplayFast.packedGroup 6 0x21ea392c1db01d91c8e2e98c688563459c04684f7056208da390cf77213d1c4631593908e032e5416987011aa51c36029888c8e0b27f413e8a8685630084103816905620c2a380c149247d1bfe935928e8dfb17d42fd8dc28df318bc19b404d809a494a2c6d2d911663c5c78c858d1bd51bce2c090168dd33ddc05746e585564b1401046e387ea1b8486e86eb15351b86089897885cb0b9485946df8a96140a34fc4010d3d18d60a386348dbb00dc214848908d247f483d80768daf044c24840e19486440c07046b385ca038438283f70d5329c41718a3485cb0b94354925726611aa691782f107ee23fa34fc3f51465178e24085e28d37304c1e88cc88d1f10fc2148cc48cf3028c19e464f8c9e3efa33ac5530ce318a445545d9844a3ed2172c2eb05ca176230ecd9f19ea36b40f0852f1b5e18746d4466f9bfa17d47014667a34a128425f4663915a2114202925714862472301cdd319f614bc301465784764e7411d84f70c4e156232acfd707b9193e87691548c930c8c323c647154e1004551404593f629bc0228a768c8f0fdc1fa8ac88c7b0fdc4c3463988ea2ada25fc4bf0c6f100c9764635859a1d6a30ecda10012369230dc0f902f200ac2b28651022d184e2d0912c8c0738046f98ddf19f637f470181e1001314342b18355091a168439084ed0dae1bcc004460181da46cc085835a8bfb05a401045f194c211e47e545eb90d60fe420189c68bc713940d984668bbb3be493645dba1424cea2e4c40125e9085623d84030429171e18993168b83170420083f710da46d44e345c193b621bc1fa91b51391136e0ac8325094a425c8108f6e891708bc13840838b823b1421f8e3f0106336a209c5a109b5020e0418bdf087a10a421b8ed31d7e3b2c2d0848b18ce025c32c87470825122e0418bdf087a3b4c2148ebf0b4210dc76583c71d5644b43768741082744948d58ece812f00ac0bc8f728107171c32886550ca61bb43238641087a10a421b8ed31d7e3b2c07c85a108260d5c896848b08aa3aac1e38eb518ce033c04191271ab2345c2b5809722aa41fc858823a8b8f009c0a18429022a03e475f45c18b823b3c8d58bdf073e3ad22e0c39d1d6916ee01a84f88b730fbc7c6926e88c316fc23045b188fa48b47b289d480f317bc18e80788b4f3e3483a45a580b60dda2cccc1d043e2daa041c027019e020a028c051044640a22cbc52f0ce916562d182cd23823d7c8924593a5060ce2237c84d109611bc42845858e221d1a0cfc19f225915967ae86ed224515467ba86c101e203dc2d191c10a223dd489b86c705d6442a268c53309a115060558b8a875f14cc2ac4009875e00240d1453d90c62174250885e8a5714fc2a189508a53142c0178f7e897f2a8c1fc88c486770cec05b866f209d075e09181d6890b074c25f4317a1a6234418b88d28263059c09883670909140e2ba8579067114060c4807e89ff00c4446802101ca4b1227dc1430e1113d67bd90f889b703e41ab44d9813a429206ec1d101b912c625284b0899f19949cd44cd84564b2482e44cb8a2615fa02dc05b2335131e252936c897f0a4481844bb83aa02ac2628425032512e604b856b047512de0638020896305647b787011dbd001e9018f8d2741000600080070229104e07c8412895f302477583951e25017e299853100be0082248c96311a625f44708980881343b41e58408891f0724034864f22ed1216262816702620ecc05683d88007000c4c64461800628ea22bc0032121112e001855082df000c0b7444980064e02053c003014d1096001907087ff000c9cb43e5800640fa1f1c00324610f7e001914c8763000c8a5437180064cd21b1c003242104ae001812a86bf000c770435d80064b521adc00321d50d660018fd486a3000c7cb434f80063d421a2c0031ea50cf60018f448043000c01043398006140a17fd251241d0a561ec842909290a160e5834484ff11847e24265838e41e2131c1c71f2908fe14d903683e3073433341cf864618e200fc46d003d06be2418c068343074c1b84133826612ba011c023160d06060118b0e82c7008c5a1415f80063fba0adc33d136d053694d92ce8297074477f412983c604a2098c4b32099044e1a08968808b11b4022410f8806411a07dc1c10ed903d617190f481bf008c58d40b59b1e0bec69640878a66088c7e7406d88b641fa035c48308cd019e5f3806b00ce0e441bf8bec80d7019c5f1838517c9019e1c6839f07323b52025c2ff1fd1007662e8eb102f2334a009c143028e2ec2005c00b17a20e3c74b400b87060e045ee40039fda000c005835906b6056c11293648007004c00182910bc500660e884070fa1004e1ad800b010e000c7f685970026002c2258019003a13fc1ac84fb06b60d7c2a985e50096390c5678487104a20cc1b5881b15421f841038d0700ce114424f823b1a72097c8ae85e280cf000c7f685530b2e121c419804b00160d6421d81231c961eec41684a7076220ea025c0031fda154c00987f30b2e179400585cd08960d6c1ae835f159e121c41288330f46172c09881cd0096394c7308e570cba40e42d08511072a1bf437c85b90cc61c4c3a0814d09b61bb4896404b8026000c7f685530fe62b3c41281310b2e1e8c243883300160e0c1be91ec803f161c36e4013803e07c41ad835f21aa004c03382dd1fd6) (ReplayFast.packedGroup 6 0x1efc05180ab06be1e1a3dfc36306191e1e7e591050f060c944b142b184820f4c0fa90af0f2a1edc1a182d3247e0ac405183cd067a04cc3c386290f7a4b448378d691aed1ef630f93731f66472a3dbcd391a860e4c69e4795844e0ac60fa879505621e6c3a442b18f2a167415847ab9e0647945f5838117e50ac61698795043e07d483b82a70146150415881fb0f560afc3ed87d28f5748fc12787ab0f1a1e2c1a187e08563079415887a386e21e3c15587d2854f445c83f93a100ba3de457882a706e11e5610f824103ea07941e990af079a04bc88b907f00ba1e540da880c8f371aac312862f0f4504be5cb879b025e2e623cdc38107062e723bcc80d17d23ecc961476187a60f347d9877883eb07d413980c51fca11860f28077044d07d60fa8461043e1d843f2879f03d61edc041825118ca0e3c1d18c5b18c241fc21e843f09061e6a3dbc1f508c2087c3b0875d8fca4cf4128875d18c91d860fa8461049e093410f8b770ec232423b9cb77238a32423b0c3a1190511860fa859d08c1122e85b936288c307dc8d78371043e0794230848b201a41f413880af274206d40b083d10015122e0fb821f03f21184135848b1f7e09ac1f793a10b3316645ee881317a916662cc8ea107123aca2ccc8131021118610f81f50482093c2308d8720fa2e7c9d0923488c3093c0fb91af06e207e410f81f503ca09ac2458fbf0f9a0f4408e83ef27421eac1a18461084a02ac0ca81d91e35118603f8f930d1a41bc77d41f583ea09cc13781b9114a0794872845683eb087c3b0846104e21ef43e587990f6e18bc0fa81eb0c42189c3df88450faa03343e1446183ee07e410f81eb0f7a079c13585690916000c7df87cd079e16e423093a10ee6166440582c90b5620544098ea107122f7240aceb11d4a334c30d8eac90270e1c1d08bd290170afc97145998b3231941d08c5c8ee71ef498187610af61edc317821f0f7e1dca3e6c1f904d607dc245821f1f7e20323dbc21f0f7a03aa3b0c1e50fae1d843b1c625069a1f24497476183ea087c3de81e50ec6403483e82710f321f340dc815f0f5e1eb4338811d0f6e334c0a187d48017002c3b08e8c8ec707dc0fc821f0f7a079c13585690f92122c3b187b91f7e202c49183ef2742188c455880f049a3acc5ea8811871e3a72407d255189920361f787789017087c07547bd83ca1ef47f2827308ae202c3b447bda35e07940fc81f70f7a0dc48068271015e202e0da83d502c120261228d56900f26e44d4894f13b63d244f1480582360d6a3f8c7f10236115a401c7fb0ff920066668bcd028a39fa3c3c3430f0e290a3ffce411c7a174471c47fd91220c6c45147fb851e09ec4f7831b13fd1fd607491cc8fe309cc22b81b521910a063d1809b015e01fc186870f1a8a1fb43fd80d504f60a4c50b895d13e2283c47a8157094e11f4140470f81361e8c2b783d5210a1fd438787f08ff71fcc13e884305d621d211ac2350b251fe61b890e5046d1fde6ab82451d9d1fd63d187f304fa1c3c2b888848fe7218444988c111923d2444047f184f6285c4ae84c714111e8e3d187f104f6285c192895c8fe3218419288c88fdf09cc062826f01220dc43de81330f5a1e7a3f6cbdf048a2e523f5cd49048a3a623f4cb8d1a0a052468847e784e6115c0dd8091205a08f23f2cbdf04a22daa3b4c03b0ed11f8e44582e3113d1dc61a1877105261f864bf83250c3e2a223efccf1048a345a3eecc1d04a2345a3edc08d12111f6604580ae8f3b1e746a947d784e6115c0dc826f0f92229415588d68fab2e541218b6a8fa70c1c3c7c78f05224cba3cdc7230f36060a3e8ca4f06362a2a3e7d25501aa2dd42e98b788f9b1f2c13887c909924c123e5c1b9036a0ffc0c847c98a3e456a3e2c251019a2f7a3e1c59901aa3172245c48b0f020dc23e0c771051e09ec4ff832512ad1efe317821f048209341a187710f7e2d9406a8c288f7f07dc0fc862d0c4e1674317826b0f7a122c844873f1f964b4c1fe846124a91ef63da83708ee709346268fbb0ee31dcc3b847bb858209a416d91148f3f1e7c127824d18a91c8e3918c648f73187c2bf47b7848209341a18c2f185216443c247998f3209041268c208f6b457c3c0c1690f011ebe3d7829124991ece0a4814319d91ec65bf814717b11ebe424829312391eb6070829310891eae7388e5f07122f323d4c14319a91e9e42282f10f4b0bac13d89e68e1f0a4c13e8857110a1c3c43e47a3852609f442b832511091e86157810a8f3f311c1288e3e8f3b090c630479b8b32050c60a4799988e090c69b4797972a050c64d479582764b141ac479381c20a443c34791828622ca3c7c78504fa1e3a3c2c78512fd1e3e4f7831912ad1e1e382827d0f0d1e365ff814319cd1e2e2ce923f01c21e26148827d14f627f43c3c2eb13cd1e1618c830d14991e0e17588cf06324b7a3c0c2310b27079c2c9477f840a10941a781bc8efb4bac1fa88968ef706e40da81948ef34e845f447658eca0a2414587708eeb06d40b047738642267a3b8c85b064a228a2b5c59101aa227a204c08d0ad63efc20483c08edb4e841394765a38e0c7c19089528ec7146c303857e81eb03d444547619d420e6c5e9475fa39231723aec39b18b11d6e74e8bd507063a3a3abc6250e391d3e7b1834c8e9316745c54739806e4192393c89704f2)) (q (ReplayFast.packedGroup 6 0x44fa0face35177a0e5471740df811646ac0f3822123e20b7483b82d31fca0f3485780df07a615bc05183d5015607d4033923f0a621fa49c88fb306e61ee493f85770816126c158870104be0ad41489326856b255c4fb84db13fd0ac671a8bbd073e38e20fac5e7044246ac9c8853126e64b3431183710b8a42dc08e845081bf022c11080df01fe18bc2a581f50dbe15ec3e092590f2907d60f2826d04de1ed422b40ff811608840f287d701fe2e2a06fc08b2356037c1108fe5215e41dc186855305a609041e981e501461b7c055857b056a05cc1a1878682e72e4c69e83951a71037e04582211fca42bc16991ab20ee037c05d80ef061a07543c740df811646ac83b82211fca42bc16980a301561e8a045c0df011605cc0fa82b08a4f1e4c911848885633d0c25c82b101060f74128843718ca31741ce8c6085633d0c25c83da846b06dc1b1868a82e7037c127808b049a32440fa8f430972320c1c9839d18e2322c083c43707b9037e06f808b020e149c158879903ea14a40b98b8b0c4e220c2e985d70f3a10f439182431ab505ce04581070a4e14a406f823503ca18c47bb80770c56014c97f86dd0f39037e11a82d30116041c29382b10ade087c0fa81e5236641ec29483cf078a4c0c2cc813302d604740b986270af618b47d980df058210cc0854599867a0d6c04c41738a520f141e7907b05621e64099816b023a1e4c3de85c3035e05cc1648fa1070e1662294c2b10a521d7c1c982431a9d149e04581070f3207d4120824d185e149c3cd8b8b1852189c1c9839d1106309461585d3087a30ca2c9c97f06322932293c2d301160904083824d185e1e641a191b3185216441c9839d184a30ac1e7843d087e4c0c6168c33181e1e140bd85f90ba6189c2bd89a0820f08d40fa90ad020e3dda130c7ff04c23b442ea8ec284c3174c2eb8ec6820f1d2411a82d303ea42b404985690472164c293821f0982024400a84b90ade022c10480ed230207543dd85891f66189c2bd853704d20c2c1ba82bf020e0f3c39580df18ca38f47598ec919b217fc3ea88b302f20bac4b140df81be1f7c2ff8261003a1b5a2ffc27911de173e4f682e311ed098693987d5067e441437585d30b9e17b468c85ff04c23daa3efce35188e38cc65e8e3b073a186c71c84291c6d041e22a81071d2e3acc7688cd907223dd476186c108b61bb42098ebc820f47540838e8f1d360e742e985091d261ca422d85a11d21041e1c981070a163adc22d85d31d5a1684394475f8ebe31923ddd0ad012203b40ea91810ad208e404984b90f92235c1f782bf0f760f3c30f87931c6a38f46238cbd1c76164483787cd82f209e44ae47bb8c120f623a4c1f5215a024c2b482390b26022c11a821f05a61d24048918109723ecc12684c1002a189c07681d50af614dc134830b06ea0afc3dd83cf0fbe0d0c3e687f98faa441419292b10dc11f7e1268c1318a2315c0bd85f912be09e44c147bb88aa09343dd8c9318de320460d83911eea3224360845b0dda104c64347bb849a1eec1a187cd072631cc2e987d59506247c1fa86a88f9b203c36b832515151eee626839318911d262b48239098242b4048809309721f248c08fc311ae0afc12683ef0e920f3c30f879318263144626817b21c24b1a3a4c4c307b108d60fa87cd046a1d240fa808b046a3d0c3e6834d0c5e1e6c113879f0c5606c40d987bb05fe1c8c12880830eb908d604581f50fbe1f54856809304691f563ea82b107420e6c1d185290f3a0f3c1e2843f0852166640a8c5c846b07d48568569047208d43ef85990a6a089a3efc7cd03ea1e6c5c5808b0af61f4e98187c08f9b022c07547b78faa0ac41cd85288e1f2d94612839b185d14a662c82431a910ac663282431aad05ce62d82431a95022e0fa81e501160ac40b985290e911c3604687f88da7091475146198bea4412294c6ab0dd10a060f281e70c621aac312834d0c5e01fc05787d90c5606fc0d9808f0ada0bfc1ef82808563022c15881f502e6087c07280e30f9a46ec3ef81e10fee14b41c9839d0fd60f441e380830146091419e8d4d1aaa354c863843d1aa200246ad44938fda1fac99e839b101105ce15881f50b320a9c113408b8562022c3db83d30e1a1862083c39707263aba07fd0af03ca18c43558625069a18bc05787d9037e0c34387408b85a607d485783d30562026c0f287b7043e039407186190116189c31680a3079a0f540558173067a0d7c7d981bd210e03fc0828107228a119423586d309263a3c6a48d0d1c5e14a470f46d39a2a388c71e8eb31aae14a616686e304be27a2249c3931d4a353c7588cd31d5a124c369852882e7028c1e68fb30f85022e15883d30c321edc07180e500e2087c16981f503ca0f343de87d302560d8c045816f02e63ecc07e835d23960b242e293728fa70f4c30c80e301ca3ecc8a2922301461f4a30cc61926a63acc1c08e9c8fa73ecc3c992430f8606f23c9c793247d1ede1e982b1268d1e563fd87fd04f20c4c43b42b1856207d43cd8b8b0b3a0ac412081f507a642bc3cd8b8b0f6e0d0c31087c120da200a158c2b105a6093c12081f50b3a1e543e68d451b0e46ec1a18393073a16446b28d8107a2150421f8d8512fe05ec64f47cd80e2023411b83630ff11f0e1a2919e856307d485783d305a609040f282b10c4e18845cd87b70686) (ReplayFast.packedGroup 6 0x213c46188c0810708f41a2808281170c14049915e81070c140de4075837206ec0af89711f39002e04180df001601d428c8f9f1f32003c32b8f4280eb002c06f80831f6a01d401a81e909e242fc11d809080eb002c06f80831f6a022c24980750eb9022e00580df01063ed404580d300eb459c2788f988017037c0418fb5001614648d58f9f1f32003403a8241211a3f1412682b50a5e1f92126c083001614647cc80df00ea09047cf800d211a3f148d58fb5049e09346388c7916ed090628c8627135d01d6041800b0a3215642998fe50e9e1c72005c083050201d412080df1f6a1d74041828100ea42341208fb51f3213bc13992c300150a0604191690482020c7da93468483020c120828100eb00d422b8273002e01d2140c241211a093c06f80831f6a034c3d58f9909de4b0c1394241810645a412780df01063ed406987ab1f3202447a6907f09e249748c140e78eb6039c5e9837d17a1039e1c483951d19037e06f859b01be020c9ad8ff90a3e15649b980eb0ead037e0419351001e4d6c7fc8fb501be42b43db8241049a1c3a06fc0df0c5e020c9ad8fb5268e037c041935b1ff23ed4126911f01ce09bc45284c10c4e0ba2073c0df010615ec37f808326a200fc9ad8ff91f6a1d943e581990792203206fc08326a2003c9ad8ff91f6a037c8568ee523b2479c07481db0c4a039c8c993732586002c120812e81bf020c28f8763251e1c72069c24f049a1dca048c0d30fee02443f540d38482093c6c38d6501230e4c8dd408b8482093c90d4083811646ac11080df0502154c317854b0922020c069888305621f9492f8f4309721e7c17882eb00d2221c91184c1113208dc00a809106f20fcc26d836b112d0ac6140862f0922020c06986210fa5034e06f80831e8608a4045879f09220a042a9854b0c5e08848d581e504e6115c3f880b102661e04422828f05621f943ee87c500d2034c5718ae1030623f446792df059a0b3c0ab82fc85630a3c127824d1f961e0c5bb806911f9020e0f280df0502022c24882210aa60d0c257808283eb279c13d8886810718bc8d580830c5a188412281f50fda46ec98c80d5073e0f441e38d53085235546a6843d092a35446ad848d0bea22fa0fac08d00fe12e411b83e51e7a0b0444191ab24be1e9c71a8bbd05620e2424481f51c6112be248872286870794045822101be0a042a984910e0218bc8d5862d0c421e543e0938b09823cf40b282c10e1a220c127925f08fe12bc42283430f4912be7388bcd1d1639fc1c4840d0912397c1e8836f1d0a17e425f4491811646ac0758281011608842a5855301be124425791ab0fda351404d8fe50c5e47c483b91bb010618b43108389072a0e7c12282dd0da61fac6a990a107a20f1c21f81d509363ecc2ff86c2895f124404d8281011608847f280cb0aa6152c31780df2356023425c82371f6613048f890770fb61c34134862d0c420afc5f892cd06e607d42ff8083095e0f4439586c317c22f545ed86190fa91b0e3618cd30f223ac2361c39f0faa1b8c51486c185d6246a257c45507ae12bc5e88be116fe1b7c7ba845b0d822f5c3768412895f12bc6878eb719a63a3c7ba86c3224d12be1ca839f19a212cc0a186e31235020e8d5808317be48e475a41f59c7e34147198e41056207d40f0845b07a21cac71b8e3b091a00242fa8a0d03da28f2248c08b0502154c2a580df044246ac2488d4506861c4431791f120ee4284186862103aa0b743c34491849e0a0404582211fca154c31780df2356023425c82371f6613048f890770fb61c34134862d0c420afc5f8849107a212bc5e68c0106861fe2248c24f0ee20d0c3fc8ce9092205ec78c47719ce233347458e8502f617e43afc98b07ea266a257c24f081a0d0c2578ce90922050c3a4c325124112be3ea8395220a337c192814311a5103672783951ce10a0606f808b03ce12bc1408f43081a2e2c25c8631069a1e6c31581b50aaa14c41f988ab237d14be1c184da881b037c0458221050207948d584af1e861e7c3a7875f0e921f740f087e5008e1fbc846825d041209cc22b92c301e61e0426d8fbf0f5e0d4c1c6852f00ca179c2068c61010a3a9a3afc4f70a9a1f9c3d647498116037c140879f04421d3c25781e50fde187c3f88770850312bc06f808b23561d241408b8a8e9312bc391c08b04420794380c76904e6115c0da84c502c11a2e92c823c895f022c95c868b01be022c8d584af09ee14c48b387110da61c043f64711a35609041278d6f173e1c061c491ba8da71b4c6a544af895e022c34582d301be1c448d587ed1a8a46ec1ca87eb0106091491f8701087e1e5a388c08b235641dc25781e70aaa0b4c34587db057e179c158923f0f6205243d446df8dbe2f541c88bd88dbf0e641ca8eae895f022c12781e70aaa1a2c16980df095e0f441e380ab0c3e18a42e18fb30dbe1f84837827d1e3e3c642fc89fe8dbf09e4148831f12b912be127824101be022c8d584af1aca2e7c1ca8d78895f022c8d5907723e2093c169868b01be1c345f885e70c3e18a4257923f08f64b1c18f832515091a2e045852984423f9226dcea304a2316a15ace9904a2316206fc08b0b36037c04582b5171618949b98710856b022c11081e50fad037e06f92b9011503fe5b48c490706312a06fc08b01be166c07f40df8116166c06f425f859a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac238854926520112238c00b066e406c03a8b8b25a213d4837827908e2285c4ae84a5141111263c68a7a829b01d491f8793029a1e2492442cf80ea445c5f4414d80160c44102814d027a09e491e8a02840b002c188829104fa08144fc90dd13ed0ad61e99373079a1de2118c29104fa4ba4382421b9f6e09144004205852209f44ab413d80160c4410d4059836a0162097cc4f04a239fa02cd26f09ee016203ac075025e04f4806807c825f04f483e826f274201d41028fb51ff204bc1218230840b04f483e807527423ed416a419b80aa081209ec075089204f47c9807c827b1124167819b027a01d431582b4846308c45b7839b18ed0ad6114862f241a3ed474486a70c1a0ad2353c28b051a482a1ffc06910dd0ad60058631241a0ccc1ff82b524b6002c188921901f61c4c353832720b6431414988668c1b0cc400542cf801601d41678f930893112409e859c859f4a647cc832b059d112603a844900161b047df813d0da618341ee46d38e3a460c05484f103d1112603a871d017a04f400586c11f7e0cdc05591c3217e4d742248037242d1b0603a871d017a09cc00583030d820b6c1f1916923cd1b0603a871d251e01d438e80bd04e63d342778fcf1f6a2fa21ffc841052623a209ec00b00ea4d44007915f065a1f2431686ff064e4d6c7fc8fb50576189c09e908d05b20ba498d85eb1f760a243be413d80ea4d6c7da813c856b21b414989da846331ac637838f16d904f61358be9101a3d3483f925d1f7d01d603a862f00ea167409e82b500ea15ec00582bb00ea04f4138823104de015406081bb03720cdc1ff81e5058a0dc408586c10c5a04f483e826f274209c406085e925fe2fba360c62d0c4e42da34ec2ab061d08c609e827103724afc005414ba43e052c2508a7c80c7217442f886310b61284031413d827a087c01a823086874414545413d80ea18bc03a862700ea167400583430a3e089c13581f9000607dc16282bb00ea18b42d6869d1f7e42249d0813d10191a76195822f03be431c1b84343844e1d84075424f94521b04541413d8852105c36940d3839a2122057c5ad218e105c09e40939a8e0914745407581260ad405780d300160b0c15d81e50d560b14828900d04de09c40f581f9037206ec0af810b049e17a403a842905ab04bc12287aa856b087c13740af8126034c00582c3057607941629051201a09c40dc81bb0182057c057810b068618c431590b70d3a0b5412882451856303c6198b65056a30ba1a1c27103720c3c13781eb201a002c12780d98c3e0cda049c00b01260cc40498f9301b2089c9508b5a81b3002c04983270c623e4c0f2807f058a0b0c069821f01b217a434e82d504a203d40c190891156203a16ac5e90466060c14cc7b3170e051c6044233a1b6228207acc1916c6051c5b840d98016024c1938fbf1f26079403f80d3020e002c04983271f7e3e4c0f2807f01a60f6a049c1e506860364828822703d608cc30f86230f5e248c3d6809305aa03d2119c00b044e03641968fbf01a608cc14c861f0c4603ac214822703ee46bc1b8908908324e84369c93117dd08ce0f381f903ee0b140f282bb0586187c2618623089a16b4244833904660dc41a2907702151a7617e81830a03140412888008a0330645b442fda3a6140412882fc8a03313c2e88c52895b304c1288ccc86a3042c1b840d983ca03641a1c21f0463115c7f28103802e2d6a06cc00b20a20b1411381eb03f207dc13580d90206093c2f48483086e41fc5f4410383ce0aec16186d303ce0aec16191af031e0c141b88337046247c4361833881b31a74005822703d6414416280d3049e0364256810306563efc1ee40d980160b14828869d044e07ac12787af068609ac0fb81e50586034c188809b235e01fc28083710656431c1a88fbf21ae41fc1f984ad01be22ac27a81f1039a1e3438987190fc62964353864b051e01a406c901914991a76005822704d607dc0fc81e705760b0c34e86d381d2479c8e18337046208bc19c83710d87107c085469d8016089c0fb81f9058a079c15d82c301a646bc1b8869d0bd20c14361841f08523f5c1eb46c3a3e2042a34cd0b122a90c1618286988d3b1a343194699830e0cda1a1c343051e0a44464410384d607dc0fc82c503ce0aec19b81df046208bc18281bd06720dc408185ac85fb436c73f42d585aa1a7433080df08fa0bf44ea4471979239b41c48e5a81a7002c161847101a61a6483e82270c6209c40fb93a1037206ec060862b00160aec0f2837125fe042c85b8bee8d3318943e446579892090c69c46199a86090c629456b9a82090c628452f9a7e090c62744db9826090c64c40d388e2002c16182bb03ca0b1482887d703d6034c83e900d04e24e840dc81bb02be093c08585e908522fa2069c1e50a3e1f5c0f5905101a6136c12744f5978639bc1c78e5489b711c400584af8f920cb4249c75301d511c601a821f0fad11be55a829308e211ba248c7030ce622321a1c8a305262a2217ec2d50d321d3406f91dd0ad6230a06fd29f0522037a167c4f123050ad62e881450305053649f814d158d0ac689d91608503168c27a424f92461ebc3d6847f012603d43a582d5025a227c34e866121310936452826e848315a419c40f5910e0a4c51540df85262272069c5690f71024e0058311051e0a4407a40919116) (q (ReplayFast.packedGroup 6 0x3cc19380e301ca00c401681410e2211920a0d0c701460dc2016c05501c6039404d807500160c44235836b0b5a05040c0849f07963ecc2b683390a6e117c27f81bd01ae055416a83ab127207c4016899d05d6259a0c0c46b00aa038c07280310136018403a800b062211441b083c701463ecc24a834505aa0eac0de926504be05541b483a50d9a1b6c81e8989153e2a64251802c828301541b585ad08d6038c072809b00ea002c18881811e82097c1e58fb30ada0ce429b845f09fe06f406b815502820b5212fc05501c60394018809b00ea002c1888451078e028c7d98495068a0b540de8155028324e40f88141216507c652e8ac9147e265c54f85ef025a070419d4141a1c20fd48fb8a9881e701d413e8a7b19ce05048fa80f3091105060a388f708f223ca079c45500aa339c13e80e301ca00c404d806100ea002c188846b06d616b40798361078e0f440518fb3092a0d142c681bd24ca05040aa836904be0e9436786d10cca1c640f8895b142642ec503425fa5fa163c2c88e2d1a46097c79240f380aa0dac2358ce704fa026c03a800b0622249c287802f08a2127c1e5856d067214dc22f84ff037a03cc0aa8f7f0d96196c08b8115005a284417589e886d742dc22e84fe846b049c005863700a9049e02a80e301ca00c42cc806100ea002c18884b9046a02342d381bd046e1f0c093834f068a0cac1938633247e1e2c3c4924307a21394235904106d51c4605183448e03441c228436386c60d140de46df80ea48fc924813c86d728ac53b897f14de0dac0e0865c8b3301d4005859917160ccc03a859905fe2e2c2b7800b03d618c4198832708fe09922ccc00b0c161b7c02a807300164dcc161851f0f920b1415d857f0ace1c040ed86310b3241ec3928fb30c0202e4961842925fe14bc6c1870d21661c3e2e98d7f04863222386cd73048631f22ccc51f0e02002c15d87c90afe159c16193730dbe1662381c7030e1a0e0464982431b111c366b3824318e51c0e63d82431ae1186632b86190702312c1218d3a8b3318c40ed805500e646cc83d87251f66166430080b9258642dc97f8c6d0d5e090c6b047018016015403880730a3e1f240b6857f0ace0b0c10f93730dbe01d419b812b03aa3ff40c9859923960f3c0998793248508168ad830e827b002c188820505aa09e409e46df80aa01cc038800b01ca038c1e983d50146008407e90c70d830b14228469da15e182c31bc07300e202ac051833700420d8c34e407f80fe023419482368c1b497c3d3888282db0aec187816d02d20dc2263c807098e09f42b889ac898f002c188880704fa18321bdc0a30156008419b81690d390b3e03f8063811a0cac11b405580aa1674031805500ea0b3c153c62f10c907f67bc907e80c7015431780550af601d4167851f00aa189c441862d0a8211e40f2800b058a089c16182bb054e15bc2ba837b17d22fbc1e283cf052a10a41f585ad067207f403a82cf11060154316854108f22fbc5f4800b0622497c932919d00c613d48f486eb25ce0d0c26386d680c718dc20183f500c62114360437b80ba14d488b83591f7a3de40dd837b0da70edc1f746c1a48e225a153c22700ea0f4c1538be88a83498c147926088df2a1413c8a12859f03ac055800b00ea01542ce80eb20ee42bc2bd92bf0df10a4e149889304f627c2149c29304fa21da103d24f0da50166903829304fa221202ac05900160cc402c800b066601520f5d1fb052609f4421405580ea1b04167805900160c9c15d8631058a01543158f7905fe11bc24482650ade094409780919912174c646405580ea1b047728059044e18c40058327059e445c88a8055120e11ac1328251048a309a02ac0750d823b9402c822700160c9c88a81eb0c62079c16782ff00aa11c4048800b00b201d41628631064e0b3c2c887f31f7603443e7405585fe445c0f593730afe081c2b3805507e61502369c88b04f627aa132c00b06221b4c3f9827b141e285c4ae826513e11b4e0058311052609f442b888510ee099443f46c1859e03aa353c219100e09f48dc447188e24a8c6484471848609446c342cf80b2002c19884710db20224047800b00b20b3c03a8471058a18c415d862b1ef20bfc23783ef091222ac97b460d934626b44a58265134d11c6167805903b6028c054903506b10b3e167800b08e201d4772805906621b641e38631044e02240f583ef0c560bfc2a0c8ab012111c6167805903b600f403a800b0c563ed416182bb044e028c318911723e241dc07792ff06b6042c2148bee85ab283c4ae8a09142a47dc47a42cf80b2002c1998075059e3b94005803b00b20cc403f86d9044e005488b820726e60b52048c471012209ec50789eb118623d2238c29304fa21fc42188c310e90b3e02c800b014601d4193823703b647c483b80ef232602ec16782271ff24a3c277837705a9016603a8b8b00b203aa224c0f502860944604414d83aa064a02cc0751716476401d82b500b2026c03a8b8b23b211241e985410c460f1c83b8fb324e2089c30f81eb0299112603a91d9059e089a09ec705027a11e4540405980ea2e2c8ec803b00b20ad6051835e80b301d48ec800b1716089c15a82c30576026c16783c70a820f4483b8337089203bc02c830e889301d491f844900160cdc80d8b8b23b2089c88b92d123e207ac0df81dd029a) (ReplayFast.packedGroup 6 0x174c3814129808a00b402a800b043e00d4162851f057604a421485750b5a0ce483285368253011401680550c4e18bc00582bb043e015403a8f7716b642b402780530c320b5c3064045805a015402286210c5e167403a90af00e601c41bd800a808b00b4310802d008a1672093c5ff049e020623c847b123d01e6459847b08fe11bc55e84a513310116093802d001601e437c907b04b2119431780550c5a3bd417c856f008a01c403a82c505860aec829816d09723ecc040909d025204fc1ce842f029e3a0c6298ccb116613540bc9134829f17fc12784790fa904a603a81291c26330c7398e6f01ee229c7af88b6827f01d41ce83911de639342ea85ff0fa904a600583110bfe0d0c12790d108f62462040c02d001601e437c907b024e015403a80710c5e05b425c8fb3215a020482982bb05860b1410f862d1dea15bc02280610622058c0a7901b027e39947358e7b189e3a046638e1706aa056c459802b0b4604a4820414f805a049c3168045093e0f3c13e814f1cfa0e4c724414f80aa018403a814e84fb38a47888e6b1a3a3c542ca8ce284b3011402a802d024e18b4498800b00f218bc77a86f920f615bc038807520a605b425c8fb3228a096480d813f1cd609e673e83871cb1096624f83cf0bba015403080751efa053e2ff8233049d01e6016812700aa01cc0ea862f20f603b403c846508320d6a03cc0750016075407680b9215a00b480a81270c5a011402a8931228a1c3416282c320a614bc6c180790bfe0f3c63687d50d5e090c2e98d62824f0154038802d00ea002c093859d215e1884055816d0df1049e0168621005a167401680550c5e002c162821f008a01d40938229097215a482c85b9065618b483d848905ba1cac095845b00ea11ac2b7813f09120eac22a8ef50016015415d82c300c20c4413e829102b609e41a386b70d6a197c340825905a222cc820814f025a05e44aa42d1868e1aec38d8d091d0e386473a84dd227e0b4447986d51421056e03a815b05fa11bc9b3897c85fb0fd453984a712f10a466618e69189a398c30d8e6c827f3bd42ff813f0686093c253897a84fb12241d584551dea002c161856f08d6015403080750622127c1e7813f040a056c13c841111e6492c4f4415b9dea0154030807524e608cc48d8a8308de28a4536897d14f2161c05b81590bda056a119c4dd07ea1c5c48a8a71144a197c4ea4205998639a47398e451eea3e0c209413f80160c442ff8343049e137438a8745212e1bac53e412ba4ca48541ec412785760b0c039807120f605b437c81d5024e01e2022c6270059007e47e891711e2007c48a402d805a01d402280a78c562e2a022c02d0016241c022802d00aa46cc05380750c5601c400582c30c3e04ac0a6833702da12e41ee412b886e00b4005862b00ea029c022805505860aec03980710256075419b83db097205b2095d07b024f109c30040a7805a18ac022800b0a3e0aec8d980a70c1e08149578336814f46cc016800b0576147c161862b029a187c102833680f304ac0c94045805a18a4016800b120e00b4005807500aa049c119821f08d618ac91f807105760b640538079027e152451393290c3e01d402a80e30062002c0228af120ea0dea09fc075247e28dc02a8061027e2a044fd8a2b14ee289c32e801f06d246d4537413f80aa018403a800b062209e49148a0e80f318ac07180e500e2187c09f8079066d04fe07180e500e200c40b6808d06c5029e00582c308d601d4148827d14f6029c67389e708020734270813f0e2e1bec24189f50b96116481d8369236a27ca16ac3f520de097e13c8a02846718ac34e41f188f6050689080a7852209f44fc40798142029a016c07500f22e2c318807500f20bfc0f5847f00aa3ddc016800b043e0504175820705760b620a0c0751716002c1998331064e08dc7d2826480f30154039802d0b3201d4005814106660cc4193863103e2087c16282bb05b2097c118823524920bf411980791179097e318907b0e4a47d41ad8c07126107c60a0863100160154039802d05760b0c0f84235958e26745318acd1e92285203cc5d305d628fc522896700f22882118c8db121e23d449f8f49128d07c60ed907b0e4a180485b835a82830154039802d0b32002c10f82c505760b0c0a081f100ea48fc83d82d70f161e2417e91d083e34b5c0ee805500ea41ec16b86010f1610a4921845b2289050600582c500ea48fc016859903e205048e8924905fa024611982510121050603a8231028224020f8c075005a16640f884710282002c1618055043e149c256846b057601cc03891b320f63d041c984bb0cae10a421b810b07ba15ac1b883b7077641bc3e6813c83e300b403a8055043e149c03a84b900aa002c7d98633065a08e427b91cb0dba490a0a0c2910a7e1c12016c127005a015403885990016087c15d862300ea002c19690fd066648fc19a80550062026c0a092490dbe05bc16c878b0302489c49941819a7e091473f414180ea48fc1188a7b0a4e47d2093c05501e700c400580afa3de3ddc248402d80aa08d4093800b058a087c07180e500e2166415d81e705860b6401680f3079602ba079c63109120b6407983c708a503ce07180e5015f3ecc2b691450a6e0ce42d690c7015e13fa016c59900aa01c410f800b058a049c11a86310576079c161833105b2))) (q (q (ReplayFast.packedGroup 6 0x3cc01685530a9e152c005814f04420b0c139908d23fe09bc0dd80c1018a4b0c09e804300420aec085842f083e19520a7c00b029e054e1618044829f00240c1847912360a3c426414b80160024016855301e646bc8b9809b0a96088401d86d904e642348ff845704de0aec1958335031e02c40dd92c3026608a47df810b204a01549cf893125ca0024422814b051e46520a5c00900160c44422828f0686093c0a590e700d21c4c0c192df214e2462079c02d235603cc0ad800900160b0c317925f008a18b40168009001618bc110815b0aa6153c2a58541091207b4911860d235a188426282c507ba0f8415d84b9085215ac2d68339076a199a079c00b058618bc0794045808a140209ec13d04a2054a079c02d0aa6056c004888324be11fc07982210016053c21b843d08520aec004800b07ba188431684b9066e0b6424482f90c1a11548e9816309b5053e016855302b608840a741ed8012497c01685531106088400583110a82122447091e9244607d20a7c0091106497c23f80f3001618b43108489066e115491182f905760b1430680af08b6053a079c00924be03cc005415b805a46ac317815a830315b419c415b8012497c01685530c4218b42a5800b044200ec16182bb059e47bc18782d9066e18340c4815b0436122421480a5068a11a4085837106de169207fc60b0aad002607f802d00123e6a0b5ca0f142e098c4ae400980160b0c00440f581c603f419e404581ea094414c4009805a4ae40048f93005a46ac022800b001218c40ed862b20ee47c407792c5017601d20a0c08f07e501160058009005a0c9c11082bb05b20cc401d862503b618bc315907723e203bc8c992c501760d6c08590fd0c6200b40058fc5025e4bfc0c08045257642cc20e90fd0136002c188814100ce0f440b588b305320bac2c78a3e82d735f41228f268283437486f826302ae2874175890c808b019c1e383d102d6050485990e1008905065fd88b31e1d011646c82eb12c900260228008827b2dc49858c74801303ac016813d0a2600240058141128a182c2bf4141827a00b40f685130012002c15d91ab215e1ee40558577028107b6004813d005a002c097c5130aaa182c9b940f381e604ba09ec02d235603ac01691ab027904fe051833d01c603941f1909506ba06f209ec13f005a179c09e41859586129c2508992827b002c01682bb044204fc09e80091fca028c0558521091208ec3118141a0ee0c3c19b413f805a08847f28009247e002c0f682c30c5204fc5fd8141030a46d20a0c14108020b520c2c02d03da153405180ab030907b609e8009005a08847f280a3015200b4290823b07ca1e4c0c086ef126104f601691ab216a04f209fc1f1247d04f607f802d235604fc241813f090204fc23580090152028c1a2809b005a002c83b8173027a3f9480681f703f200842aa90b709e2460c181811d021505ce91384b30931056e0b98245081a2f3209fc0a301520d14016813f02b6119c0c2c02d0012002c110862905760b0c30f83371fca48fc0a0847b20ee42845fd830f036a10041fa907504be29ba0adc0a9014600b40048345027e14642aa413f8a62119a093c11d004101e68b0913b21f1007e18786f8801318b4005802d0aa603fc2cd82c3057608847f2803b23560b1404d854b001202ac05191f120ee0b5c31086f905f20c3c25c8fb3003e0da41b9818507a2427409f812700f239b41cf8bc8827f04fc73f8cc71c2e3a040ad8e7a830b0024005802d0aa603fc8d591f104423f9415d90770156188437c830f09723ecc2a5803b0586028c16b801f06e60da404d8185024e07b45df8391178507b61cc839f1c8906160c28e491cd60e545e34185940204fa00fc09b00ce49d497f83d120364b9400583110bfe093c00f86e317f50026005802d0aa603fc2cd82c3057608847f291ab058a026c2a5831108d6122422a922302520da48fc845b0156028c83b80750c420dbc37c82f9061e1cac25c813f029e0f440c28ccf199a32e46608c950d361a3c0f1913f001217d424681ed141906160b18e1d1cce3a1c73c80f7226216a4458416382c603e42d083570dee1bb434b8741114e386c39d8e1882c739dc70a8e7502b703dc2d1873b1ebe229a0a7c20502b60e547088cbf1c8e053c728415b96fa2eec5e28bcf029f0ac4209413f9dea00b429c800b062217fc1a1824f0dc61b5c0c283a721ba050c48c4129844246ac2a980a323e241dc966807481ff011407540f3858603d4224825119d902be07f82511c9e2f341c18e5e80eb0aec161837100ab42dc0854045a35600b602a802d00fa002c057805501ca00b403a80450b3a476493b8673030e013c0189147217e28140308fb50c4a18c4921862b05760c9c16b92ff098e0a3413b8219046a08c450785b113d502be02a802d217e01145028075001616ec01a8fb503d213c411d8471015e476431586250c620cc419386a70c3102be022847100aa00b450280750c5e189c09f9266808b00b49ad8054805b011402a80f30059024601880ae805b00b4317800b012211ac4838045005a01d444184790c5a1502048c045005a01d40058129029e0b14483812f0c5e0244441414f82520114016807500160b14483862f110618b40a78541097215a42dc92f708060fd4393414f9b061c3c2974129805a04a42ce413f8c32) (ReplayFast.packedGroup 6 0x479a0c7c13b05520ce20c1c5dd03061abc76c83871dd1060e9aa83850eed05ce24d8427093905b66e88dc706fe37a20b5c391070a37120b1d31b02c60e841ca8e4c82c72efc1c98bca82b7009c27d415985e60bb44c0414b888a0f7205bc14b016e25b418d898282af4d3c48d415387362eda0a7cd271b5a09246cd413f986a36b41298d9a82571cc40049311183d03fe2448dba8017189c00540b786260c844bb400b8256002c1e9813f0012166c9a44023862e237a005c13f20ee04ac0048023001618bc07f859d04423f9431080ab029e0f1c1e88fb30c5a126c0a9830b09820a7477a80b682a7002487e8153266e37ba0a9c73f02960fd40a9414f8256028c055800b01fe18bc09f90770b3a18841108fe50a96002401185db037e06d40ee814f061a0c2c26084b920ea0a741eb84b3016f02dc0ac414f8b3a152c09f800901fe18bc09591f120ee153c31085db03ba4cec05180ab044200ec0a5873f0be24d04244845b2446053c1fa81531f660dbc1da8021067204743d041538ebe0c844bc413f8256002c31780ff0012089410f859d1fca0f4c85786210f7e052c31683cd015604fc7d9873f029e054c1fa86e11b5504ae005862f01fe002407591b320f60184112821f0b3a3f9431090530c5a15d409587bf061609a425c926f053a0afc7d980ed203e06fc0ab83cf009605660a7875f06424aca0abc62d0012008c1ec849f096602dc0a781571b9636746e785d3022626020abc393072236ac089823312f902de18f832514fe24844ff8a2f151629cc0ac833f016e19b2095c0eb044a18b483d90530b3a188410f8fe5236618bc07f8009029604ac1e283cf255e3ecc24d873f029e0fd44c2897912b20c044b7412b81fe18bc07582250b3a18840a5821f1fca4164095862d20f6414c00481571ffa053c1c98c39048e34aa0abc0ff0c5e03ac112859d0c42052c10f8fe520b204ac316907b20a64abc0a9c0090e7e053c1fa83930dc236720a7c6d71b45052e18f83250632294209ec239046e13dc955412b801231041238d2e8253002462082531c1503fe005800901fe2e940759077025236c41e883c70c4202ac3168dbd0936366c45981430292328c21f8dba825303fc0058009174a0e546db40ff801600246db91ab1b7e167405783d3079e0f1461b8dbd1b6a0e746dd8429087e36e430d8ca281eb0e246d940df9b7e0e1c6d940af9b6e007e6df83931b61002e31380df015e002c15d90770156188400f40f3a6b2372206fc0eb015f0b0c0398071001605b431084bb0df1029e2ca8d9081070024396402d9a4e4cfc6d6400b801600b48578fe501061d842cd802c810742bc0fc80bd011a15a40048073044603941e98083221e4c8203cc39d1b95002e0758fe3257218bc01685690ade08a4188800920b212e493788791f6646041628257065a0cac343867f0d0a1c6c34486b920f60b6c77a82f91e8e01e48a284550016029c22d805924e6099c53682fd09b9029e6f48da7263a1f52005cef50e56024c23d88b30015024e48d847f150501e6095932a805b1674294862f005901666f88d8f00f2379a016c59d058600b2022c0e501e900b631091ab01d60aec1628221235614e425c8fb304520c44004809b21fa0c1412a862d05f20cac34186870cfe1a1477a91f10ea21c6c34486b905ae3d1c016846b091204a422a817308b6011400584e1093e1b8c6d781631941011648d8a83245a28a2016cef5005a002c24f849b11663ee4009847b195d00b648d824f1f71002e26f84dd24e611ec13389148013024c0048059001600b402280ff0c561c72049c093005a08841378045001600b402c8009171618ac097409380160114016851300b2182c8ad407f8ace0fba03ad2bf066d0166016859b008b01643158045005a157431780598126011403f805900ea00b2049c00b008a00b415d91ab0a323ed405380590ab626bc298809305d202ba053c04500120a9c772409385be09ca03fc07f051e0a2c471407f80122124144884080b300b47cd8045808a18ac004802d008a016407987af00eb179c049405980b2002c0168221211a011416191ab01e6002403a87af0bce002431488ab01be11ec5fd404580160164016822104de09cc06080c5014e42347e281bb23fe011431882c3235601fc07980090a420b7411e87ad060602bc2148350814f0114318807f01e600243d78093805a002c8d5815280ff03cc004800b005a0164110876904de0cac2909182808b002c02c802d0442011413980c104de03cc1938521047901d61988768808b00b48d5800b0586016407980090f5e01fc022805900ea00b203fc009005a002c1108769066a18ca02cc0f300122e2c318802d235603cc02c8009014d0166079800903d601fc5c5800b05860114235833100122e2c005832706660994128800900b22e2c005831106620c9c13282930ae21fcc13d816b02ae257203fc00901e60bfc01681eb044204f4235800901e62e2c016853900160b1401d833105760c9c199807f04ca0b6402c82450ae2081c3f982eb23ba09ec0e4809317261d5450785f501aa418209ec00901e607ac0168221001203cc5c5800b027a00ec03f413d801203cc00582c30576086c16c82eb040d03ce01691ab0c5a18bc0168553027a03cc03ac00b044209cc8ff81bb0182031403a413d8296)) (q (ReplayFast.packedGroup 6 0x25bc18989788b1f0c6418f8a488b1b17e437e8e0e8b0f381c2fb8e08804b00940158b7a8a0f14342838e0c83e714b40f9411992220462277c4ef1f3112c625889508ad744e47b64559879a0fba2abc05d0041151e2f2855c861f0af418745459de20e845f545418e020b22297c321063e2682295cbb5071a375a294ca3f03430fdc51840d38342034a287c1a10a1e072444e45278376042c1bf433f9bde4cdc6db433b86760cfc4d0450f8342034c48d45019136227425088a289ff3ac478c82491ae9074600d841902d9034e0e880d289f73794704848d1bf5139e41f88d289b74d1448a445d980632140668df0881b033460b43a5874a117420644d9920645b226ac7e3109d127624e86a886f700241bd43ab89020eaa263c3291f8112ee284872884ff09fc87d44b7888e202a259c0092025123e202848e835700240d541f585c607d213ec2ad04f912c64ec84a313b912b639a82b0863b0c744cc89a10942265224ec2f12665126e2e789fc82fb36dc61d817d1bd51246878834c88e711bc0be817b182511c608980090095016605a8058863b0c7425384a3158901ee2b384ca803b007403d446f997a38ec0bc8c4688bb03540688b7288b315a48de9058816b02d46db44499fe20ac2213d2f725f217542eb8f1c862b24dc202930d10b2225418a88628843318c0678bda883f0424209441d986e328c6da8dbd0c3636e2209c37f07dd10466ed83891771103e6f885f91bd5102e20584b08757118c21785e2803b0eac00e440d9766033c61f43e987d237a2203d3a11f1a0e6a1f9cdb3071a2e921f4cbad071a37421f1cdd1071e37b21ccc37f07e1096e010837f0da501e603c8de904b6371a13dc399222d0326011847f04f503169c180c501920dd21ddcdb51b7a12346dc43ab82f605f460b431d863a2b2a1d3c9e513ba129c4a843a59bd631fc0668bfc873741fc7b89116873341f49d0826e832306e40da819082bf057c138439788fe11cc46a43918806100443743839292129c46e437f818612da177c36d0a6d05ce17788dc82e305c40b9437b83a213621b7d0b908420ce21b5c01123bd093e1b5824f11a50dae18f874886a3174c284815a869f002499d40b18c5a02c218bd22b1d1617e4742424f8642237a125cdc31b8217d46de413982720d42006c00d1f3d0506004824a8163189c05840db80d222ca058c34f062e18bc1798489244600240058845069202c416182bb058a036a06ec0890281036e5d68cf91b8e32ac6c78df100d2342a058c231001621141a4862106d61c6438f864b0d7a02c404d809d2606044a058c1d100121b9c06d80dd00d202c413988f1049e23e21b5c1d109c10d8660880cf1955092e65a8c97049630421aec86910da21544394351818e3f321a7c0091b3a2e8c1ca8da28227044c4b188d305d626021a4c845068f100c11842078376081a1a2c2c902020dc2122c0f904890cfe18c8a6686770c9418d8974863b129455e4317801245e216fc94308f22522167c2df12420c6c48541ad859a08b202bc0570359008e18b802312420c54489427ba61e09ea009cfb9059e004a17fd3a105fd04fe004813e850b00241428e00860b002c57890828027369c0098cae86073eec9848da28603002499c42ffa446467c16e42fd9f6a0bce004823c8297052c1ed42df86420c4c48942d596f60b462a88ba0859f05240a38b7a856f00245db42b18b7a139c2db42a780120992093c00927310496092812681f715c40e68009094e03ec19286051ec21c642e9861526250a961fd88fe853b129445d42998012369a049c0bd24dd0206040809285272774203887084fb0c24185822f0bf909ee13d8a4f063a2a2a13dd30f1301095e0db825680a33ed40288f9b00a249dc004827a83130404164418783da26d41fd827c820b06240c381bc82030404082428fa65e164a04ac3d707e20252107c5370a05060e1078182851b245448e83fb123501e603c932485174b6449483f5127d098e7d9914480f3098c03c8dc684c70e4412dc3971bd9083e2a28263150d060e13189c080f73ac463f817719c901460048fb5030601442f3807a81af0aec16180d6830700249ae807d00a241ec0c190c3006e0d6c8c092648307096c2ae807a80a33ed40284087a3ae083c2a3405180a201f49ae80350511014612d807d217e41ec145818323b201440438fe48517060c079c40f00a603ca028c2dd14720144100900d22b21562144c35b0e490a166dd8253187909f647289b105c626f203dc03500f609ee029932084ef438431e899684cf14ac4ce8545129d09969af931d1b5617446d742638a8614fc4e1425f9b4a30d46d08da90c3632820c1ca050305096e005807c84b30a941844257836606420c2c4d303090956004876a84a300242e341af8012096a09ac135035d093e0048348848b009c1f44015802a2d0211ed179268108de15b830a84670d3c16d415782ae08ca11ac2f11299055e0ab82ed05e62a0a119c9bf13ba0bc447342319482093a114c46b2645041608281bc841b08345254223a0ee0c3210dc2ab060d05b61a2846482d73f148ed903481e705b40b580f2823f046c08f80208017002c37f416f82de125a103c1b701320d3a102d07b0c01053605580e9029907d6096828483e30e8c5d441ed91ce26fc17189b283d700249a441bf87c6) (ReplayFast.packedGroup 6 0x3ee23e80fa80b7016c13f40578a62015a090c1b502420dfa0e1c3b31f6503f624086ee812707c43e340898382070c0e28848803b007472e8389179500761c383a11781000e00180fd0ad2024c4b9400384f2456c305823b00a209e48ad860904f208ec00190af05221d4a001c23b03ea09e48ad807300e2000c03585690126407c31280fd235617a42b7907b003a08e4044876d04523aba00ec27920f615a40fa80fd047646ac8ad807300e2000c03583df2366024c80f86250bd20c2c15f801d0bb90a46039856902c23f92001c569012615647d9825b236612e40018fbe84f303f411d91ab0a3a08da11dc23b084e15a407e82fd012603bc0d884af1fca07e41209283092508ee07e851d05e508de0048078845f0fec51240fd846e08bc0ee823b017a07d48ad851d0d1a17b429d84e3218e03f422842378c4608be11d811b047603ac2f88237045e087c126423784761f242be85f101d60cf48af907b236602f4001876d0c3e122a001c29d0c1608dc001423b8f92416419684270c3e15f42b4823b217e130c82c84b9215e09e422c8623091218941d882ad0672087c24491ab0a6e0bbc03583d9087e11c41484427a15e03aa00ec1a1003a044a1a5c47308de31440bb8cc884f3157c85781d50ad249bc07641f58a36181c8ad412d844e0bf206bc0e1080208c2035c0d7235604b4035862b03e901ae13c82ff025a04ec035412d84f204b409d8289a0a60142096c0d7235604b40fac1a102a300249b0412d801642cc06b828b00c211fc22582eb025a1aac13b81c102a219843aa93a70726061206bc03704f246ac213834b03ea0bfc06b41f5890645fa06bd1ab04f2002c01b8051084e0d2c038837705164abc85981f505120b4c312841903a2035c9b9843708960bac0048dab1b5236b42c5806683eb002c8598279006e109c1a592af04ee1154145806120de0684233846b08b610f4004831f1b4a36bc0fa8d9b227e0aec6c54467a356119421982a6869701ac1a5444b8d3e14a2213c71120f50a2633c828886974994233427984f20d2c0d0805100e60d7c051907b20a50d2e13c800b23560b4c31590b309120b14004935e84f30184005828b084e09e483781cb08ea409c32f86b700120d2a13cd145235618ac244893104f1109e559840122910f561cf839d17950ebe3bd83d503210dd6262877a853b423429a90b083bf14641d741a98bce0bf20cdc009196d064e47c828310a506160048d9c82df12f4244415d837206d40c940c983760b6c0cd40899dea3f2c2c7873f02ba0a3a033c18526590166253829c807300e415f81230fb2420c8a9808900ce10fc02c848709063ddc064907f0c560b640ef40c98bce2fa202cc1232106023c8a98067087e02240648059090218c41f7837502de06a42e5822104da2e2c99d416fa2a61204044808f07de0dd45f440598246420c033842d057e0b0c163816f00b10c1600484fa80b3122422a8af1253222ac004805882df03240918067087e0afc058830509124e847bc9153016213445f440c9824600e437440678246454c01c80770246454c1b5803904b6048c064915306023f1403340c980720b1c16182bf0246420c044808f07a63ed429283d1086a166494c844b1eee05bc0648227096e13ac21344b78a4a152c25b8180884f22ac1f9c009067d03263ec9299060e454c1b586310c5a13940d9846504ea096c5c583750c0603241f9416f87a6048c94c82c7057e420c0478fb5086a112c8a9803907a205bc16185990fb20c1c11084070b3a46c42c384270c622e2c13288ad2255109e4558427063a13fa2c3c123235e420a125c24b0b1a161a09bc13705ad181652f82eb143d15b62fd85f91c1d08d611a8950889717a42b685ad08950c5e18b8e411c7617d471f46018a264dcc2f385548bff02f42f641ab8b0615c40d544858b020fec242428d80160a322e4c24f08fe0e2a1c2c385073e2ea2256cf75095a1b1a1d7c221075d123e29883998a2a447213ec17b0009040e2ae89af016100ce0198103073107de0048d9882bf014c2418ae680970bfc86a403f88f6172200dc24d003600d4021803f065a02c43e4826e807f006c0f28043006a02c43a7871d023600fc28f815f00960664260826f22b6187c174855d04ce36aa0afc26f0986456a00dc26f26a2115c00d826f08ae05a446b87c90b36040c113411b8a3e3fe401d811b02be1d4c2b4808d065a05847f286d907aa123a0b0c1f703f209f419c411b80763fe48d7816100161b641ea848f03ee07e421280210a06046c15792590ea609c40dd86c2891f093422b827306561dd20b0c51f1ff2456c1e9826f043e08840f5415fa01a0f5401d91af04e2057c36c81b5066a0582143c05105f902ce0598583050e123a2fec07100a117c602880ea8bdb014407745dd8012368a0d0c00b051641bc171869f00160a2c17181a1263d16d615785ac8a7701cc1ad833d011a46020efc1df0c2d13b628686910d2603c439784ed0e8215cc29d85b48b9f01f417e45cb8442089405845c78992066229bc45b0a6d16f623a898e8b7706e429345b788be12222d8c09f13a116a626486108b4f100439f415382a637322ccc3d307a218422c9c08d20e9164605587f48a5f456c186452b820e0f6a1c5c52f15160c944c0401b80360aac8af41f18a560e2c0f8458f8b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x36e24f83c7092a036a0e5c0230852127c1e384950c420344032862d01b6008c214803d087e0f1c1f781b90a4e067e15d8374813b18b407a81930bea002c2cd806501a201a4286854f00460f1c2a58589013a158427e857303021ccc32c800502ea4a6204ec54b0a9e008c07a81930bea002c31084bf00ca03440348429078e009c2c483390b3e14342fa873b0e8e1d0c32c872f022a15cc07c85631e0d008e21480f50b36019406881790326008c07c85a10a1a17d4013873b229e002404e8747186a19640a1811482f3109c22540238b3603440c980f500ca127c1ee82830b5e188421f82250a9e154c2a5862d0606050c24f846b09120dbc025819f235243b41dc83390c5e16b44678023057605e462f419f91664a1c31786eb04620cac2508921151e244a0c9c4290b3603d4032843f0b12064c1e38009195632b465a8ca90bea14342b1848d0ae61ccc20184a883270344032843f06c2035420640f5887e03d421e819a81eb089403280d1087a064c24f8429092a18840048df109f608846d7814301ea0fe449240f58a9e154c2a5862d0c5e03d491186eb06dd064e1e382f281a3166c2a98225087e019421e80d1078e10a415b849f092a18840e585f5033e2dec5c28b7d17062e040c991648397088424f8495044a154c0058c05179e300c5fb848d0c5e18b48d280f524460d1a0cfc59b044a03441e38429056e17d42868009175e2eac2d0819e832708842a9800b0c5e18b425f80f51f1a488c0c9910481a30194112859b01a247845db40d1887a0194112846701a210a40048bae81a310fc0e580f9005605e408b86590e8e03442fa830e81a32ee40688c0288cf00245b341cb96f603445c14065887a166c1128065056e072c11280650bea0bba0e5c009044a10a4032849f001618843168bad175e12fc82488bf091a072c5d540658aa6166c110843d00ca127c23380090495119e31782bb05b2002c42280092709016602c853c80cb166c1108429087e08940328009196a37e46d68d01004e03e41248643224d0196005843d0c42154c1108429087e11ac29c80090c5e228c032885283970f1c14140659196072c03282f1013e36bc6d28ca1117214348b5922308cd016602c88bf09462312249c23106050a0e214859b0a9e152c21e82830925090e6288d41048636a2249c43707ba0ed419c85ad07070aec09542838a9e152c1418f8d1fae16b415690888507166c25c852a8327064c17888cb050628621b7c94112920e0c250836f127511a600585e5087210ac22084ab09263ddc84f862d153a2234244805308d112ae00580910927166c21c843d07c111662888f7e866b0ed41f5432f8b8a13246ae8123065e0cd422c432f866a048c24984ab0a8242ac19790af0331124e6ae851f0246124c19a8a9d0aee0f7a257c053044d12ae26483351aba046c98244938246124c19a85c6893b15ec4554493866a3fe42d440ed81d603b405f806a891712242e741d782ce075a19bc32105f50416082833683fb07f413d447d8bc24e4223ac707095511ce8ce920903310fa60058ff500160bb41708904821f027408743e38b020fdc819439780b603ba1c8cba30712367a1bec0090cd50c3e286934c86170e5c2de88dc860f066c2e98cb2803b007427a42fb8efa100c975429d82ca09a214dc39110da10144ed4249976e050c65a4219808a0142109c0bf0bd9062602280e301ca062419e420d8b160382105cfd7053a12e20f4c20900a2084c0f48219171e082c106421983d20864106421383d2085c10641e983d2083410e821119fd07a65c48bb5042608320b5c30f066d053e6db8db306fa36c2089c009194503d602b83ea81b30a6c831405b817e016c9d080e30012016c05d80d9176a4dbc5d640d987c60e841c48dd6817708847cd40b9976e382c7078df906a232d202dc009017a02e40dc80bb01b20b14484814f0076036427c80e3044e06d4162834d06b602ec0dc81bb058e042c05e80b912120c1c004805b01ea044c00485e50c3e004c1674113836a00ec06c82c5069a0d6c09980bd037202ec05c8909060e0b1c00480e302262edc6cb8d01196a0bec6984113817e02ac089800b01c20024124858f016e3f2c18c8d2d07f6188c30292de81b30024071816b01b2149499d40d982d600ec05d80e3001607a411384730aaa0c2c01d862b06b602ac08e80d905910c2e00585550012038c05f81b906160b0c2f3862900260a2c1f4447381c600ec0f4822702d602ec004854d267600ec1ad80e3017e06ec0dc800b023a042c214841900261bbc498828b1bd105ae07180bf036a05aa05dc0e3017e06d405d816b82d64b0c11384ee817706d401d82c105760d340dd80bb0dca002407180ab1fc202dc07acdb701ea2e92238d0d9226a2362237c49d09b624aa233c88f25de232a044c08925f6139a17dc143059a0bec47d445d81720cf4028445987a60662066c0cd1815112e62180cf1bdd033670380cd191d109e06680d519050d4e00588e885e7117406780d518890bbe0048bb8852300245d2427f81f215aa13cc5a31fed08ee28681f484733efc25c86c50d3108a605f81dd0bd9086e1a9859683a327244d4894f13c607444dc41f581ee168c8a841f1828604420e8c0090999004600881d082d305a410d40d38a1e134c06940038016000a04ac1b90129) (ReplayFast.packedGroup 6 0x17641e9851709e6155429080cf023a00e41ad80a323e2017a067c0cf1fca459c1f940cf81a2459c067929881a30b24137833f17161aac1a6836b0fb206cc18682b8819308247da404980122e8a003c0f1033603d401380d107a60f1c1e880c91c1e3cbc74580d5042e050c09486530c8201bc89380491a4a3c1411080068253045400280f702f607dc15d8ed2819303c40cd80f5004e064c0ef80c905763ed40fb820901ee00246d78d030286044616680d3822a034c32840ff81a618fa064c193007a03d407885d9033603441e98517078e0f443088fb50192053416980091b5e370c0a1824e81930b2406485550a62002420840c98a9a19d420f8009089a13ec24a8e090dfa032207ac5d905dd03c62ec82ef087e0344004839f1c05034e33b80f109d2426a068c0091be1033e1ba82728193155430f84870eb103060048ca0814b0e6400883ac811b014423582fc810346ac28c8fb50205006e1048fb50161003e31888aa801b00342ce80a5011a002400680c1001e006c04090510596002c0ba856f20b2062c0678dc301a2026c0c68307019200246e1820917720aec0a18027035e07dc34280f70d720444328865301e21a8c14f82f504564e5442140d1814a002404680cf1b86003470680c100364d7c165800b02ea4b7409182bb060e0b640fb802b145a03dc5dc81430222194407882a1071e37ec0368dda819f003400d808d014a030400482cb001605d42e98dbf019e4b7409182bb060e365416c802b01ee47045168695176a19640f840cf801a002405280c10ba636fc046801b059605d40c6830701922ed415d802704f23652064c01b0192003a052c08d00120034060800f0036020482880cf0316091c05292dc819f002482c90fd25ba04a412985d31c1d030604086270c5e0cbc06782cf01821f42067c009001e003400d86270016079409180cf05763de4068862d00121224230807720fe024a067c00f0036033c052c1e50149033e089862f0c4e003c00d800b186e066412b849f0c5a414c5d281431282214448f80cf2015033649880fe81034a2400dc00f001a002c2ce80cd0102496428181f90035020606686270c5e18b4118800b01a600342ce85790ade0024422808d001e0cbc844824d08de07e41fe85031be237b42e980f501020d0c18d85ef21a240ac53e849f08350206313862f0c5a08c4005884507fa0cbc069800904a24e5435d864d0ede052404040cd8c4e18bc3168231001600342ce85790aea2114046813b08de06041a480cc831734bc2e98d32819b00246f88ded0ba603320c0d2592716082c2dc413b80120ff46f88ded0ba60334195938b215e4c0a066c0cd00124164696822b01eb288c527408d801a167404686270c5e18b4118800b108a048c07a846f058a0ebc1f783cd07920f9a07ac009065e0ff465582c5053a36dc167814702864112046c2c70119032601880a5814a0d7a060c32106260bc4533408d801e0b040f282c505b608cc0528256801f189c0c0800f05ba003c02880b1011a0bf4091843707a64672007c00d0c5e003c005886500a20bf40c0920301ea274c09d862d24c9003e0c0820103fe0304046856926a2147c007868b048103060c08271037603040648359241202b409540c9830206ec1548502811b1674006c01100a2064c0588533001a00440cf818100a2064c05881ff024614cc0468271018203241ac80ad0315064652a88ed05e227120c5c2bb03210236008819f030201440c980b103fe14cc135859b25123efc1ed83d7015a02340c5877e833f004402881a8801b0034101419380223ed20c0c6ab05d103d6005862d0915036e26c81ec81a307ec09b40cd893623bc884409d8ce222b2042cded043a2eb2032c8611192227c42791411169018e008800b095e1182011c59d0023154c011854b0022018c2e58043086a18b4032893080c7018c01180110b360b0c14240638022002c01c40118012154c04280230c5a24c400885cb0bb2010c11080132446018a040c081126208c423c836f12920c8480540638aa6008c31689310a96018c032d27f02da0edc03240638aa618b4498854f0a96002c21786210c5e018c23c84931099018e428836f07490046042854f0a96008c2cd85530016172c2ec804304420f1c1e8862d00261884498801100ca115c219841703024a64031824b05bd02160118553001608843168da7010a37a431782c105b20d22042c023195e172c2ec8bb1044233ec6d380130c5a166c700800b1c0602146fe86210bea214c4a184031bd102161e883c3085e30f46ef8df306aa0214122406588c611940db81b303760fbc2d240238046172a025c4b50911008e011843f0016012c01e83c715e210a41f781b90a4e067c36c404b8506008e21b804b004610fc1128065087a10a404e80091765027611083c7001232c46f08cfd1bea38246d480270ac6078407c85a10a1a050c08a86510dda086c1ab8dd508aa015a032c225004610dc2cd83dd0aa610a4327862d074a090c04e848900164354032409d80160bfc032c62f1089012e01182250b36019404e84290095027621b80cc809718bc01185530b36002c3168489086e3a14025884480cb008c2cd83d10012381a011c62d0b36019406880f50326008c21481cb013a0f1c31080db02ea01a400280090ca237e46f186ed0c25)) (q (ReplayFast.packedGroup 6 0x168429684ba80730024002402f801236ea014c4690a8d00160008de9000a37c40178ded005200e46d185d7008a170c4754045805e368c042917103d100e60148039195600046f4814501e900a60148bad005e0112014c029000a37c4221803919560b040bd402f805200bc2ec8bac805f00e465580a11b46018401780b4814300a42ec800105f900a60ad8029000203ca017c1ad000b0004002823d007232ac00280011b4600bc6db82bb016a0bf2017c039195600046f48da3028e17540678deb079e04f46f74005835e00e465580011bd2368c0a385d501922eb4002802f0056371c61d85d91bda16546c782bb1b6e033c1e88dea800b00046f480391956368c0a385d50c6a363c15d8db7019e37ac0648bad022e00140bb8c3b07a202840798dec822f00046f480391956368c0a385d5019e37ac0648bad0cb21d1c15885f71bde0f3c0798078819300e465580011bd2368c0a385d500c2009c31a8d8f057636dc0678deb01921d1c15885f71bde0f3c11e40c9807232ac03080011bd2368c0a38659000a05dc064823c807300046f48039175a045c1d18dec822f0b1c08b82c3000e0b1c6f8819b1bde36dc2fb80011bd200e45d68da30292045c222819d260a05f446f4117805200e6163819b1bde0b0c6db8117058600e402880a30311066e0cd91ab058636dc163819b1b4600042cd851f1bd22eb40a4823d071a0f3c21a8dd11bd6103c1e28de70a62377424685550c3e125449e419b8002066c1e980788337000403c82c7000217a415f8d8f1bd237c46f685d10a120b0c1e78435260a05f46f3828108aa0c2a022cded00020e8c6f44029847a00060008429005100060cf8cab008a02846f6822119f2368c0cd8000833f10b401440c987a230ea022c029085200a402280a11bda4cec28c806d01624daa014c045005237c421e8523014237b42f28103008a00a46f884411956368c21e80a11bda08840cd80b48053379c2d78045175a06a46e380a1005237b40648cab087616842d782c3033e36da0d4cde70b4201145d6843f086e32ac6f5802701f2368c0a1827f022a123432c8ddd0e8e0f1439d8dee833f37c46e38511081e18ec22c40458352368c0228cab0bb2067c6f641afa2e233e20d6c2c11be106a68d5815b814237b2022d1ab1bda0b1c6f8842d087e379c6e38da30ba645c467c81ad02b5005600a8044833746ac99d819b0a3214c4052817101923d620b8c45b1f4216ac8838373077a05c20cdc23d26760b740afc53123f1056e15f8d8e8143371c29c819b19564d2403c9321035237c46d185d3006a014410f8cf90002056c6db805300a22d6c16980a1035e0e2c05b815f05561efc22b84b8835f17cc25640a1884a07548e680a1020106a629c819b19564d246d182c100a2087c0008cf8833714e49a48079033611046f8419b80a2371c6d185d3043e0afc67c8d8f059a08b42168de682b7165415d8d8e827b0f4408bc253187503266e38de723562eb46f885110192043699d80d38a32017e298805e819317340ad8da2816b000467c8221269237b45d6810d071e37441d18de9087a01b406440019b1e03dc10482cd00022eb4013814301a500066c782251bda00042ca82c51be1000608682c91b1e0b3410480b51bd2051c2eb82f70d421a9433b8659000207ca05acdb70a5a363c16680f7041210f46e3850b005e0e046e8811703de09740cd8695053e0be405a86ad0279066e01786c8822f03dc33e867b0cb21a4c08b8319053d05ee6d182251bda087c67c8d8f035237ac08682c51b6e05ec2e282c51b6e087c67c8da31b1e0b342e181af09820b5c0cd8a9d016d06be6d181af148e25ac3558422835f0b146db85231bd617ec6f781af06420c6c4b18961069a18bc0d8852e835f37ac1628db70bf637bc98286ab023642bc18480b50642286a0d4c5951be1067e2148437087a379c6f58df10b4244943a087470dda196489680971bba0f1c61d419ba54a0d320ccc05121690636289805e8317169c14741818302152420184d4830310142008889113a0b8c4264101867a038c0804175806a22a209dc04d234504466cd817b1b5103d60288bac81e313dc278805e81a324d42368942819f09f42fc8448819332ac6d18ded175a37c41a88de680bf156c008855480af4554095403d908a1014070400780120f441e980070c22017c01e80c9078e092c06780d100220fac02b8fa681a3001c064805f07a20f4c308824b0276033e28b80f1001600444e683f910e5001e02f85d90192001c1e983c707a20b0c15d8fb50176004409d80cf001234046cb8dad196a03dc5db802704920442067c2bb0bb203442fa8009270e2ecc6c98cfd019e32c2068cfb50022002406880f4827700f41e3812982520fac02bc3ef00ae04d41bf41298a2e4de41f540f58a2e03c632386310c52155429883ab01ab03541fb894715122b3404f8ab881ab24b45398aa9013e2a52068cfb500220aec2ec85170666188c30f82d90aaa14c41f588ab03420e42067c027059a050c07b80d280bf0f441e980070bb2017c16182bb001237ac5d68cab1bde368c6c785f50286009c11d405f9f6a08842ec800707a60f4402f85cd019e00246f58bad1956092c6db8da302860ac40bd8584819f17641e3843f086a00e405191f1024a119402b92cc80bf3ed40088221007a) (ReplayFast.packedGroup 6 0x43c1f540378122037406c857f0ace01347d9809f111a01dc01b83d8814f029c67d40dd8c62024400480050c5e028204fc3cf013d036628e8513046d0246048862f0c4a18ac9b9818d060102461e980eb078a18c431780d90922024206cc62f0c5618c406c851f14e903661e980eb0aea15a4078812d057607f40988090813f18ac261809f0b3608da04fd373031a08da048c0090191019e008860726e611f2017c8d302e62332006c00d0c42188c19780c901ba1b62006c721012200348d5806718460324314812707a60f440178005234e178c21e8fff0ada0352046c0b7005d019e8d58127078e0faa00cc03900ce006414d40678c4618c431489c1000223a403389d10012027a033c9e3011a127c033848113ae469c252894e811b12f4004801900a203d45d9401980322704169801913820c9c00c89c101b2023407f81db0426074207fc01913820cc400c82d31381023600c86251381006600492af129e0d041a98019027a000404380ff020e188c033848113c6275c2058f708033276c04692af252e3f6c98b92af129e128c00c89d6827b121c14340ff8002157423f8107090203fa098c56707d5049e0049320824703e4246856508e9046e08d8403080a24fa08dc84f0802213208bc73924c903fe8bf80fe821f14c40c64109909e214c42381ab1085041e00583530b62270207fc2e9053103ce07981930c4e002c316859d078a0fac1538f4e81e710a421b80f30136064c005859d0c5a0f1414a83eb060a4692079c193252631ec0c98387192502be89380f7059a03fa01dc5f52745003608380f30076002c2ce862f02361884857800d0fb201d418680b7001202ba006c0f3020e0024002800d26c1041e94980f380223e6a06cc1db0bfd019e240844e80b30164202806680c34b7461a403f834e22aa00cc0190386002c24f84d300d6191c25382770246053200cc4d7093e134c2e286250c4200640e1906f00d60a2c20083f5001242d430f827721660c7c04f8f8715221aec20a8669093212540aa80e901360f1c922817e80334124455400180322774318801913ba188c01f89e101b200040cc8870807f043c00cc01909a600fc1d389e512a201844f0800b10e2041c1bd905f034a133c38a4061807e279400c8951080203ca01fc03f09a618844f0801912a2071c084849f09621cac80e89cb07f6273c27080610e3d0426269862113c200644a881c700c21c7c6af84dc80c31af48c38625138500fe00c895113760c64004862113c218944e190a90d761c6c01f88ea803304244f0800b10e2100c08489e1001621c400c89c303a6002419789e5024e0c8435d900b262e1934250846b13b20bf40988060821300644e181d30012134c0848293065e27941908571027a402c98b848521a2127c4e589d90766125c20a89ce821300644e1800909a6045c19789e50642357c98b4019820e006431789e080330064084413d82ca26ec0b3831b21a2276200cc01913563ebc438813d093e12840eb89d8827b1d9c1888c22803315c400487371f5a26ec39e816506521c6c00c8871032e23ac24f81cd09bd00662c1801908ee026c24f84c6820f041c08bc00b08022782030c0610ede272a087c62d13b9042619789e4820f100c43840d993ca270c4a889e1020e23ac06c80090646043c4e5918902122762087c3f70de5042683186bb0d620c8c0e284a520ae408c0e7856f0752026c980410792a2270c4f289dd074e0c8c0048d5f1fb503664f089e51386254419180d913ba0e9c2008009201503664e189e513c20c8c06c89cb001215c41f140d993860364114887081b327841918069080a041c06c823f0d76272c32686b123121afc4ec89ab20460ea47c6400181960a5c20280010b9d041e083853f13ba042408b810f1845045e0848d5f0a7e2774873871f0d7a041c0e480cb03060a5c10a8f47065e0ba44c8925d09150426083853f02122772087c3310213099c004810e820f23a429f88ea81eb0ffc47440f3864a071c253857106fa185450540df872e03aa067c39f17690336444840111150326455800480af0fac31380a0808b46d403540338b3a22aa017c0330bb200bc21e80450192167400480011b7e366c6e185d301390116017843d087e011407185fd01ca01440518344808b0114019802f085210dc06491b30932015a022c02f019214aa019c033006e0f1c026870a806700dc064803308860f741db8433087a05b406785c300120332019c037019217642ce9171006610fc0839287027e0edc1d983e5008a121c318811901c10116214843701923f842ec859d22e201442ec80c9041204640338ec91d9a344c75d85d3008900ce06485d90b3a00cc067c4bd0dde139439c81b507e100ce2ec82610bd203247f08037019e052c21a83b7076605b406f91b50065037e2228053023e24c418e8ec0819f176413085e90a4a032401b8113250e04fc16480cf01be0f0c08c8ac708063ecc46340df87ba11341da83b3021216ac7d0837f06c9033e7f08eb51d5e317475b850d028e00ac3848ead085e107c75883b30639032601780c90bb2033c01c80a10902451400480de819f03241e783d3005e10a41e2800b007218b414a91a500120eea064c3c51f6604ea05ac6ef234500be2ec802e814301ac455402f805e00e4004839d1b7d02160048dbe808b))) (q (q (ReplayFast.packedGroup 6 0x184318800b01c2077402891ab0de20cf486382190012003403c80fd07de05bc1e68451058a0462030c0bf2302005202cc00d2356054200ac051002a00348d58126802b46ac00a800d001201e42db8288802b46ac01c806b001a002403c93610912116c2db805d00b20b4c00a8fb307961b0202ec00b01ad00ce004800b01c200cc118405983b618c4076402f8b2220148e7402d87420212007c011001d009601781590469008e84680c8803b00442ce401b804600462cd801b00220fac1e2812680370074004801b0b360044093800d00c90076143801b8b360044093859b007200442bd83c507d610fc1e7800d07a6002c313862f0c5a016425f82fb1e9e0024214843d04be0184079841d060e00942e985b322020aec0448bb4802300749d0802d0016006c0088009000a18b42f540118022089a02cc337097d00b600e805100a6002c8ed93a108c1007600e9171003a0144008800b00a6118200ec0590022089c02c851f20fe017429a801d03ca15d4281825b07620abc88b802d2111007628f801d20fe01b429a85750a06063c88b827b0576422404582690b5901662cd857b003a11ac005862d00b2480c05881e907a60f3c21f83c50012189c31783ef000a06ec0ae82dd06920c0c1ae4059803a0314846845f06da3d3416d90890566140a026c1e506bd0076143801d0a3e05d4031401d8b36147c1138301274203442ba801c805b05848de400f801e188c24e83c5005a187c026402d801e188c2bb83c5093a1474016861f00b2023c19c836d0911023e0078623093a0f141b38413005a10f421485b480b310a406e83ec805b003c31183c5093a0fac39c851d001e188c2bb849d078a3e34096801d8a6a0e6c93c907e801f14741e2857f001e023431480f0801f0d9c1e793730a3a15fc00783d3078a007445580591f1a0efc209937b026a10640068fb5023a0d7c01682bb0556023c74183a11791023e047833b02360bac0668403080a28fa047c42117b6044c0a18108803b18a4318851d22b64dcc00783c5011e12049b88093062202dc12c800d007a0072049c3cf0a3a0f141e986310c52023c21f842906ce456c0048093007a097a049c20724121072047c6290c62134c1b383cf0a3a456c00783d3078a173c27281b1036a026400483ef06be027401e82990b920994223843302d603041a58e371c76311c0918e32802f005c09a8378801f0f4c1e283cf011e22ac338800f0a0a10fc214800904be11cc01e408f81860fba046c367025222aa044c3891c4d020e28f87b880ab02f4075918122e24234035403783b647c407790770c6218ac31282d3001602a41ad82bb0586016c02a803680e315c44ef4067a2c61bd40d14065844e4e8404940018a7e150c000405780ba101c1bb83b70aad013e043840102ad00ce2008004805b16ec1f7400d805a00840048739001900b60108525001200140ba85d9005a013c02b8065086e1ce41e280330c46167431886290756468c03382bb026e198c9c380d480cf092c06a406580ae013c0168021001200142ec85e904ca0f142ce88ac80af013c1e282c1058a013c0108739047204aa027c02d00421494004800502ea176439c804f22fe019400286310c5a12f4456804b04ca198c223843304bd013e7da8067009e00240108739000a10a421f843704be015c31886290c5a465c01e405780ae045a033c021234501967a780a1006609942df820e805b008409d83c50a4a05d484684b90042010c0168429087e04ac15d85bb0e720fc2016c5d90a4a00240ba8005005a04ac12a82c3058a0aec0a08083073a029a010c525001200140ba8fb50bb2010c005807100ce02248bf80b5014242340328fb3078a0f0c25c83b7004204941f2812b058a113420c8931053237fc1068e0080cb002c00480051f6a01c404480b500ca0282044c52500120014033800b02ea010c214843d086e02243148481011a0f4c1e380a300ca098c1f286b30c39023604481dd0c4610fc2148009000a019c95780432302081422e82bb05560232044c525087e10a47da807100160024002817500860284846806520f646cc7d9825b078a12e41c1810a80cf002c31881db014203b4032c3c71f65016601f805880974b2c2724029885610f40148011091e019c2f280a501e210e4299804b21620f841eb826d07820194204827480cb06e424c404b8bca00a4008851501ea03640258f37087210f4247806700ca13ac06383e080cb1794014801101ea03640258f37115a0012025c04b01ea036401480111715012e0258481009600a400884390a2a1794078842b087a123c03383e107ae023c032844103b202b48d480950782065427582bd0b75019602586230052004406c84390856019c21e800507c20f5c04785e501e203fc1e090ed01ea0294299848f08d616bc29c8315011201942ef803d05b20af40a7406581660fdc1fc806481ff00a4033801101b210e421e83e10bca123c28a84eb018f031c446933a8167225c4f98a6f0166245207ac63100970024002842b0052004424785e501b2012c45540dd83764d8a014c0290a2a179421e810281b3002c2f2855d0016123c8d580a50a664ae405182c7058247c483b92cd06e210ac08540c3818e0574061811e81a30f1483e85690b71027e068847b0c710246837864904ed017e28b805e809b) (ReplayFast.packedGroup 6 0xbc00c91970266096a023c03d000901161ca80451949003e21e800e8027004c01e4035800a00d411e803fa676179c0694035878600fa00dc01b006900fe00d803e8067006c019402f803600ba016c01b005900c600d81de8043006c010400b8036002a00fc01b128d006600d80310c46006c00c400f801e0014006801f07422ee200fc00d000a003c00f803787420e745d8401f801a00140078001003a141c21f8429086e0e8400f8b7b175e2ecc2e980f922c6019c3a3848d0cb22eac04b83c716cd009e5dc85f51765008e6ed85f51ba9003e6d58023001e0074283800d176a383421f8437085232cc01b8e051bee050c01381f522d6365415d8084804737fc0068023176900f600d803c808b050c6ce4039887e179c069834e803b00740068bb6803b007401c8dcd004610fc7004039872a001200ec00d176e00747008023873e001200ec01b196a00345db8dad0286009c00e8429087a10dc6fc8e0f0172381c07c81df022a09fc6808653091a011c10886411bc601bc1e38178803b006c65a8dad001a054c70580291c1e37640af85311b9a2edc0a1851903be44dc2a882dd01f2365c0b88df88037189c00d80810039007e00680488033006400583f9154d006620283f700310046008802326e6011430084cb0a2601ec23e80090062013c01c804d26e20efc0dd8465007a06e4007818d002e048400f84312356004a00fc3d9003e114a027c023002201142658009066a00c2026c01100fe15fa011c0452356004430f8045025e043c004803107e206e40c68533004615dc937830d0c4a0cbc01c80010316039a022c009001a00140009348801f0014000c001001d00fe000808c807b000408d40238002008a019c001007d00c600080c8805f000401e402d80020602012c0010a01008600088aa803f00048414019800222ba00ac00110a5002e00088c880072314000c003255e0084000801905a6013401c861f00b90006000801500160a4401c802d002a0a4400480eb00a201646d8400180020b4c00c804d0065000600f800103ce000400a81bf00620f7a00fc01f00430054075800101520ad200fc2d3003201340d0803880170b4c02680390016024400081e705a602dc00f8fb3002a082c111401f802a13f494182ad03623e448de4019809e00640018039009a002c21b843d00420f4c1e38599062e3ecc3234019809e010c001804d002a0a6400c82c70182002401785c3088604442384019809e0a6401c80150042001c1ea400180023e6c0104001802a03ac0228001009a009402d80a30152002c00c80150072032c2e08fb320fe0f1c1e683e502c6014c06d862500e1000600a82fd090600940058019000201540268009003e36aa02ac04d004a016c05f80151f11011601c80250016100400c4025a55e018400a80250006021410e8290804b07a4030804d004a18ac02280150c3e02dc8f88a38808b036c7a691b500aa0112012c31100c2018c169802480c70134312801e804b0134005838b02ae021c012824f01f60642030c0151f6a058a02dc0390016450a02cc5c3000d015617682e100720a941f4404d80aa3ed4377843d090212f431486230012000c3188039001600841e383d301463ecc02680d50d660c5a02ac01501d6002400a8059021a015202cc00903ba015400a8f9b0a9a176a02ac00900c1014e01c801500a60e4c9104053807200542a24035890e1572006c01500fa089401a807700a6003409340379c1638342fa8e0480070054162803905860aec02a8003001236ac1d08ba28007005416282c3057601540018fb503d5000e0018059002a03ac16280370c4a016c83b91f1037a077416182bb00aa0cb401c8063044d015600a80eb1f3602ec0038209009e002400a8055194a01445bd4055802a032c02a8ba719ee02bc6c6405580aa005402882d080c7018c84481a080c700e40059117236a187c1724059802a47c49044037802a00dc075404581b600e40058187051a0fa4173822e806f00240018037008a0b1402d801523e2041417c82c30576016407781dd05b600e403083c71f660682030c0152691016600a80bb000e002402a805900a20b5202cc015019636345d38cf7194a03dc4538645224d015600a8bb91b9e01461ca8038808b011401082c5000e013e0c28039002a00241ca8ba2808b00dc0018015008a0084162805b00120b0c15d80c123e236b46d78d8b1b5604140f180f70b460be41e382a31b420d542b183d1270e13b2022c01502c500de001801503b6037a001c0150006011401b80ea808b182c957804480074abc3058003002a18c483b8074806f005401b40458072002c28f857f0ace3ecc14582770382000c2b78015062201d483780e9013612ca00fc01f007100c61da8fb280430054075401f8016013a00ac009000a00c40358fb3002a187c018806b076e0ed405f901f003e46cc00a862b00160154041907500ea04aa00fc01500a218ac0398031001246ac07280e3014602ac0028219067a01ac863804500c641d40108fb307961144162861f003e05a405b4045806200240228004806318a400ac009000a005400691ab0062049c07e9144806302fc00a81dd001a46ac093806100a200c4378863102020cf431180630b2607f416c8059062205a405580b680c702fc84483630189016605f8059002a)) (q (ReplayFast.packedGroup 3 0x18a402580d3005e0e1414c4011897a00d2003c03f000e011c002862300020074014843700460e240138015080a007a003c029007211ac0028007008a01a402680010032017c0af8031006a0b7430f80330c5600b46d49387004a000c834800a800f00a401c8b7b0036001c008848701a500465d38bb90022007401a80d3004e1734256401ba676001e00c803916f600a4002800716ce00ac5dc8001003a143401a8429176600ec5d74019800a00a4000801d0c6210dc02180230036121c1b483890092009c017801923620d7a026c389194e050c6cf40238c6200140148001003a00c421b80430036121c0698d9f0046) (ReplayFast.packedGroup 2 0x1a00240009349001e00140008037019e4d0a000c011000e08f40028013088a111c000801d007a00545d8866f071201a46e9805f0c3e002c2008002802b001c11e80050026111421a8041088e0084000801d070a0e7c298805f004e187c00b809f00ae04e412d4011800e004401880050c62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28280 : (runProg 6 (evenMask 217) (s28280,get4 s28280 0) p28280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4504,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,Z5484,Z961,Z961⟩,⟨(R u36 Z2047 36),(R Z6867 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3200 u64 64),(R Z7559 u88 88),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z194,Z4810,Z194,Z194⟩,⟨Z1189,Z5747,Z1189,Z1189⟩,⟨(R u106 Z2269 106),(R Z7019 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3528,(R Z7681 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z446 65),(R Z4986 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,Z6255,Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R Z7318 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3735,Z7792,Z3735,Z3735⟩⟩,⟨⟨Z694,Z5146,Z694,Z694⟩,⟨(R u36 Z1821 36),Z6740,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2814 63),Z7481,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4008⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4676,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1000 82),Z5595,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2121,(R Z6934 u92 92),Z2121,Z2121⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7583,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨Z275,Z4857,Z275,Z275⟩,⟨(R Z1259 u26 26),Z5833,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,(R (R Z7083 u88 88) u92 92),Z2351,Z2351⟩,⟨Z3581,Z7702,Z3581,Z3581⟩⟩,⟨⟨(R u106 Z503 106),(R Z5011 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u22 Z1515 22),Z6547,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2575 113),Z7390,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3765,Z7834,Z3765,Z3765⟩⟩,⟨⟨(R u15 Z728 15),Z5192,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1837 36),(R Z6793 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2920 49),(R (R Z7504 u88 88) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4734 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1078 22),Z5648,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u106 Z2178 106),(R Z6956 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3352,(R Z7642 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z340 79),Z4898,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5866,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u102 Z2389 102),(R Z7110 u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3632,Z7723,Z3632,Z3632⟩⟩,⟨⟨Z577,(R Z5052 u76 76),Z577,Z577⟩,⟨Z1606,Z6627,Z1606,Z1606⟩,⟨Z2665,(R Z7430 u92 92),Z2665,Z2665⟩,Z3842⟩,⟨⟨(R u15 Z759 15),Z5265,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R Z6820 u92 92),Z1923,Z1923⟩,⟨(R u106 Z3003 106),(R Z7520 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4196⟩⟩,⟨⟨⟨Z141,Z4765,Z141,Z141⟩,⟨Z1136,Z5704,Z1136,Z1136⟩,⟨Z2230,Z6987,Z2230,Z2230⟩,⟨Z3437,(R Z7659 u92 92),Z3437,Z3437⟩⟩,⟨⟨Z379,(R Z4924 u76 76),Z379,Z379⟩,⟨Z1399,Z6057,Z1399,Z1399⟩,⟨(R Z2479 u64 64),Z7139,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3686,(R Z7749 u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z645 79),Z5115,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,Z6711,Z1712,Z1712⟩,⟨Z2700,Z7448,Z2700,Z2700⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5310,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6838,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u128 Z3108 128),(R Z7542 u88 88),(R u128 Z3108 128),(R u128 Z3108 128)⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4532,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5500,Z970,Z970⟩,⟨(R Z2054 u38 38),Z6876,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u128 Z3217 128),(R Z7563 u88 88),(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4834,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1193 22),Z5751,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7028,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3536,(R Z7685 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z452 65),(R Z4990 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z6383 u88 88),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u49 Z2543 49),(R Z7339 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3743,(R Z7799 u104 104),Z3743,Z3743⟩⟩,⟨⟨Z711,Z5169,Z711,Z711⟩,⟨(R u36 Z1825 36),(R Z6765 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2859,Z7487,Z2859,Z2859⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5604,Z1023,Z1023⟩,⟨(R u106 Z2164 106),(R Z6939 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 (R u127 Z3296 127) 128),(R Z7613 u104 104),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u102 Z286 102),Z4879,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1265 90),Z5837,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7087 u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3591,Z7708,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z513 15),(R Z5033 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1529,Z6559,Z1529,Z1529⟩,⟨(R u49 Z2595 49),(R Z7400 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3797,Z7846,Z3797,Z3797⟩⟩,⟨⟨(R u15 Z737 15),Z5219,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z6797 u88 88),Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R (R Z7508 u88 88) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4740 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1085 22),Z5655,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2183 106),(R Z6972 u92 92),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3392,(R Z7647 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z346 79),Z4902,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5870,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u102 Z2394 102),(R Z7114 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3639,Z7727,Z3639,Z3639⟩⟩,⟨⟨Z585,(R Z5056 u76 76),Z585,Z585⟩,⟨(R Z1630 u64 64),Z6663,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2678,Z7434,Z2678,Z2678⟩,Z3849⟩,⟨⟨(R u15 Z763 15),Z5289,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1958 102),(R Z6825 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3025 63),(R Z7526 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4224⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4773,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1154,Z5726,Z1154,Z1154⟩,⟨(R (R Z2241 u111 111) u123 123),Z6991,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3456,(R (R Z7667 u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z401 u104 104),(R Z4934 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1403,Z6079,Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R Z7156 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3692,Z7760,Z3692,Z3692⟩⟩,⟨⟨(R u79 Z656 79),Z5125,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1765,(R Z6719 u92 92),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z7454 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3881⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z5439,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2016,Z6845,Z2016,Z2016⟩,⟨(R (R Z3121 u92 92) u123 123),(R (R Z7547 u88 88) u104 104),(R (R Z3121 u92 92) u123 123),(R (R Z3121 u92 92) u123 123)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z5504,Z978,Z978⟩,⟨(R Z2107 u42 42),(R Z6887 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3228 u125 125),(R Z7568 u92 92),(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z4838,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1197 22),Z5825,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2318,Z7034,Z2318,Z2318⟩,⟨Z3557,Z7691,Z3557,Z3557⟩⟩,⟨⟨(R Z480 u26 26),(R Z5000 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1500,(R Z6475 u92 92),Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z7348,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3756,(R Z7824 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z718,Z5183,Z718,Z718⟩,⟨(R u36 Z1829 36),(R Z6779 u88 88),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2878,(R Z7496 u88 88),Z2878,Z2878⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,Z5628,Z1064,Z1064⟩,⟨(R u106 Z2169 106),Z6944,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u128 (R u127 Z3300 127) 128),(R Z7634 u92 92),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨Z300,Z4889,Z300,Z300⟩,⟨Z1273,Z5856,Z1273,Z1273⟩,⟨Z2378,(R Z7091 u88 88),Z2378,Z2378⟩,⟨Z3613,(R Z7714 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z531 15),(R Z5043 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1538 90),Z6583,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2623 113),(R Z7409 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3814,Z7852,Z3814,Z3814⟩⟩,⟨⟨(R u79 Z742 79),Z5239,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z6801 u88 88),Z1897,Z1897⟩,⟨Z2966,(R Z7512 u88 88),Z2966,Z2966⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4749 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1092 22),Z5662,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u106 Z2187 106),(R Z6978 u92 92),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3412,(R Z7651 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z369,(R Z4909 u76 76),Z369,Z369⟩,⟨Z1355,Z5971,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7118,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3656,Z7731,Z3656,Z3656⟩⟩,⟨⟨Z590,Z5071,Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2688,Z7438,Z2688,Z2688⟩,Z3860⟩,⟨⟨(R u15 Z767 15),Z5300,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1968 102),Z6829,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3085,(R (R Z7532 u88 88) u104 104),Z3085,Z3085⟩,Z4248⟩⟩,⟨⟨⟨Z173,Z4782,Z173,Z173⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5730,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2249,Z6999,Z2249,Z2249⟩,⟨Z3463,(R (R Z7671 u92 92) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4955 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1413,Z6099,Z1413,Z1413⟩,⟨(R u113 Z2526 113),Z7296,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3701,Z7766,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z660 79),Z5134,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1810,Z6726,Z1810,Z1810⟩,⟨(R u22 Z2768 22),Z7460,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3902⟩,⟨⟨Z940,Z5451,Z940,Z940⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z6853,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨(R u63 Z3140 63),(R (R Z7551 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4636,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z5508,Z988,Z988⟩,⟨(R u106 Z2113 106),Z6896,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3242 63),(R Z7574 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z244,Z4853,Z244,Z244⟩,⟨Z1201,Z5829,Z1201,Z1201⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7070 u92 92),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3572,Z7695,Z3572,Z3572⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5007 u76 76),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u22 Z1508 22),Z6495,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7352,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3761,(R Z7828 u104 104),Z3761,Z3761⟩⟩,⟨⟨Z722,Z5188,Z722,Z722⟩,⟨(R u36 Z1833 36),Z6784,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2884 u64 64),(R Z7500 u88 88),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5643,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u106 Z2174 106),(R Z6949 u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3323,(R Z7638 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z328 79),Z4893,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),Z5861,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u102 Z2382 102),(R Z7095 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3617,Z7718,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z556 79),(R Z5048 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6607,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R Z7424 u92 92),Z2647,Z2647⟩,Z3829⟩,⟨⟨(R u79 Z748 79),Z5255,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1905 102),(R Z6805 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7516 u88 88),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z4176⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 (R Z1101 u18 18) 22),Z5699,(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨Z2214,Z6982,Z2214,Z2214⟩,⟨Z3418,(R Z7655 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z375,(R Z4917 u76 76),Z375,Z375⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z6019,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R Z2475 u64 64),Z7125,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3666,Z7736,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z622 15),Z5094,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6695,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u100 100),Z7442,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3866⟩,⟨⟨(R u79 Z788 79),Z5305,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6834,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z3093 u64 64),(R Z7537 u88 88),(R Z3093 u64 64),(R Z3093 u64 64)⟩,Z4328⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4802,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1184 22),Z5743,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u36 Z2259 36),Z7007,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3500,(R Z7677 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z415 1),(R Z4965 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z6151,Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3716,(R Z7779 u104 104),Z3716,Z3716⟩⟩,⟨⟨Z689,Z5140,Z689,Z689⟩,⟨(R Z1815 u100 100),Z6730,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2791 102),(R Z7472 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3984⟩,⟨⟨Z950,Z5460,Z950,Z950⟩,⟨(R u36 Z2037 36),(R Z6863 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3196,(R Z7555 u88 88),Z3196,Z3196⟩,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4508,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u81 81),Z5485,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u36 Z2048 36),(R Z6868 u104 104),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3201 u64 64),(R Z7560 u88 88),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z4811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1190,Z5748,Z1190,Z1190⟩,⟨(R u106 Z2271 106),(R Z7020 u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3530,(R Z7682 u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z447 65),(R Z4987 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z6339,Z1478,Z1478⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7319 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3739,Z7794,Z3739,Z3739⟩⟩,⟨⟨Z695,Z5147,Z695,Z695⟩,⟨(R u36 Z1822 36),(R Z6741 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2815 63),Z7482,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4020⟩⟩,⟨⟨⟨Z35,Z4680,Z35,Z35⟩,⟨Z1006,Z5596,Z1006,Z1006⟩,⟨Z2122,Z6935,Z2122,Z2122⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7585,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u102 Z277 102),Z4858,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1260 u26 26),Z5834,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,(R Z7084 u88 88),Z2352,Z2352⟩,⟨Z3582,Z7703,Z3582,Z3582⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z5030 u76 76),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1516,Z6551,Z1516,Z1516⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7395,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3769,Z7835,Z3769,Z3769⟩⟩,⟨⟨(R u15 Z730 15),Z5210,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1838 36),(R (R Z6794 u88 88) u92 92),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2921 49),(R (R (R Z7505 u88 88) u92 92) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4736 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u22 Z1079 22),Z5650,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u106 Z2179 106),(R Z6957 u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3355,(R Z7643 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z341 79),Z4899,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5867,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z7111 u92 92) u104 104),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3633,Z7724,Z3633,Z3633⟩⟩,⟨⟨Z579,(R Z5053 u76 76),Z579,Z579⟩,⟨Z1617,(R Z6635 u104 104),Z1617,Z1617⟩,⟨(R u36 Z2666 36),(R Z7431 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3845⟩,⟨⟨(R u15 Z760 15),Z5266,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1955 102),(R (R Z6822 u92 92) u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7521 u88 88),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z4204⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4767,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1148,Z5705,Z1148,Z1148⟩,⟨(R (R Z2236 u111 111) u123 123),Z6988,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3439,(R (R Z7660 u92 92) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z380,(R Z4926 u76 76),Z380,Z380⟩,⟨Z1400,Z6059,Z1400,Z1400⟩,⟨(R u128 Z2492 128),(R Z7153 u104 104),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3688,(R Z7751 u104 104),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z646 79),Z5116,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6713,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z7450,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5311,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1978,Z6839,Z1978,Z1978⟩,⟨(R u128 Z3109 128),(R Z7544 u88 88),(R u128 Z3109 128),(R u128 Z3109 128)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4536,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z975,Z5501,Z975,Z975⟩,⟨Z2083,Z6879,Z2083,Z2083⟩,⟨(R u128 Z3218 128),(R Z7564 u88 88),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u65 Z225 65),Z4835,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1194 22),Z5752,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2295,Z7029,Z2295,Z2295⟩,⟨Z3540,(R Z7687 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z455,(R Z4991 u76 76),Z455,Z455⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6399 u88 88),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u49 Z2544 49),(R Z7340 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3745,(R Z7800 u104 104),Z3745,Z3745⟩⟩,⟨⟨Z712,Z5171,Z712,Z712⟩,⟨(R u36 Z1826 36),(R Z6767 u92 92),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2871,(R (R Z7489 u88 88) u92 92),Z2871,Z2871⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 Z1025 22),Z5605,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u106 Z2165 106),Z6941,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7625,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u102 Z288 102),Z4880,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u90 Z1267 90),Z5853,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z7088 u88 88) u104 104),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3594,Z7710,Z3594,Z3594⟩⟩,⟨⟨(R u15 Z517 15),(R Z5034 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1532 90),Z6563,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2597 49),(R Z7401 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3799,Z7847,Z3799,Z3799⟩⟩,⟨⟨(R u15 Z738 15),Z5220,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1892 u38 38),(R Z6798 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z7509 u88 88) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4745 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1086 22),Z5659,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2184 106),(R Z6973 u92 92),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3395,(R Z7648 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z353,Z4903,Z353,Z353⟩,⟨Z1341,Z5871,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7115 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3641,Z7728,Z3641,Z3641⟩⟩,⟨⟨Z587,Z5058,Z587,Z587⟩,⟨(R Z1631 u64 64),Z6667,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2680,Z7435,Z2680,Z2680⟩,Z3854⟩,⟨⟨(R u15 Z764 15),Z5290,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1959 102),(R Z6826 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3037 63),(R Z7528 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4232⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4776,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1167,Z5727,Z1167,Z1167⟩,⟨Z2242,Z6992,Z2242,Z2242⟩,⟨Z3458,(R (R Z7668 u92 92) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4935 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1404,Z6083,Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z7159,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3694,Z7761,Z3694,Z3694⟩⟩,⟨⟨(R u79 Z657 79),Z5126,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1770 36),Z6720,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),Z7456,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3882⟩,⟨⟨Z917,Z5440,Z917,Z917⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),Z6846,(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨(R u63 Z3125 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4552,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5505,Z979,Z979⟩,⟨(R Z2108 u42 42),(R Z6889 u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3237 63),(R (R Z7571 u92 92) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4846,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1198 22),Z5826,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2319,Z7035,Z2319,Z2319⟩,⟨Z3559,Z7692,Z3559,Z3559⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z5001 u76 76),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u22 Z1502 22),(R Z6479 u92 92),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2568 113),Z7349,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3758,(R Z7825 u104 104),Z3758,Z3758⟩⟩,⟨⟨Z719,Z5184,Z719,Z719⟩,⟨(R u36 Z1830 36),(R Z6781 u92 92),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2880 u64 64),(R Z7497 u88 88),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,Z5629,Z1065,Z1065⟩,⟨(R u106 Z2170 106),Z6945,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u128 Z3316 128),(R Z7635 u92 92),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R u15 Z308 15),Z4890,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,Z5857,Z1274,Z1274⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7092 u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3614,(R Z7715 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z550 79),(R Z5045 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1539 90),Z6587,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2624 113),(R Z7410 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3816⟩,⟨⟨(R u79 Z743 79),Z5243,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R Z6802 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2976,(R Z7513 u88 88),Z2976,Z2976⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4750 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1096 22),Z5681,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u106 Z2188 106),(R Z6979 u92 92),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3413,(R Z7652 u92 92),Z3413,Z3413⟩⟩,⟨⟨Z370,(R Z4910 u76 76),Z370,Z370⟩,⟨Z1364,(R Z5975 u88 88),Z1364,Z1364⟩,⟨Z2454,(R Z7121 u104 104),Z2454,Z2454⟩,⟨Z3661,Z7732,Z3661,Z3661⟩⟩,⟨⟨Z591,Z5072,Z591,Z591⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6683,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2691,Z7439,Z2691,Z2691⟩,Z3861⟩,⟨⟨(R u15 Z768 15),Z5301,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1969 102),Z6830,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3086,(R Z7534 u88 88),Z3086,Z3086⟩,Z4252⟩⟩,⟨⟨⟨Z179,Z4783,Z179,Z179⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5731,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u36 Z2250 36),Z7000,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3465,(R (R Z7672 u92 92) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z406,(R Z4962 u76 76),Z406,Z406⟩,⟨Z1414,Z6131,Z1414,Z1414⟩,⟨(R u113 Z2527 113),Z7302,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3703,Z7767,Z3703,Z3703⟩⟩,⟨⟨Z669,Z5135,Z669,Z669⟩,⟨(R Z1812 u100 100),Z6727,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),(R Z7469 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3922⟩,⟨⟨Z941,Z5456,Z941,Z941⟩,⟨(R (R Z2029 u111 111) u119 119),Z6854,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3177,(R Z7552 u88 88),Z3177,Z3177⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4640,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5587,Z989,Z989⟩,⟨(R u106 Z2115 106),Z6898,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3244 63),(R Z7576 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z247,Z4854,Z247,Z247⟩,⟨Z1202,Z5830,Z1202,Z1202⟩,⟨(R (R Z2345 u111 111) u125 125),Z7071,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3575,Z7696,Z3575,Z3575⟩⟩,⟨⟨(R u90 Z491 90),(R Z5008 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u22 Z1509 22),(R Z6507 u104 104),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2572 113),Z7357,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3762,(R Z7830 u104 104),Z3762,Z3762⟩⟩,⟨⟨Z723,Z5189,Z723,Z723⟩,⟨(R u36 Z1834 36),(R Z6786 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u128 Z2896 128),(R (R Z7501 u88 88) u92 92),(R u128 Z2896 128),(R u128 Z2896 128)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4728,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5645,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 Z2175 106),(R (R Z6952 u88 88) u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3324,(R Z7639 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z331 79),Z4894,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5863,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u102 Z2383 102),Z7103,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3618,Z7719,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z557 79),(R Z5049 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6611,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,(R Z7425 u92 92),Z2652,Z2652⟩,Z3830⟩,⟨⟨(R u79 Z751 79),Z5256,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1906 102),(R Z6806 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7517 u88 88),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4757,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 (R Z1102 u18 18) 22),Z5700,(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨Z2217,Z6983,Z2217,Z2217⟩,⟨Z3420,(R Z7656 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z376,(R Z4918 u76 76),Z376,Z376⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z6027,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2476,Z7126,Z2476,Z2476⟩,⟨Z3680,Z7737,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z632 15),Z5098,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6699,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u100 100),Z7443,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3868⟩,⟨⟨(R u79 Z792 79),Z5307,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6835,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z3094 u64 64),(R Z7538 u88 88),(R Z3094 u64 64),(R Z3094 u64 64)⟩,Z4340⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4805,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1185 22),Z5744,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u36 Z2260 36),Z7008,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3503,(R Z7678 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z426 1),(R Z4979 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z6159,Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z7315 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3719,(R Z7780 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z690,Z5143,Z690,Z690⟩,⟨Z1817,(R Z6734 u88 88),Z1817,Z1817⟩,⟨(R u102 Z2793 102),Z7474,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3992⟩,⟨⟨Z951,Z5461,Z951,Z951⟩,⟨Z2038,(R Z6864 u104 104),Z2038,Z2038⟩,⟨Z3197,(R Z7556 u88 88),Z3197,Z3197⟩,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u81 81),Z5495,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u36 Z2049 36),Z6873,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3203 u64 64),(R Z7561 u88 88),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z4812,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1191,Z5749,Z1191,Z1191⟩,⟨Z2274,(R Z7021 u104 104),Z2274,Z2274⟩,⟨Z3531,(R Z7683 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z449 65),(R Z4988 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R Z6363 u88 88),Z1481,Z1481⟩,⟨Z2541,(R Z7332 u92 92),Z2541,Z2541⟩,⟨Z3741,Z7796,Z3741,Z3741⟩⟩,⟨⟨Z697,Z5167,Z697,Z697⟩,⟨(R u36 Z1823 36),Z6742,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u63 Z2821 63),Z7484,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1012 82),Z5600,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2135,Z6936,Z2135,Z2135⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7592,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R u102 Z282 102),Z4877,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u90 Z1262 90),Z5835,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2358,(R Z7085 u88 88),Z2358,Z2358⟩,⟨Z3586,(R Z7705 u104 104),Z3586,Z3586⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z5031 u76 76),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u22 Z1520 22),Z6553,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7397,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3771,Z7840,Z3771,Z3771⟩⟩,⟨⟨(R u15 Z732 15),Z5211,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1840 36),(R Z6795 u88 88),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u49 Z2926 49),(R (R Z7506 u88 88) u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4738 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1080 22),Z5651,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u106 Z2180 106),(R Z6958 u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3357,(R (R Z7645 u92 92) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z343 79),Z4900,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5868,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7112 u92 92),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3635,Z7725,Z3635,Z3635⟩⟩,⟨⟨Z580,(R Z5054 u76 76),Z580,Z580⟩,⟨Z1627,Z6655,Z1627,Z1627⟩,⟨(R u36 Z2667 36),(R Z7432 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3847⟩,⟨⟨(R u15 Z761 15),Z5267,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1956 102),(R Z6823 u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7522 u88 88),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z4208⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4769,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1151,Z5706,Z1151,Z1151⟩,⟨(R (R Z2238 u111 111) u123 123),Z6989,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3452,(R Z7662 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z390,(R Z4929 u76 76),Z390,Z390⟩,⟨Z1401,Z6063,Z1401,Z1401⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z7154 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3690,(R Z7752 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z647 79),Z5123,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6716,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2719 49),Z7451,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3879⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z5312,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z1990,(R Z6841 u104 104),Z1990,Z1990⟩,⟨Z3111,(R Z7545 u88 88),Z3111,Z3111⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z5502,Z976,Z976⟩,⟨(R Z2104 u42 42),Z6881,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u128 Z3219 128),(R Z7565 u88 88),(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u65 Z226 65),Z4836,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1195 22),Z5823,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2300,Z7030,Z2300,Z2300⟩,⟨Z3553,Z7688,Z3553,Z3553⟩⟩,⟨⟨Z459,(R Z4997 u76 76),Z459,Z459⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z6455 u92 92),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u49 Z2546 49),Z7343,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3746,(R Z7820 u104 104),Z3746,Z3746⟩⟩,⟨⟨Z714,Z5178,Z714,Z714⟩,⟨(R u36 Z1827 36),Z6768,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2872,(R Z7491 u88 88),Z2872,Z2872⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4700,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1027 22),Z5606,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u106 Z2166 106),Z6942,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7630,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R u102 Z291 102),Z4881,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1268 90),Z5854,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u106 Z2375 106),(R Z7089 u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3595,(R Z7712 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z518 15),(R Z5035 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),Z6567,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2598 49),(R (R Z7404 u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3810,Z7848,Z3810,Z3810⟩⟩,⟨⟨(R u15 Z739 15),Z5221,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1893 u38 38),(R (R Z6799 u88 88) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2961 u123 123) u125 125),(R (R Z7510 u88 88) u92 92),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4747 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1090 22),Z5660,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u106 Z2185 106),(R (R Z6975 u92 92) u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3397,(R Z7649 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z365,(R Z4904 u76 76),Z365,Z365⟩,⟨Z1343,Z5872,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7116 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3652,Z7729,Z3652,Z3652⟩⟩,⟨⟨Z588,Z5062,Z588,Z588⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),Z6671,(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨Z2682,Z7436,Z2682,Z2682⟩,Z3858⟩,⟨⟨(R u15 Z765 15),Z5291,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1960 102),(R Z6827 u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3071,(R Z7529 u88 88),Z3071,Z3071⟩,Z4240⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4780,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5728,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u36 Z2247 36),Z6996,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3460,(R (R Z7669 u92 92) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4936 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1411,Z6091,Z1411,Z1411⟩,⟨(R u49 Z2524 49),Z7165,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3697,Z7762,Z3697,Z3697⟩⟩,⟨⟨(R u79 Z658 79),Z5127,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1808,Z6721,Z1808,Z1808⟩,⟨(R (R Z2750 u119 119) u125 125),Z7458,(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,Z3885⟩,⟨⟨Z935,Z5441,Z935,Z935⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6849 u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4628,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z5506,Z980,Z980⟩,⟨(R u106 Z2110 106),Z6890,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3238 63),(R Z7572 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1199,Z5827,Z1199,Z1199⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7056 u92 92),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3560,Z7693,Z3560,Z3560⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z5004 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1503,(R Z6483 u92 92),Z1503,Z1503⟩,⟨(R u113 Z2569 113),Z7350,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3759,(R Z7826 u104 104),Z3759,Z3759⟩⟩,⟨⟨Z720,Z5185,Z720,Z720⟩,⟨(R u36 Z1831 36),Z6782,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2881 u64 64),(R Z7498 u88 88),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4716,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1069,Z5630,Z1069,Z1069⟩,⟨(R u106 Z2171 106),(R (R Z6947 u88 88) u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3317,(R (R Z7636 u92 92) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z309 15),Z4891,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,Z5858,Z1277,Z1277⟩,⟨(R u106 Z2380 106),(R Z7093 u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3615,(R Z7716 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z551 79),(R Z5046 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1545 90),Z6591,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2636 113),Z7418,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3823⟩,⟨⟨(R u79 Z744 79),Z5244,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R Z6803 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2987 u26 26),(R Z7514 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4751,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 (R Z1097 u18 18) 22),Z5694,(R u22 (R Z1097 u18 18) 22),(R u22 (R Z1097 u18 18) 22)⟩,⟨Z2189,(R Z6980 u92 92),Z2189,Z2189⟩,⟨Z3415,(R (R Z7653 u92 92) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z372,(R Z4915 u76 76),Z372,Z372⟩,⟨Z1366,Z5991,Z1366,Z1366⟩,⟨Z2465,Z7123,Z2465,Z2465⟩,⟨Z3663,(R Z7734 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z618,Z5089,Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6687,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u100 100),Z7440,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3863⟩,⟨⟨(R u79 Z786 79),Z5303,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1970 102),(R Z6832 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3087,(R Z7535 u88 88),Z3087,Z3087⟩,Z4320⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4800,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),Z5738,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u36 Z2251 36),Z7004,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3467,(R Z7674 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u1 Z411 1),(R Z4963 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1415 u26 26),Z6139,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2528 113),(R (R Z7308 u88 88) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3704,(R Z7777 u104 104),Z3704,Z3704⟩⟩,⟨⟨Z671,Z5136,Z671,Z671⟩,⟨(R Z1813 u100 100),Z6728,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2782 102),(R Z7470 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,(R Z3976 u76 76)⟩,⟨⟨Z948,Z5458,Z948,Z948⟩,⟨(R u36 Z2035 36),(R Z6856 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3194,(R Z7553 u88 88),Z3194,Z3194⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,Z5593,Z990,Z990⟩,⟨(R u106 Z2116 106),Z6921,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z7577 u92 92),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u22 Z261 22),Z4855,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1235,Z5831,Z1235,Z1235⟩,⟨(R (R Z2347 u111 111) u125 125),Z7078,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3578,(R Z7698 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z5009 u76 76),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1510,Z6535,Z1510,Z1510⟩,⟨(R u113 Z2573 113),(R Z7378 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3763,(R Z7831 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z726 15),Z5190,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1835 36),Z6790,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u119 119),(R (R Z7502 u88 88) u92 92),(R (R (R Z2908 u88 88) u104 104) u119 119),(R (R (R Z2908 u88 88) u104 104) u119 119)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4732,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5646,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u106 Z2176 106),(R Z6954 u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3325,(R Z7640 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z334 79),Z4896,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1321 90),Z5864,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z7107 u92 92),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3619,Z7720,Z3619,Z3619⟩⟩,⟨⟨(R Z562 u76 76),(R Z5050 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6615,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2661 36),(R (R Z7427 u92 92) u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3831⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5260,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1911,(R Z6818 u92 92),Z1911,Z1911⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7518 u88 88),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z5702,Z1129,Z1129⟩,⟨Z2219,(R Z6985 u104 104),Z2219,Z2219⟩,⟨Z3432,(R Z7657 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z377,(R Z4919 u76 76),Z377,Z377⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z6031,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R Z2477 u64 64),Z7131,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3683,Z7738,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z633 15),Z5099,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6703,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u100 100),Z7444,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3873⟩,⟨⟨(R u79 Z793 79),Z5308,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6836,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z3096 u64 64),(R (R Z7539 u88 88) u104 104),(R Z3096 u64 64),(R Z3096 u64 64)⟩,Z4352⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4808,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1186 22),Z5745,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2261,(R Z7017 u104 104),Z2261,Z2261⟩,⟨Z3505,(R Z7679 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z434 65),(R Z4980 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1468,Z6163,Z1468,Z1468⟩,⟨(R u113 Z2534 113),(R Z7316 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3724,Z7788,Z3724,Z3724⟩⟩,⟨⟨Z691,Z5144,Z691,Z691⟩,⟨(R u36 Z1819 36),(R Z6736 u92 92),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u102 Z2796 102),Z7479,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z4000⟩,⟨⟨Z952,Z5462,Z952,Z952⟩,⟨Z2039,(R Z6865 u104 104),Z2039,Z2039⟩,⟨(R Z3198 u64 64),(R Z7557 u88 88),(R Z3198 u64 64),(R Z3198 u64 64)⟩,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z969 u81 81),Z5499,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2050,Z6875,Z2050,Z2050⟩,⟨(R u128 Z3214 128),(R Z7562 u88 88),(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u1 Z213 1),Z4827,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,Z5750,Z1192,Z1192⟩,⟨(R u106 Z2280 106),Z7024,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3533,(R Z7684 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z450 65),(R Z4989 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1494 u95 95),(R (R Z6375 u88 88) u104 104),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2542 49),(R Z7333 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3742,(R Z7797 u104 104),Z3742,Z3742⟩⟩,⟨⟨Z705,Z5168,Z705,Z705⟩,⟨(R u36 Z1824 36),Z6746,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2826 63),Z7486,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5603,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2163 106),Z6937,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7602,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨Z284,Z4878,Z284,Z284⟩,⟨(R u90 Z1264 90),Z5836,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2364,(R Z7086 u88 88),Z2364,Z2364⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩,⟨⟨Z512,(R Z5032 u76 76),Z512,Z512⟩,⟨(R u90 Z1527 90),Z6555,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2594,(R (R Z7399 u88 88) u92 92),Z2594,Z2594⟩,⟨Z3773,Z7844,Z3773,Z3773⟩⟩,⟨⟨(R u15 Z734 15),Z5218,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1843 36),(R Z6796 u88 88),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2930 49),(R (R Z7507 u88 88) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4739 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1084 22),Z5652,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u106 Z2182 106),(R Z6971 u92 92),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3375,(R Z7646 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z344 79),Z4901,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5869,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u106 Z2393 106),(R Z7113 u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3637,Z7726,Z3637,Z3637⟩⟩,⟨⟨Z581,(R Z5055 u76 76),Z581,Z581⟩,⟨(R Z1629 u64 64),Z6659,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2669,(R Z7433 u92 92),Z2669,Z2669⟩,Z3848⟩,⟨⟨(R u15 Z762 15),Z5288,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1957 102),(R Z6824 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z3024 63),(R (R Z7524 u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4212⟩⟩,⟨⟨⟨Z158,Z4772,Z158,Z158⟩,⟨Z1153,Z5707,Z1153,Z1153⟩,⟨(R (R Z2240 u111 111) u123 123),Z6990,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3455,(R Z7666 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R Z400 u88 88),(R Z4933 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1402,Z6071,Z1402,Z1402⟩,⟨(R u49 Z2511 49),(R Z7155 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3691,Z7754,Z3691,Z3691⟩⟩,⟨⟨(R u79 Z648 79),Z5124,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6717 u88 88),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2732 113),Z7452,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3880⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z5432,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2002,Z6843,Z2002,Z2002⟩,⟨(R u128 Z3114 128),(R (R Z7546 u88 88) u104 104),(R u128 Z3114 128),(R u128 Z3114 128)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4544,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z977,Z5503,Z977,Z977⟩,⟨(R Z2105 u42 42),Z6886,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3223,(R Z7566 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z227 65),Z4837,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1196 22),Z5824,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2312,Z7032,Z2312,Z2312⟩,⟨Z3555,(R Z7690 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z460,(R Z4999 u76 76),Z460,Z460⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z6467 u92 92) u104 104),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u49 Z2547 49),(R Z7346 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3747,(R Z7823 u104 104),Z3747,Z3747⟩⟩,⟨⟨Z717,Z5181,Z717,Z717⟩,⟨(R u36 Z1828 36),Z6776,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2875,(R (R Z7494 u88 88) u104 104),Z2875,Z2875⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4704,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,Z5607,Z1063,Z1063⟩,⟨(R u106 Z2167 106),Z6943,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7633 u92 92),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R Z294 u86 86),Z4882,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1271 90),Z5855,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u102 Z2376 102),(R Z7090 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3596,(R Z7713 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z519 15),(R Z5042 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,Z6579,Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R Z7408 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3813,Z7851,Z3813,Z3813⟩⟩,⟨⟨(R u15 Z741 15),Z5236,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R Z6800 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2965,(R (R Z7511 u88 88) u92 92),Z2965,Z2965⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4748 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1091 22),Z5661,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u106 Z2186 106),(R Z6977 u92 92),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3399,(R Z7650 u92 92),Z3399,Z3399⟩⟩,⟨⟨Z366,(R Z4908 u76 76),Z366,Z366⟩,⟨Z1349,Z5967,Z1349,Z1349⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7117 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3653,Z7730,Z3653,Z3653⟩⟩,⟨⟨Z589,Z5070,Z589,Z589⟩,⟨Z1659,Z6675,Z1659,Z1659⟩,⟨Z2686,(R Z7437 u104 104),Z2686,Z2686⟩,Z3859⟩,⟨⟨(R u15 Z766 15),Z5299,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1967 102),(R Z6828 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3080,(R Z7530 u88 88),Z3080,Z3080⟩,Z4244⟩⟩,⟨⟨⟨Z162,Z4781,Z162,Z162⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5729,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2248,Z6998,Z2248,Z2248⟩,⟨Z3462,(R (R Z7670 u92 92) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4953 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1412,Z6095,Z1412,Z1412⟩,⟨(R u113 Z2525 113),Z7170,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3699,Z7764,Z3699,Z3699⟩⟩,⟨⟨(R u79 Z659 79),Z5130,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1809,Z6722,Z1809,Z1809⟩,⟨Z2753,Z7459,Z2753,Z2753⟩,Z3886⟩,⟨⟨Z939,Z5443,Z939,Z939⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z6851,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨(R u63 Z3128 63),(R (R Z7550 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z987,Z5507,Z987,Z987⟩,⟨(R u106 Z2112 106),(R Z6894 u104 104),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3239 63),(R Z7573 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4851,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,Z5828,Z1200,Z1200⟩,⟨(R Z2343 u111 111),(R Z7068 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3561,Z7694,Z3561,Z3561⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5006 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1504,(R Z6487 u92 92),Z1504,Z1504⟩,⟨(R u113 Z2570 113),Z7351,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3760,(R Z7827 u104 104),Z3760,Z3760⟩⟩,⟨⟨Z721,Z5187,Z721,Z721⟩,⟨(R u36 Z1832 36),Z6783,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2883 u64 64),(R Z7499 u88 88),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4720,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5640,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u106 Z2173 106),(R Z6948 u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3319,(R Z7637 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z320 15),Z4892,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,Z5859,Z1280,Z1280⟩,⟨(R u106 Z2381 106),(R Z7094 u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3616,(R Z7717 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z555 79),(R Z5047 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1550 u86 86),Z6599,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2645 u119 119) u123 123),(R Z7423 u92 92),(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩,Z3826⟩,⟨⟨(R u79 Z747 79),Z5245,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),(R Z6804 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7515 u88 88) u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4753,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 (R Z1098 u18 18) 22),Z5698,(R u22 (R Z1098 u18 18) 22),(R u22 (R Z1098 u18 18) 22)⟩,⟨Z2192,(R Z6981 u92 92),Z2192,Z2192⟩,⟨Z3417,(R Z7654 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z374,(R Z4916 u76 76),Z374,Z374⟩,⟨(R (R Z1388 u92 92) u95 95),Z6011,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2469,Z7124,Z2469,Z2469⟩,⟨Z3665,Z7735,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z621 15),Z5091,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6691,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2695,Z7441,Z2695,Z2695⟩,Z3864⟩,⟨⟨(R u79 Z787 79),Z5304,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6833,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z3091,(R Z7536 u88 88),Z3091,Z3091⟩,Z4324⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4801,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1183 22),Z5740,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2252,Z7006,Z2252,Z2252⟩,⟨Z3498,(R Z7676 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z414 1),(R Z4964 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1418 u26 26),Z6147,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2530 113),(R Z7310 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3706,(R Z7778 u104 104),Z3706,Z3706⟩⟩,⟨⟨Z688,Z5137,Z688,Z688⟩,⟨(R Z1814 u100 100),Z6729,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2787 102),(R Z7471 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3980⟩,⟨⟨Z949,Z5459,Z949,Z949⟩,⟨(R u36 Z2036 36),Z6862,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3195,(R Z7554 u88 88),Z3195,Z3195⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4648,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z999 82),Z5594,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u106 Z2119 106),(R Z6932 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7578,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R Z269 u38 38),Z4856,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1256 u26 26),Z5832,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,Z7080,Z2348,Z2348⟩,⟨Z3579,Z7701,Z3579,Z3579⟩⟩,⟨⟨(R u90 Z502 90),(R Z5010 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u22 Z1514 22),Z6539,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7389,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3764,(R Z7832 u104 104),Z3764,Z3764⟩⟩,⟨⟨(R u15 Z727 15),Z5191,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1836 36),Z6791,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2912,(R (R Z7503 u88 88) u92 92),Z2912,Z2912⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4733 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1075 u81 81),Z5647,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2177 106),(R Z6955 u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3351,(R Z7641 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z335 79),Z4897,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5865,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u102 Z2388 102),(R Z7108 u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3620,Z7721,Z3620,Z3620⟩⟩,⟨⟨Z568,(R Z5051 u76 76),Z568,Z568⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6623,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2664 36),(R Z7429 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3832⟩,⟨⟨Z758,Z5264,Z758,Z758⟩,⟨Z1913,(R Z6819 u92 92),Z1913,Z1913⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7519 u88 88),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4188⟩⟩,⟨⟨⟨Z139,Z4764,Z139,Z139⟩,⟨Z1130,Z5703,Z1130,Z1130⟩,⟨Z2224,Z6986,Z2224,Z2224⟩,⟨Z3434,(R Z7658 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z378,(R Z4920 u76 76),Z378,Z378⟩,⟨(R (R Z1393 u95 95) u123 123),Z6043,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2478 u64 64),Z7135,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3684,Z7739,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z634 15),Z5101,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6707,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u100 100),(R Z7446 u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3874⟩,⟨⟨(R Z810 u76 76),Z5309,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1975 102),Z6837,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3097 u64 64),(R Z7541 u88 88),(R Z3097 u64 64),(R Z3097 u64 64)⟩,Z4356⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4809,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1187,Z5746,Z1187,Z1187⟩,⟨(R u36 Z2262 36),(R Z7018 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3527,(R Z7680 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z437 65),(R Z4983 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,Z6167,Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R Z7317 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3733,Z7789,Z3733,Z3733⟩⟩,⟨⟨Z692,Z5145,Z692,Z692⟩,⟨(R u36 Z1820 36),Z6737,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2801 u86 86),Z7480,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z4004⟩,⟨⟨Z960,Z5463,Z960,Z960⟩,⟨Z2040,(R Z6866 u104 104),Z2040,Z2040⟩,⟨(R Z3199 u64 64),(R Z7558 u88 88),(R Z3199 u64 64),(R Z3199 u64 64)⟩,Z4500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28280 ok28280)
