import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s37411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 57349) (lf 57349)) (node (lf 121506840682637) (lf 1135007172595253302) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 7896161319033439420456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 9002749773083725561864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9739988966106397196292) (lf 3375457) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239321546759) (lf 684626311150501904) (lf 30239321546759) (lf 30239321546759)) (node (lf 133605361344659) (lf 9150512902146787754038) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 1098955282677432332) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 96218744414351) (lf 9150287705672744402968) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696388745191309338) (lf 14966423564) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056315) (lf 9003056033251550101540) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 107213658357800) (lf 5838675991) (lf 5838675991)) (node (lf 11511308769138242404376) (lf 7822176177757792567324) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 7315693637) (lf 14094426194) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 120959567364166) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 1826977) (lf 954868685058244672) (lf 1826977) (lf 1826977)) (node (lf 15772377291) (lf 837769590141796396) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 120955406614536) (lf 16980517101) (lf 16980517101))) (node (node (lf 11342585993) (lf 3244397) (lf 11342585993) (lf 11342585993)) (node (lf 31338833174565) (lf 756683905188560912) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135158293) (lf 9150539929242110165056) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114419) (lf 120956211920916) (lf 16712114419) (lf 16712114419))) (node (node (lf 720655664502898824) (lf 878287699444989976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282388627) (lf 927825091356885016) (lf 12282388627) (lf 12282388627)) (node (lf 68725718605853) (lf 1004418175557320724) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 9002812839971183280166) (lf 2072701) (lf 2072701))) (node (node (lf 1677910025) (lf 95668450738220) (lf 1677910025) (lf 1677910025)) (node (lf 1581243) (lf 7822284264148849655836) (lf 1581243) (lf 1581243)) (node (lf 7986798631) (lf 1062972119552196658) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 129757136912476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 270361) (lf 1080977167783411747) (lf 270361) (lf 270361)) (node (lf 44535523139655) (lf 1080980466318344236) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 9002956938666584981512) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 127554691580068) (lf 1080943082922672144) (lf 127554691580068) (lf 127554691580068)) (node (lf 120960574963860) (lf 9298122900026426048596) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121147507) (lf 8117315080136474017828) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 954870333587488792) (lf 12013756563) (lf 12013756563)) (node (lf 1351829) (lf 7896026202248525037592) (lf 1351829) (lf 1351829)) (node (lf 1827031) (lf 1062972118612672548) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 801734195918815274) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 119859854393388) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 864783491727196200) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 1099000918181838922) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178773) (lf 127550328700984) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 11208302727) (lf 11208302727)) (node (lf 1351843) (lf 1080981569252753494) (lf 1351843) (lf 1351843)) (node (lf 7583965201) (lf 7822347324439237607470) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731837160) (lf 765688906225369100) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537279629) (lf 107215269134371) (lf 10537279629) (lf 10537279629)) (node (lf 837765199679471754) (lf 8855391997673941401616) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1108007568553853078) (lf 14966390792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 127554355527716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408787) (lf 864780749122306076) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 9150512885654113337368) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 122606955462698) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 13556596792) (lf 2056431) (lf 2056431))) (node (node (lf 51129237069837) (lf 1080959579020197934) (lf 51129237069837) (lf 51129237069837)) (node (lf 1728707) (lf 9297978760649094119464) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 6051198663690790535176) (lf 16175145129) (lf 16175145129)) (node (lf 3522847) (lf 1099008059235991620) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3506479) (lf 90119) (lf 90119)) (node (lf 14832345229) (lf 927848738104918074) (lf 14832345229) (lf 14832345229)) (node (lf 15570878600) (lf 9298113868637915480104) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930661) (lf 93467615510536) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9740061028098951421956) (lf 3514795) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 96218610196615) (lf 7084234350616960499728) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206032956583854226) (lf 9150666024534118629430) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 6567779561946705330196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 954852740864573456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 7084306412609045069848) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733373595) (lf 1062972117002059788) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 765703199876530214) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268893319) (lf 864783498371137576) (lf 10268893319) (lf 10268893319)) (node (lf 32439015923739) (lf 819740897712635932) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 15571083368) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 120959835799626) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 1564823) (lf 981890282822516800) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 1116992771199516716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 7305712368694143107080) (lf 7584211023) (lf 7584211023))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999399) (lf 7822176171160722800656) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852433477) (lf 9150666030031676768320) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028069) (lf 801722102096216084) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662154376) (lf 89620398571544) (lf 87970662154376) (lf 87970662154376)) (node (lf 16308920467) (lf 1080947480969183256) (lf 16308920467) (lf 16308920467)) (node (lf 68725718556701) (lf 12819136548) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619436) (lf 1098969576328593446) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3825410057) (lf 107214866432044) (lf 3825410057) (lf 3825410057)) (node (lf 2072763) (lf 8855364982673246896156) (lf 2072763) (lf 2072763)) (node (lf 15638257863) (lf 122609103093816) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 134156257230956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 10805813401) (lf 1117005970372755534) (lf 10805813401) (lf 10805813401)) (node (lf 12322920481182758518798) (lf 1117010363385823276) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856946257) (lf 666609715228344332) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944059559947) (lf 3391869) (lf 15944059559947) (lf 15944059559947)) (node (lf 127554691563656) (lf 7084369458605781860368) (lf 127554691563656) (lf 127554691563656)) (node (lf 1761367) (lf 9150666041026793046100) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 765702101170208804) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 1080953530968047640) (lf 1220629) (lf 1220629)) (node (lf 134152365310100) (lf 7084387477402337886232) (lf 134152365310100) (lf 134152365310100)) (node (lf 1585337443753263136) (lf 14966636582) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 9445872513900345131228) (lf 1062942977796112426) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 136352529055788) (lf 6107389979) (lf 6107389979)) (node (lf 1441187619047669792) (lf 981877083783659560) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16175145191) (lf 1098993770618060882) (lf 16175145191) (lf 16175145191)) (node (lf 3326229) (lf 990907372917112888) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 11208417415) (lf 11208417415)) (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 63227757748243) (lf 9150539919346505515054) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753663525096) (lf 97865930522636) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3154255887) (lf 878285499884830736) (lf 3154255887) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 9150666003643397701648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 712729) (lf 122604673859592) (lf 712729) (lf 712729)) (node (lf 66528306077753) (lf 7305712384087305895972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876933) (lf 963859940924637212) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220062870) (lf 9150539907251877609496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990891) (lf 14966734898) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 15570108472) (lf 2023615) (lf 2023615))) (node (node (lf 10478164982626875818004) (lf 837769597188259894) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11953940565910645915652) (lf 7600923341861002149928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 666607516205088776) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 9003074085033454960744) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 1106053) (lf 1106053)) (node (lf 221199) (lf 963877535123947578) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 8855419032465845207080) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 8117333079141820743688) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268778631) (lf 3309923) (lf 10268778631) (lf 10268778631)) (node (lf 100617059360903) (lf 8855121781696298680336) (lf 100617059360903) (lf 100617059360903)) (node (lf 5704933445) (lf 8855419042361449857082) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867093) (lf 747678905762365460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 981874338628845584) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 8043537104443686584344) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 1004393986301149204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 11140628518) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 954870334661230632) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 963856087935975452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 16376389748) (lf 16443613413) (lf 16443613413)) (node (lf 1157563659344281792) (lf 14093533264) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 8191210140627507527822) (lf 1116998271643877440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611341) (lf 954868679756480556) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 74772159856648) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3506545) (lf 5033517067) (lf 5033517067)) (node (lf 57727112224777) (lf 9150341744470226436112) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995510293) (lf 8855392031758801862734) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 945837291111645204) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 819744752580083736) (lf 5570207763) (lf 5570207763)) (node (lf 133603213598867) (lf 7084333434206809341976) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353243) (lf 105014366765092) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025498824900700) (lf 108863060230186) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 720660063086346376) (lf 107215269134380) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980123805) (lf 9150539909450900865052) (lf 16980123805) (lf 16980123805)) (node (lf 16577781959) (lf 122608834625604) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 891810587452407858) (lf 3178765) (lf 3178765)))) (node (node (node (lf 738671712145571973) (lf 3195211) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12953329817) (lf 981901277938794580) (lf 12953329817) (lf 12953329817)) (node (lf 1071978770998051014) (lf 1135039055815114796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 738667308461096972) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957888517) (lf 3359103) (lf 24740957888517) (lf 24740957888517)) (node (lf 58827831877675) (lf 7822284257551779889168) (lf 58827831877675) (lf 58827831877675)) (node (lf 7986667591) (lf 9298276025712291807322) (lf 7986667591) (lf 7986667591)) (node (lf 16712130791) (lf 97867541135396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 756694358065217564) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 7822284261949826400280) (lf 31339772698647) (lf 31339772698647)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 974959) (lf 108863597101106) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 837765199141748782) (lf 14698127515) (lf 14698127515)) (node (lf 140750441922720) (lf 7822203205952626606120) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257833) (lf 6051162634893771505672) (lf 15638257833) (lf 15638257833)) (node (lf 3473693) (lf 1099008059235991608) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 1117012567442522202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 133605092925651) (lf 7822257256844736544822) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896947) (lf 120955675049996) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239495) (lf 878294295977984016) (lf 3154239495) (lf 3154239495)) (node (lf 59926403915789) (lf 6420169582758764707864) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120868889) (lf 105012487913480) (lf 8120868889) (lf 8120868889)) (node (lf 136905775554793) (lf 990882084149461028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525670533) (lf 1080971123422527516) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023607) (lf 9298122867041077215256) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990819) (lf 1564740) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 13556596804) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361557) (lf 954863187500105782) (lf 10537361557) (lf 10537361557)) (node (lf 12027664488512300269574) (lf 9150449844055423057960) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 9002677715489687502856) (lf 16846266603) (lf 16846266603)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1597573) (lf 1597573)) (node (lf 1319067) (lf 1116999922454822970) (lf 1319067) (lf 1319067)) (node (lf 12175328519691862294538) (lf 9298275998224501112872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 9127362568) (lf 16175177963) (lf 16175177963))) (node (node (lf 10268778629) (lf 3260777) (lf 10268778629) (lf 10268778629)) (node (lf 8486285992611741450374) (lf 702640709660016656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045651) (lf 9150512907644345892928) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 9932668948) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035389081661512712200) (lf 1116982327450206224) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11289920815357227327522) (lf 783709901133545496) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6241869909) (lf 1004400583371014164) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 120957419880486) (lf 16846250203) (lf 16846250203))) (node (node (lf 7896026202252887867526) (lf 1080956280485314600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845856947) (lf 1134992876326191132) (lf 16845856947) (lf 16845856947)) (node (lf 1892455) (lf 1004411580500721714) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 16375513168) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 4362346525) (lf 954876381639639118) (lf 4362346525) (lf 4362346525)) (node (lf 129757137682572) (lf 954876376337989676) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194287) (lf 990866690986770440) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3309941) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 864770297587662864) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510330785941) (lf 9298239990318203011150) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 6272640672762163413028) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013707411) (lf 878307490654584856) (lf 12013707411) (lf 12013707411)) (node (lf 2007219) (lf 6863008534118911098904) (lf 2007219) (lf 2007219)) (node (lf 14832803997) (lf 1004413778584485924) (lf 14832803997) (lf 14832803997)) (node (lf 16980599005) (lf 120957688315946) (lf 16980599005) (lf 16980599005))) (node (node (lf 87971199107208) (lf 116561319460908) (lf 87971199107208) (lf 87971199107208)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 66528037642343) (lf 134155384815684) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 9002956961756329164850) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (node (lf 303139) (lf 1080980471888609364) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 9150404811357684154414) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188991568) (lf 91268860657676) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731940491) (lf 3539327) (lf 9731940491) (lf 9731940491)) (node (lf 102816082649227) (lf 9150512881256066826256) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211661586583) (lf 860277697908342792) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 111061680865316) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876947) (lf 107212853051420) (lf 10268876947) (lf 10268876947)) (node (lf 65424633159703) (lf 9298023787849274884120) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925349) (lf 1099000915765919782) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 129754318340146) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 954858789453594670) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 7600878305864728363048) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 630578719186059272) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408159) (lf 1098993765584617540) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541129293829) (lf 3490139) (lf 22541129293829) (lf 22541129293829)) (node (lf 15369314469) (lf 1135039060579942512) (lf 15369314469) (lf 15369314469)) (node (lf 133604958691475) (lf 8855301946572114755638) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846332147) (lf 7305712370893166362636) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 819744752043212816) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 7822122132363240767512) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 1098983321566609416) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754200477940) (lf 1062939679261229092) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 9298275989428408090648) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852597349) (lf 13557555274) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 15570108484) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 981884785264377910) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843527) (lf 8043708250025619996712) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 738665110243147784) (lf 16040943787) (lf 16040943787)) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 90117) (lf 90117)) (node (lf 10537312397) (lf 864793393975787578) (lf 10537312397) (lf 10537312397)) (node (lf 15637995657) (lf 8043735271623384268840) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 91268592222216) (lf 1941613) (lf 1941613))) (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540153895) (lf 6420151563962208682000) (lf 56628540153895) (lf 56628540153895)) (node (lf 8929206034056162730178) (lf 8855392018564662329398) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 1062926485121695756) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 9297861658262689251352) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 1004400582834143244) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 9003074047650059616292) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 783718705078321192) (lf 3691175955) (lf 3691175955)) (node (lf 11511308765289750265880) (lf 8855193845887406506012) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7315693605) (lf 14966997074) (lf 7315693605) (lf 7315693605)) (node (lf 1056833) (lf 127556637229126) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 1269911) (lf 954870336271843392) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 864791188308672556) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 127552476479496) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342651529) (lf 3309933) (lf 11342651529) (lf 11342651529)) (node (lf 22542605918217) (lf 6715371526736136437776) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241820741) (lf 9298113881832055013440) (lf 6241820741) (lf 6241820741)) (node (lf 139104664576213) (lf 127553281785876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724123619464) (lf 756694357796782104) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 954846689523761176) (lf 16308953267) (lf 16308953267)) (node (lf 8389369941) (lf 1062972117538930708) (lf 8389369941) (lf 8389369941)) (node (lf 68727732019293) (lf 91264028966950) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31337759285257) (lf 100066497314860) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953542813) (lf 9150449837458353291292) (lf 12953542813) (lf 12953542813)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 134155183489116) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 4362346513) (lf 1080977171206242382) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139599) (lf 1117009263874179116) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040714415) (lf 6051198665889813790732) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 1044928033423917192) (lf 1116971880478507024) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134154714497172) (lf 8855419056655101018196) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121147479) (lf 9002758795676143108132) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 963859940656201752) (lf 14161240211) (lf 14161240211)) (node (lf 2007205) (lf 8855256894083166552088) (lf 2007205) (lf 2007205)) (node (lf 1827023) (lf 1099000915631702052) (lf 1827023) (lf 1827023)) (node (lf 16980549869) (lf 1062942977796014122) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959644179) (lf 131952334995500) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 927833887449907240) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044840) (lf 122609640030288) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195157) (lf 129749620391992) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 1368227) (lf 1080981571400237142) (lf 1368227) (lf 1368227)) (node (lf 1513271052884099088) (lf 7896161322331974303790) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507124990184) (lf 765688907030675468) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537246853) (lf 119857706909763) (lf 10537246853) (lf 10537246853)) (node (lf 1053944579064422562) (lf 9150539902853831098384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076798001593970114710) (lf 860285394489851912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 878307490923020316) (lf 86321931657349) (lf 86321931657349)) (node (lf 855784546461073558) (lf 7896161310237346398232) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990887) (lf 1004418177033715754) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 655416) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 1116988376039227438) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221260487139394) (lf 8043618178033072422952) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712016041) (lf 6272559592575707807752) (lf 16712016041) (lf 16712016041)) (node (lf 3178789) (lf 990907372917112912) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 155655) (lf 155655)) (node (lf 8117288054694580748428) (lf 954865386523361338) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15570878600) (lf 8855401018067335692328) (lf 15570878600) (lf 15570878600)) (node (lf 62129722662957) (lf 6567806576947399835656) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 92918464454791) (lf 3539297) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 7600743184681767469072) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056095482002) (lf 9150449853951027707962) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 738671706507608084) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 954870333050617872) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 7600815246673852039192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410684874907) (lf 1099000914021089292) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 8707628905994274553894) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282175639) (lf 878307491728326696) (lf 12282175639) (lf 12282175639)) (node (lf 67623924949035) (lf 864776894657429532) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906709733) (lf 15839256684) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 127556905664586) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 1826967) (lf 981891934036115520) (lf 1826967) (lf 1826967)) (node (lf 15906611403) (lf 1080966172666970156) (lf 15906611403) (lf 15906611403)) (node (lf 7584210991) (lf 7748434226463977652232) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3408241) (lf 2885787659) (lf 2885787659)) (node (lf 57727112241161) (lf 7895963147455695224848) (lf 57727112241161) (lf 57727112241161)) (node (lf 5704818709) (lf 9298276011418640646208) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 7748434233061047418900) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 83567380365336) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 1116976278525018136) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492372788973043740) (lf 14966620196) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227619420) (lf 97867943788586) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84626873552489231146975240) (lf 105557411594275) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980074653) (lf 7896161312436369653788) (lf 16980074653) (lf 16980074653)) (node (lf 15638257831) (lf 129755190755384) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 97861098733618) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 10805813393) (lf 1135020366734786638) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 1080983764853276716) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 6272631652368769122316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559941) (lf 3416479) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400875) (lf 7822239221555506102288) (lf 1400875) (lf 1400875)) (node (lf 5839151175) (lf 9298239993616737894484) (lf 5839151175) (lf 5839151175)) (node (lf 7986798647) (lf 7453250307880231714852) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496403) (lf 1080971123154092056) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 7822257240352062128152) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 1004400584578973734) (lf 843877) (lf 843877)) (node (lf 1056891) (lf 1062942977796210730) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 138549404860460) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 1080956277062205480) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404841) (lf 1099000918718709842) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408153) (lf 1098993765584617528) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 13355901063) (lf 13355901063)) (node (lf 24741763391493) (lf 1080983768276009050) (lf 24741763391493) (lf 24741763391493)) (node (lf 102158438002440724053245970) (lf 9298113871936450363438) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 9395699724) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 5301739535) (lf 5301739535)) (node (lf 24741897609229) (lf 9298239956233342550032) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120885273) (lf 891817738707189768) (lf 8120885273) (lf 8120885273)) (node (lf 8121131065) (lf 7748434241857140441124) (lf 8121131065) (lf 8121131065))) (node (node (lf 117108257235077) (lf 963877533110681628) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 9298113859841822457880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 516152) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 15838576696) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875817996) (lf 864791194952532022) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11953940565910645915652) (lf 7822284270745919422504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 666607517010395144) (lf 7315742763) (lf 7315742763)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 1138821) (lf 1138821)) (node (lf 188431) (lf 981886984287633466) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 9150566937645734903848) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144620) (lf 9002776794681489833992) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11342520455) (lf 3342691) (lf 11342520455) (lf 11342520455)) (node (lf 127005875364007) (lf 9150269686876188377104) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852433491) (lf 9150566947541339553850) (lf 7852433491) (lf 7852433491)) (node (lf 112434676557187077582389332) (lf 93468420816916) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035172900632860393480) (lf 981891930814890000) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 8855193843688383250456) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 12819005460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 108862791794726) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 963862690173468712) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 981870486713892892) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676901) (lf 105015306289202) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 14764703824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 15839494346) (lf 1080969471201902636) (lf 15839494346) (lf 15839494346)) (node (lf 16175194347) (lf 990866690986672136) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3539313) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999369) (lf 9297915697060171284496) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045589) (lf 9150539936938691559502) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114389) (lf 1062930883168108564) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570453523) (lf 878301993096364056) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 7822203197156533583896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832853149) (lf 122606552809508) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 111062083518506) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 720660063086346376) (lf 113260637044780) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2072733) (lf 9298113862040845713436) (lf 2072733) (lf 2072733)) (node (lf 16577781927) (lf 14965932100) (lf 16577781927) (lf 16577781927)) (node (lf 3195149) (lf 945853783786160178) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 12953329809) (lf 981901280086278228) (lf 12953329809) (lf 12953329809)) (node (lf 999912930287337614) (lf 1135043453861691436) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577312605488510992464) (lf 738667309266403340) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 58827831894059) (lf 8855301925681393827856) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839052823) (lf 9298276037806919712880) (lf 5839052823) (lf 5839052823)) (node (lf 16712130775) (lf 11006312484) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 85764860043292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 7896071238244798824472) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 1004413778718703654) (lf 942187) (lf 942187)) (node (lf 14093889000144529899582) (lf 11946033202) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12550627475) (lf 864786796906020910) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 8855220874082240544808) (lf 1597507) (lf 1597507)) (node (lf 136905372803301) (lf 76974940848136) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 115454224498756) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271623) (lf 3277145) (lf 13745036271623) (lf 13745036271623)) (node (lf 10773348921001831055364) (lf 1135026963804553306) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211795902611) (lf 9150422830154240180278) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332403) (lf 127552744914956) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723143) (lf 89619861700624) (lf 5301723143) (lf 5301723143)) (node (lf 1351104630041640972) (lf 6715317487938654404632) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 991257) (lf 945860934235734024) (lf 991257) (lf 991257)) (node (lf 141303956283625) (lf 1062939679261130788) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14295474325) (lf 1116982328255512604) (lf 14295474325) (lf 14295474325)) (node (lf 31339772715033) (lf 9150566928849641881624) (lf 31339772715033) (lf 31339772715033)) (node (lf 8929278100447367282850) (lf 1826884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 655428) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 954870335600754742) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736546106338197510) (lf 9298023796645367906344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 90169080578056) (lf 15906726091) (lf 15906726091)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3326265) (lf 1138823) (lf 1138823)) (node (lf 1319063) (lf 1135009371618508858) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 954858784151683116) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 108860778528776) (lf 16980484331) (lf 16980484331))) (node (node (lf 11342520453) (lf 3309929) (lf 11342520453) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 7600761199080276983824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995624981) (lf 7896161332227578953792) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 108861583835156) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 79724190736521) (lf 1116999919636250640) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 819738698689380376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389369947) (lf 105013293023252) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 127554489745446) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 1116985077504344104) (lf 1253401) (lf 1253401)) (node (lf 12550758555) (lf 7822203199355556839452) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 1004413779524010034) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 120960372670546) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 270365) (lf 963883580894396494) (lf 270365) (lf 270365)) (node (lf 129757137682572) (lf 1080977167783411756) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943823) (lf 1062924286098440200) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3342709) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402121) (lf 927820693310373904) (lf 128104447402121) (lf 128104447402121)) (node (lf 134704470319253) (lf 8043744303011894837332) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 91270471270436) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161191059) (lf 927831143637172248) (lf 14161191059) (lf 14161191059)) (node (lf 12013838485) (lf 7084369463003828371480) (lf 12013838485) (lf 12013838485)) (node (lf 16980353181) (lf 105014366961700) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 127554758180906) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87971199090824) (lf 117658683621420) (lf 87971199090824) (lf 87971199090824)) (node (lf 516151) (lf 9298275991627431346204) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 1004418178912763974) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457297) (lf 5369266232) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 4765048839) (lf 4765048839)) (node (lf 319523) (lf 1117009268907638868) (lf 319523) (lf 319523)) (node (lf 7583965263) (lf 7822257252446690033710) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 8707610877302113878028) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246859) (lf 89619861889040) (lf 10537246859) (lf 10537246859)) (node (lf 129205167055019) (lf 9298086833846011674640) (lf 129205167055019) (lf 129205167055019)) (node (lf 1108007568553951430) (lf 1004392885984198664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 11006509092) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 783715955829489692) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 7822347312344609701912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 12819185706) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 134152364916786) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 963865988708352046) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 7822239234749645635624) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 630578719991365640) (lf 15638241449) (lf 15638241449)) (node (lf 3440927) (lf 1098999263142838340) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666164741) (lf 3178845) (lf 22541666164741) (lf 22541666164741)) (node (lf 1026913085091496068) (lf 1135043456478969976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 133605361377491) (lf 9150449851752004452406) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 7748434228663000907788) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 878301992559493136) (lf 11745239183) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 7895909108658213191704) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133398212635) (lf 1004392886252634124) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905708437736) (lf 1098968476817063972) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1677910035) (lf 92361929850915) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023593) (lf 756690502258327580) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258181) (lf 14966931530) (lf 7047258181) (lf 7047258181)) (node (lf 1056889) (lf 15838576708) (lf 1056889) (lf 1056889))) (node (node (lf 10805813397) (lf 1080963977066709046) (lf 10805813397) (lf 10805813397)) (node (lf 13893165191) (lf 8855364989270316662824) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 738665111048454152) (lf 16846250187) (lf 16846250187)) (lf 3326251))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 155653) (lf 155653)) (node (lf 121506572181645) (lf 878307492936286266) (lf 121506572181645) (lf 121506572181645)) (node (lf 1900742) (lf 8855392010868080934952) (lf 1900742) (lf 1900742)) (node (lf 68727060930667) (lf 747672310303211528) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9740061028098481635332) (lf 3473761) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 88859811120682653817520134) (lf 6715299469142098378768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043744303020015894674) (lf 9150539923744552026166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 1062926485121794060) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 13892706439) (lf 13892706439)) (node (lf 131403384971407) (lf 756688303235072024) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 122604942196748) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 93469628776486) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 819747502097350696) (lf 5838921751) (lf 5838921751)) (node (lf 11511308769138242289688) (lf 9150341751067296202780) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7852564549) (lf 14967079004) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 129755660517446) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335435) (lf 3522875) (lf 1335435) (lf 1335435)) (node (lf 1269903) (lf 963875884313002048) (lf 1269903) (lf 1269903)) (node (lf 15772246155) (lf 954863182198259756) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399416036) (lf 129751499767816) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 6198790635083801870468) (lf 3342701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 7084306408210998558736) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852499029) (lf 9150548936441364922432) (lf 7852499029) (lf 7852499029)) (node (lf 16980549875) (lf 129752305074196) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662170764) (lf 878294296514854936) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550824083) (lf 963853888912719896) (lf 12550824083) (lf 12550824083)) (node (lf 6241820701) (lf 1004393987374891044) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366109) (lf 1044926379994841126) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677893641) (lf 107214597963820) (lf 1677893641) (lf 1677893641)) (node (lf 16980123835) (lf 7822347314543632957468) (lf 16980123835) (lf 16980123835)) (node (lf 16040927463) (lf 14965833784) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 270353) (lf 1080977173353726030) (lf 270353) (lf 270353)) (node (lf 12322785372643846045710) (lf 1135023662652096556) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8855513644349823500462) (lf 81373255860236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 1134986279256424464) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1098999269653364884) (lf 9150566961834990714964) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 93469494558756) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 963877532842246168) (lf 14161436819) (lf 14161436819)) (node (lf 2007189) (lf 9150404799263056248856) (lf 2007189) (lf 2007189)) (node (lf 761937) (lf 1004396186532397094) (lf 761937) (lf 761937)) (node (lf 16980549853) (lf 1098971775351849002) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107127827) (lf 131954482479148) (lf 6107127827) (lf 6107127827)) (node (lf 1564847) (lf 954855485616783400) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860028456) (lf 134155384815696) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277077) (lf 134148203774008) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 11208351879) (lf 11208351879)) (node (lf 1400995) (lf 1117010366271782998) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 8043735274921919152174) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 765688907835981836) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 702640716170477700) (lf 138549404860483) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 9298113855443775946768) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 712789) (lf 1004400582565707784) (lf 712789) (lf 712789)) (node (lf 8121147497) (lf 134151425392676) (lf 8121147497) (lf 8121147497))) (node (node (lf 10537345173) (lf 927831143905607708) (lf 10537345173) (lf 10537345173)) (node (lf 1107989974220161190) (lf 8043735262827291246616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892547) (lf 1062972119015325738) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 14093533240) (lf 2023663) (lf 2023663))) (node (node (lf 10477894764999764770828) (lf 1116999921649516590) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459212463387459588) (lf 8855274917277769089064) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150666052579048063144) (lf 81372987424776) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 9003002015344788996178) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 155659) (lf 155659)) (node (lf 270363) (lf 954870335869190202) (lf 270363) (lf 270363)) (node (lf 15570878600) (lf 9150548923247225389096) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930605) (lf 765686708007419912) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731907719) (lf 3162467) (lf 9731907719) (lf 9731907719)) (node (lf 100616656707719) (lf 7822104113566684741648) (lf 100616656707719) (lf 100616656707719)) (node (lf 1744981) (lf 8043735281518988918842) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 738671707312914452) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9346855575561) (lf 963859940119330832) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 7822176175558769311768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029675210) (lf 860277698713649172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 97867675353126) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429659287) (lf 927833893154439208) (lf 14429659287) (lf 14429659287)) (node (lf 11584834533905444192282) (lf 927827290380140572) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443580645) (lf 15839518828) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 129755928952906) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564815) (lf 1080969474624847936) (lf 1564815) (lf 1564815)) (node (lf 14832722061) (lf 1116994970222805036) (lf 14832722061) (lf 14832722061)) (node (lf 7449960495) (lf 9002812823478508863496) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033271307) (lf 3457393) (lf 5033271307) (lf 5033271307)) (node (lf 31338833158153) (lf 8043537100045640073232) (lf 31338833158153) (lf 31338833158153)) (node (lf 7852433429) (lf 7896161339924160348238) (lf 7852433429) (lf 7852433429)) (node (lf 16980582645) (lf 81368424316948) (lf 16980582645) (lf 16980582645))) (node (node (lf 1543675923) (lf 107212584615960) (lf 1543675923) (lf 1543675923)) (node (lf 133603213631667) (lf 1134990677302935576) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853205) (lf 860285396368900132) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025499227553884) (lf 11408965674) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84122774184073) (lf 105564055535660) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581213) (lf 8043735265026314502172) (lf 1581213) (lf 1581213)) (node (lf 16040911047) (lf 129757338239032) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 891810587452309554) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 12953329821) (lf 1135020368882270286) (lf 12953329821) (lf 12953329821)) (node (lf 113813078204559) (lf 1135026961187029036) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186193) (lf 90169349013516) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 24740152582149) (lf 3506557) (lf 24740152582149) (lf 24740152582149)) (node (lf 32438747504683) (lf 9150404794865009737744) (lf 32438747504683) (lf 32438747504683)) (node (lf 7986667603) (lf 9298276022413756923988) (lf 7986667603) (lf 7986667603)) (node (lf 7986667575) (lf 765702101975515172) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 1116982327987077144) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 9150422813661565763608) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 122606687027238) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 11945836594) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 138551552344108) (lf 10537361547) (lf 10537361547)) (node (lf 1441222253865320480) (lf 1116985074618040360) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16712016103) (lf 1099008066416705644) (lf 16712016103) (lf 16712016103)) (node (lf 3375389) (lf 1098999263142838328) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 13356032135) (lf 13356032135)) (node (lf 55528357437477) (lf 1080983770423492698) (lf 55528357437477) (lf 55528357437477)) (node (lf 102158438020455122562727954) (lf 9150548926545760272430) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 9395798028) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 878287698908119056) (lf 3154239499) (lf 3154239499)) (node (lf 59926403964965) (lf 6198808653873847435288) (lf 59926403964965) (lf 59926403964965)) (node (lf 991317) (lf 1004411577682149384) (lf 991317) (lf 991317)) (node (lf 8121032761) (lf 9002812838871671652388) (lf 8121032761) (lf 8121032761))) (node (node (lf 14295441557) (lf 981874339434151964) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558569) (lf 8855401009271242670104) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925283) (lf 1564728) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 16375513144) (lf 1958079) (lf 1958079))) (node (node (lf 10478164982626875768844) (lf 878307492667850806) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1630279) (lf 7896071247040891846696) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 8117233999950018412552) (lf 7181262891) (lf 7181262891)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 516111) (lf 1080966176089964602) (lf 516111) (lf 516111)) (node (lf 50033081278475) (lf 9150666016837537234984) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590572) (lf 97865662087176) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731907717) (lf 3178857) (lf 9731907717) (lf 9731907717)) (node (lf 6715398561535624495238) (lf 9297843639466133225488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5704933397) (lf 7822347334334842257472) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172250681428) (lf 97866467393556) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10035389081661512728588) (lf 1080953530431176720) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 63225878437907) (lf 9150341748868272947224) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956382669815962) (lf 14966489108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 111061815083046) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 963877533915988008) (lf 14429642887) (lf 14429642887)) (node (lf 12550824107) (lf 1080949679992438812) (lf 12550824107) (lf 12550824107)) (node (lf 16443547813) (lf 122607492333618) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 15570108496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 2214830105) (lf 1135012670153392192) (lf 2214830105) (lf 2214830105)) (node (lf 14765605004) (lf 1116998268757737516) (lf 14765605004) (lf 14765605004)) (node (lf 16175194343) (lf 1062924286098341896) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 10920940896786378440712) (lf 783705503087034384) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327135043605) (lf 9150548944137946316878) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 945837291111743508) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 837759151089598488) (lf 10134659219) (lf 10134659219)) (node (lf 1466533) (lf 7895990173451506008088) (lf 1466533) (lf 1466533)) (node (lf 139103053766813) (lf 122606552907812) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 11409162282) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87971199107220) (lf 113262784528428) (lf 87971199107220) (lf 87971199107220)) (node (lf 138551351525532) (lf 9150548916650155622428) (lf 138551351525532) (lf 138551351525532)) (node (lf 15503777959) (lf 122609640030276) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 1098976173398458418) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3260747) (lf 1543577607) (lf 1543577607)) (node (lf 864779649611399312) (lf 1080980466318344227) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1071978770998050958) (lf 7084369475098456277038) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242064) (lf 738667310071709708) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90068884478223274941366282) (lf 9150449830861283524624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7986667543) (lf 860268901815189512) (lf 7986667543) (lf 7986667543)) (node (lf 16712130743) (lf 11006410788) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046451145187332) (lf 89620667007004) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 65424633258023) (lf 8855301930079440338968) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 1004418176765280294) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 115460666966066) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 878307492130979886) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 9150368779262130241576) (lf 565315) (lf 565315)) (node (lf 16175145189) (lf 6567671468958578475016) (lf 16175145189) (lf 16175145189)) (node (lf 3522845) (lf 120952453726276) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541129293831) (lf 3359067) (lf 22541129293831) (lf 22541129293831)) (node (lf 10773348923200854310916) (lf 1117024662070427760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 133605361361107) (lf 7600923349557583544374) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 129751768203276) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 107212047745040) (lf 5301985295) (lf 5301985295)) (node (lf 1351139264859291684) (lf 6862891440528599253016) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1549304248285167640) (lf 1004418174752014344) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 1153058410315284712) (lf 1098968476816965668) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295408773) (lf 1116999920441557020) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136297) (lf 9298140881439586730008) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 13289119814) (lf 1876069) (lf 1876069)) (node (lf 1056893) (lf 14093533252) (lf 1056893) (lf 1056893))) (node (node (lf 10537361549) (lf 963870386754863158) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 7822347321140702724136) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 6567779555349635563528) (lf 15906726059) (lf 15906726059)) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 1319055) (lf 927847087293972544) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 1080959575597105196) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 111059801817096) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322024707295297670) (lf 7822122127965194256400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 8043735284817523802176) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 111060607123476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520417976457) (lf 1134996725959720976) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 837753097467297816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241869853) (lf 122605479165972) (lf 6241869853) (lf 6241869853)) (node (lf 16846119099) (lf 129753513033766) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 1116999921246863400) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845856939) (lf 7084369465202851627036) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 122607492530226) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 129756465823826) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 2214797329) (lf 963883583041880142) (lf 2214797329) (lf 2214797329)) (node (lf 15839494284) (lf 1117005965339246636) (lf 15839494284) (lf 15839494284)) (node (lf 16040943791) (lf 1098953083654275080) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 128104447385737) (lf 954842291477250064) (lf 128104447385737) (lf 128104447385737)) (node (lf 134705007206549) (lf 8855401042256591503444) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 747687703466000420) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013723795) (lf 927848735823216664) (lf 12013723795) (lf 12013723795)) (node (lf 16443138213) (lf 7600878297068635340824) (lf 16443138213) (lf 16443138213)) (node (lf 1135028616763703452) (lf 945860936114782244) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050861) (lf 129753781469226) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269787) (lf 117660831105068) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 783718697226567720) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 1099000917913403462) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 115454224400440) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 9597689991) (lf 9597689991)) (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 5436465169) (lf 7822284274044454305838) (lf 5436465169) (lf 5436465169)) (node (lf 141303419347177) (lf 93467883945996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321394720901) (lf 92369916026920) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204361715851) (lf 7896161305839299887120) (lf 129204361715851) (lf 129204361715851)) (node (lf 999917328870719638) (lf 860280996443275272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 115459727441956) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 819744752848519196) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 7896134288639582126104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 14966669354) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 557112) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 963877534318641198) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 8855256902879259574312) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 8117197971152999383048) (lf 16712081641) (lf 16712081641)) (node (lf 3473695) (lf 1062977062656868420) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 9298023804341949300790) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 8707664920497642422284) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 8043483061248158040088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12765561280206010400794) (lf 1004396184787566604) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 140754200477928) (lf 1062939679261327396) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1677910023) (lf 92369915838504) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023577) (lf 6715371533333206204444) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258149) (lf 1564752) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 16375513156) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506840682645) (lf 1080971125167358006) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503909063) (lf 9150512894450206359592) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 8117306057544056471560) (lf 16846250155) (lf 16846250155)) (lf 3375405))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 14832345237) (lf 927843788759089210) (lf 14832345237) (lf 14832345237)) (node (lf 1622152) (lf 9150539916047970631720) (lf 1622152) (lf 1622152)) (node (lf 68726792478765) (lf 8117315064743311228936) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740061028098951421958) (lf 3490145) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 100617059377319) (lf 6862873421732043227152) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929188018558074372242) (lf 9298140897932261146678) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 90169885884436) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 13892968591) (lf 13892968591)) (node (lf 855780147877691534) (lf 6715371531134182948888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439131) (lf 1004418175020449804) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332443) (lf 6567806593440074252326) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268893331) (lf 837761900606865448) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 783712100156801052) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 15570821224) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 134153707094086) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 1237135) (lf 963877535526600768) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 1080963973643681836) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 134149546344456) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 7600815242275805528080) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241820693) (lf 9150566950839874437184) (lf 6241820693) (lf 6241820693)) (node (lf 16443662549) (lf 134150351650836) (lf 16443662549) (lf 16443662549))) (node (node (lf 87970662170760) (lf 83565836787736) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308986035) (lf 981868287690637336) (lf 16308986035) (lf 16308986035)) (node (lf 8389369885) (lf 1004396186398179364) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419804) (lf 1062940778772758566) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3825410069) (lf 102265520603180) (lf 3825410069) (lf 3825410069)) (node (lf 1532061) (lf 8043708243428550230044) (lf 1532061) (lf 1532061)) (node (lf 16577798375) (lf 122608834625592) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 134155988795496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 532513) (lf 1117005968225271886) (lf 532513) (lf 532513)) (node (lf 12322920481182758551566) (lf 1080981565829988396) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 666609714423037964) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 127554691580040) (lf 7822203192758487072784) (lf 127554691580040) (lf 127554691580040)) (node (lf 134155184283796) (lf 9298140914424935563348) (lf 134155184283796) (lf 134155184283796)) (node (lf 7986896983) (lf 765702100364902436) (lf 7986896983) (lf 7986896983))) (node (node (lf 7748434236364146507923) (lf 981874339165716504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443023509) (lf 9297978751853001097240) (lf 16443023509) (lf 16443023509)) (node (lf 1056849) (lf 12819152934) (lf 1056849) (lf 1056849)) (node (lf 16980484317) (lf 990885382684442666) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959644171) (lf 136350381572140) (lf 3959644171) (lf 3959644171)) (node (lf 1581121) (lf 963862685005742120) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 1062972121699680338) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293461) (lf 990900775847247928) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 1117010368419266646) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 8855392014166615818286) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 8707628891700623392780) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 734170311808974864) (lf 1171471) (lf 1171471)) (node (lf 1053944578863022218) (lf 9150548910053085855760) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 991319) (lf 105012487716872) (lf 991319) (lf 991319)) (node (lf 8121131113) (lf 801730897383931940) (lf 8121131113) (lf 8121131113))) (node (node (lf 117108525703317) (lf 954870333855924252) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161174) (lf 8855392002071987912728) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892515) (lf 12819251250) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 14764703800) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 1135002774548742190) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221259480481796) (lf 9150422822457658785832) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 6567707497755597504520) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 9003074072938827055186) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270351) (lf 963872585778118714) (lf 270351) (lf 270351)) (node (lf 1900680) (lf 9298122875837170237480) (lf 1900680) (lf 1900680)) (node (lf 68726792429613) (lf 765686708812726280) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 92919001325703) (lf 3195235) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875314855) (lf 7895891089861657165840) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241820755) (lf 8855392020763685584954) (lf 6241820755) (lf 6241820755)) (node (lf 68727597867109) (lf 91269397528596) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 44531361898509) (lf 963877532305375248) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 7895963151853741735960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191345281055680184474) (lf 1004392886789505044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 11140530214) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 954855490918711336) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 954848888547016732) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638241445) (lf 16376127604) (lf 15638241445) (lf 15638241445)) (node (lf 17248952513) (lf 134153975529546) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 1826959) (lf 1080971125838446656) (lf 1826959) (lf 1826959)) (node (lf 15906463885) (lf 927847081589604396) (lf 15906463885) (lf 15906463885)) (node (lf 7449927727) (lf 74771354550280) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885902347) (lf 3482023) (lf 2885902347) (lf 2885902347)) (node (lf 57728185999397) (lf 8855193839290336739344) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045637) (lf 8043735292514105196622) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205973) (lf 81369229623316) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 783715955561054232) (lf 3422724115) (lf 3422724115)) (node (lf 133602945163411) (lf 6715398552731947221016) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733455517) (lf 1004400584444756004) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020088513050675347548) (lf 11409063978) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88520954912905) (lf 105557613084716) (lf 88520954912905) (lf 88520954912905)) (node (lf 2072769) (lf 8855392004271011168284) (lf 2072769) (lf 2072769)) (node (lf 16040911015) (lf 134155384815672) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 945853783786061874) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 10805780625) (lf 963886881576763476) (lf 10805780625) (lf 10805780625)) (node (lf 131405532717199) (lf 1117024657037197356) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184976) (lf 6567779557548658819084) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 32438613270539) (lf 7600923328666862616592) (lf 32438613270539) (lf 32438613270539)) (node (lf 5839151127) (lf 9150666042126304673878) (lf 5839151127) (lf 5839151127)) (node (lf 16712130803) (lf 8117333094534983532580) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046451145187346) (lf 1116999920173121560) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 31339772796951) (lf 7600923333064909127704) (lf 31339772796951) (lf 31339772796951)) (node (lf 827427) (lf 122606687125542) (lf 827427) (lf 827427)) (node (lf 1007727) (lf 11945934898) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 819750800632234030) (lf 12550643867) (lf 12550643867)) (node (lf 17248559265) (lf 1134999473395957800) (lf 17248559265) (lf 17248559265)) (node (lf 136904835915945) (lf 5460866824533992112136) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391773) (lf 1062977062656868408) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773096719422698307588) (lf 1117012565295038554) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410953392339) (lf 7084387493895012302902) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 9395896332) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301723147) (lf 756694357259911184) (lf 5301723147) (lf 5301723147)) (node (lf 59926403964941) (lf 702645107706527768) (lf 59926403964941) (lf 59926403964941)) (node (lf 696345) (lf 909832137216704520) (lf 696345) (lf 696345)) (node (lf 113643749955258445950943288) (lf 90165322645540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312389) (lf 1080953531236483100) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558553) (lf 9150548914451132366872) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990851) (lf 1826872) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 13288128580) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 927841589735833654) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511682) (lf 8855301938875533361192) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 8707529810309797806088) (lf 16040960235) (lf 16040960235)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 1335429) (lf 1335429)) (node (lf 10551816850932691550222) (lf 1116994973108994106) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 12175328513094792527882) (lf 9298239969427482083368) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 9127264264) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 92919001325701) (lf 3211625) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322024707362447522) (lf 6198808649475800924176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995625029) (lf 8855365002464456196160) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 9932570644) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035389081661512728584) (lf 1080971122617221136) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11289668611578869858322) (lf 9297915701458217795608) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1810525) (lf 860285395295158292) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 11140726822) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 981877088682983464) (lf 14429905047) (lf 14429905047)) (node (lf 12550824091) (lf 1116978477548273692) (lf 12550824091) (lf 12550824091)) (node (lf 1099008067021611172) (lf 122607492431922) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3219847) (lf 15838576720) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 2214830097) (lf 1135014321366990912) (lf 2214830097) (lf 2214830097)) (node (lf 15839346828) (lf 1135012667535654956) (lf 15839346828) (lf 15839346828)) (node (lf 16175194319) (lf 74772159954952) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 92919941079177) (lf 819734300642869264) (lf 92919941079177) (lf 92919941079177)) (node (lf 134705007206611) (lf 9150666037728258162766) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549861) (lf 8117513229723985657876) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 864780748853870616) (lf 10403094675) (lf 10403094675)) (node (lf 1466517) (lf 9150368770466037219352) (lf 1466517) (lf 1466517)) (node (lf 16980353237) (lf 1004411579561197604) (lf 16980353237) (lf 16980353237)) (node (lf 16980599021) (lf 115460130095146) (lf 16980599021) (lf 16980599021))) (node (node (lf 84122707067016) (lf 116559171977260) (lf 84122707067016) (lf 84122707067016)) (node (lf 532543) (lf 9150566931048665137180) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 134153237332036) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 9002902918560800620594) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 2617319431) (lf 2617319431)) (node (lf 1335331) (lf 1080980469741125716) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 7822239238048180518958) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209296) (lf 6272640659568023879692) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 7822347307946563190800) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 135804116164807) (lf 1004384089891045384) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 108862657576996) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 85766403620892) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258007) (lf 9150449835259330035736) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892581) (lf 1044957720237375526) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 127555295051826) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 927837191689322542) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 7084369471799921393704) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 630578718380752904) (lf 16712016101) (lf 16712016101)) (node (lf 3359007) (lf 990907372917112900) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342749829) (lf 1135039058432458864) (lf 11342749829) (lf 11342749829)) (node (lf 120410819158163) (lf 7822284278442500816950) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577896691) (lf 134149814779916) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 783715955024183312) (lf 9731956875) (lf 9731956875)) (node (lf 1351139264859291660) (lf 7084252369413516525592) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51133398278219) (lf 1062954524547579912) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 1044925280483311652) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7822122132367603810436) (lf 1134996726765027356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279136281) (lf 9150666008041444212760) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315726437) (lf 14966898758) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 14764703812) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230797) (lf 963877534855512118) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101703) (lf 7896134297435675148328) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 738665109437841416) (lf 16040943819) (lf 16040943819)) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 1564833) (lf 927848738507571264) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 1116988373152940076) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 9127460872) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268844169) (lf 3195245) (lf 10268844169) (lf 10268844169)) (node (lf 1384489) (lf 8855139796094808195088) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 8855392024062220468288) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 9932767252) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 720655664502898824) (lf 1135014318145765392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550856883) (lf 864774695634173976) (lf 12550856883) (lf 12550856883)) (node (lf 51133398294557) (lf 1004411578487455764) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 134151559610406) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910037) (lf 1134999476013858856) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 9150404801462079504412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798663) (lf 1004418177570586674) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 134154512400466) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 4362346521) (lf 981897979403911246) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 963886874261880876) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1062924286098538504) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 92919873962120) (lf 963849490866208784) (lf 92919873962120) (lf 92919873962120)) (node (lf 134155184283858) (lf 9150548947436481200212) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023543) (lf 7748380198661611896868) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 954852741401444376) (lf 14161207443) (lf 14161207443)) (node (lf 16443138197) (lf 7822239225953552613400) (lf 16443138197) (lf 16443138197)) (node (lf 1827035) (lf 1004418176631062564) (lf 1827035) (lf 1827035)) (node (lf 17249050845) (lf 134151828045866) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959660571) (lf 119857706909740) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 819747494782402600) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 1004418179181199434) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522833) (lf 120952453627960) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 10134560903) (lf 10134560903)) (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 62127843434513) (lf 9150449847353957941294) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837160) (lf 6567806579146423091212) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940485) (lf 10939293740) (lf 9731940485) (lf 9731940485)) (node (lf 129205167022219) (lf 8043735258429244735504) (lf 129205167022219) (lf 129205167022219)) (node (lf 1108007568553951382) (lf 12818907144) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 120957285662756) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 837759151358033948) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 8855364980474223640600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 1004400584847409194) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 13288128568) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 981880387217866798) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 9150404808059149271080) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 9002641686692668473352) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490079) (lf 1099005860212703300) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 6198790635077291409424) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092909203) (lf 7822347328837284118582) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 1062926485121597452) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 878304191582781456) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 8855139800492854706200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12765696388745191374874) (lf 12818939916) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 140754200461544) (lf 9003001990056021557284) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 3691192343) (lf 92363473387560) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 7084306414808068325404) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852630117) (lf 1826896) (lf 7852630117) (lf 7852630117)) (node (lf 1056881) (lf 13288210502) (lf 1056881) (lf 1056881))) (node (node (lf 10805813389) (lf 1116999922186387510) (lf 10805813389) (lf 10805813389)) (node (lf 14430036103) (lf 9298086847040151207976) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 8707601867903835865096) (lf 15772246187) (lf 15772246187)) (lf 3391789))))))
set_option maxRecDepth 524288 in
private def p37411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1948a7908ea0cf0184833515180da16d4200514f820603fc01643e987aa0fa28a6c0190aba09ea8a5c5650042423a8a4c3c30daa062c1b3514797ae197a75ac493095a12a475a448787c2121a8a2c3c501f640ba8a1c18d225145061308049222a155c13d513f84c216ac8598011053544f611c913b837e07a289cc23b111607a43eac8350fa9119e0e4870b08ce13fa89bc09f226b093c0d84bd78c6a18cc2b94b3b8786062c1b148bf918222fa583cb3b17ae2c241b88b0697af0df41bb8bd696770dfc1ba837b1675249689a892506fa262a89ac37f06f624e2899c5ab0bc944c6030912f808e0292896c7570ebe1d22890c3d50082054487083e8890f1a1c2434bdf97be4482895c3e1098544a62a086db07fa1382893cf7d1d4e127c7cf4487828a121a892c78720ee44442b9499d933a28cc1bc894ea2470f7c2ff857298f7012403080a48ff717ac055855505aa224c41387fa97bf31ec1bc836f17bd31ee5f8837318f544865a28b1506da2d5a88fc13b0911447600c80210149446e8889114a233011c0bb9117803a029288ac0610535444e29f8541090544462d985af0edd0c6e12f831aa21f09240d8510d87c204ec24350778f0e41da885c3e1090d44262cd80590b820214883c89b0f5b21fc3d65105849e06e2881cf871f1e11047cc502384c616ac14b4803a046200a338c0e905fd16862d0867106aa155414287a5112544062ff80c305cd0c361e2830ca1ff15ec2e050fd861243ee320863d0ae543e626584f487cb0f541f250f784ba02ac16b50f596022a4c0678b2a9c8f06a40d28e46a1e7385c0888e6aa1e33a5c0d28e16a1df1d7c3aa86fca1d3063426f501b87b217b480d90e8a1db00f41f550eb8432088c0d950e984ba02c416b43eb8b020faa41fc87f107d439e10c822303711f1e43f87c6a1cb0dfc34b50e387aa078c824907121c321043e4c8270f91402e2da900aa1bf162c2d59098a1bb18ac1de80e905f9436e07d8124879b1dd41db824707994366315860d0ca9435e3bb83caa1ab1dfc2308548a1a70f542c083e6a1a3160c2f5825d0156413c16a90cf8fee1f8a866c66f095a04bc0a8831b219704a43e050c9a1321e143b750c787ba150c2a08400a18b06942568150a18702c416a480d8cde12b4097869920560c72094c8c31019048e094821d024543060d28e98a17f093c85ec0fd024142ee85d85870b063f8285dcef90afe3bea0ddced505463c420dbc1b7043606ea85cc14509150d6e1dd835aa16f00dc1f38081216b1ea441c50b38b1e09ea7f5c3b71fd542c601b83e680cf0f740338107080142be27284e916d50cbe0169013065e0d9a856c58f2157013413d50a99052429e4698802a14b087c1168120a147220c3e7c8cb0f9d4286128909f831a06e284ec77f0c52112432b909ba046216a84cc70f0e1a15ca84bc253212b03ec09350939db63c5c1518e1ea12317dc322427b84c209ea847c2630531402e131900a87a30efc3c683d0a11b0efc1e8508b87ba094c093806701fa1002844c1c10a01421e3158656a10b18ac13f82fe88ab150c0838454a1071c5423a8510a103091c7f5907f8a9220c4443c889110d41f60258137005941ee0c58251037141e638581c9072141de319876ea0eb14fc1e0871d0edd41ce2e686f4a0bf155482f8614a0e312d40978152a0df15f4139506d8b46016c1fa506b8fca1ea646287a8a0d318e4332506780da102a37fc7130edd1bee37f87570df541963c38748a0c722843f350618f2a20da82fc89d11862232827c2590076413a82ec1dd02a5416e2f582ef0c25416612481b4a0af414410181370236039282ac0e503de07e411850539076228645e88a0a0a307fc08e80e48f3b1e7445b8698a09f0bc413a504d8dbe065c1b3484f909e230c41b504b835e06b411850498b0a010425a83eaa08f197432d876ea08b12840988152a087161c13a50418dbe065c26f503f82a640f63f487c5914e1f1281dc21710ee232c3ec503981aa213c46187b0a06f1bc4379876ea06b18dc3325033843a086c186876506d140c62fa8573004e0b9a817c639061919a605b80e48cc7198c3ac8668a05b17a430a502783521bac5494007800e00148134137826e04d4118502b901a230c45a44558c861152814c3c50615409e337831a8fe7150c22a47a58f4a1fca425c87f109540963a9865711a2408e46988a89087230c42747958f2a210a765c5eb0bd23b2a3fbc8c30fed40864228850a03b17ac80e501f831a08c240dc7a5103521ae3ce886a912f17043cbc797112d1a4e2e085510d25203e3ce880e908b1e5c422501d913a185280dc4170f421fe280cc61510af213c461889c860f0f1418347a18f42215a3f7c8c30fdd046608c9017910a1eee45787baa02b06440ca802ca027064c0c7802ca02306240c3802ca01f03a408b500d8cca162c333500b80da0a6a804c53f0836115210ac21504221c141c9872d200f207446988c6a00b0edc1e65003819e044a800ce5d05e23cf27ffce4d1dc60bbc7624ffd84c60c041704ffb85e239da7fcc4ef09da13945b74add95c6139c56e4ff7891e128c7de4ff58492062c0dc427184b209c27f9cf590c963d5a7f8c06500d208c27f7c3d509560f927f6cfed1fde00c401a8e429fdf3fb46f0803b1b9d3fb60198039007e37427f5c2470795) (ReplayFast.packedGroup 6 0x1c5c198521b81f2049a198c1d306620e7a90cc62b23a2485e4598654a42b1f3c3ec52138bc2198a467c72d0fab1f5446752118142048a907c5e121ad483607e81269ccb0bc4732520b83921c2c1c952098546044a903c1c90a01481610e82270365480e0c58368a403027c8ae51ff87f215ca8fec061211d47ee1768f04a3f3464c2a451f78b56423a8fac1d10a2547ce3148446a3e3089409051ef838214843818500a3db209c46651eb818610d28f4c41b0a2542fe04f90bea3cf1d0c26351e58b060bc482790630c29471611d91c4a3c709240b3820aa3c3107c06251df883611528d4c705208618ac16688a9214e20748d482fca3bb038409242158e0a1cb410a88c7214e0bf28edc8b10cad476620d91d783b61c7428951d587ee114a8e9c3f708ae19663b284e08ca719643a68652a3a308e48e7c781200947363de8830a39703ec81451c98f0640128e3c6230d6a1d228e2d0d5214607aa8e1c6212069470607d91a0a0ff1e0c83f9004a37f03ac22351bd915a195a8ddc1bf03d5469e3c191a6a37345641f151b7a2b21a6a8dac77f03d6428c2a451b38e22144a8d8c74b200922ce41988b2a35f1e4c41b47cb8f9e1f2a8d6c4a91eb946ae1bc83c8a35308441c951a786f23faa8d2c5492347221c45851a18c7240a28cfc6432051449e31882fe9d6b3ad4893519d822e466e8be86568fa31eec3e8519990d620f28cbc70309fd465611381b8a3271cb445b8882a323435480b8116a31f0384105518d907e1f7a8c5c24d2119462602e805f0461461e3cf87dea30b162c2f2518384a2423208cc461023243528c0c217112145fe08a865522fb1efc459517b8c6e115a8bcc04501ca454e00d80a4a24b16148ad511b8b1644ca87ec0db0059438e31b865ea1bf0fdc27050d981d6045a86bc6370ccd434676a85851dc943366e98e2505de3822862c8ad0ca9430e31c8308904b209444550b7903a0e42858c72b0afe1cb284ec2632249415602590548ff709743fd432f87860cba82bc04b20ad1a4e2bc86928617098c185429984c60a622d0c25b0b4142061e290fca0ef098c88d480d84be2032839c25f219941c61ea90b6a0df098c8a9505180664312821c77321b140c61329030a0670edc840501b88b64272801c23720053fbe3879076933b02c480d4925924a2672338c3bd0ce12f7e5838bde91b3098c86f48d7876e435a1f5c3d507d5235617890d091a70f5485848d18082438a465c5ed218523263c78664918b087c81948c3807e410a45ec25920dd22be022905091130104838487f8da241ca18bc25f062d09be12c826e85fb0ef417e42d784ba0b5a16ac25d05a921e6121900e87df0f5c1f743f587ae0fd21aec3bb06b90a1612d828485ff0ef417f42fb877a0bea20bc3d9082d0e3e1dc838e84e70964139427584b209d218ec25f06390c6612f831887970edc1e543c9876e0f221f3c3d507cd20d60208fee87c70f541f1446b87b611aa1f8c3d707e10fce1eb83f28fb720d43ed4833906a20ca412c8351049202e41a880a8f7f20d43df42179112085a3e9c8890fa5217e444885e904f222443c47bd91121ef2007c827001d1fb641387ec8f6f209c3db47af904e1eba409c82710251e7e43f879e8f6b21fc3da486d90fe21b2456c8af11592176457885c900f22bc4034801915e200245bc8cb119121de4658876903f232c40f47ff91961ffa447c8d3111d1e8e46987a290eb234c43a485b91a6216a40ec8d31039229e45388b690fb229c43e4873914e21ca40cc8a71031219645e886490a722f44294871918a21c2431c8c510c5205e4628816911b230c446479391861e4a433c8c310cd1d4e46a8752912723643a9489191ae1d4a447c8d10ea515564478554911b22342aa47e1912615523efc8910aa9085e3ef82168fbb1f7410b47db8fc2085a3ebc7db042d1e8e3eb8216801f1e8c007479f8f3e003a3cdc79b001d1e663cc800e8f271e4c007438d87720e321c8c3b907210e4e1dc839288330f6420c446d87b611b28a0c2b7228144fe15c913e98f70adc63d511584c64452874c54121d1448e1329122a23f0f8488f50d5848a43528bbc7831fd545d612990daa1731a1c85c504987aa4122827c583209d41e61dc9078a0db0f5c83650838a7e420a817c3c5205d0c261e28308861f0f1418744598a861162170c26505c10b9613282e485c70994171450d8a7e1432214c3df0851114e2a1845288a3150c22844578a86115a1b2c3c306c90da61e1836886d70f0c1b5448387c2120a1cfc3c1073d0a6e131829a852f098c14b429d84c60a72173c26505cd3ff605d8ffc89170f84245448587c2121214ac2630529138e2a084e289c3150427044df8a82137a1b1c3c306c50d9e1e183668667099c19942e984ca0ba2200c3dd080112261f0848889b7150426d44dd8a8213728b9c6372011145629f85148a2314fc288450f8a7e143a289c53f0a2545461ee9150a2e3164c855511387c2444a880c265220141062a09040a09b0f0c826516f8c72199a8b6c12722d701948475169808a02928b3c2cd1d890c2e14a829b0b5e0c2a3ecc7d9042d0a662ab858f20ce0a628b2c04107d1458e0a988c1a1c20fa23fac8c10fe920564608814a2c340ac18d515f81f645761278126a2b71a5c1f49159907e22e28abc12f224145563e388b8a2a7)) (q (ReplayFast.packedGroup 6 0xdcc1ba939182a2455434b538f815603529c6c7f308014e2e9c38272a71322f49c3c7eb107e0f9a9c2c0b705c140f60a8903d11794e0e2cd938180b20fd29bfc03f02a240f4139537d8cea04cc235537b84ea4de634b9377914e1fa29bac66f0d2d4dce33d911ea6e30f0c1e2936f80c20a529b6c62b0ca94dae1dc8705111d4da63c0921d848648729b3c04307c64d9691c8270a6c7099413183088d0b11fc27146818d0a1a029b0c7050e594d7e19481470cf60d229aec6030cc94b2e2db92cb08154d6e3018436a4ef03d493b53598eae1d943305357817a02cc21b5355806a0ab42c39353810a4d468358272a69f015c01b8085216a0f929a6c1db0e3a14429a5c7850d561be29a4c0f701f200b28e6d1cd07954d1e0df870507214d163ba851b0a914a1e122845d250d4d0e12983d0a63f0b34930509784a603ec84b931ea683149c0f5533f88b62c8299ec2ad1dc14cee2c483e8a5ef06fc97b9260a4533b8c1578fa4a2eb385c7b482b11da5425e12980fb22ea02dc914830304ca425c081908d0eae0e84173856b01be4ce6809802d06420d9a914c3a12485425e9149175016e03ec1d0924305ce158488a9096a0fb02dc132907ca66f38d40d28eb2a66b0ddc0bf86c506b94cce73982f11dc14cc673582f11da53f3e9988fcf0dd63fa2998c6e70dda3f42626d331189a14745cc53318a36149c5c9532f8c1a1cc2996c19709c54cae28d8b02a6531c0c8fc4ffb9dca3fec7d45327828604fc118532589ce2bea991c46f09b54c86910818b066e06d2648c7050e06324298fd029263b1d648465291820a18dc948531b83a2108428953198eaa1c5c38d900d0ae54c5e659845d15c54c560b381b2a49314e492481cb00594c4e3bf860d0e06146c396529b8146427a8e4c2e50c764a6a65bc0e102452ba6123882923912b6656c8ae908ba32da56cc46108b62b62988c643020e115a982d305189d4c3e1758d28a61b07348f0c10123c1482e166920aa61707ec09b5309848e0b3438581c923920e4c40f882aa60f02dc400530588c22b0a953d2a707cd4c0e0508126900317d417247fd8c560b3417b87fd1002429c41782fd041e473a980d0a905f94bfe12391c8a5fb1c2c90352fb859a0bdc3fe8801214e20bc17e874d20094be60678e4ca5ef4b1c0f551ff8a6e1c4420d91e9238e1434219822508ea186c8ff8452a4fb223c93e52f581d608dc22e92f3a4ca405e80b81149ce33a841018e708207040c148830ca5e3056c0b5802c8fbb1f7408a52ef808a0392976c46f09bd4bae02b8284a5a7190c96952e9860e089c1b552e78bfa0b9a972c7030e594b8e96381e890bb217444241cb8396057c10552e18302085a96fc19709c14b760c684e0a5b70a249214215859a08528fcc77523f14b668a7830ca5af0f841ef850ea5ab089c81452d3820e0c3287ec539044606240c391e3249243f2968c4552202467a967c42303b2144a964c41b25914b360c286cd23014b2e0388116a5931d543ac8513044a1fca95ad08d0eae1d6495a47d58faa07aa8ecc52d23b14b1e3e98822a58b09f433848cf837e1c1446781eaa18b1834230877521aa464c442874f21894b0e2bd83e6a583012c33452bf8096039295ec18d21bd4aee0e084fea573089428945558f2e1552959c28706120c1c3b292b2a56f028c85047a18892111c2cd87a108314ad6143830d2567089c1b452b188de4102957c1c30721467e083919ea55b1edc42052ab8e9e1cb2954c59d254f1704952c79710714a8e07090bca543011c8c4802ca53f4624052529d844a049a94dc5ff0fe547a638891e8a533209c0e08703042e133c27f529787f6114a94ac7cf03d54a4e0c581b4a0ff091c83f529187f6115a947d1010865079e0a681e6a51b21dc441528ba00a07ac944c7d310614a1e0758114a50b48e41f4480f8bc218dc92d479b82fa05ec18d880f0f354a0e0e581cd00594a0613e82c6a4ff13fc24987268fbb1eec3ee527d91521952939c62b01d2218442d87bf101622a4939527b8c5603a44408885214e1eec4569273a1ba49cc08a48a58f6e229293cc6d70edd49de31884468d031a043b752758c620bf2939c2ef0ca949c62e087970fc949be3f1866f11191e863d087dea4db11bc288875f09bd49ae074862b22fd49a63bb9004a44f08dc9139264a4cf03a408a52658a4e1dd42a45263910a22b43dd8881214e03a431590870ce20aac08b5261837e1c141c9525f8bea0b8a80fc541203d49763bb9258a4b71e3c3335259a00a1cb492bc8b7105549560b181570059494e3c391c2a4a30b341c9524f8bc2103a926d17308360414080850f08ee00b23d9c0d50b821e5c3d9524b83a247a2924c0e302e2082a8c9c77f23264352923c5e121c549162088446a46f033c91b5243860e0c3431e82e6a4833b6c91fc589247b010c91dc3e304e648e63f68840a46f03a4166811521ba48d685387b8a467404c1b4523181ea1122917c527238948b638e8514a45718e42f08666a453028484b51c58476118406790d5238a221410887bb0229489e38281bf0772149c3ba823b1102220c40e87cf116e0e4c1c881e903d61cb439590b1015617ac337812f0c2622743fb8129111a0b5418d86cb0c5e223a912c24f023d488e230907ea443062c1b351bf8c5246fa90fc0e9243b40148e681148663) (q (ReplayFast.packedGroup 6 0x16c2d183f2a87713cc65a5113890a444c00e8563218d1e663cc885327d550e6336912490d319bc34c40038bd221a44358853107a106400183eaa86f018c86354358b020f8a81cd03908311e763ce883ca86704bc0a8543188b6330aa17c0c7086948ee91d83e8976714fc5d9851d198d50b629f85432857030c2ff8428a8531d1429e54278f8a509641e83e481e7006c07240ef81de03cc3c95423916e1ca2a10c5410a7e50128aac15122aa1a62a0fc36706d20c8ca0ec28f0ae54cae995851d0a4e2dd2a0dc5852241506641a923ba476210293ac0f524e9503ea078548a82f1884330487190e220e2980c0f50c624c02a0ac7810c52090c22f9413a37a0f2aa08c77f08c24354a07d1a30cad46f68de882e9a0f04ec2454d038a8214fc0958131025e341c6818687091550362a0853f2811502e33d9112a81304ec24241538f92054aa03cd071a0650161f090b8a8071d1ca00c2070a794ffe5d98bad8a362eb29fec585116a22e4094883f000e0fa292cc7770e0649626a3c5811a8d4fee131826105814cae9958afca7f31e2c37e46ff8f0e1bfa865c12f0cde0544865831ca7ef4a942df53f58af64fce37682a90b8147c610c91f0a77713cc9dd53f185e2230a436c86d10214fbe388850ca7db0ea417340a98152085a9f5c0ad0bd2105a9f3c5eb05de43da996c59d25d54a162cd85c0a4771f240a851878dbe4cb280cc40100c6103a6d5c0ad0bd2406420b4d93a3320fa2698c503223d346e021933a9a2f1e0c2a442839ae20a0c6948589008612346984283850635c2686c5870cde09cc18d81290fc50a0e6948db7050633fa638d2690f4620a2141c2830956344a168c23925150a0e14193971ab50a0e6b38d13050634346c74283825e162402183d50562096c1e083c50cde4a14461827318e20a04141827f18b60b3c16891869a1b343468b82b118e20d3468d4d0d8b12010c15883c1077e4f9c686812f18e20d346d58743247531c61e083c3078a31c462b82cd184934362c48043056234346c953e382664f8a9f4c589008609d29f3c2ed274f162402193a6a7c719d423653d5834a02129e0c58900860f9a409c5eb0c291f8640987e0a7171df41e5523ba4760ed29c4c559270f15a435e536589ee11b29a9c551063548ee0ee91629b6f36dc19a8d289b6f48ec2c48587067236da91dcd71066e344c02184ab1a630fa442087ed008609cc69882b09a8f0fa482986129a77010c9c5407f80ae068c03f4d31854235b2597c37106fa2cba686c2a1247533de6c7849d1b0133c6374869699df0ccc335869684e30bc41384ceba0c6184a66ec59b19b3192c2df4cd5a20e16fa158c2b119aa33fc6a393d719b20bac6ad4cd59a62336466a857d04ea34c466c8cd50afa1fac41f83e71ae10ac66b88cdd1a62336466a857d19d60ac49b28d0c99d733746988cd919aa15f46a38ceb04e20a7c9b88cde99d7336466a857d270d33766988d471ae233749b8829f19b233542be938899bb34c46b88d4727ae336466a857d27660f9c41b88431a7633ac66e82ed19ee10bc6778cf1016217b422084169a7721043f68d3119b2335415888bc9a6333640218d709a5b069c0a84d0d99b200d41f34cf98b3616fa452c0d5114a40b2679d021082d339e3fc87b5271d338e5ef8d6c99ab33546c34cd99a8e33649ea8d2899b3351c66a93b3081133566a393b307860f1481182b90b560aec14f829d00a64f8c66a8cd91a6234349e081a31a5a02143d587c502a21db4116821f0bc2178c22b8d3b024e13b456c4cd599aa16246b84cd58786351c1e2902305720aec9f18cd5053e338c1394cd5807e4f0466a4ce3a7ce4f8c6a383c3078a16ac14e801d20460aec9d982290ed21fac3e3935319ce335467c803f19c613840d38151091a12546798d3d8cf6442a671c12f026234f467153539a8e4f8c6b683c3078a16ac14e805326a6344a9f2c13102a14f8e9f293e327cf161c6a383c3078a16ac14e805320460a7c9f3803504e61fac3d68085035235b29f3c3c31a8e0f1481182bb19ce1bac3ae87690d161be49d9876d045a087c22b812719e2178456c53e5868a363a9f1c3c31a8e0f1481182b91a51372633d85729a7b0f041e1939d066619f46e44d2d825e04c4696939d1a794f8601b83e9216a020a9efd38704e11f7e42587dea7bb1ebc04245558cde15529edc37706fa308a9ecc01104f54f5e1e083c3078a4eb617193ad05c14f5615b93708faf20543eb53d3a6da200c33853d186da32129e7c5910e821af29e6c66f2797229c34b53c9896a455a9e3c05901094d4e01f81a3055a4d4a9e2c05903460212174c5ff01860ba29e1c5ed082d4f0601a80331a194efe09793a322aa41429d1c579274549c62be927111794ef62c38272a0d741ac04253bb95ce13a454953b9a0d609c29dbc0f5042d4ed65428371151140f6097903ca74719bc9d153b387860f149d8c5b500da0a729d7c5dd0de94eb62b0801b053931562c4804318a94eae94481e8a75306a404253a7a50a09d29d2c0b10bda10629d1c6e7095a1a5a62ad38704e92cc662a837716614e861d98b8aa73f19ec35e539d87820f0c9cdc1450d0e0cca63ccca906ee31e29ccc80b11254e5e1e083c527094e5661a836f18514e4e1e083c524bd4396337812f27260c6c40881290f8e22d48728150a727) (ReplayFast.packedGroup 6 0x552e0cb8368aa93010c13953df80864f7aaa3c4f32a1d235e11c88d6aa8b21dc41551e38a72478aaa1c1c10faa4b92aa0c03500ae4d469a88082aa7f52645cb50a3872a0d220f6c52724ca428c0f6553d896a4e9aa9dd15100ce0c1a667cb7709d2333aa9cccc9193e0dc46415537813e2f7aa9acbef06e22f72a99c0d926712a9e557845b154d54c61bf8b54aa5f01a414d552d96262fbc1b78bdcaa570e84173550d816a5432a94c2090865549e589952589de3012a91c473005954862988748aa2b54545bb84ef1991547e5ab84ef194154760ed839eaa3701b48475519a16a0222a8bc05729d5541607f9504992f117464b551589e613b45b355138a5a11bc25f54f7849e53da079c01101e554462738b24aa1f2cac2748c488ff31eb43fc550d83ea0392425c7f1109641b2a85c371163554263ac87650d62176437b550786ee0dfc5df5505816e0c1aa81c539098d540610484c6823f089c08f54ffa20e020aa7ec253211953ee01e92a78b3a4a9aa7cc05929d553de9068644a9eb008c07254f38a6e1d22a78c287240553be58284e9178d53ae01b94eaa31b463482454ed88ba30eaa75c08329d342d44694c2f88b630baa73c0fb060d193e44288ad0c9d539607d94e38496049aa70c041096a537e3379124a9bb440421b54db8cde04bc18e54d9a7ee0f9aa6bc12f29154a9e2bd92a6a6331d8498c47fb85de1fea197c56f065d415e0119056a97b1b5ca5e4cf18af233c2a6ac57b247901fe153807e99b315dc66c54d3807a0f9a994c51b26514d9e2c49366a07b00fc81e53d38c564f4a999d3331f494cbe3b9932ea68308ec9a050fd843643f290cc7812431487e121921ea0ef4dc483b54d189525302a58c5a52961528e12294a2a9271474a494271807609c2a67c03f04e54d9624d93648dff0f0437f53f184b24fc29fac59d27e933762bb8cdca7430ebc9d053b7877a4eda98ac2492629471e29b91c6a447091491151ab847a46aa842c3bd2109530e17794c2a99b1e3c84654ad832652b2996c2ab26591a1636b8684a63714cc98d54cb847249a2932c23b24c947a629891e8a49714cc92550ed87aa43b2a54c04929514dce0a49460897712ec9b954c981fa45ea6abd0cf1aad531e10c82250249073e0e7839ea98b098476954c3815617ac16a54c18b0a0fa2a5fd24305c152f62b8856f202a00b41ff84e0a977107c0808452a5bf1b7c96f54b98b4a169c3b7435b8d8a0d6aa5bc2bf0b1e0b1aa5ac0b7016640a242ec54910ba1122a59c2230436082aa58c5ef0b1615caa57c5390a661222a56c28d06d14cf6159933ca957092c07c8230a9530af485954a785620a8c66f49458a8603f41184943928625142b94a6589d22992a52c63b0ae5528e0748461202e4352945c23b0f064a2a819c78320655286075845f0c521122a4fc0b705cd52763ac87610e91526e3c286f4a9331e348c152a384964a8aa4bc6b30df552563149410a9270704a465491847607a2a47c24508ba4d12a46c23b03d5522e337831aa6cb04c49b2548990ce11aaa43c4cb26f9521610192c0a90704c40978d9ea903002c890547f89ce3002a3ec5410a7e51ee33d848aa07f00fc81f827299fb0bb467e53a397ea116c60251619962117457050cfa8960fb42db8404919704bc33791612745230e12c88c3219e232aa3cc4ab091a51e4a0584951b6951e625584ad1b71515e2db840ca78b00cc9e251138a8214fc88954558a82150ca2a54498a82150ca24544b9aee150c2a091511a914dde10192be9a5b04c424a8d2ca17340a414e47c3a6ee09ca3d4c7a90f85356601f81509a9b166c2ce8d5928f23534248944a9a9b16742cd8d4d21725184a2b82af0a9648f4a254d59a1725184a2b8d150b3a166c6a686ed0a961544a39940d1ab2512c246915aa17316742cd8d4d0dda1d9c2db875b0dfa08ac2a082210a7e150c0a481a7036a253ca3d8131025e51e485c8d9922a2352aa3dc22b044205240da859b0b3a35340d387670b6e1d6c37e86ed0a822dbc272854b2242512aa3cc5410a8635548a88dbaa2b7010c8ad4d4d8a82150c6d391511a9951de21884bea8af15042a19456a8eb02dc172547389765032a38c53f0a8602e4214546fa0321012a36c79520d904661228118a8c30d0468a47e78fce518aa21c4b7281550be1a08d409acb0bc41758d648fcf1f9ca16942f05d63572a17c03b1b1215f4a17884107ce35caa17cd890fda510a3f3d42f1a2a518ca36803b1b1215f412c8d7b1b1a0bc482785e9015a51643f3848d097a5182a36d46d280714fca01546d9b12123425e803b1ae63644a2c8d830afa1b9c336915aa8d704cc18e5469888250f2a33c3411a8551961a38dcca8c734541a08d2aa883510441c546187b21f8c3f5883f07d236d46dc944b0cda22323f3c53f0fd61f9c3da88a101aa1854a2fc1dd0e4214f2a14c2070a7e12f4a14545d9762033c571545b8bea0b9aa2cc4b92819515e2ce859b28ab34948a88d36a8a7331428e8bb0a8a31b9c3768daea89f217c223544d801611aaa25c5410a8616742cd94499a9e45446d8544789f613e48c04d598a82150c6ac91511b79341e2a0853f1a0d51162fa8624a88715f401d8274917b0abc45e53e389ee4f8aa20c7970b7950fe1a38d3e82a70f940a98840a55b0bbc9c792ad07d550964359424a87b)))) (q (q (ReplayFast.packedGroup 6 0x1d94aaa564f8b064d4601a9350ac9b40440dc551991a600dca8c4fe7892212a47f3562b84ce58aab25c041096a4492b14c6872c51592601f8de8ac8f160c13956458e8a0d22b21c5f7086d58ee2c090baac731d843ac94f38d7253cab0fcedb05e239bab0dcf971e6a3b6cb05c2ed2aa5230e17688c2ac0309e42cbc6b70b2d57f6a8f82c8abab3b8479d82ed1f49573679782ed1da93cc676b82ed1e61547e3b087592c014e569ca8b1ea37b1e048de91d0aa1706fc16854f784c209dc016549186ee31d25cfd3952a162caa579caf3173d2086410880724e94c0ea8f84f32c752bce1be8af2a5b70b3493a5243abaa587a3fec1c10a3a524204ec09d01f6561c31180a102464a74add80d901be103c322d63721f61a941d4924305120ae4194c7610eca43ec01692db0d1204ec9af409d8c4217bc194809d2bfa53da194c6210142545c19495cd0c8a52c420743298142048c06f80d9085e1d942f786212a2e188cadd8af50eb253f430180fd2606114c119955107f6580c3fe8261005a529416383290b6e178c6678ff92c151ff63b285ef0c42545c31180a12b762bd4091842f01fa114c1fd96032aa24c0c11983a908624a743b0851301be0364063875929fa180c161961b0b6e178c6678ff92c1600a42b8848b0ffa1ae425f47fd8ffa2882b05c627294a1a94b05941f2c7158863c083caabab58841be95d4ac831e0432a51a3a346194ab1fc13902ed58f61318261058958ee2768b50ac7332842798b508ca31e043284cbf997e13a45b455558d5a1be2a0fc7810ca2507645991ce96c713cc2768b6295fb0364aaa4af5ab5e507a505d5af032e552cac7941c8ffb26dc52b89d90ffa282a578cafd15ea2bbc9058af088170f74205563787ba101ab1ac145098558ce38181c10a4213fab0ec76103a658741cf4b9f973e0dbc5804c93992607aa412d265104a4982639cb4d06de31cab0fd61f129d55462d69550ac63088c11380c52021513ea278830ac5f016c14255e5abca4982b16c603119d58aeb0e802cab7f138420183ff2b7d58a60a28488ac4f059488753df8b124f7a9dad627276a0df41bb8ac8ac4f2b54549836f159958963ba885ca7734ee404256238a5a122c26155a58eca5694a524c6d89d231b29ddc19b277551ae09d84be80df0fec0374b498cde51aa579caf706e22bca59ccb4906e22ce2b10d5d506e224cab0fca3306de27fab0ec76d0ed604f4aa646458ace15b4322551787ba545ab0dc2672c29586609d8176999f333c27984e716d956e62d68400aa2f0f7cadc8c8981fa114a5aac5812a2d2d0e5a1837116a931e66448c78a9f31604a7c561780d2580ab0ac3dd0eca0afcb08806d2c05584e123823b04822bdab08d4ad2671047e10d811eac1f155cb07432fa95a0cbaac2d3db2b0956ee10d95baabeb19f4afa560f8ab21912649c1c1037e324ab06c58129d5582e3b087650ade1a2423c802cab731594adc56038eda1d843b587592c05582605a80b30461581e2fc82e4ac0b02fc1185603a2220a720d8d011036200b2b00c3430e9157fe19a839eabfb16942d782c6abf756bc2b94b6389ce2d8aafcc2250a2157de1f084beabeb5664261552387c2548aaf9c29d058157c60cb959906d557be0118176a53b086494e55ed844a0e7aaf5c26504ce28a4a8e8a02abd314b428655e78b6e5592ae3c21b2b8d57968039360abc705e41b5530381fa4c0aaf0c42d0245420e0ed9082abbf17e417155dd80be0662841c52d2105576e0268668a5b715c42b78329064e4b6c01655d986062312aebc4e71681575649c837713d94ba6132826304ce4ba29d7c7590eca4ebaae9c0a32b7906c60ac81b0aba3098c13082beab9f10c433155cd8ac615a432255cba15609ec0248122ab930d9c1b28193211d571635187610eb257120e5c0e10a72048c09294c70396082c0239348ab8f089c09255c58c4253caae1c47109bd564e0e89082aaa7564caa98b2aab831acc37c55bf853a0afaadec16d036d56ee1138126ab7315ac32255b7810656d63d68810ab6717bc31255b181420b1aad7c26304ce0d92ad6c5f928e956ae2d285e4ab534d1c0df92e2ab4f028416455a587ee5602a52c63f2949568e3ac87650bc61bd2ad0c76d0ed604dc0bb559d850e5672acfc04b02ed56761918364ab371d643b286a10ded4f6e1f083dd09b54e569ed9394ab33099c1f086870ae54ad695a9597850e2312acac7590eca178c37e559389da554c5914929925224b42b95591938e27242b9558f86460d9aac6c3232441562e38581c909fd562634384c2ab0f099413194e6ab0b4054270558388e243a2ac0c47109b555fe2389040aafb0744244557b83a2082aabcc5310a2555de04f8122a5db0634976555d89c2557426d557581760b92ab9d31f037e207c3ec438f8e0a0e3aab8c5d52ad545b62ea86628f9747f48b645358a6a47d20d5c7cb035555be1ca82e2aadb008c00e8108aad7187c3315569863e4132ab3c19706d5559603882c2a27344e42a44abb88c2116c55d556389d23032ab0c3a106660d22aafc7590eca1bda8eec24b23b932261be836f191155760c88488aab70a1c160435b82fe0d6a8ddc23b23755566289850d03aa442aaabc4e9197933e602c94ff19f1555606f9012aaa713bc2798c42aaa30fdc322554f8d76165aaa6c1410461) (ReplayFast.packedGroup 6 0xd22492c2a51e1d230e1bd8b688c8b543caa39510813b230cb28809d075e027c77e8bdf011a1d944928645066a0d941b3821b21b519164619651013e191449283a92c7210dc8808e852aa524961d788c3013e594477e809d011a0254492876517be56bca9950518b5a15ca77ec6451186025404e905120021c84859827b0d6e3bf2800cf6b1eba39ac7698581200248e48275051918659443228095013e0274390811b023a3dac7ae85812c72036407095532b423a5c2558835107a229c82b8ed3066a09ec35b9050a0af0bb479685f927d93b1e1788ec6a0030f9c9e0803d1ca13ffe308905307c53bf67b68f691eba39ac2bc86e7095200f470846458c4202744618a652ca20ebc7ff86b70d4a56ac3228a650bde027c3b2840520020f742d695fb17bd19164619651011a027c1d7809d04c6595c32290fb07be0f744928efca0033da47698f0f2d0e3d727ffc09d1ffe16948c24fff9ffe0274461809f075e1d943a390012b8e0da45ef8f670a8a3d8a800c7471ffe180c461808d013e0ebc04e87610ed61d643b290772cae190cae38367066e131ca8a964f2d0a599a7ffc8c3023a046c04e8a65012a023404f83af0eda1dac3b280d901c210141ee962b0692415c0bb802d091a098cad78bdf1eba3da476994d51e1d3d2e37586ed1f4d3bf67ae8f5f1da63cb47b18f61278217b405884412c0d29960249678929b3bf4532894c9dfb13cc27389429d0b3ffcb35900105d639d272ace551e963a141758efcad1f2c8c2748c3eac9f593cb46c4a909563a9a592c4e509de2c92764c573125213a44dd4e639cc60bc41778ec89cc7398c1768e52ad173a947d28f5911963ea2b44c7f510595a1e1528d3aabe357c4820568588b632cc2798b5aad070fdc96f54d5854a535264ecba10a3a3272ad0c0472b415a060309656a8db51b441b4d3b8b1234ea459c8b31795436e86d9656acff161402084b51c2159f601e94deacf739cc1528e58acf3164c13d44b189623a9c2578e98896312cc2588f7ca36f19bc8db4e659cca39fa7a5ce551e9559de1b88bda97c707040df8be2aceb03d484256738b5e0a5a328c6512c41555eaab8b6709ca2db2aabc4ef2aad46963bf91a50ca9558eab18b1509ce2c3aab1c4f32ac5193e3bf864f0a9159c658684f3180d3b3670b8f6905563c3a732cec705de394272ace5505da399272ace5505de3b32b37cbc1179a0dc45df566d97822c141be8bcc9e87163cad546458606191273fcef31cfe0bac7a1566b9ffe0bb48005669960a13cc5e648b388b62f0a328c8b30ca15976b2e91ceaccf189ca8a93032ccb4bfcb2ec8b32c814f0e05893c29d6f12b425284931d6d230e4618122a36f12bc8924f29855a0a8c7944e11a36e0f9a6eecddd05d63842adfcc4108b630e2780c5851e0145b64a484e914c1427649184e91325230e461965d0cc6177404e916d215656ec1d7810b0eca4274adf8369220a2f7ab31c37b06ea308ab30c2ad1c05597e1768f2aa13b0274461965d22da56ec33186390eca4274ac79022acbb1884461565b8262127c8905659854e3aeab2bc5af211d55567d484b51d49230e461809d0eb21d9420785a52aaa1792b05c04329bd55062c29070a96f0a949385481806e4492868d0d10b0e16247be51378cda19bc7154e1d85465502461c7650eb21adc461858f0c461bdc19a8341075e027470e8408a0a33db44348f4c9c3b042cadd913706ce402c5ef8f0f1c2e3da47b58f5d00ae0aacb0648c3880e188c2cb85d7075e155c04e810b0eca56eca5b824f1186546cadf836917bd230e3118597296e093c11995bb0bae15641d4949f0eb21d8435b87490766155c3b282f90c86539ca9d842d00da137cb0d90511c4a37cc7138e1d1c12230c6f250518d6e15d408590511d0e3b547728033095a5202828c5590eb21d8435b8749085a0ea4a4f8575021600d4828848d2c160fa442087ed04ea5204752965585da3a4aa40c3e910821ebc0d294810101582e7bd8f711efa3cbc4618e98a0a300d42cb85b70ab20ea4a4f83af0d6e157c2ae85750c4e582c06c80df07ce00b4420812b0f921fb413a95152606507c1768f3f20a23a4ab05cf7b2c163cbab27cf7d095a3a62b0dc04b09725862b0ace23055e37cab07c66d0d31581e4278416abfb38946f982ed1c1156fe7b58f0f1c2e3b4c194c2a3065154d67878e1705463b4aa8fce031be60a8470b55179f2e0bb479a54b7ab764a743b68127128a03ecb07514b8d6e52da84ec76d0ec21dac3b2914b213952de3528bd69d7b54d460a4e059d7a38146fd4ebd854e0ab475e4e0585423812848c6ad29350276050809d02452bc61b88b3c8c8b17e41d482e28653015cb27409d81421d64a7e80df01b20384063809d2ca258e43b087650c8a098c2d78c9306521d24a8f95fd07521adc3528345036e1784b1b95bb2c36584487d94a52b7e4244aac854515e10ca606c864504c6037c94e95bb081e0ae42ed9637080e01b4b0a874501f60ca2649c3032c0d191606f80d92ca20b1c649958701f652dc94e95bb0c89324e04e95172426324aa8bd51f057d324e04e875929fa037c06c80e1018e58e43b285170a6256eca8b83a9057e09841a09611220a2bc6981961325fe20c441487d3103a2bc4878837d19262bca578caf11926524c2768b64aca717a479956518eb2)) (q (ReplayFast.packedGroup 6 0x5b2cb788b3eae73435cae191c316ce2d2c5b4878d0c42438a86bd5c32eea2a3459183ad15f2033c8e18b6716962da43c68b6b25ea435c5ad55c3a3862d9c5a585dd16d124fe8e18b6716962da4ae18b232eea2a344a0893f16962da48e18b67075a2be406785df0c6e557c5ad92f516d61aa434e8bd6a3872c8cbba91c315192d2ebba8a8d16962d9c59191c3875a2be4917976e96972d2cbba8a8d075a2be459180cf046e470c5ad80eb022a2d2c1d68af90f762214bb851c38f1e2d2cbba8a8d075a2be459180cf046e1decbb888850f76499c59991df206a2d9430186210a3a5a4c5b54b4baeea2a341d68af91646033c11b83bf127e25048e18b6b0ee25dec5b3878f0a4e11745ad85430c6e40d4ab886670c0618642e488cf2d2615cc5a58b650e2e5b7cb9c577baeea118454651c3aeea2a348e1846116cd470e3c4977b23862d6abbdd77508ba2a32bbcd69923095dde1fb8c88aeeb5dbc591977316ce18341d68af90ee6425c599862b0742149c10a8b4aaee71e3ca7e5673ace6408c33351a388c2468c86a4f4585de3d12b02c2e101765812bb8c4f324ca5dbe1d78b6aaedb09fc074862b0ce248d408b576b85420a8c70b5661acc23c3abb4c6ad0df55bc636a86fca46f08dc91b413382665bc2bb3c7652ecb5a041b445d98b9e17642b95395886a5aa421e4b9f973e4e52bb1c60d24b15d869ed84df046204ec9a44fe98b0215ec2c28fe89e0315ec780553186f654c2654cb7706f232a2bafc37916f15d762b085590bc95d6e2209606aeb315942ae85e4aeaf159c2af85e4ad470994b515755a082402aaa6d2df26364fb27a4c3c3031e553477cc6d506cd3a0e19083629cc7028c0db4ceb9cc63d2477c82eb1d0509c62c18ceb04e12e7e1e38b9eae3b1ab4b8e575386da09fc78757518b3a0d3415485c1112a1fbc094828500160c6ab62c04f2165581eb0393c08f87161c3e1960ea42f1ddc30696c5242d5d3e355949a9d13010c0208e88a577147c95d574d84364232ba5c6d309b51a7e357869f0ae55d261e286410edd5d1e5eb8666ae8b0d140da574386724132b8fc531259d07660ec971eadf30114b7c57418da61e3437e573fae6e1ca23eac7d50e555cf63c587870d795cee395925727155ce620d9734ae6f495c802573588a25c6c3f952b988360fdc95c5733843a5332b98c41b08655cbe36990deae5b157c2b886bcae57163435e572987ee5c62b8bc3df2e2d5c161ef85912e095c9e1fb917aad731d643ab96b8ae4b177433357238eb21d9437c572187ee4af43b28450ae3f0754016571d8f0a1be2af4c4212bd15c6e112844d0a295c6626e84db044e1d9422b5717883a15cab8ac45108a61d9411384e2a57311442298761257148b60ed922cae2714c428652e3859a4b8a38ac7150e3215cab88c6370fe55c3e07e8456ae1b005c0148176abdf004caf7570b8b4e1b5c2b95709809a0392b83c0a703ba0392b82c5f30ae521964328846ae071e2cb5e5701803a05dab7fc3f729915bf603184049a6312e469856fb853e34eab7cc0b900595bde05980b90fe55bd615794ceade704ec01640af8fee02bc16b81c30f255bc633a831aaddf17a420c56ed8c52149422d940eadd7149c91156e98efe1522174d5df05d21fcab73c3c30daa1dba2e9c5d30b8e15ca7f8cff105395b9636d84e0adc70f84239914ea5cf0e7497356db8c7240bcb6d8308a6f7161c9bd52e3837e4b8c93056e1803603fc14d902eadbf1a0c33f876eadbb1b5c3b7868309c55b6e07f82e6adb30194b6bc5ab0535401e8038392adab219441d56d38cf219dc3b756d1846e033c0f556cf8bba197ab66c78b20d1449e07a9126ad9718c413f8670ad9335bc6b69046ad8f1b443678572ad8b1d3c39456c38bc2496ab60c78d23155afe314845f0ca9473612191ccad7b1b4c37a56bb8da65ae61fb96b7a1be089c22b56b58bba4fe2b59c24300fa47368e68116a9e31b54a7856af8b9a5abab58c7110e1a1d7ca4d86ab0d5255741fe9098ad5f175c84c56ad8f0a1d22843c3f7262142162dd877901d2421c401908481131b4c27040878112000404356ab9f46128c7be4925924a415e82b82af05523aeab54c5f308515a9e2d8876e839b058c0ab83c5229e08c40e69254ad4b4d8c016914f00c20c32b51c263061d5a86121965cad3f0f7c21d547b898e51ec260569d848640129ccc3bd0c624e6417f535f8ade15c49af802ca70f16449c38624ad370f7c2b5855d0c4a10ca258c4b11eee3e8c25a8ea0ad33155c2b08624ad2f117c9b449259ed2249476956959eee3e6c24f8ea0ad2708dc0679542ad2317c431256878ec21d5433056858b92175484c56678eaa1d7c37a563b8ec21d5433256398ba6171c84c561ba4ea49dc42f8808abf7433c6c452178f02485c7f555c38bbe1e2c33341558b12127c098937e829f0554002814ea81f1dfc11d940eab43088c11380c4a0a30f74828559d85d63ceaac7c57b29a501fe019807eab1b1604a695583840a586aac0c6032c75552e36b95c2aa8f1b64ac755338db256721adc37706b5546e36b9580a46318c491854d1806e5342138c58304e1544636c958c8a6b1c4429a550f8dae560a9f6c6df2a954c6e2da951a8d0b064434252cb8e324c6a926c64b25951e6e0bf879aa4734b5c92650579e360a847704efd8e86) (q (ReplayFast.packedGroup 6 0x1dd41d082e7141258b4742522b819e117473748ff91fe1e3c91548ff83ba009c00c80e50aba15ac31288f587be10da478c3af13151f463e8949283cf48540f343b98772245c233c78f004e15ac1d082e72342087484643b9875a23b411d981b120e145c3bf845b0a92220444188750f9e22dc1dc891b11ea119c47f83e107be48b448993133069119e3bf823b0a2e0f840df81e90d96247c29885371226242c0a6846711d25e7448746cb8c1a4d821dcd79311fe0ee43bf8517075a23b411d981b120e116c2a48883116e1f3c44388810c520be41e9983911e24ad447d86cb0d8a247c44885310e16244abc9c77f0a2e0eb4476823b3036241c22d8549110e18a4c1b983911e24ad4bc988fab07316eca07583787c20f7c91689130e0660d61d2891eb01b262c1d6980cb0671dec3bf8a74b063183473f580d804e0064072980cb03f0f84c0ec6b3097d291622e8461148957de27489209fab0f7c1f093ee93173f5431c898a9fc71e4c3d380848d870f741f086c50d8627b48c38a269fab262c481981b143e0f7c22e95f7086609141f086030c4226c451b8775303a220c45b981f12c66054515851b0e061c9c3458fd51fc61274511982f82e61312c0fc527303d60769329345303960b6c0a8a2aabef606c50f89031316117412285172bee180c31089b1146e1dd42a48883116e607c4b1853325ca28aac0fc2450eea152444187cf07be0f84b6896932ffa06f451587010a2957dec0f898b2bee5b3e3c596ceabef14ec51b89033036287c22e8539144615bc2ae8a330d7a57dac0fc02700320f7c07284369317607c4c5440b8bc6102ac14c3dd07c2608e0c684dcb03f01c4b1b498bb036287c51789031316607c51b55f78d223e624c5c903145e608c4c598293036287cb898a2b08be03ac12281170f76221486a85170a32288c05195f712721aac2798a32b0571b4c9ed5829b036287c22f8e1eb047608cb1b5827ae2628aac11ca2f1206606c50f862908be03ac0389823146e5c4c51582450efe045c3dd87bd110a22c486a86570a2e14642dd8a231466609635595f6ae270f7c1f087112e25608e517981b3046287ac0dc6433035608e038981eb0432814381922d1455607e075845f048a045c3dd888521aa523c9328517303b28acc0a8962b0370f741ef810708b160661669234b02f18dc228581583a24b5a91ad287246a49d2c09c4f309d2604c52d86d3149d604e27493db149d6046070980cb01f0c7c77c580d87be10d2c05c6d506ce086c1e851478aae158c2e39146ae071774b815809a0164b4aabdc2492af5601e1bf837b16b152bea57820ab00b10ac3f958038b225fcab6ad6d508c5600635886faafff14c421457fd8a4e5fee11d91f8aff30304214471f8a0a1c7a6e4c3dd07fa3724bcd57f78bde17c43b755f187fa1b7caf857f58a7a4e52990d32104a21d5c84657f3a1f615cc2fa9028afdb5fb4bda842b098159c6276967081af4a0c1258231024a035c80957f18daa4d2abf7c5030a795fb621584c6afd717bc2fa91caabcb1dd429395e4afd31154baa54eda9da2b02bf3d2d12ea95f9622e8bfaafc7051482057e188e61302befc4ab247d5f7633d84888d531d943ac86fc884f0404213469d8d3a1aa42b957db82b206d2b78c78d2de15f662798b28afaf107420041cd849207340da57d588e6130abe9c4ed09ca3032be8cfbd09263f129fbc3e30b3a4fdabe7c5b10da6100216ac00905a95f361a386faaf9714dc26357c98daa0daabe3c78b2e8d5ebe2fa97aea79316149e4557f87ba0ff4abf8572af8b0f741fe950f0ae55f0e02083e6af8313cc589447f87ba0ff40c8847eaf7f0adc13d57bd8cde0c7223fc4df08fe15cabddc03d2f7315ec2ce94d8af6f1e1c3335623ac46131abdac67b2e092a8e552837115455ece020812f0956069ca0c4b51927e2d42bd8c7570eca199abd7d45b05c602ec1864427884e1fcabd6d4b52d495eae98d900b233e41348a857a9a1c2053a5afc45d16bd4c861289320af4f1e3c8b757a58c6e56e2bd1cf9909523dcabd0c0fb06195e7e07e9710af3b0634bcdc6d309bd4aee38392baaf3308ec28e8548af2f17d4a4f57958f1617748b7579387761b144485791831654babc7c66f2ea15e36460814eaacf1b7cab34ce799ce4f9abc5c3f72e1d5e267d48e7705de3cfa7a2cfd11e8a3a02bc3c71b073d5e162ce93f2af0706a49e353a980ae4ea2234c05907b61e543c9846927055d56baa9150a7530a9c9d45775896e5dd2bc0c59504f55dfe17c94c2aefb0a6cbbdd02300ca40a2bbac67b0a061222bb8c227043a02640b581b28faf1b54901435b82fe1f5c1ad55438a42550a174c2e102020ba2bb7c2eb18a912ee28184baa48b20c442f845f0c5203ac92280eb08be20c441787bd115a0454b5f80c72e73180c21c52798a8249e2b79c7870c425bca9a0c0fb23b942c634083328ff7117cb2e46cb903a149c38281bf24c24dac9b090b126821b2436587faade7178433056978b260b229c8c66d02624e42ae1c3f7080d505e63c8b76a51b011cb7951c3877605fc3ed50d78eee070429082d0969703acb4b4af98db20c8c1b545018a924a34280493f96962da43c691c316ce570c86b893f166618e4a0b493fab865dd4546893f161a2c8c1d68af9019e2d2c5b4878d2e722d6c94387b9214e) (ReplayFast.packedGroup 6 0x286411a95a8939b0cdc51183dd136a132c7748fad1f6e010c3759438805700ac00c83dd07c205dc4b3833713da60a45278a23143e027c4858a2709963bac4e68e7a944f3ba44e68e78943f287c511c3dd07c23ecc2658fb0943f0f741f08a1f09963ba45028e28943f3bac7158a05855a48fa4f6c3dd07c23eb47d784cb3052293a4f2c9c5069244ac4d889e5128227b42b7802b07be0f845028333245a0e9c29e4a0d819e0b42502c51707ba0f7c1f091870316293c0da8219049e0944124890b03ce14f491184e70a2a296452d85dd21dd27b628b856f00560ebc1d983a91372079c4b38333141a062c0df81b5049e242c067928a93cb26c4c0949c593620d144e249d5834e44824e6c0cf274d271619c8f4f136a3a2474a8131138a3b9ca138d2c938b162489081a71e9926d61f08f5493630f844d88491095626d41a283391d5526d64d884a909220f8475a83371f7126c61f089b11d6a0cdc1f08fb309263ed24d8c3e1068a0ce475484951f6526a602185891b264f8a4d2c5892a91262e36a8364909f1104a69884f27d525e60b684c292c746e434b4939a932079a496c09d239523d615c829a91c3160446947278c5618a4524981b13c91b0ea7480848a771d7c3aa86f889ab168cb1743d38c0659aa0f3c3d309aa28dc1dc89d5077a0f7c3968a1f01ea23d4393853b12c608ec4bc88e1086610dc5138537018e60a43618a2303ce24e229dd713004e14ec481c0e127291c9e26a8a37004e0f4c39697131456145c28e87272729238647084e9127123d626a8a372e2628ac0e081c9125a258a470c3d31157027cb1b472d87ba0f7c64446c387ba0f848c3982913510f4e26a8a370e5a3f5451583d3018e0ee43618a2f13aa240c074824511ea528c08a851d0f72258c85390dd13620b34496472d87a6031c3618a2f12060ee44ea851729450f4e3618a2f12060ee44ea88ab0a2e528c26a8a3707a614c451543d392060ee43618a2f11ea09144ea862b0a2e4694396877f21aa49ec26a94110aee36ac44090a70ce2167486e85eb10ea28dc47083d30a76417c4b18707211124b61d58a0491571b0c51784d5146e0f847ea969f1456180c4e28519125a288c25f86ab14651cb648188f5048a1b0c517877f0772275431580e909aa28dc47083d30a2e469486a941110ba2204442927b0aee166c853885b10ea1eec86e91f3022e02ac2f6803120be185429d85310a6e22744b18a2b144611a495d46c389aa28dc1ef8621086e135451b8019004e1b0c29d80e48d87135451b86211369135636188ab09aa258c28b851b30591b0e361860307be23d4396890291eb118422e8a2f09c6287a455c77507722754455890301d209142a488850f7623d4063811491eb1b0c30188f491571b0c30183df0e5b10dc26a872781c2258a361c77509aa258c4d283b913aa0ef44c5872d139a6054515851b1156288c4f686c3146660ac5138a4d0e4e233444388270a920834266c4cd09fd29364558a23139a13544b183e10d1660ba4f6c77507c2223c46387270d1612fa455c4d512c62734c0a8a2b0a361cb44c58775134a0ee44ea83bd115622444478887104e231c2a48727041a124c27f49cd8a2e26943ba89cd0e4e13544b1853914461cb41f084a909263f4a4e6c4d512c614e4511898b0eea26941dc89d5077a231c44788ab8d7e13949ed8a268e5b262c4558a2f0eea13544b189a5077227541de83dd07be138c50f845d1206038421a85170e5a231c44786c3146626062ee84049157273428b89c513020ee44ea862b0eea13544b189a50a6614e45158a230caa469445888ab041a209c45b927e939b13544b198151456146c4e284d53022258a4c0c3dd07be116c4c049c58772275431589031383091423091a4936b0f7c21949a993da05fc49c49a587be0f84382982089ab13544968a3293170ee44ea83dd07be189c3188451143d24b627384f3144e60a449c44d593160ee44ea83bd0eea08ec293982b144e24b451581c10e064a6445889a5143e18c444884cd09aa40ec27f49a587ba0f7c644840508a2240c2db85dd0c4e28bc230865693170ee44ea83dd07be03a407a89031303322450f492d925a0f84296981c925b288c272982b144d138e1ee83df302d0ee649683b909c6425c1da892d0772138c84b8a37130228bc3b989630aba15ac1ef83e1245a28ac0e085211362189430692e5119a1f4c21b80c7291926061dc909701f65e54519920109e624e2496c3b9125a1e24a7e492db04e138c4b1851d047624b4c0d8a1f12f3180c3108a2f0c52116c8d2492d87be24b451189598a6e10ca496c8f5018e138c4b185250476606c50f83df086614c451594930f9e220c2768a332f2a28bc22d96e889c74d041dcc98b301a138c1dc446781ca3a121dcc467075e0ee428b83ad12f225c4862895891e31de4075845f0c5216ec8ce44e39316603447884e291ff13cc2748a49305628f2271c3b9046e606c1ee83e111fe26d44e680eb13024ad44d283bb08ba4994440888b1352470c3d1892d02f206148c189bd0eae138a4d4c3df07c207040df89c1245a26a24c0c3b911fe273428b8981303626d4075823707ba11743ba9265110a1eec456811700fa24b450489c5292a4934b5f4a0984a2533247fc3b9303623fc8a680cf03ba009c00c80e5046e145c2b5922b149a))))) (q (q (q (ReplayFast.packedGroup 6 0xf7e230865487bb1e248c141ed9e5a3b4c1768f6a83cf3cb476982eb1cd5009e3c7918a80330f8400c80273052079c266890683cf009cc14982b0ee1009e27181ed00320f8427284e7004e159452d402789c6139401381ed03ce25e44b341e787be14740f3801913ca5a6a0f3c4e309ca07b400c83dd07c215ac20589912e3a0ebc36a81e713e60db47e484cb1f8d15ae00c982487bf15ac27184e500320f7c1f084bf14a614ec286456b89c613940f6801912f2294c96b821904465d12271c1ed00320f842718a4f0acb05b426044e3804e25ac00c83e10a4a138c2b28fd709520d147f24565804e25ac29284e30032124424983451fb5138e00c83e12d29009e0f6801907c260542718565004e297c52785192d2a05940f6402789ca0ecc2718019302a294c0138a2b0a361c0c4f28a590ad6464c485872d120515ae30689b88acb07b427188fb10e1157631487fa89c700641f081670981133625f8345098107b600c84cd03da607c39541ed803213342b7855d0ad615944a184f3303e299a010c5df0589006639384e3003207b427284e7004229644bc8a74804300640f684e50e4e138c01080c70a2e0f74202840700e2027c051975911560464485853911d922ae00c81ed09ca008406385172932079c911890b0a6e14b448f90d712251c9e271801903da13a44a5872b13da1cb4393862908b628bc28b83dd146610142db940e89c700640f684e313ca1cae27384e9129d1c9e47f893c89c70f744c088ab003207b401080c70e4e139c47d85370a7229f44ba84e325ea2922393c01903da139c48d401980320774c14982b0e4d0066c1583dd27b61d943ab8021004e00642188405080e1994bac80a101c90ee676993df1eb907b61dc8021004e006407281ed03ce094c2b7855d0ad615941ee8407013e250c27983d114cd0ee6104802083db1cac1dc81ed144e13320f6c1ed14d21cac29b84cc83db25ac1dc856b0aca15742b7872b128608fc01080c70a2e0f741f084cd14321acc51e84c3029227340f643b987721cae01083e1126621c4527840b132a1cacb8e86ad0daa24841b689f68e57031c28b8a69121e25ac102820125261cac4fb490f943258dc51e809f25ea243a499c783048e145c1ef83e102da25e48958a670d161ae4ae98a69132a0decb9d87050e0626c2490d7d1095212447e54917844606d23b8c4ef0ee1241ec09894091f713942738a5a90e3293c2768a66899b15bc2ae856b0aca28bc52784ef1285102e051840a804300841f08343068244ac75a9813128260a40db8a4f09ce296ca5486fa88b321c41f243b98ade15742b58565128613cc533402187720f7401084e509ce13a420284e30bba29244a78a5b139255dc29c891b245625d2010c3dd00421164202402187720084188851707ba0f7c27284e709d2296453a894b0a6e14e4296914914f225c453689fd0eea08ec0e087030776061421b84070c06027c48b88fb099a291247dc7032ff523a63c0865688b316dc1dc80210622145c1ef845911d24d6c8d148e98efe13a427384e50a2e0f741ef88e91236242c8a485370a7214b447d891f11da244c1dd81850d9a08ec38181c11242241c266c45308a2039c31384cc92431dfc22d8629144511662db83b909d2145c1ee83df0e5a101c21b809f0c0628bc49e8a33047626f21dcc3b9305660a422c87278e4e13cc49084ed0a722502393c94f138a25d222cc3dd27b61d941ef83e109ba089c22c82230ebe145449983bb0d7e60a4c158517127228444ee983309e629c45248a7d14ea1c9c381845b14472244443979893bb60a41ee83e109ba101c4ee840494230f741ef893d0476101c20284370b6e180c4de894b13bb1784ae3911c937b116c314864e927360a4c158939129e14dc2768940927314dc27798128ee313b44a743b98772293c01083110a2e15bc2ae856b0aca13bc276894314ce45244fb89390e57286451e9637013e028c487899508ba0db481943b98a2e15bc2ae856b0aca14dc53483b914ce1dc427989430e5625ac103852f2256297c3458703075a574c0f38995048e0decb9d472b8a5a145c51143b98a2e15bc2ae856b0aca0f841dc81e70d66289c261896b029205b439589430df61f3c41591a70bc626521dcc53714d2145c2b7855d0ad61594a4c894304820f1c1dc89dd07c20e84b6086b3142225ac26189bd02924b8a519c5392bed28be27284e9128128ae2728a5c944f05cc359912a92f30f8435989789447297c3bd8a6907ba0f7c2038437013e180c4879693137928661ee83df143232244874a19a446138c53149ffa7565a7243bc3b7253221da4f6c3dd080e10142f1911c93cb0f744c049cd88b6260453148779062532a266c2170fb2224443b84cc938b13bc29c981292670f741f098293056461c49984f313fd26d636a86f88e570f7c1f0913d0e5626c6508922d14bd1cae11c81c103d100ae38187770e5500864e289e5066e3d6c4e289e5040e26c44e68021005615ac2b2816d0aba15bc4a184f3066e3d3c2c289b50cda1a5c89288b5000a5222010c9e513622714103802b0a2e05b419b8149305600844ba84f312410086c1583dd07c2461c50c8f4d0042159492183c707420ebc1dc829d13da1bac7768f21143f0a8491f4a19b0560f741f091871f563ed492186eb07420ebc4f6c94f14fa) (ReplayFast.packedGroup 6 0x274448a438b83560e2c13182652b0e4d8c86183070c4e1d6448a821d211a09841328901048e23cc79a8edb05da59721c5c38b021627240d5826304ca430c4e9898904c2157c012856d04ca005c1d683af01ca25f43128e8493a706ac1c589d304c6098415f93fb014624dc27985e31461274e9b1826504c61b361838493843a4c721c5c245021627240d5849304c609943c189d70d9a260c97f89d326c60c1c3b2862701ce4ba41c589ee9293099c131817906a60d8c4d146cd93b227444cc80eb048a0984131826526c60c1c3b286270ec2089411392e913f61b341b782bf01462522366c783076e45dc81988310a2e217c224844707da1044270851314c229ac3668185288d275e0d589d704ce098c132936321860c1c3b095ed14292766249826304ca430c52149d78f060914249907f25fe274c50388fb147e147428d89650756292a4e9c51724890e2e1dd826704c609943c082431ea63cd478b838906ab0e2c1a98355230127461318265218527260d5826304ca430c4e4492fa6c2496449749cf804a15b421b97ff087927363bb969c939306ac24995871392268448a845d148527261308263138b3b6c78b82a11ec526e649b84e9144926c607591cc934306ac249898188c226024cac46111e52646063921c9307488c83f898188b624124bcc52720fd073e1338265039d256e22d907e929f25444cc898912fa267c4cb82392ec5250e06790d68abb090c2ae492f922223ec47e48f786f25aca249c1070c865a8a0d5c1ab125e124c27984e909de278c4ed89d90dff1b4c9a541ab8dfe26840d589d312f2256c4f091d1105e22b44a1894f0c06259c4eb90bf11ee033c2308e6e8dff124c4a189a10356274c13082650c4239542a292ff1062209c4c086ff0a6e276427684e513c65c0c4ed46ff892618843c38943087236148968749293a104437f87010e22274490389de9303124c31089430e8a10f24bcc3b3092525ae73782eb1db5259e314845b2c81253e4a789a0892725ac4a1849313be14cc4b389d909de24bc0b2957a92cf279c24989df11f6274438281ab12d614cc4e9877712ce401441588b7128605cc263868b0e52180c21e449393ce146c4f381ab13a61ddc4b39005105622dc418882712d64964015860309260e9c4e8449393ce1c0c4b589430392481c8cb8411092610e429c89d892eb14e44b8c173098d25ae0d589d312b6279c1da88fb13be14844b3896b0c0649624b5c9a11286253e13082651d09250e0d5894312d6253c47d83b492d706ac4e9896b0f9e20ac97f496b9286256c063896704ce0984a4989df11f627440df91bb03ca14940a489d90d720d224a1c3b30356274c07088f70412250c06389e7129e1ddcb4e88310f7a4a1cb9889d692cf06ac12389d2929f279c4ef81ab13a6031c4a790d712b5253e4ef81ab13a61ddc2b880290406082407088f72d3a146c41588b700561a2c26389d909123ada4a1c0c70356274c301894313ce1ddc4a7895b076a08e447d954313bd253e0d589d31286279c3bb855f0ada18942178603018e038447b969d106220ac3de88b7250e275c31b87f301ce48741d389d10a8a4d824a1c9430766256a4a1c1ab13a618844f087430e6e10bc21880c70472474441887d32926277c47d957913a206f48dd81e50a4a052426389d8918f177487147fb8a2e131a365c52100550b162f182c483572684463892f128606ac4c1934311ee098413187fb13c2253c4e782670abe00942b680170d960ebcb6089e70c4a256c072860d019e396c1a68e7c8d97098413181ab13061fec4f093430abe00942b68265002e0ebcb6089e70c4a0394c1841ab918e24bc4a789cf02fe1b2c1d089d104c60dcc4b383af2d82279c4ad897112ea25ac79481490a4e06aa4bac94f139e231c497837312e25b044ad83af13ce05fc1d089d104c60d1435989d9029a14a474882a3035525c6b60895b118e24bc36582611dea0d143598e8b029a27624b3c8c7128624ba4a7c26704c623361b283630eae5d32463c26704c6231c59d89ce918f52644f18251299a27843bc86cb074227441d789e70e0a26843068729118e20742af856d0c4a0eb47b583a113a2098c4ad9347069a3c72365c6cb075a256a365c6cb075e279a365c1dd07422744133801f04c200941318017129e259c497823512e205244c589cf1342149c89d87d3119a1b2c4f087fb2ee6260c47b80e5014a0dcc067807d1bad25c6345896b84ce09841a44967a932253a365c7730d95253e345826704c2278c34889d9128624bc4a5c16d069106ae11a81ab2275250e27989e291f7076c47d47318f064732397c7310e961cba4a0c5891c3924f62d582bb222924e633793fd0d2d24ce020858521c9247e00c86ab0ebe5abca4d491b848e116c3148870922713b4a3f490f8b3a15f415285c0921716242bd8ee08ba7006438b871b0ba5241e3c59724920744dc71686751c8123fe25284a3091e3f6247dc26704ca1c741cf48ed847208dc48048abad72438a438c7812825205e230926a8ff7177c16047e5905e0f223b8c5e3058d1cb606782cd1cb91cae19a980a8e4f5dacb30468f902e1f92346c5b7292d15be1db81c118e115ae36a83688acb033c72244e381d24854b6844cd806e1b0a24ec68f0d1a4632205cfa31f3612747bb43e1813a1992106c20d200d)) (q (ReplayFast.packedGroup 6 0x6861ab8859035609841328783243e031c0d08a4b143226ca0d0c1ab0f06487c97f88310f7a21e40188829214e217c83f863124ee48c493a9127015a068427c81c58d8a21120d0c05907b201c497f883310521e0c12281ab01d20ef412b889309a241b44268847001e214c9d281c50a321e8c4f289e702f206844f89315126121660d58a1d146a0eac50189ad059a586c93a8411100a14d440f920b14510d5e1ab885913ae27aa42cc7750356099c13192ff20fe487c41888290a46146c06387bd10be429c43c8845147e28e44f781d123c6559c49d84e91475211603881ab04c2098c93b923124ea449c9d288590f4a424c26a4357835603a43ba835725fe41fc90f88311052148c28d80c70f7a217c853887900e200c43628a3f147207448f1893b09e623dc523898d0bbe103a362d277246249d489396cb274a216442887af108a4f1c274906c86af09140d58a1d06ae280c47d89ad14524d149948881110a429c3dd927505de4a1a1abc1ab0c6227b43ba824501d20ef4133826304ca1b145188a6b131209fcb658f051e1a0e241ab46c5835618c44f68775077a1b14449880b25b626b2535c775048a099c13085df14d615242918a2102e61acc1a44a6b84c2098c44287bb2aca4362521c915235225bc52183ad1459290e52191f314ee1dd40d592ff20fe487c41885170a46146c063885f14ae29ac93b81d10822143c8f1846f22d947ce0d583b1075628b450a89c325fe0b3498051a9835624540748a43235229dc8f98a2d0f0645ac4e151f383560e944e18a15235f033cc0c51a9a5ea033c4e151a7858625f28ced0a705de49d28cdd1a911f9464e3158870a32342cc1a441b39d2206ca8a5c53303a2452a8c7c58b0c492c96592968ea31b14cc06d8423086932fe5b18ff9197d461e2eb85cd0ae546062909692a2d7033c90e514fa076082a8a6c0c30bfe0b928a5c24b231d451e19f8366a27b04140164eeba5923baa89dc39f04620c048b548d78382465caa288d6a27311841229190a0d700040058150934b010c156906b13491f7e3ef83f288db04c42365137a69a10b4916512b8972443288ec0d90241212e42584d48b8b16ac131858d0de640dcb6985c38bfa15ca2a5c5c50a96170a87ec03327a916b62d696a6a1f714e40e88a4d0836038c21a401980325f1a0e6c019039943be00c97f281af006406b50c98032600a34ec0190d3942fe00c9146a153006496c509980324a322ecc0190bb11a7e00c869ea1130064b7c471580321c52840c0192e15076600c81d8a0fb0064ba3506f80325a9281dc0192505405e00c96aea02b0064b585013803258e2808c0192d8d401e00c92329fcb0064b424fd9803259327ebc0192c553f5600c914a95fb006457e4fd3803258c257ac01915e9282e00c8a0a9f970064a7b4fc7803256927dcc0192c2106c600c81b09f6f0064a5241cb8032072a7dac01929613ece00c93489f63006499c4faf803249527d6c01925e13eae00c92489e53006483e4f21803243ea780c01926313bb600c90fc9dd700648ff4ee980324a82773c01920dd2f5e00c8bd69d93006484048d98032236275bc01921913aae00c90989d5300648094e9180324042744c019202900b600c802c8ae700642b94e83a4ae1cba73ec019012a5eb40924e7b8d0614142454e7984c2098c4924e659e760a94782494d8ae2157c2b68567129939761d789ca918f1e2c46349298ae2157c2b68567134639544944e5b87aa534c01e91ae9cab099c1318b3a9b5706ac16689e91c5a0e9c47d83a112ba27e46d589ea9c8316048384e2d93d20ea45004e2b86da38a649884e913e936ae11c852121ae0bbc92c49fb93de116c4fd4d9384c209947324c8984fe2842638cbdf03cd2bce29c843c947b28f421b4a7d8a224e5253cc7610ccd29d613382632f91293e2ad8a4e9353125c4d448e98c5623a2427c581109d29c607e980494db00f41f2432f8ae20cba534d4a71a51299e388957894c716247804a618f1e41a252fc57d2de92976121962094b7063c7414a59816e4b9a213c63b084d294e00c82f90356453a528c23b2271293e2b195f48f37097c3cd4a4d8a5a48e2524c3c715e50cbe36c832e80df04140374a45a33e54ea51ec43d0a6610a251bc7271d763b4c1538df2946709841328a2faa2e3b6a515c26104ca25ae4b58f34944f05cc1054a23875a26b23ebc01904ce098cab389bb0ae2157c2b685671d92139c3eb4a198c423a124dbc1ab14a2288498489b6900f09841328ec4830303f43f9417f84ce098c0bf8181130a559c4c9438b81460e2a3a9c6d32e9d0d5e4048807042e0d5c3a94a11a5fe42a417f49fd940606fc4b049e583560ef413382630f064bfc4188829042e279444748038c561dfc86e880307bd27de480845d14390836382877726c2083492e49f38a4e146c4b649ed8e021c0c38295ea93cf20a48538831077a03a4121867106b2085a4ecc7772d3a532c4754393872227641c947d78fae564249bc247048224da4f2c6bf2bc5278e50d851b1425278680b854893bf08e492e49dd84ce098c4c549db92be033c47e49d985a616824ebc26704c6559c2b8855f0ada159c59d898b1299274e0c6808893a31dfc314919b250d2726130802504ca005c23349a189a224321c5c26104c60b120d5c1ab0716561c4d089d908ba) (q (ReplayFast.packedGroup 6 0x23ec4ec89111052148486b919d24b103561d78001120a003c48a862113ee0b0c06a88fc8587091c3c188f3038b06ac166930120090356130802504ca005c1d5846711e5003e4c0800183560ef4007862b0efe071406a80e9048a078400096a126d24bfc5088831105220bc3de90a7115a21e486e88e90062015c2f582ef0aee16741558615113a228c44f87f70fde1eb43da879727ce4cb4042938f0b8206fc1aa835a83c30914074877f0c56218442d927310161efc45490dd05fe045c08a936d0cae015c01885eb0aee0aac30a889d11461fdc3f787ad0f6a4f9c9968085271e06fc8e14001801e071406a82c3048a06ac3bf862b237e52840f083b10002469427c84fb072500060d584d3082610541ec80e904ae000486a913929465254440803100b215dc2cd88750c2a417c44e8707015e11a427f40018356134c28e84f909f60d5c12281ab01d20fb43bf81ab0c560ef413382630002195c81288b111521afc26893b7214e05e41ac82fe800316dc2bb859b1cf240b444e88a3113e1e543da8797271e170400084e707e9134e20a824501d21dfc31590dd246a202485388870f7a22a4bcc811726da195c018857711490ec620880d5048a003c3bf81ab24f6152428b84f909f60d5c063973907270fb40d5862b077a099c13193d30caa49f445886bf09a24edc0bc835986b20dac27089f486af09140d580e90efe18ac1de928713a21f743dc85b709a6429c4478e7905fe0d6442541e181aa003c0e282c3237e09140d580e90efe18ac0f088091162437417f936d0cae16742db857706ae4e941c9885510a249ec43e87970a9239e429584ed0b810d5e0d580e90c56202417f94a100b643748df80b10efe22c49b686570aee0f641ab83939026215c9d2435783ba06ac315877f1162195c2bb85b70bd6202417f83bd04ce09840128257002e0bbc17680e50f42393c73c86730b422242161c1ab149628741d883a51366259491b8a0683c309140d580e90f7a04540f08a4b143a0ec44d980cf12c9078612280e90f7a045408b877f110e15241de91bf294202b416184d309ca085c0f0852b10f6210cb7793a510050b0e074862b058622a485390dd05fe4e94810906c858718ac9b686572dde40849c140d5838a247406a83af120103560e2891d120a06ac007862b13064bfc123965d106220a4417885f214e22b493b927511d210442bb835711d6035428e88fd274a0b34421901c838b003c3bf81ab0c560ef41618905038a260c97f82472cba148c28d8723106220a44848911111e217c35f923107da1344991890c838b06ac48081c511d6499444288ad208623ca161c245001e1dfc0d582c3102e03a4315865511621ef408b80311152429c42f80c726521c8432382610abe15b413286251d0a06ac4d987d70d8a268a161c2c30c1a06ac29380e9227201c431594110b6e09143bf926524c6098413191a6858718340d5862b01d21dfc4d9850f23b606ac074862b048a143c40482ff21ba1814304860d0efe098413185b70b3e21843df8117022a01c4155805707260b0c46e459f835603a4315850f10120bfc86e86050c1218343bf83bd04ae46fca5083d90162016c2cf82ab07264a1ca5187b90a361c8c44787a10d921b1c425459f8356202486e91bf01620f64074862b05fe16742db86050c121dfc1de82572272146c3918e79274a1e8444888510d82225a1c9c82303560ef412b80310556339c9c787050f62224405783928a1f18143068245110e1ef442f9345022e045401891bf015a40e21d1c6090c1a18ac12280e90efe0ef44188829110e1ef48538549022e045486e82ff0e4600c415580ab0b3a223c37287b2838b06ac1d1919b11e503560ee81ab04c200941328017123a0e9407288f312020f4c90c400f838a003c06a859f0a1e25844af907f11f627cc1d489768a1f09140d5850f0e16033c93387bb110a20bc93292ff146a280c38995ea8a1f1474287907f135920163e796d08b3f009406a801701ca0714007826104ca09142cf895512be23ec1d2896d12ee0f4c994459f848a06ac2cf870b019e499c3dd888524ca20141d78a1a900b23ec1d28a728e17269c47d89be8b3f143c1d089a68a1f09140d580cf0fa2499a0e2c00f01aa23ac47e88fb122214741d0907f1201003e01280d5002e039428781c5001e068229ac2cd10424c7a007c1ab04ae003c166895511be489a007c1ab104a49d400788088a1f03540d588eb120a23cc11d81bf059a586c93a841110122014443885f276e207c91892510e961c0438585491222145c29284d30a1a2424237890c838b06ac074802501aa005c07281c50a1e259450e89b30f0645aa287c1ab0a1e25544d6878325fe41fc90f87d7106220a428e80cb13461ef442f90a70d8a21e2287c1ab059a48d493a80cf214e2ba44b041c583560ebc0d08977235e272a0d0c1ab04ca259439689b281ab0eb40d0400f835618c43828775048a03a41de88870f7a217ca47928721b249dc918803100b2003c06a84d11126202c0e240d5a0da0fd42cf9398801f0f6405681ab04ae213442387b7001e214c06a81c3274a208492841a1948606ac0d08905120218c43c192ff20fe20c4414851710be49dc918841106ae2474291851b121224440e888fb0a1e23f423789a126d50d5e0d583ab0a6a23f447993091221) (ReplayFast.packedGroup 6 0x99430182f11d72364c1a69353050905e67258e5f03ca052401f812f1dfa1e4c73387e32c8d01ce01080cd123a0ecc47583a911fa06fc1d788f306b206ac166890104720ef4133826304ca01cc47c8179042a3c1a0bcc1ab077a098c132834f042d01ce01080cd123a0ecc47583a911fa06fc1d788f306b2240411c81ab077a099c131836302f2085a010c0cd035603a40398001004a005c01083af07520ecc07281c7058625544af82cd07165a7441490a7103a0bf4905874f12da49440de91e887170ecc3c0877d12de25cc2ef976886a30b34074880910620e32161c073019a00841d783a90766009400b80e5038e070c0d580e90ae2157c2b685670586269c0df83511012208c418969d07921d2c3a6877d07220bfcac8834d13ba268a1a8c3af0766070c00087bd06a2270c3c091d1105e22b44ca81ab0c5603a413082630cae579c08b43518c6e5bca161c073019a00841d783a90766009400b80e5038e4bfc41881ab01d21ef480180712ba1071e0e181ab01d20ef4133826304ca05fc4fe89611406033c16683591cbe395c10b835302f20d8c4f541c3848608dc4b04021819a00841218237146a0eb44bb4021819a272c039855f0ada070c50d88fb074e0e841618a7312ee272c0678a35035603a40e3900300e2008441887d32925008613082632d3a1df40108a7a838f29cc4bb89cb019e1f420e1c0cd139606ac0748001059a0d440df81c70392070c4bb8a73075a28d41c587b90f76429c417838d85fa1d34b4e438b875a28d40d582cd11ca03a412b92ff105220ac85387ff05f60e2c97d811305e600d402b838e8717031c20d853308690d460d582cd01d20d640d583bd04ce098c10b817906a20d8c500435184c609941a8834f869e0d4c784435983560b34404882306ab0bf43a7925086a306ac1de826704c609941c68f071046085610b83511e8105fe72e89ac819b01cc066817f122a1c840d5855f0ada099447986250c1a272479e83a7059a23f20bfc5e102fe246427689092ba613cc473417f8716525c47384ef1211033603980cd075a0d540bf83a103560854862896f142a033c98f92c7237508560d580e904c2098c4e1862b2822579c89c41cf8c56183410a417f804a005c07287210002157c2b6851713e6106c9648439241e1892066c0730e4200040bf81cf019a0ed447d89f2819b0e9c390851b0a460d6451489bf13c6238c4db80cd2ba61e2c4a384f314dd0d6628b92c9241d073e039817f0002073c1ac88fb0a664b24925870107560e8c4d643ab8002090c92e860320690e8e0d5826104ca280c1668ecf1a763d1a1acc637035603a41de8359135a09144f68a29074e280c0e492511046209c10b92fd232e1044267845107ee28921acc359137e238c1d38a13019a5ae43c5894d0727028c1adc165036d0d661218777200a20ac45b8829103a20c431b81ab01d20ef413192590056180c1d385e12d9e0d6490581c920f2271c10b89490dd61b9c7924359942e139c4558a0e839f000431b8721076a091447d81cf12c225b492c86030bc25b3c455897309ce25a20e7c721076a23ec1338265039e1d2c38089ed0e060e7c4df81bd1419073e39083b511f609140d583bd039e0d645148775038246044eb84e30c0627ac2f08185115628921acc24504ce09943bb925d141a180c0de839f0eaa491a0e7c721076a23ec12281ab01d226b44df925d0c0621dc0e789ba82ff1c84130855f0ada0994312817f1d0a272451980c7040608240ee81ab01d2099c130826508c228b41d38243142a0b3497d8e931d8a3cac79c860f025e148c81f417f8356270c4d6862b0ee6090c8e78831105e221c456899526da195c93283a280ef033c979407382fe01dc039899e82ff25f40d5826704c6099472a898502fe25441d38987059a3c14795834d1e5905fe72a898500ee267c4be88ef0356099c012826304ca005c0ee80cf01ca0d641d08987059a397c72b834d1cc101de4be88ef03560094132801707520ecc4c380e50e5a2542039c8ef124608f40bf801f002e02944be81ab01d223741de826104ae09941ad8951075a0e9c4c48987139a0b34418882b1c123cd476282170ffe04440398077038e070c17b838f8f3e1facb23435b91de08f40bf897d035603a41de80cf06b20e84ab9898686b307743908989076a435c47d899686af06ac477827f11f10d56407800085eb1c44a9042c38c4a27220e7c5e111550716122811483431dfc32b40d581d244e2007c52111ad000606a81ab001e03a4012801700020ea41d980e50342259450e8a07136608dc06792fb0c06273a000c0d5001e00040e283a7039e06ac00781a1143a281c4d989cd105220749058a3f0a6600040d589b3059a09942a28f38819b06ac16680e9139a20a485382fd0c5a18bc313881d071e20ac45b87ff0e0a1ddc1218257053e178432f860325f60bd439480cd0b0e49bc9de41cf88ba292a0e2c0d5001e000422e83b511f626cc4b28a4b143a250c51f40d5801e009400b83ad0742039406a81a1801e117400040d58342281a007c1ab120a035448e800f038a23ac1d088f30a6a23f20e2c3ad001f0b0c48080d5123a24140078915048e23cc4808777038a23f447d81cf12221d543b0851b12021ddc802882b116e4d7449742c39202035448e8905035623ac47688f3076a)))) (q (q (ReplayFast.packedGroup 6 0x129c1a28d2087a7134c3a183a389a6145c3b1875b0a8214fc2a1874907465aa4011848509c60f4c6e584971b710f4e24c83d289c71d6c3b1851709a61d241d18543085e10443018621045e088429f84e3195e330c1ef812515bd138e1fa875b0ec6145c26987490c420e8c208842f0a3a180c11782210a862e945d783df024a2a72269c3f509c6134c5d944e38a3214fc292852317710e8e1fa83a309c613e427f84fb0a3e143a27ccdc1093213e2287c53f0a8614945d344ff8882123c27f44f99b7e503427c44ff894a372c8898dbc89f714fc2a18519174d138e2718dc3281a371427cc4b31a29138e24c8dc48747180c1fa853f0a86134c5d9862107462e945d7845b0c5259941d78c9c87470fd42698bb30c42180c29f85430a3a08ec65783a3198618a4b2e8c9d0a7e150465d84e909ce2d94a4c8cc489a70fd429f852717590f7e314845b0efe46fc84d83de89a301547f1441381d618a4306917e87eb104c1fa940b09a2129c2478d2089a30fd411582212e8a150429f84d10a3632ec2748b6489a30fd411582212e8a0ecc2a084cfa15e3302234c03f296d119e2c2915a882b024401643f58442104c115875b0a821d9c0da83f488271d6c2a0876702ca0d141fac6f9197d0f4e2578db48763139c66643ab9b3e132c6cc43a38a7e150ca188cae87230ab4042438fa80a360a1c6c75b044242321c5c4c71a0e12fa1c4c7ad21f90d6602b805928950d5e2bc857d1a850d46a108d96869f14dc355912c86271d943ac863f0c76095c37c42fbaab60a1ca99827704f2296c79090a885a7186430f85728587186c3119010850b011494f42578d621a842b94215842a2ccc2798c68842b13b42778b36841b59c460384ef1629071e1df878f2dbd070ebb98bde82ff17740bcc17916c2139c5ae417989d250ea089c1ff0cd103b608081051f590336098849f08d501ce2c284af0e4a1e741f540218dce0f8c00bc83d1072229c3cb86928003033401080ed04c200941318265002e0004089807307420eb44af80e513b605fc97c411380420984131826502f101ce0008021035603b414f801f04c2098c00b8073018e0bac75d827f1b5628ac72a8111042901ce0398001019a0084130802504c6099400b8113074e0394726817f9cb20a840f341138356098c50189351caa5d4c4f44073804203b414f801f04c2098c00b819b00fa044a000c0cd035603b40748073000210fc133826511be272c4d3870b074e0e844aa81c3135a435c29081c10eee27642b780c9019627fc418882b104e22dc8f791970d962674250866d1e561e6c86540cd804206ac0768261004a098c1328017019a0774072872d038e01c403e892904fe05fa0e3c2650356008407680cd004a005c0ee80e50e5a01cc1c383b5053e007c13181c704fe380c05294991e1e0dd44e341c784ca06ac01080ed019a009400b81dd01ca1cb414f801f04c2098c494819b02270294a8f40cd804206ac130826304ca033408982cd02f33c1476282a11e59044e5118954819b008407681c7035603a41218179018e044c3dd87bd105e0d4406641c783560984132807100fa071c13f82a322ce24a20e3c26104c605feb308eba82f300840d5829f003e098c132801702f23c1470182cd014a066cba9892882f300840d5829f003e0984132801704fe05e47628df3059a02940cd892882f300840d5827f01da090c039829f04ce007c132801705420f244188829103a05e40528e091c2a0b341c481c682f30e1c1e383b503560984132819b1caa05944948a01059a0f4c905820d13f2145cabd40ed81da01cc48e81ab04c20094132801711e60b3447e88fb074e0e8448888eb01ca2404381852107a6277a076c021053e007c130826304ca005c0bf407380e6008414f81ab003e09841318265002e0ea41d9895512be0b347828ec504fe0a8c076895c80e70084130802504c6005c0ee83af075203944768073037e27f447e89a713b605e497c8e590f760a843f2407380420a7c0d5801f04c2098c1328017075201cc47988fd059a05fe7828ec506ae0a8c076ce55014a3822039c721075e0ea403987bd004a077400b80e500420a7c0d5801f04c2098c13280e902f21cb40bf80ed1d7609fc494819b00fa08560528df281db1c840768829214e06ac0748263038e0bec33882d30c5647944e186211e39071e0d580e9077a099c131827f1252268cab392e1137505fe72692091cb105e60d580e9004a077400b80e50042098413189a713b64be480182a31cb101ce01281dd002e039401081ab04c2098c418807301d203b497c80cf06b2396450182a1079103b60bf80cda3560f241b6892880e720c441181ab11e6240407688fc804306ac0668021123a0ebc1d483b3120223f447588f3047206fc0398823106203b68d8925080e70084066891d075223f413382630fa603b4039831311f2559c72a89dd121a239c275891881db0084066891d11e606ac1d488fd059a099c1328f2a80e7095c01080cd123a23cc1d988eb04ca098413388db004a005c07283af120208e40d583a911fa0b340df807301e203b40bc80d10f3e20443f887930fc6098c0e38215277a09cc2a6831b050a39fc1a68f0a850b0084066891d11e606ac1d488fd059a09943a18f3e842b0084066891d11e606ac1d488fd059a201a0e3c26104c6) (q (ReplayFast.packedGroup 6 0x159cb2587951afe08840028d850a82150c2158d39088251a469282bb0fcb139c5fb47dd90721e5c6b98d891a9a43fc3748d6e872335cc2c28221286e018c1c885991b121b9c2e047d19ae61614345883d114e21043e487b11b7650846cc87bf8cde4f24279964a8f6b0af48b847b39a7635ca3d8cd73096a01040a480051b0a14fc23290452c1e130ca2f47ab807a44923d2d4d51ae50e3603082bb23ed0d662d1888c845734b46d4422199c21d9c6b7875b0f4a1be4115822103720e34156854103523fe491f8db91ade0e341ac93548f4b1ea41c68d6f000a3614a2182ad006a34ec6da87a51a3a1eac3e28d2c8f530014a148d848f4b4ea4bc194488f4319b4a40479da79234ba3a6c005085a36121c6c38d1a551d2e22084628e53101c2d485e48e1706949e446e58ab617921e9c0051b0a34fca2c8d0e871f150429f8d910e1619bc33683d2871b35bc1c683430dd636421c6c7670eb60d0c37c8ce1071a1ca41158541044214fc0d48b6f162a0a9c846944b17be132c1c783668a3f11745f4438d99c206a41c687290ece147c3ad83430df21b9400285410a861bac5ab8b610bc2256c66746e58686364228fc3431b125144a3083430ece1d6c37b829f0e52147c246822b19c2068c019874b066a0d9c6d18b45025e0d340a886e528951d2ea308ce1034600cc6c4829f0af24424940944a8e5b19bc1a694d7205633c2394c22b044206e228fc51f0e470d0c3b3875b0df11c4e30c86648e1735cc8928d908a1f50846af446785e24f7a1d1c5910c110e2e01a8057054602121abca8f09ce2a4a1a8cd3f09965152002c005068a0d42002c0051b1251441a893730746123428b83571a6636bc6d2838b0cd6119a1abc3a306a200146c4937306ae353428b838b0cd6143c9f990ce8d83419c14d450f800a0d449b98d8906ae0e8c246889b113220fc45383e319e236e21a8cd6f1a2a069c2878d1506a20e8c29f86b902da05cc995450f800a0d44afd8d890a1e0a942be83a3091a533c9bf87eb02561f1ca3e86c086a300146c4850f0afa0e8c24685171ade0abc3858149207a131491e83508e1734540028d890a1e35bc15787670eb61bdc2be83a3091a14fc91e8db90dd205b40b98b010a3a2dca287cd730a1e0104a31450f800a36242bd83a3091a0fa441c87971a564dcc385850f0e264fd419e8d948e270014a308d890af60e8c24691568e170014afd4707a95234e2363d049106e04a409786c68e03068ca0d46c78cde535c2c29049283620f41bb93ca8d83356419c94828bbf0bb4409459f9a7e4f9468743ab869a04ca002c00507220eac00d85df0096100c2cf400587560e8c28b85410a7e1b1c00283a31b620eac6b7848d04561d9c1b38d990d8234dc1a38dbd0dd6161433789628d8334ec15082ad1aa224f467643ab800a35bc1d1848d0a2e150429f947b025600741c88db10d92347a1c8c5410a861b12002cd6f0746123428b822b0a8208843b3853f000a50841b38391036a51ec095801d075634746cb81a70d820d346a785ab127a1b2c14d8ce91a6a0a7c6ac86e58f524f121d5c5410746145c29f839128f604ac00294211ade12341d586c91a310eae2a083a30a2e14fc1c8947b003a04ac110822b036a1d9c002942106ce35bc24683ab0d92343c3658d11069a1b040d494a919ad1b062a086c12bae2d12365c5ab11e91b260d384d5808250621d5c5410746145c29f839128f604ac1158767000a50841b38d6f091a162469d82a1055a2754688893d19ad0e460028d070cd651cc6b783a3091a0eac1c88d9088d71bac89243ab8a8a36ca1c8c6eb0b0a258a002c3a30a2e130425f822b0ece451c1d18517098212fc6b78005068e0eac246833f127a0e4469f8d351a5e336ca43803728490e461c88db519ea0ab469d4391874612341c88d9719d2521c0d48059055a00d49ee886e87230e8c2468043278220dc42088670f5e521c67281a900b20e421d5c3a3091a35546928d4f067e4f046a5883710ce521a002c3a30a2e12fc26083ed067e0014836862d075636d41a686c909aa1fc441f93c1287d00161d18517097e13043ca8837109221ac19f83ed0746123436583ab1b2e367c1f183e50a9a001423546cb909221ac42687a5069a521c26a86c9854250fa363d405067e12fa362c5a908011b061d1875b0ece5702349d4051b7519cea5a802c8c5f0104bc641538082054a316c4cb20d918566928d411a6e34d467d8d3f21da183e265946c8c1317d43a186248bbf145c29f85430b52431c00d93948b4300ec9bd459f874608bc110812702e603922b7c1610059159e336866f07eb0fd469f452b8bd217ac69c942d1a4d143e3fd83a289c7150429f8d9b280a36fa24dc5410a7e3684a028dc687eb508469743d3871e35a21d1c3a307a657ec6c4822b0a82088424d83f50a3e32fc376850f036a138c1a382a51a65147e1158541044206e465f450f8a8213fe0518cbe892f0a9469543d387a6125a27dc5d10ae50f4e1e985e309c5125e1d1822b0a820884ba28cbe87eb125c1fa853f28a5134e1bd93d087a713ec1e9829f0746134c28b843d086651c4356975c89f7134c3ad86210ed61992271c49707ea14fc27144f99756139c5d844e397021474601449b87461ab426944978746125c24d83451a2912666cd8d9d0882366224bc3a32816) (ReplayFast.packedGroup 6 0x1f9a0efc22f0152034c3f3822103be52a468741df845e00146c281df085650ba0efc0051b0a50a4115822f044202a406987e70e0e35cc6bf80d314da20dc4338795000a3614a149459045e088405487e708060d04a338d3707a619b4a34835103bd08be0548d151ae6034c11793a705d60bc43d48d5d1b1a02a406987e71ae600f40028d850ec61d9c2c585f50e8e18941c78d910dd65b22117c0051b0a35cc2c480d3007a0f9c42087ed209e50a4115c48d000a3614a2c8d7328063f9a069c0d3045600146c294591ae612446c14133815235cc24883d281a734040998d8901a61e94afd4133826608842018d768267034c6b98043267620dc0948795000a36143a6822b28b208bc6df81330c5a354a099c0051b0a51643a68dbf044201143b5826300c224f41c6834b0266366c09c8672845f034c6b98043267620dc3ca8d7f28d235246bf8d7301a6010c99d883710861e542208009025208ac110876b045e0e34140902883bf51340ef4281844224f41a5806104c6011405b802d025604e418d8d68845702a468a40d3815235cc11080d30af616042c28d890456343c3da8d228457088411582bd22e25192115c0051b0a10c46a040d38e9a02a46bf8d73000a36140698d891a2a51846a694591a720f8c41b87950456512c220835107dd08ae6b980d31b1202a4a3083e310721e5c6a693f31a65034e11084030e9a01140548d7f1ae61dac069893d071a0d2c1158d371a72343c1e983e3088220dc094884302664f0c6978d27027202dc837422b84420aec85640d38442100c140822b01a634da140c0d31a4908ae3a68221295235fc6b98d3907c64184a3440d3a9520882054cd73000a3614069849f045650b4215874d01524e9c6b28cfd1a1102a60548d7301a6127c020822b07ca20dc3fb874d000a3614215942d08ca088424b84031a4e18546a08cfb29860be41c640a9868635cc02080d3093e08ac1f288410fda1d3420880a9092e08841d58d0b209e52a46a1422b9ae6034c24f804107ca21043e4822b1ae60104069849f07ca21043e48221092e100c6968da71ae6034c24f804107ca20dc43388430f2a35fc2658441001203320efc4cb08820fc2069c0a91b2200146c294431b0500262a98551001102a606980a91ae6161402084b507d220dc0ef82811ad1077e42187950442125c2018d7f000a36142a0853f04ce0c44a02849b1b7610ac2c584e3063a51a424e8d550bea24f42d583230ae502a66b98585008212d41f488371086088424b84030a8214fc05480d303be0a0418e874d280d0c766bf85410a7e138c9e1849908821a4a140c7bf1ae5077e0548d730b0a010425a83e9107a229c42087c9106e04a400281df0cde4f240978889063a1a6411a92f683bf034c6b98585008212d41f4883d114e20dc42187950442125c2018d7f093a50b427185e903be1a642a887d10882002620b800907e5077e06980a91ae6161402084b507d200146c281df03ba0824681815283bf1274301883910c621043f68d7303be4fa43068221092e100c6bf942d086e138c02286691aee042c3a541df892e0d6414f81df285a10dc85683f481a735cc2c28041096a0fa441b88670cda596c06684eb2c9502a66b98585008212d41f488410fda4fc406983910152031c30181df285a10da0efcd27066a357a054c25b1ae6161402084b507d220f445388410f9220dc09483590cde4f24097948b11120d4c18e8699046a0eec14081df24c2396c05488228723034c6b98585008212d41f4883d114e21043e4883702521a2c1108497080635fc3d887d1109e0e4449e834b29ae138ca16849d8a1e358a069cd730b0a010425a83e91076228442087b7092e16dc6bf80050156416c17786492822034a24bc3591ae601040028d851b124b0c41d88a1092e50b4215874d2bf60aa46b9857b1afe35846828dad0c96416a24bcd7b092e35cc0208d89258620ec45088390f2e21043e4857b1a9a0d640a483d5000a36142a185670b7a1654a25825b054a35042958611093a350ca3c84f32886167a2cac4970a86159c6bf8d7300823624961883910c621043e488370f2a35341ac829f044251a42208d5728f20fcc231806120d610dc085819b22d1159e6bf8d730082362496188390f2e0d6432585bb1a82243cafd4543892e0884024876b0eb635fc32f8d7300823624961883b114220e43cb857b1a9a0d6414f83d50a86363432585e90c2216f413d85570b2a50dc6c88d77093a1104520449786b20a7c1108a651b120d6424b95fa875700146c28dcd085637021acc359106a35ca1acc22106b2159c37187230ace0d6441c8797106e04a43d98d731b1235342bd85bf1a5608840028d850f3a0adc6c88d6f1aae510c19e8d83075635a23cec5431afe150422d87e48acf20e43cb8d730ace36246a690fe8acf0d6411085670e4752a442087c9106e1e543d98d73008205240028d851a86510c69f849f0b3e066c11084031a6e1504ab1862d057634922b3c35910821f243d98d73008200146c287231a86510c69f8d2d1a650d6611087dd29520d621c8cd53285a35121acc7dd0f6620e43cb83911aee35cc2c2883707aa08842b387fb1a8214ac3ce82bb1a4a096c1ac479d9ae61ecc2b3964b0dc61614345883d114e21043e485410f6234fcab1942103361e723fdcd730f66))) (q (ReplayFast.packedGroup 6 0x2fe40080bf272603dc1184a39a6ee2152519d377050528c63a18591145b167c3124a178bfa285a262d39b098928ae38e951c945310dc21e84210a79289e022950d0509289619a839f03ae074c7e54a238c46186c4a44a1da60e26ce06c80e1005a0ed40e989b28abf15b42af862494370f0c11182272b8e035c9838a14943318cc34f93ae942f0e741714a15873e0ed2509c41f0fe5283e3aa8a7892274544206422f922608ba503c7670529082e125820a87331d7c1cc836a92db4a741cf47398e7225b2500d3d7043a2802501d55909052806aba8561093d27f64a4831a93f31d7c1cc8366800b0c7c00249f784ae1bda4fac3c5061240a403289c893df019414d49ed813a0ed24f5c327073d27a614982f903560f141ca82d907363aa400248dd8036237246fc78d07a2576424e40dd81ba237a4f3c3b5072a48824f2c6d52121278e3c2849c93bf47741da49db85f206ac1e2831b061a25242d9829a93b318e417c81ab078a1e2c808831a8a3f147c55249cf86de2f824e5c3a704965e5c09249c9871e0a6a4e3d547053526fe18d838f12920a6a4ddc2f903560a4ca8882d2936f2b44546836f159526ce192839e935b17c438b857291bb004446e49a7a4f21b6c2b9422b8456268e5a884e9193523de47b8caa845713bc11549a195a22b8c1b88aca933b090454446898a4647e20ccc68907e211c40cc49978d3a557a38dc71b0ae52656198839f0e3a120a4c4c45b15ad261e0d481a71bdd260e72381a71b9d260616e857292ef15a43ce45038a0650aa4b9c7852d7925be1f8910a92db1cfc18d49698a6e10ea4b2ce471bad258e104866892c35fbc21b495fa20210e24aecc9f16ce0dbc641495b999a149c5d849518a462eea4a4c6dd0db215ca1abd3bb06ad251e0ec8512928715a4199493b85f206ac320863d0d3e557a2fdc5fb063524d617c81ab072a0b6c12b834892635ebc184492f8bea15ca48ec0a906910fd617c81ab078a0b9c744891883e30fd40fd81f1113102fe1cd80bf28b524661cd8230922b143c2b947378e6e1cf418d4911813a56ca487c21f045a049a486c59f0c4a0274477490981760422482d14d086d240662c836f166d23f63c5825711f7404437b47638dd21d8a47cc0b501c923de63e837716b123d62c9944491e75f3473148ef86a61892476c27d0562105c1b0859f0ae523ae36f81970a563ec2473c04d01420364217840927623ee43b286df03024542472c27d056208c4754849e91c703647dc48df853640ec754823091bb007483748db8b02235eb6a88d2915711cc23e853c913b02dc44e92be914b069441a90b5010d228e05b85ff220244dc214486590ca118a44fc65d0bc2143cbaa489d816e0eac0fc806907e522660cc82309127092480f4891a9a21b9c3e8c7d11071223e805840886a740441a9487d8e76138a00bc6e70952005ca68487b8af6536243cc253024921be12b955e90d74fe437d85912021218681d823090b304e40164857ab96163cab547d583821c0c3ea48078e2a201a42ac00101ca0cae748905885bf0cac16f802c90a72ae455b8371158521461e083a9073a1e4424b484fac3e3e5a288c1d90a21213610f822d0249212e7d980c50059143638a850c9007069c78b8e6f1f32200c7a948498eae1d9433247fb834e1fea423cc791686505a422cc9906de3202412cf311f09208e76f8f3905da3e82410d4a91002079a40fd3311ed5205e74484dc90270364016475d8ed21d7437c48118d3e077a05ec0c1017a126a407c5730e2718cc389480b944e0ed2403c5fb08511ea61b6827f0f51200e01c87fb869a41ca3f3c7150a25174e1e085d306351f9633693648fbb075c0e9802c8fa31e5c2a547bf831e051a3dbd035085e5e7a3dac3c3031608c23d9c15902d2294a3d8c24f01f608c23d4c2b52d1245da3d2d0812b091e7689185f5086d1dbe23795e88ed707043b9852125ca47b48cb46918d2214a4397430f94a60c3a3b3c06900ca08c2066c66d01991d8e2bc978e80bf017c046805d07551d6e2c491568e9b12d491f474b80925e02391c58522c91c1e25a888921c25302349c5ab127a197478085730db20c6a340c10722f519ce05f82308c93161c01f937521ca22ec3f694ce8c2b1b4c37e45c3877e602c24e84170b8517a62f481a9034a3a2a2f4cdf7034e3782002c0052275071e00281c68b8b001494f4285800a0a122dfc0050b8916b600285ac8b3f0014bfb41cd800a073206bc00501ad165600296048acf0014bb04553800a42c22a1c0052e9115060028f488a7f0014b6e452b800a5822287c0052dbd138e00296d2893f00147f8449d800a5b9a24dc0052095126600294aa892f0014a5c4417800a1a021fac00526150fce0028f2887e3001499343ef800a3ba21e9c00523110eae0029054872300147f7438f800a44421acc00520ed0d4e0028eb686a3001481b431d800a411a09bc005026d0c6e002876e846300141184281a67a5852117d7d3180d072e12581ca845713945a94221844213bc2748c0084432c342728b0e83bf404437c413388aa4722069c00504c61ccc39d861b222215ca054c395063e42e2002c0051b0a08846b98d7f0152034c063803d0fce100c11781df0c0608ac6878d3728b2213c09990d31a72185441b942d071a1fdcbbf8d268457088405480d32952) (q (ReplayFast.packedGroup 6 0x48c20195c7099602a41259341017d132e054858b0bea099464d8123109a196c32e83b5070e0e541ce849706360b4c4a4809f09c6143c0e18f651eba3d7c7a68f6d0996124443649ad8c4202a6054866291b72e145be837116fd235e10187dc8a3314645dc406b80d6063420048c98e724192455c13707e2130a450c3b510cb0c7c1cf483ba3f63aea152c0430b3a0a9443d439783ea0e5c1da47dd866e2852308c7dd076914262ab85630d790cb62148509087902a62ee80a881bb26b47ec40b1adaa434a054cc9b015242b40588ee301ba100c64d80b10baa1724054861104c64c6c80591c101f63894add9201107644042ff9123065a316241dcc9b1ef616247cb810b2f3e5d549e088410f9215147d095831d4a12ac0d2906b20e1184608580b101ba100c7bd8e2512823c72151c44111ad03760588f85299202c464d80a9215a3b8c7cb85d50b92191c0858f7b278220e4431846308823e3406e82a311924702151c0b1193602a48568ee30b12042c1c691f7229a3894029886529d503760588f970216191c64d80a9215a3b8c9e0883910c6118c2208f8d228a453453640b18162326c06e931b080656ec42491c1201617542e482a32202448c1968366854702c464d80dd263641a43c3840329ca02a431c94b500da098c2e4979f08025d5406f8433115600b206ec0b101ba0a8c8e0838d193617246879023015242b43238ec5109257f476a80e10bd61604469883b1142184439083b5063e572206ec0a9299217542e480dd229a2326451942b2202448c07d908308f6480465f40dd816202a41518c9b215a3b6c323810b11b603746f942a3854602c464d91c123ee014c1c680a9215a042c67a95fd2c1a219615681ec8b47093c3d887ca854702c405480b7192653242ea85c905464534451942b2246037c240906f080d0a8e15180b1080e037605480b71926232413e82b104c6172464d811d02360e3446e85a310920374a4f839107690a8e05885830b92042c1518f731c3e3dfc02c94eb06530ab47b142a3815202dc64988c904fa0ac41318c9b008a047408d838d127a2374b1d866513d203743c383b4816302c464d80a9215a2194194810b1d7633d402b960d054e07b2058c329054602c4536c0a9193642b42168545104502c60548c9b215a219419482a31d963b14afe8403016121961948c9b015242b40858d0905da0ca443284031c112196054832905da3c141518647193642b4085882510ca1514799842d10450ca619482a304ca02a49cb80b7228a4e14ad6914d0b46326c8568a6d1a163b52688c3ff0059342e0548c9b215a160446988410f5e00dc75d93a91da5236e76a8ed711b63b62536cc9b1a152196a34844110c90ca6151826501524e5c05b9145270a56b48a685a31a22042c19480350b063c4453688d29a2302a415191452b5a09949cb80b7270a45342d18e1900864f04536c8410fda1c9cb2345a3af3e23240548c9b008a047408d8403013e02344249585005a074c1188ea917be3d847af844102fd0a8e64d80a9215a28bc64d80a9215a3b6c0548c9b215a45149c294750bce168c0858e1f1e2e0a8c02b960d1ee5168e05b8265018e011408e811b0806023476d8f731e2e3dfc01682592782160c1ea85a3072a29b441b888d1ea619d47c840b19d7620940588ed89a1f094c3e54d0ba15a37ca679c5ed016112be2c084af0e4a3ffa058c0b1088233cca344d0985da3c1467a805705465832683c3c30ae6252420b95c891b7110446d40a9824652a47428265109a571c683808d012a172468487570eb21e3c3c38369071a03ec06b83b501520d9a684d0690cca0e343b286332ade0daa683c12329523a1449e9145120919863c590bf26b2198437b863304ad33fe67f8d8b05e234a2682c3c1072a0d441a44d038aae4f62680c2e305c21564009827a99fb39fc67e82ef1d8d33f672882ed1cc133ee19a836699eb57347bd4cf1863e0daa676cd5b1b160bb46944ce99cf6130a673c5a70dc13396b7082e299c3178416444698b3a11a266ad39319a9187630b861d1d5627f266dc5ed2eb5335e7698d3b1eb90f863c383e099ab356c9878cfe998b3cbc73682ef1ef532ee66a8086995f15ec2bb8f7a993b3cb47b582ef1cd5326e050924e98f301047434c5986ce2eb43ab87652019300676d923d1ee52fb6295937697c357bc9bb4bb38be61fca5d8c3a128b52eb64a48366975725249104ba7a85610d24c1c227043a06d24b2c98312c92dceaff83b48a87169c2d58b730a85227e2e4865b0b1643bc44f902e96e729648614b65808a454c5b2485590aa01140db4b6f85ce5b6c2d596e096cb22bc5134b5da9522d261a081b6968b18042b94b4395120afa342c47309b911fea5e847f0d092c3e58484e917d92ba62c58a2c95af023490d4acb82da08ba0d8d15d01f203dc0d89204935b012c0db496d81c218841da858b0b9228fc4d6808d12d91c6e2c285892b023c0a38bc39f0e2e1c6a55bc4c31d6a24fa544c5ab093d06c60b481b094f7138c28784c28c1317d4a22860920221cf437c41558346055253cc31f076929de18182be94e703dc7d54a6f93da56b4b0e476b8c1a1daa536d09905060fc2535c6df1f71291ebf1904c948716a4b724a418ed208a42704a3f81be26b44d9486d969221b49be4a3b8e2e0e7a48cc9190b29) (ReplayFast.packedGroup 6 0xd8a63ec37b06f22d8261fc51522561f9a612d5af200d2d6628784de968b3bc491f8fbe95f3301cb3b8bea86a70d4c34e875c95af1a7437c4a69aac60834ac284df147f0ffca914141828208c250ec2b1054e337a4d6c9ad161927de15882a11a51273e1bc836d167d1bde3c586f6893312645ac49a7939e2c5a494d54b0ae5239e2b485fd19ce0c6a437ce8909bd0dae1b590e887c32f5c5a241b189820fc4a3d416f99d2131a054cc9b02de02a44be83e1049e027c0d847d793a6063420181b887c30f840b780a92cd21784054816f07c259a4050840e87c35e543eb85e107c11f5e33187d704c60f8405082c911ce048a3ebd5b107c30f840b780a90bba1e2c333886f27f625f2330c9a70635171e1e187870c3a19921f0c16f015259a21ccc4ef178905be14f816f073219841f085ab0fad168ebc885a287c30e6414f816f0cc20f8453497730b8e066c054953517720d2c494824f2aee48044c195bb15ae14ac025885906c5212e14b8d03052919861cc816f22be30fc14f931b073210222e3c39902de0a7c42586610b8e1f5ebc891048cc3212c131839902de0a7c140866122e21f5a42bd6591be50f8685690b3023e0f82425c5dd187d1f5e08f967907c3013c89a4399813e05ba1b5c75f134d072e6128c312ea6306a0b7c3e1039618e41b595bb163605bc14f87d72cae004400d83988faf1d941b4436b963605bc1b5819710ad0dae0e58639053e5a043b2816f15f20dac133957117ad072e0e5812301be036458d839902dd132e98d8406873302a43eb88572aa64b7c1ff95232081072e0e58b1b02de02a42018a3e8397103c04a808d0cc6132c92d8e792f62283c0b78399052628740b785611cf2571c0e583b5063e31620e5c0a91636072caa944cb9cf205bc14f84cb012a02341e191fd01f6035c8e0925b2f620ed416c8fb08997198c04a808d2f6205bcab584cb023a046c06c89f68997571ca638af919e20dac2b99031064217cc425439987860da411384cb2b8d05bebb9839902de02a458f84f318690e662ee829f073230fa1f0c62107c131262938c5296df3b4c9d38f5c82df2c6c0548b19053e1914aa996ff02de561c07d91452016546c20285d50b9243bca97884909c10e663c582632ce6470431c96cd2fd645bc806839916dd30fe14f8663124a164cae54b1b8bba275a58cc37906da2c6a539c86f0ccd05be8bb8829214e05bc2798c3f163105be60f8c2904fe29ca0aec15d02de00b261fcb2113522c6a51fd2df0c8928d651a8a3f09ca312251aca35188530f60b4815900592f6e2738bc69773598c61a836d18512dfe216860096fb139caa68bc695fb2bf461a837916552bf61bd837f163d29ce60f91271879184681d861094db2f04582836f177d21be319863510dd292e13e8297071f0ac41c74a3f89da28d62738c3e90af1914054cc9b10ae02a250dc5b5222a4544baa85732afe11ec29e4a158446031475449f9890e3ad24fbc3c31d5200b4118814106d527ce36a859f13ed277e78c8f931e723e246798f8089332fcc1b98c7c8243038412590a5023e47c4090849914e502fe1d390750a7902a605480bf13af1e2c354866693671e2cbd880190b221bda4d6cbeb06de2f6a44cc3d3113126a613f9126933f0ed418f922085030a048ba496d95fa047a4a0c01b080121961da89f910c902a605480bf081d1efe29f96e50ae51ec60218e508d0b15eca2083e28a870104721419183221a120ebc0c52076075c1da40a9813e1ec406c811b023a011405f8c9b0a86098c0309371005a04dc1f880a924b6070e31c96808153036401680a90862038421780bf141e188464d83b513660e540e987bf03863d747b08f671e9a3d944d48ed28a875dcc05487b1228a4c1c0708045017e5ec450786211936191c1da808d1366099c1cf822306d2070c2a147b1aaee1ec244fcbd906e22fa23d8d5c7017e5ec464d87b1113e18e4bb2489f8f62025404695c7017e5ec492d889f06d1243e98d8404913f098c054862106ce3ec418f80f713bd1ede7358f691eba2494bdd8f0e8f63326c0e180bf0d273b4c7ae8d3b124a174e80584048a873c3c7b48ed3054a3d72265cea901ae52d41da831f143502fe2ee80be873340442e942a39db63dcc74f89c52fbd02fe05484cb017e03840548c9b017e26b4151809f253a243cadd87b122ba03e48fb9307049e483421780e70b16042c1da83870862475c2e48a3f035639541cc89f31496267c7168a350c6232221cccf771c423b7c4a08f18854702fc07089ad017e02a41da8693253a56ec15191c10b92150c18f896d073e098c1cc45439936042c14b81c31c2e3b4c7ae89411e1d0a8e05480bf0cba1edc30c842f135a1a4c1da83c10cb6162c64d8647021609949838a5901f645142a190ef13b6227c271829121a2070c70b8f631ec23d741518f5e8d270ed4054858b080610bc30c869323820e342e4808d142a275c51f46938782196c2c58265260e1a4c8a24a159936070c4a6cf2d1ec63c3c7b08cf31ebd02fe05480bf09971974a7e40bf935a571c0918c9b017e47041c684cb129a1d7cabb836918e125360548c9b0cba196c091884d0636027c63886df197e25340e544cb9936048c4d680bf23820e34ae394c7076a132c1cc957718e121b67368ed505d63cba265c3b5073e079c18f9536817f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ae01e8e4c9a470df460a4d03a22a16cc12c969899e3347c62a8f6f1ee23c447b98cf31e5d20867bc8c551dc11a4e00c869310422134638d1850b4e162cad587372ef120865328a3918e22f7c00c8693230a162cad585ab0ac6162c4108a1d10a25eba638c0190d2646142d585a90b4e0f0c96f83690446086cae385c5016a012415189f986ae11846674821904229ca349ca650d2524169b8806126de03ec1854693920a2f7c349490593b6018413183c3120a006404a84052b8e16d498d954701f6348406b862313f129f657e8a7293f34c6c13189f914f20ed4bd5904d05b215bc65f490594ca2412539cf5d18aa3b4a482c905147200645ef8f5d1da6315469d8c71124a0e8ca2d91312145241651c8001120a011c89883371d520d8a4fcca792f560e8c1a44905920a276e49293ed2ac5241600c890506720e8cbd58404920b1f7c51c801906920c7c191835f06c2340c86f945b120a25d4263874707692416aa99303041a079c4b5837b15b1129e2538e98900f3e0c78d8f951e7633cc7c547df802a445a3c5d2df208255fc9cf46f59446096604e8736845b5f6462741c78cde3b420b7c16f197d070e24689f8816b44c44824019815205fc05a81c70856070c000861f00321e2c3338a390c32283cbd886372d52101431b878b0152000403197a50dea11ec250822314f9070e0bf840502fe070c05a8a650c32187c11689da838f070c0bf97b1141e02d453286190c3e02a451c864704b22004a2d863913b240bc92d822719e2071a12cc259015200040bf878b14e509660e180b514ca187c0bf80a90002191c40381c70f1e41f433589db1a3e09641008c5484b309647bc8f6f1ee23c447978f730afa0f5c2cd844100b617b43ef49db82fe191c05480b514ca070c0e3925b0c6e000430f878f20fa018cadc8925211a083410d954a920b28e40238c24900f05fc0e180b514ca186430f822d93b62494ab141c382fe5ec450780b5015228e4000913126e2070c116831b10020c043c58905100e45ec1fc90872fda32fa403c0b5100e2416054817f038628e405a822d10020c04a2d86190c42187c00084350fe62414202489da7ae227216fc26505bd017e00d805e81a7188c06949d188b62742690ca1b21dd347650d90c8949b2d945264a198c6a2862500c3011401244605489108e0f010438345df8b06177a0f0c46103c1346607b911c926712d44994d07a6c642a266dd0172029316601e92ac94171b7c5054a4f8ad2293a50eca1b1d9127de50e8d6c8edf27dc6b647198e321dba169cb6505a52dbe22f91be96cb02a40004a1bab0e00024ffc09b01260284000802c871f09f41c749eb846e27fa43bc52110ed12866e4808884bb12849c840af84ba02ba4edd5f125bd09c61788270921f56bc7d84905874e286a116c17f045a467c4874807815205fc51c96a9100e101242ace971eba3b4ca9e8f6c900f02a400085b522a25d5423d82d28f6f115498d46819d0e3a4c1758e44845b05fc05a86192ae2101498d91512eaa0a4c805420190da34ecb3d82eb1cc9071e5ef87b682ff02a405a8a65146602a420185c90bba02d432d858b0cba299451c800104020efc8468219043608748bd82d30e2619ac0e3853f09c6105c62c893d205e0b94116864502fe3fe4410896b10da440c482804308d508b6215880714f9080605484030b92177405a865b0b1619745328a3900020b4c3898201045a0b946838bdf10a908b61e288dd09c6105c052804706910806532865d0b16196c05480010b920b4c10085dd147210acb548807045a0b946838c7117be19146b69278845b0f1446e89db0a1e57e2100c0a9080617242ee800122f61a04113822d2aea341c3df8c710c8907de10081f70509241676b8ebb1a3a3b6242aced31cd63d747af8f631e5a3d840558cda852741341499598816b27ac3c390690cca2414ad68663080621245b292dd0122177405480010baa2f5c0e1876d295258ec9018855016a02cc24d91831a3207b435295c52c9e3482482c663080621245b285dd13d61e1c33281c320d252a4323918325ba241251cc01322a5215600092ef1f5e21524f5c66316de2d9404c85d50b9202a4a86963b147202dc05c83e1141202dcb1d80db13d60ed268cc569146a293c1cf8d1893033ec4a88898096df2d94504866316de0e34201884916ca4b74a5485dd0c8e24164828e852406348c5dc8bdb97b62f325b7c66310922d945308b6e9a4f3b547bd82f11cd934967438ea505e239125b7c0910b9202a40008d0f127a5e440e6899e96cb198ca5480a916de28ce02280a50036031c5198b649a473b4c7358f6b1eba348c7964afd95fa59b2691c5892782414c82d4b6f8cc652a46918e85080617744248b6f0f1e423410d84e10c892dbe74286630bba1914aa992df091a2e7c5b74d23920a198c20185d50b92177442480a90c722374052804729ba52a400082db072a15cc1a486a70cf6136c65f4d2189a608ba684cd091d5a12547de4d1f9dae3b6475d8edb1a3b33cc762462d9e3a3e143168f9c9a331a9c68c43e1815200041f04d1986924e6c2614d159e220a8476a44d389a631dc1ba8ca09a1f40bc685c7b31305342624884ab1d61340eb118cbe99d3138466fc429197d0cb61968436885310dc2148c9b8a5a10f2644c3672b5e3aa25d6cbad04c6) (ReplayFast.packedGroup 6 0x2d40e395c7012a16943b280d720020064b91840309c2272cb2182568033400400c8bdf08065d9c96f8d4d0c86351466741c7816a025400c81c71e860d0cb9141c7812a100c00080b50b4a035c6ab972304ae17e42fb863d1d0a268a04ac1c72b8e02d4354876501ae02543a5868519f62f7a04ac1c7011a025420280b5013a571c354876501ae40045ef843d086e276c48795470896436cbaa8023049634c4bba8a3c838f02d4354840500c602940248d56816b02d410094a9016a080420180d70032071ca7e93432b8e21e4b8787572eba03dc67441c781ae353405a90010402100c1df8019000228e43ef85950b9a175c3c683d1043608741d0808908ae2a9c0e385c3127a52fa0e3c6e31d0a40a4592838d091a1acc2b58d1506b24e9c6a18553038d165651c800101ae3534800820108060064bae89f30dd654ac7428d430c8a16348408d4884030ebc1df80d70032101403182010b2a098402480a5298e571c12988791a7e0cd41a083ad128a03dc0a3827b0ab225822cac405077e35345d886ed145227ccae3909704a60e8498d859520ae3a145e64a29a92e1e34b7886152016415c11049f3a60a10dc74283a12201080606b8a29200102d605a94a9016a27cc1a186fa816b035c80080b513e6571c04680950402100c2e68089139610dc49a91152f4245347428a7929dd24d636a95471a9e243a100c6e3292e1becc008405126a1a8421b91231d0a472c592931b2a9a080258fc6dd0dbe5f5c4a44a2986861a124f9ca29016a531c046809501ae0064859874b04f610142ab84370d0a2f7c4f980c323c2472caa6946e93e72f7c1a58afd216634dc130890f005a1b7c52d83212f5644041d483412d16333cab1860d2ebe32aa342cd371ed63d747b18f69122227cc32585510d092c667b58f630c963da2514c0b501ae28a48004af388065c3a514c0d7086e2f7cae38afd1d0a44042ff80c3063e55a466f8bad197e5c3c201954e904308ac110837906da13945a040b58032035c51c8d551aae353480088210002095405a8af3223226b4b2786ad0d421ac451491870ae624d42024af381ae355421b87df1472000400c86b3292e326c3ae840315e6115c20e8225230e0fbc527834895e750ac5538e8514f32c646118373163d02d606b8437087a35543ef80010daa5c7405a8a3d0d421acc51491871ab928f653c8348904310dc21e8d4d15e614cc6af8bd9164a1b4cb5d8a3d29da15a4325955d080620826afce85074e44026aec6fb080a5dd449a904104ae1074a374d5781ae40046a6801915fa2f7c21b8e85220255a44fc4d55809252a46a9d6fd0149150e01e85429aa300ec01f8e489a9f10948c34d4d909e34b22e9c93d0ba5352e2308c409a931914aa984db096e10f269fcfb310f134e64a4836892c310f4214896097b33b8c62a8f7a8a0710dc281843c97634ccc41046e58ac61b9223ac4750a19273e5858bd906de2fa24d6c9ad139e31dc1b98b5097533db474b84b51eb929ce9ba86970cda3d52534c57b0cea5d424f9ce6b1eda3d7448887aa939726e453a8e2b2139268e1c68cf0926b0ff42da8925044116862d096aa922346b47b6484d9cd63db47ae967d1e99168625484a51eed0d661ac8e4d1dca1eac76a435998aa39b42d08f7c824b335439b40d78032035c2c58403024a173442695c712224d0c04489350d5a1e14b8e853b093a0d64367861b230e06ac4dc909d2ea638a249aca650c4a51142f997eb14e647f449a484d81ae162c2018a65024a1b8c000884d0e421ab43c2971d2ca2405c868849d06b240442f985f519e2347c6a1886d008612a4708484d81ae00642c5840314ca049431294452d2256cc2b485f314e6213449accf11a3e21b469d82a11a7e3962426c7df26e224f41c6913106a2127496f90292c9e43443c69623044208944d188a1164a0de40ee886d0c5e1a02400c55b0c491a4e3f997ce81af0494bb48a65024a00642af96990d262134ae3808d012a525c9a180d7126a17d412b955f2f425ebc40095752146272caf749358ad629943718201924a29cc69c8a6d10da08044858e4d1d764aa4a6940d7a6864454847980f01f6035c1da469380325a642af8a65024a28e43ef94970d26249449a85f51002516c12b90a32abe011c837493594ca00645d48aa7080a0fdc11046938fbe28e400c96990abe2994092913126e2018488a908f13e602943ac878d005e1a4c49a945a8d27467c8148ba914e634e4112821d044e2a9c77c9547055e3b5448583e710821f247438a7906720774a578d43208a3b72092cbb10d26094c09283af0032157c04a977914ca425cb4c91fd29fa1d5cae380f7124a29a26a2c45b02f134fe1758f049a6f3d2c7b486e71ed92ec63498bb1075e006469b93872d325de45328d3e976328e45d84d439dca3cfc73b976f1ef934fe00c8d3f1a862b648cf91fd124a08326a1c96b2aa534fe7a581e72aa534de00c8693075e5de45328a391a6e2ec44928ba91a7e2a9a6a0d705086934fe20283f72ac534de00c8693075e5a64bbc8a65147200048988061211e0e84968945b14e62ea469b8ad89a7339cc770959d104134debf684051e9610d425b9754975325ac6964a7383ce29ca54fcba908ba2a7a553caa72fca11845534d359f6e115a699cf21061934be73680391d3134b676d8c551ee5)) (q (ReplayFast.packedGroup 6 0x142e2308ab087e3149429185188417082c29c9394850b15a4400426b8a6e10f20fec6dd08b6118456d41f3808e07f40f985c483f31b4c04e878519b60c6a0fbcc411872246c61841d98b161734477417f96a6139c5ab4179838213f208ec3f92e2d02fe22e8178816311548a8408d8a5a10ca02fc1d90a29009653c846116bd0066058801902fe100c2db804500e242b402f811d017e02341328263004a22bc0fc826b0de61bc48468c25146207dc5a385c319ea12ac7498e8705da3a92135d64f07a227740fb41f984065c320fbc1ab1442263c3d489f0817f08a4158939701122c946be8d751ab633b4679842f1af102360588019215a0fc4142808d0162017c0fb86f30de2006413585cd0bae05fc12b86ad0d4224342fd88070a8224f4699908d003204740708433076a29bc05f41f7850a023400c826b016242b402280d9005a04dc09e8348823b02c402f85cd08060064285821b043e0474044800114721f7c97781f903ee51ec26392cb0d3d142e02f86b3003202c402f817f215a123451988a30ada28a408d88ab102e100c1e889dd12fa253c29d8af313f62264aee89cb085a5fe428584be939709944e5894c93f7099436980892696088c46b494f835615c41329623098e544c28b842d086214dc4a784531a3e33c4a8b89fb04fe20ee41d8f1c94671b8c6b88db71a52010c6c794df1acd228e00c8a290236023402288a29453006451c897525dd205e0588019008a4dc4030838d04d6029445597231cf9017e0588019215a017c1f8c11d1465017e00c80450162100c0bf9757050a0364575826b011a00b41f8881700be32fa142c0b1003242b4519426b844a046c142405f8032017c08d808d14d21234058817f2eae1b94bae90ad0806011406c802d025604dc1f88191115613042c6842d086234cca3a8d1f19e2558ca8b826d04d633d41f28837129a1e544ea8a2880bf02c400c817f2eae5d740228a390fbe0294977853900be2bae1df83c280bf100c022805f07a6131c0e8858d0f4a51ea534c0b1003205fcbab804526e20184899838d014a163407d88a39156204a058ccdf0162228c00c811d07a127a64d6894c9147006466f811b023a02c4371804513d2525c45181772c7e586409b8d81056235c46c38d6714d235b2451c0b119be006405488a3292e1014c0090ab124a0a8c11093ed07ee4e8c5a389cfaa5a116c4e749e999c6337a4c9c6b3098d26160ff81f5046125f6359897492475fa498d48a3816200640228061014a101408d811d00c24dc4022900b2636228c0c786a91cf9228e98d82630a5608c401681d302865f9a36ecaeb08ba32e21f9d3671da502c636e801919be0234058897d26de046c08e80a912460efc1d783f3026e0d0449289850abe228a4c2c8070031248e5ef892292fb046c08e83c507e63162491c019023604746b68f5d07e6248c1308e791326228a491c019023a046c6b68137100f011440945bdaa0e0dcc61441418082458a058ccdf003203640588cdf0032425c1d09385077e0ebca7e87570eb205042de8343008a0234403936f124a228c08d811d005a0fc44379562914725f44cd8923130a0ddc0f64807a9fa1d5c40345bd8032337c05883bf0236047404680451146098406c94fd0eae0efc00c811b023a0234022802d07e221bc2de49059ef63a947ac86c71f51228e1a480d904ce04f4016480781b2243a0a0c11b023a0234054804522e2157cb4c842f01b200b48fe818107e204f4492886f069210049c38d1f100e12342be923f18023c447b88f2f19e63dba09ec13d028116f62618cbe819b136420240b18786337c04680190236047408580450dba2f7c74b8f691eba3d8c020857b13263dac32580b121a620dc41c88670f2e03644518f0f0b3a0a942de94c51da600b43a583f11eda3d9427380cc914710fc7b1811b023a0114131900b120a00b47af83f10882228c7b04993815245c47698d3b1a06249236eccdf011a006402280d9121e1b7c36e8a5b132600b236ec6dd0dbe1d943af8cdf0032036408d811d008a47f48e589e9220204cca3749939cf2264a671c0e10031264e4cd892309d6264a1e1c3c319c507e602281ef03f21712691d23f1da533a69208f7299bf00640228d528a5f13a4631420b83a214bc1054cab8986131c1f8852d091532a62c8859f0e661892604cc0909de2c5a62cc90529cd308e62c8f2c97b30e547424bb19ee65e8c9d34af38df65c8c5794b479eba2d062558e968bf717dc2fd4a8b975e118454e49c99a5e010401e8e448927114c2498450937312744e44937835624dc4e589b922da18ac3284139827258d253cca9108b62a2a536c6d50f1a602c3df86f90cfa461a514ce9b1d3a51a474749fd9a962af24f9cd3715b11efe1e186d50b3d196632c87be93b7010c6a848fb8f0a23ea4d3c3c313f925de1bc836d168d25867ae8ed312224e9a499d8092621035e06b8f791f4e3a8c4998f56928b269c24c48799a26359c410c4b50d8d1a1636a890e8b8729e45364595808634aa2b5cc3316520de45e5444b8ac215644bb43598dba47f2100c8211359071e0e38b131a462fba0e3d5311951035e15480b59e1a3c4474789331e3d0256ac49622803302d43ac876501ae0064a7e908d0402000410d85a50806355427085952e461acc12b8b250bf23a1200cc0952952) (q (ReplayFast.packedGroup 6 0x6ec75f87a11d8524e63718435127217cc15381d904c63aea49ccdf91ba238046fa8dfd007a46da175c2ad12720bac7068e132c16382a49ccdd91bbe582c6ea48ef95f62a3c5b6922f16e117a64fb8c710102162c30486e309de06a40d3837311de25946f48de31be20bac2c285e912720cd46f348ef93ee162c638808106e606a427786090dc65b1419b8e1921a2350c49c8e148a832d445b3854116b5194615686510a8a3772328c2ad1bb60bac7074463825e1352040c58d0de21bcc3568a2c80f7118c03d88ef0ca2118c03d808111df0d0c46fc33504db3a5c7ae8f6d27923d32040c46300f6003c4fb88ef0102296405b88510dc654d470b8e971da6324c019826d0b7e34141a48f6d270a3ff412e8f652736278c46f835f1373261451e4851aeba527c1d090a310a226362c685e4810302040f6490d8c1a2de23b5c9b90ed65b5a477c081103d218e8c388078bf217f41a8408188c6003c4fb8c710dc602048568343066a2d1c426475b8b9a42cc008858b227e47dc77c82271a4102062c5800f13ee31c4304846300f602040f3460984ca1822040d5350b1627dc63880c70dc616ac7ae8e171d2e2d1c76980370eb609b468d8f4d0c5e4484b2d8841107a0ce4006800b1eca1ebc4538f6d0102566418892f50bce17ccb038f608f6f4b7c4004463881e5b143db84632eba01ec1a28337100e012c1018f5d1c2e24447b68f6b03da3d3401b94c1293e19a441b8387021604a4bde800b1c81201eb6287b708c6207a3dbd6c50dc60d1419b8f5d12223db4769960b1e991ea6bd5840680f701ec878478b827a0cca03dc345001e13bc27983371eba385c7b68f4d00f6537a3b5c78d14791a6e29b86958d72131a328c281001d193e2c787288a9b04dcacf44638f52003a21fc987266d0d3eaf78177003a1a1414d43118d36153434a420f897e10d426c80d904aa14aa0bcc41102f1082e3db9150823f588c00a81392321003e207800f041a558c08f8b1504161bac10786b9091a14dc4ba9513098e2bb458881750a3a42cc7ed923f1dfd083e58a86eb11de0834ab19779162e18347d48b172eae5d742c685e521021e2c2d484db26462f7c2328b11075a1dac576420b823e003c1069563041e1ae4246853712ea544c2638aed04162c42107c00f023e23bc1069779162e183471a848d1f864d3c91f8f271de6163c899411f801e23bc106956309e6047c0d481a7041e1ae4246853712ea544c2638b85182605d428e90b31bfa48fc71c420f891a5de460c860d1bde05d48598dff247e38ea08fc4f3001e23bc1069563023e1ae4246853712ea544c2638b851826082e0ba851d21662d1208fd779183218342468e35034a3acc0ba90b31de648fc7e1400f801e082c08f86fb0d161acc356822118121b4c30686fd0f1a083c5868b090a463a0c1e6420f8d6613bcba189ac823f003c08f820baa4e2c4c35984e90a765c8c3ae8c0b0da65c7418d8c170f1a54b45f79569256241341e68be5192230441888829039242da08fc5d7023e0d3cb8e411f8b6e10fc08f8b170c1a101c10583ed1616406c22d862901ce083c32794e30a4e2bb208fc43f0bae16dc007824109d213bc0d481a7023e088460495c30c1a2fd49d18e3f137a5a448c785170a36149c2f98c0323ea2e0208fc5cd0d66047cb9184070a8a2634ae189f10302427460797ed0c1a37ba21fc5b7001e28a421f8b170c1a48bc8d18aed0a4625f4586443f88c206a470f411f9bd638dc0ba8d3b216637ea007c00f0df61a2c35986ad0442549c36986fd0f1a30244038b0909de2faa007c00f021600042eb8a21162611847188fbb13f6047c01b84ab09aa210400593dc801f17342eb85b71452003c589820b1616116c7188fbb114a27ea105c4072b864a8c4f8822115da1acc4c985370a5a130c58b8b1108ca1daa08fcfbb106a27ea007c4071452090427484ef121a05240d28e311c5e151469d88351c6637dc41c827b2156218c0088013023e10fc9d184012f9e082c359898d0a6e14b4bcd86f91706305c60884650f1a003c5f7443f8a8e10fcae190bd08c608841298537161e1944607490d89de13a412089fb0a8a151c48693a30d6625d44c68c0b17061b4ca8986f918221e343fe8bef25123faa4c6c6b30eba116c4c68bf70da607e4a8986f917fe2fe43c6860d24b22fa2486c4072b8627c484e8c0b0442264c189853714e2243460749f1ab8642744f849fb9f7634ec4fd4a29955e29fc12084e909de2aac55486d30d6625d4b8e86f92a262a5c559878d155a149c30692591549288670b84070216175c0d28f5d1a7627ec553811106260fec1fb8221144217a48558964944305d40b090b3005a5bdc72849fb9dde3abc027827a93e30c4cae1818107f6088420f856f82ea15ba4eecac309e62a024e5d54d2045263e45984612e1e2a823d4c7a92309253e8c285a9080d24363068eb291df5f0460a48ab85a65b3a36ec59d11190d3e369909d04420d3c8084651a2ee20bc456882b116e183436e86510a8a4aaa33ec67d1e41228e7db818091331d9c8fb48178e9e508a403d177105622dc90b8545265d0d3e30d834e9003402ca9780888fbf410480584db09ba16cca9747a98b5654d236ec60d0ca50656aa6829526360a5c0ca96e48b8b033ca49456d81f655d22a0c2470c52507a28ccfb708a1) (ReplayFast.packedGroup 6 0x1e1c30e8fe511910e4631c8bdf0f1e239c19940698c7217248148391044e01944e340058b92175405480012046423c00d80692a8e15cc1c882e10bfa0e9c1d0839b04aa00121c8c5c905a63a12199cbdf2dc254aa16dc139020602d400785d50b920b6c1998391084a1f7c18084711a423fec3758b1503521502212d3ed205e5ccc5ef43918baa172419980a900021b3c3ef830108e215cc690836185ba0d7c82686df05220cdc028890e86bf29845ef43338c720f1405480011d0a40a40dd822712510b6e00785c90baa04e408180b501520004aa68bdf0f1e42341d0821b2a962f5c2b982db24be199216dc6191d0904e608180b5001e02a40638139041a32fc4fb86cf0baa17243ef89cb0c7252d416d8301113a0d2497390a327360d7c1b09599063626141c8878f14790b6e31c820d015240a48cf80e7043a5334981837b06f231f43c18a9308ba487209cc103016a003c05481392ac61b3c16d91f706660c0444e838186920d3e26184c70a5a5012199c5c9072d0b6e4ba80f2827302a42ea85c904422f7c1e190412a9a1b7c9f6829305220e4409c95011479088605480010f1e423410d954b101d04e6000817302ea09544754103816a003c05480011ada3b4c7b68587044217542e48139041a32fca9a87df139618e416d81030ae6197428742db939618e4a5a87df1eda35b40548569037607b49bb830105b60d248788e97028a0ccc25686df032e24fc1c889b8837718e432e85f10bea167c36f89f4827302a400085d50b9204e42b981030cb6197428794768207040c0f64139827217c42fe81ec827315a42e485d50c3207b40dd80b70692428c17081390666131c104853714c228f2110ced31c2e35b405a800f0152000440f81e70cb619742c585f51ec643cc1ab8e1d0cc23c3c50b92e70b561f7c14996e08207527c05b9377214502d605a8343016a1acc00781030bba003a0ddc0a902e605d49bb8669084a0f82081d3f90da60a0411040b5801e177437d407b863616b4370400f881e01ec00780b50206163489983430d9d040e03d800f020606ec85686ce8377040c05a97572eba06ec03d800f0d9e42cc00996c5066a0d3c328952b17bd0d3e2c7833503eb25241b24103801e01ec0dd80b503ea44cc2c785752eba040c1e383a1075a1164a4f834b19ea57f446981a9055a2104772881b0dd60e02081c00f00f606ec05a81f50206080c10487272c9e131c4619302820701ec05a8bdf038e003c0dd81f52266163cbab975d0b6e27dc0818851069e28f4afe8627293a027415685171dca504481341038b560cdc025904d197e058408187651912572405b8397948a101a081c7a9016e51d4081802c869f0d240e38bdf06c228f439c84c7197e4c0cb41837b06f231f458096ed16d107d6899858f0aea3a147fd8d2705961bac25482eb066e2f646928727169a59fc317839716ed02d605a90ad037601ec00789f70d9e098c2d581f5068a0ce435986ad04ae1c9c40395fd2f560ab43db8ee32aae1834100d0af16e107d6007807b016a42b4367853b2e4607d43c696c1093a11620fad723001e01ec05a90ad0d9e16ac13181bb13ee0d3c1a4820103fe07d43b38899053652d419080e300590806b91853b215a08041da8a3d0ed6428cbbd42018b56278c304880104010d3e29d90ad0d9e16ac0258203069e058477386090f56012c44e950d11ad1eae02582630f5602dc01687bf80da101a3d5d29d11ad182629b96ac88b35b5c811909701e510fe22c84f4816b06ec03d800f0c120d048598343066a005421f964f120a1c9c3d580b5054e38647138de50d8e38523d5c3430682593cb91853b216600bc19a913f13c641342318b670c1a2daa231d64f0dc6047c4be866b076a0e1c3d091251d4e118c7ad47a19efa3a648658f4e8e4f06a40d38de48c131824132807b001e27dc36785ab0e4e1d6e40382568e4f003c03d8609037643447fd86e31a4e12a42ca83e9107a229c34b866b0d9e16ac13285d70f3a461a367c72710ad18260dd807b001e1d6c1a090b306860cd400897230c12194221fc1bb0f1a0ebc37c86cf0da6047caab910b1d6a2adc267860d087d1d6e0dd8e848d0b10fc7528f591ef64f247d44651a19a0a9c05a4609a27e47dc36a92d519f517a6ae490228a8338946f982f11ba50e5e30695e485d73fec69384a90b2a44943378ed1055a38520ddc07b001e162c0dd90ad05d644cc21885e885d727dc04097230a7642b42c586090b9a10bc218840705d6157c8c785e92636402c491806d08aa1efc200878d209a15041cb84c70fce58a22f4ce050a8a17a46fe82a11c0d17a615682a71d811506101804b11ae4a7447c42eb8c0616dc1d787370c361b4c0ec89372b7600020ddc07b001e27dc63880812e4617a40dd82eb04c20cd40ec85690eb602d41538de51c32389c9e48e1485d717a44fb8c7101025c8c2c586090c0616dc7f680510692099c0ec840705d6593c49f8541135a109c1fd868485d715a4371848d023e132427a8873107a0f9443641bb801e01ec2f489f718e20204b9185cd0a76162c30496c5066e101c0dd82eb040e1d1c215853d2e1a0a1451583b50f1a24fc37c84e50da623bc8f88c3e85d7194449c41bb93ee31c4b9196c50b161824371848d05d624e421584b9124606ec6fc8dd11c02240c3d541bb854e)))) (q (q (ReplayFast.packedGroup 6 0x8748ca407995462ac2033c0a901e622748d091f6805f103c03387bf000a019c2d597910372087413181b72dae47dc01791490bae01e433e972280f31b542d58263205205a44c0402f80ce47dcb6b80050b565e440dc821d036e00bc8148765066e4882017c0670b5600bc2f2858d000a439c4fb85a322361b94b6b97910372087413181b72d8a227403c81b7086e10f40618d311f5a410451a4079903e3fec375833705d500be03391f72dae00142d59791037208742ea802f0c7216ac131865d1a4223b436c9220805f001403385ab2f2206e410e91f70c7240a4b6b824904c600bc42485c713cd019e00281b72d8a28da017c40f000a09440dc818920f606dcb6296d7146d001620780790b160014ae5800500f202a44a7934300cd001603c80b52cf200bc008813302725b143718005080e05bc08f86d307ee0654baa913f09b233ea08fc0b5080e01e4b3c8011000204cc09c96c50b9a0014a778b25080227dc359831303b215a408f419589924fb42e181f682df162c1df83af0f1a423404095b3231e1be410e85f30d2502d6000813302de019e09c85cd00f2001420380b527664c6c0408067233e29144b0856b041e34b4106809506f230ba05ac407000a28dca7783f7016905be099813900f2162c00283bf14da0ebc3c680672b6628b419986d3146e53ba09cc94f00f104ce03c80050bba172432d865d0c8a554cb3489f7026628dcb628a7b05a504ce2c5819503761f7a04ad33f165101e603c800502de2c940998095227e5fc439590b3002247dc359848d005e5b1485685cd0dc6101c20092d1063e118c393884c812b04cc03c800502de53bc4fb8b250d665c8c24690b3002a5b1485686e3023e025453d898b027221320b7c13300f21b4c0b7913f032e33ea0b7c13300f20014110820d13ee05ba0fbcf5d21e22d1c21f416f8da617742db8005080e0fdc148816f0df21e3448881f6852342b413085cd0de6095c2fd8436844301e409996c50bae17742db80050d66264cb91816f0a2e0014ae596bb21e20882099c0790522001459294ef146e04cc20342939db60ca470f41338d66173403684012636402c8cf92d10daa0b6409990a2852301e42e685dd000a1b4cb8e829101124b7cba587b7043628dc1e88bcb179e08345e085c30d6611bcb918bc9131e146c819429180f21b4cb8e85d70b9a17741ff83f7016a098c9d9819510021f7c8268a47052618f410796290e2a0d4421092cb086e567c3b5420f8da61acc37c878d0a7606543ef85d70b9a2004149863d148e065c9d9826307fe5c744be876b02ea12e449a820f005902d60028a37160a22cc10684ef0d6605bc05a407980f2193c03c9757000a59a4aa98645146e1f7c23984070c8a0ffc14882cf8246037c4094291845a27742308d2c80f3101c00280a913ba59a4aa9864507ee01e485690b3002610a4389878f15fa040a03cc3f70152001403c931b14c229f203cd3ed00f254d2110cb2916425254540420d87322c120b7c6d327da1be409cc78d0b8504ce0ba890e816b3bbc9d38fba80f3424c2de8139165501d63cb864b0a95019e040972304ca019a034c4970ae5019e2fa81d8800b0014207400fa47e37ca002c0b5001e001485990ad2d8a004400a806700ea558c4fb85c900d20e5c8fb4069868605bc2c780a9000201e4034831d0cba1c4c4a44079997e0d0c0b7806909860c7433f8ce680eb019c00296c5215a02d40078075227e0cd48264075a7da0d0cb2780690cb6197403a872717be0efc846893f043629ec89482d280eb3c3c70b8f5d21e23db408180572a8101a603497890e4e0cd437586511629019e00290b3005e005400996c5215a163c05a800f0152000403c9563197e0d5c7fc89f70b9201d489f834b00ce05bc26181030e4e112c2b9894905ce5664335831d070e1a143d0858107d220dc094831908d63d6a033c5c9197e1a9c0334075801e02d400280790b92558c4fb80a906ae42cc00a96c5215a163c000834302de040c03a81330cb619742fa89a6826732fc424809506c9040e8798f6280eb0e4403a4079a1660044856858f00f216ac89f91f70fbe413414986870f3901e6b628079068601a203cd3ed084a01d65ef83a11a0101a687888de800b02d400780a90002040c2c6820d04fa16ac158807500f232fc00286a700d2112c2b9407984fa0ac42c685ab0fbe272c0dd881f2e860d7a03ac20d04fa0ac4081858d016a16ac00780a900020884ab18cbf06ae3fe43538bd70ae604cc199834b00ea1974148840680eb07b4afe8345067206a4156807900ea5eac7438ed11d8a3b5c12f812f07ae05443e081290f260b3c18b43338b565df2099c5ab016e019e891840722a24c6c03381328443272c31c822120525d0cb6c42218b1a16ac3ef867b04fa0ac44e581bb22460884b9e9068844312dc219420d816a28dcab1800f0b920834081858d27da12341108bdf2a6a0b6e6918f5c8523000403691512636115458f85fa82730dfc1ba8a8508ba2cf2081c0b5001e040c09c8291041a32fc4fb86cf0baa17243ef89cb03763a1416d829306650b6e74286cf06c2272a0ddc6390152000432e81bb12290a4609c8103016a003c054800105b6558c4fb86cf0baa1724002863900d20e44148844b0ae6252419195470692086c0c7817302ea533401682d9076a) (q (ReplayFast.packedGroup 6 0x103c031912e9187006414048b3850244cc51b47298e52103a037c093051a064c037489f92922bd244cc37b06ea2b22449cfd30371215eaa884da87fb0ff426d485187f218fc22846c388aa4c6c361484d8ce6206e7db87f2902733242308ae2901f19b43378f54900328741838225147518263048a631df615e477b47df8ce6115a3eece870f7f34ec74c47ababde586443747a9805a19cc50947a19efa4e9c772479d9ef23a8c7d393c91ead1a0e3418ad28ed719cc84484528ed302843b3c09f00311d6e74393a71d311c7e25f872b09150cc650e83310e3d1ce625b939e8e6b420496e46cf8e6a1b3c59b473589e631b2395d46b098d1c7e52983068e2b30642938b848db3256c29289508d9f139c2798b348d8f38649b38df2816302c420446c388a6114408296568d6b4f7c7b7468fa0ce0a72247c48f1ee91a1652990288d07116c2308ace8cfb402cabf91508ce7040489e465180ca115a327c45b1535187639a86830e3d184e0628e88892f125c8c2455d975e2e8454e855d1749182653185870afa3f7a2ffc50f2219102e47f840a8bfb410465f45c78b76194a2dec0112e01168e3af87650ed219821d8c3b119810c5e18b86128ad71c5428a4547806e015c36144d389a62be22a0c89f17f901de12280768a7f063429f451f9ed63d7476984671cd5140e4a4920289430afc0024499876a0cdc51540bb817619ca238cd711a7634a2231c01529e9083621e820d086d1166aba89188853038c06d8e90884b14ac95f439b8736103a1f9c37718dd0eae2138940873717840024399990a0dbc650439786ee0df463b43918eee5cfa1c2ca9908ba2e321b5ce9f1ea61b1c7cc43619a7639321afcea51d260bbc72243539ee634ec76d43339a763b4a194cf5d1e1e5eec7b4431f819e29245ce8af706ee2e8a18ec5eb1a8d0c6617a942a862f414c1f3430b844e2852175cab915860df45404291944a0ed2138c74723cd08ce35186b50ae508861f98f5c841f290c2b9908116b107de0fb8adc841b106c29e418983ee11740c484ed09ca32d20fbc4ed09ca2b9a0c4d31708ba139c656413789c25684ac24109821204da0b1cbb92cdd04e61c2868f04e5049624c89771289047e39390f081bb43c413640678c3221aa002c005081d00be0c692df2dca0a6a002c005016a45740028067024a0374017811f016a06dc00083452e461fcc2f981d8805f03740928067000a06dc08f80b521ce00bca4c92250272092444981b9031204ca09cc00102720d1429d972303b2186c3ee41398b1617d4a2290110f0a1be465484970d3900be00280b522ba049400280dd005e2a9c0db96c508623dcc7c98edb094648fa06ec12500ce00140db96c50b6e02d401781392932058c8cf80dd244a3a145e58aa117822ef4230824502df507447440dd800a02d48ae800500ce058c0db800101ba000495f83132ded058e0028067293204e409281b72d8a16dc05a802f02c648947428aa717962a845e18bc10efe0914314941d0cad058e00280b522ba058a06ec24901b603720b1c02f024a2a9c00280c7027206dcb6285b7145e2f2c55089d1178504e600281b7016a09941068195027209240b18fd9018610da09cc0670bae00140db80b5041a06540339499024a04e4132802f02de07dc8a685ff25a6190c80885ab06a6267c49941f7800a06dc10680b5032a10da0b7d499154e5b144278bc702de13941358bc4837709943ad4139824a019c00281b72d8a047c05a802f21ce06344499105258204e20b7cbc117962a845bd96eb179d04e613285d70376201c25041258bba019a08fc21f045206e2033c005016a480400281b7005e047c03391852286169c0b2858b2b565de4b628139024a2f6a09cd1852286162cad580b50271047e00281b7005e047c5654139885e1fcc07981338d8a101a08fc00500ce196c32e858b031a427c521821f0152000416986190271019e00281b7005e019c882818d1595019e00281b7005e019c56583372099019e08f8067026600140db96c50b6e02d4017816f1596031c0c6909f148608cc10f82490bca03cc2ba830b060e07dc5e68bc1177e2f2c5508bbd08c20dc48c941f7833657f40f68cf51d7a236ca8c877f238a05b423084a317a2487c5f54067826600140db96c5016a00bc8d081f700ce3a145be8bcc80cf001405a81f71fea06dc0338849240507de08f8133000a191c0db96c5005e2b2c0fb8e85179a2f045df83711ed63b4c7358f2d0bd609c20fbc005036e02d4054818d213e087c1d580b9000a427c124818d148604cc05a80a9023e06dcb62802f21ce066c2ea91d3109258ec87483e10d0e19ec51d847b0866434428b81f715422f0c22e8d2c83ef57f40f68a2f19ea236ca8c8be30a3e151c5064133800a04cc10681f7272631c2106c265016a06dc9129105009602dc74841f7800a00bc05a81b72d8a04cc0ca816f1596062c8a185e50b1a06ea0b7c11f000a06dcb62802f02de450c2f2858d03ee2f345e08bbf06e20ee20fbc81f1a4e3fec37584a902da301a0ddd1d3154e213c0cbcbb11db504ce099816e832b099402580b7272e3a441d5416f805e001456581b6826702a400281b7016a427c10f8249258204cc2ea85c904ca17d432e865b0ae604e6287836a826706348e988490a0643a208fc005036e00bc8508aca816b) (ReplayFast.packedGroup 6 0x2265c38b7b09e62e5c2fb85b70c7a2a64b788b8904fe13ac12983bf09d22e440448f168c7b0f145ca824108c201f4bb696f1171117de1e28b95170e18ac5bd82410bee2a64230807d034245f423a45f7878a2e545c3862b16f602bc27581a109d222a45c890a72a9a5e2c5c49675171913ae1e28b95093b02bc22d84eb17190f1605784f3120e2e5a0c1c5f716f6060c057895509e613a45cb8b910f0a247c369849d06362e241e282b104fe2e1a2fbc18309e613a45cb8b910bc61d4a23ad00f170d117e1e393a0888f178c206438582ee045600c8004815f1d942238b95015e5ad45cb40af815e18fc04f8385171a045454c44478c8e111c057863f171a027c54c845f022b03ac12289690bee0452223cb97172a18f423a8b8f015e2e5404f8a990c7e2e3422f84468c7f1d9495e863e8c7b1aa45cb447588ea02be0578aee88eb027c54c85b70c4e1d94a08971d1471111e0578aef013e2a640758b950efe189c4aa86550a2e18f435485b70b4a175c32b89d11162031c42f8447082211d47da843a8cab02bc577959516f61dfc04f8a99048a189cb74941124c616dc49d8b868c7b1d949a58c4c815f13cc34f8b95154a2a642308b9709de2e3c4aa80af0c8218f432a40af972a2e5c2778b8f154a2a642748b910eca2e1c05790d52696313438c846f10ad02be3bf82410c4e255c4a98881110a222c55190a70f7622b432b80af26d91a7e2798b9709de2e3c4aa8a188c7f2e4431f863b09ce2e5c4aa84e5171e195634f97228bef091406380eb09e62bbc3bd87610eb2189c3b2895509ce13b45c88b8f21d24b74a87846f07da112442e885b189a22a48e386550bee41424b4c0eb0c4e1d943dc885b089213cc1f684e715de4b745c846558c4e25a430186210caa2e52552caa515571da40024aa589e62e5c050c0a10b83178c207418389de2e3a057c57708c209041de80e90ce243740e2811700ae16742f580310156170444a87ef0f2602bc97581830fb52a8e44287bb00fa498c86c8b870c862e32275c067172a118454c809f2f1613ac57748ab82ee00123d2ca9907f311845ca806781520e141fc8aef0c6e019c2ee8b971156100ca5d8451083a1e92033c63712aa10141fb8aa3172e019cb6747a592aa17742ea8b971156026420187a5154522ae20383f715450fe605483f9070913ae2748b9087f318dc1fc8b912d7613cc5cb43f987f210142ee84eb172d0fe631b895507f2139c5cb88ab2d9e17742b4886a9547139c5c8408b813e022c00c4a9d813e484454e4a9f813e006409341338266103a54ec01902452a6e189845685af17ac16b4a938eae2a4a54bd7232b552a4e16184968a87276c2a14a8fa90e466468d4a858f0a0b0c30d8ad694ff3fdc7df84911f9129f682084df134e4ec209fd10b221a04fc0da489d8602227253dc035277119469d88651053927d611289f48113402c5038223011129e6aaa8f7a8107020c883928494e302dc8e44a6f80460c94a2d4a6d87520274bcb91ca812b027c054809494d300cc8844a638afe15dc7d34a578bd6594a529c4d70b6219fc3704a49a9fe1702521cfaf03690d660c397da8387070c1a4424f86c60d64910409f813e093cadd81b88397072c5e248799ada21e46c742d58bd60b5251dcb43059128e6292852317311c6e38d90ba946f098c036802c9467566ca848fb69453325422d8c9e944b0ce438b4a219fd228847ef857f1fb928862bb85791fc1285e0c681b4942b147494547cb86c60d9c2d987ca942748a47b54a018d3e12fa4fdc75f0eaa32a24a1c395128655ba4fbcf7b247e3b8a4fac227028e19ca265c38d099527c67f29686933b091c4ce49b3993650ac21b490b93663dca437c90b1daa15f47bc4473804611cc43749e79dc248fc7bc49e39efa48fc77249d590da272e91f8d1e938f0a1c96949c387ee14621b0c3611cd91a0e3418461192d2676122899c937b26f47bb400f801e38624ded23f1dbd13de7c78fa309ee3e7a4dcce19022239b24d9c4ab1d3d26065788b4e8a07260428149ad9f2a3b6c1578f62934f1d9481441b3812206ca1c7c38f053926663509186932b05b4464498f8a124e7c2b5498ba64a2c024c4d7a524b526064768baa92ef27dc2384909860224224b2c42b0ad614f2408d0110dfa1734408496187f234d2480c61309b905de2f186fa821357bc0848176908b240442244138ee6104a4adca1b1a652466243891892a32d9487d42fb94360bea4a7c105252d252606d930c87fb1b6c1fe461d8be218724a2ccd519fd17e61128a00860b17e4182485984ce21624a0c0010152295a49cc0010152270a49bc001015226620ccc2270331075e00d81d688ff156c23f43f587ea0b9249ac9b30cc51f5629087d491cb098c47248ed84ce23b2364c4ab0d9124a625589d48827117c209492387764b3243bc23910ed24660a1899487e30fc49ff491593fe101a488cad909da24168b084611311240e1fd87a891d723ac5dd851b176d24061be94908fbf240462f43fb87f61f7a47fcabb29d9184e11182270c25193e54f84610c9e2a7a477d699050a34820b8d3b508c2211a0afc17102be00b2475c5270a3a3342474c5f3231d0dae7b1836b1ee500862bc84a90041239e0d381a91bd50c16182957491bf294c46dcf212051105604c84148b471d5c2d148c9880a))) (q (ReplayFast.packedGroup 6 0x453a31ec6af0bae1bea30bc5910c49183e0d482ad14f517be82688ed27d9057e113836713dd0416000855d043a089c059810502be10922f2d15106c9172e7ae85011ed9140e2818b748327064c1b145a981b600b2247c4a3091d15762ae83411a511576134876f1a7635c2287c513223d140e6688377190d0c563848315255d1406a548e17006e163c2c283d506823a5c25a8723106e210441e87c9114e1404281829f05723c3c12d805727c2042c081804d066a3d3409788892e0e1e4a281c5e5066a1b8c9ba8f4c8a0352a41cd44698eda1d643b2865b15d10a8e25584a31d41095e1518e6304ae1bec0db834304924a4c37189ad1f2a3b6c74f803f08d249c478b859922290a8e7318257036e027c12481b50132061c354929305461bec1a185d312490a8e0008903154d095e1518249036a06dc37985cd0132027c4c1822900023a44a4c86f10d5a095c2fd88070852075a151c35b1306092494983a7013e24f420197230eba115ca54964f05460d244828a4f0f1513fe887809f000210a21f7c09f00020fbc7ec430588a20c142294471aa5210da0e5ce850395014e02982b18ed2103a029c73d0ed2101c3b480530c36162c29b85a92f9612fc2b9809d0a1e0d044bb405384c2014c15885370ed2101c25f8005013a0a7c2f1847114a61cda158c61b0b161da405495bb056234e453a97568563574469c405384c609f415886f5227e02a43b4826311b209f415885ab091a042c091825914da2a4c14e829f00a64344007935129d63b52275c29b0ac61e2a20bc62908b659921e1c78d1369087e2f083c30b9202a42ee821f0cba196c2c58001000a52a42018019127a024404c8a090c420b4c308850f082e138c2758ed31ebe3d747878f650c1e4f02275c94b0692134c0b2896508150f0e2e480a90cba196c2c58001000a00643898502843f178410f8a410806001210fc5dd0bc20efc114821f000a0f0c0da94a90ede2b2a26dc057021658320aac2ad02a9127615697de8903161c01a82ad04e511e615094ce82af027c0ab8462862f160418b4477ab0a11d62398d1088932d9c54694a316650dae3a4836b0e1e1c342ec43fd9ed639ac6118f5c87f30b0400c436bacce1d22198c29f11850c3631b83f7080a1144a8d85d50b925c5a0f5c211021e07aa0e9c0470369060e164800480d31e1c2c687330c2e196c43e8068828f299400240bf8b2602fc49883f914363c8431c864125a6045c0a3818306820c1c9028593143617bc19a81f50e8e0ebc79086a50c72189c30184b103a609c4b91811f136e54e4230899d2cba2d420e9cf671d2e39ac7ae8f4d11a23db20c1c6a5066a17bc1a08182828f164c50d80bf12623c841fc86a5066a0d0431c86410bde4b4c08b82e7002659e40a38183a952265c69b8ad91ec6200c74f41478d4a1d1c1d983af06820b1c2db86270c0606dc258811f098e24142ae8b51237a2d9a05fc593017e012419a83a9073623d440040bf8b2602fc1d483f8817f164c19882d925a6045c683830d03a629bc11383a911ea0d041d38147017e0b4c24084792fe902fe6838593066229bc0e9830d044e59e41a08147075223d42fa839d13b20e9c1a18a1b043a0b6496981170b960b1c0c197f5091a5b8c1ac836b017e0d5a0c1c47d08ee13fa08bc11703060ea4bcb4117a2e2164c1fc94b507fa02a4b848117074e24c21fec59322e20a14a22811714390fe631c95b2830724b48b883b32e12541408bc2b70572103a057c74b0009022634586fa80cf0fe40448aef013e2a640338b9508c23d8c0448aef022e2e2c0578b9706f6060a057c0af08922dec109c5e3292d02be0338b95093a045c5c5878101122bbc04f8a9907fa02bc4d88b8c815f0224577809f1532045c5c5824300ce2e54b1088310f7a0ff424e8475105a1fd40578b7b25a609f434682b4815f0224577809f15320ff408b8b8b00ce2e543c0849d239a084c121962110621ef423a882d102a53c45c494970b6e21c43a8835d04fa4b4a033c067015e2dec04495d315dd02be224811717160ff40448aef013e2a6405789550f061cc481989b101ce145c5c684db172e45cc62697b70d561884809906489b7139cb938b908893045c5c5808915de0db45c4844906f62e5a224c6d52fe2267a08bc08915de54fc0448aef022e139c95b8b90822f045c1d78b98841f0644bb88672822f0efc1fe808915de027c54c80af12aa1124033878f09ce09145c8818d2a1e44a41698a610cbe2e1c2ea820f01d21c6408b8b930f7622149a2444996f6022457783fd013e2a645ca8245089223c42738b8d17225a0c8438b89210a2e1a224c08915de027c3d243fd81122bbc03881b707f202240b68aee87f32e3c0448aef013e2a641fc808915de027c54c824509da13945cb8b910da6274c0c6972f07da2e3407583c5173228e4b1286292d6a2e521e2c6d32e39060eae98b7a811302242798b9709de05dc3598b8e8113060c4aa8b7b01122e2c1bc84eb09e640cc2778b9709d2145c6268b8f172211bc38c83fd140102265bd83c5172a060c5cc8775048202bc2798b97011218f454c846100fa11245c681070fe640242088b93189a1c0c2808211227111261e28b9508c2060c12080eb0c52436489c84e909de1ee46268b91171e216c23786d308920fb426d463d8112094c2fbc0fb153d) (q (ReplayFast.packedGroup 6 0x1bde09889fa8d3b04c44b74681826226122fdc1310bf5076609881d88cf304c451841b1826206c233bc1310e6d096609882588cbf04c451341f1826207c230ac131140d16b609885ac8b3f04c42cf45678262159a2a9c1310aa514ae098852a89c704c4271449f8262127a2fcc131203d126e098849a87a704c41e9435182620d4218dc131063508c609882308bcf070450a45cf826226fa172c2e50b970d0c16442e5800a178c09880050bc25cac33b8679271202dc1a1949f05ca29dc1d08791063516fe6618ccb193e435c5d742658d4209922ccc131060616fa132c13104ca218a1f8c3f10a3a14942938cc681a704c40694579a932452436a83390b321bdc2bc45998bba15e68a483370daa062c67d833904ae5c7451e40bf856e02fa2b6cf21239515763b48a768aab1a9435b85728a9f178c30a44b3826209244304459831607321ecc52720650f4633986ab0e221c3438f40d781ae2492154c3d11d45035e1a08343066a035a136c11d1035035e14f82a90032066c06b826c87a31d2c75342a985523b3415982a71e350aa67018e2305523b321e0c1310b161bcc37885cf0b3e1a745164399a76241048a8411182621d04215858d096e12f4246851708622a7400081110de61bc42cf88108223087cbbc829f153a180c2db86171cc617d41e084030686044408f8398822325ac340886d06c2003c08888a487830a7c54e8001080e0af415d809b077f24044ea864487332ca48d18a80872f28941da4305a622453418242df857244ca141c13108b1046e025843c81ef2e0c0678bca812b0d0411383350106046c07e821d0216031c1df90ad05720a7c1b18283075e0f441d683a105be03dc393809485bf3d8c033809f015208ec16f81bf11ce2ca4596852723690b7e58e8c2106ee30b2141c227066a0efc85682b906c6020c08d82b9053e027c08580f70ee22e7a07bcf0f1c2e3dac5aa8f5c8107042c07d80fd02360a0c130804d1f660b7c1cb80f701064544535931a8107042c07d811b050609840268fb305be0e5c113821d06421f2c1a0829f044e042c07d811b050609840268fb305be0e5c1b983211df20d2c1a1808307820e64711859b1c350f067ca859b1efd0e6608583991f4e3a8c7c18f570066535c02c95b68733027c054859b1f0a3d7c7c38e9b0c96068c3748b7681070dcc04185e70782097c2a78f511eae3d4c1cc8e14878312cc1e08e251c3e386c7138e1514c633741eb855487830f647cb8f7f1ec63e6474f8a63078112ce7d28fa70ed63a8c7c18f5714c6535c1eb87e087b30f6453185791f510f661cc8f851ebe3a6c32581a319750e661cc8f6b1f523a941e0c1a30dd229a21ccc64b19b233e444a803302523a9c0038e94810751d404142f38ffe0bca041c12b01050e5e098834306e604ac10e8225109617e424f93b1053e16641a083350107020c7128e231c3e386c7138e151c12298c2f583d719ba097c2aa408394420e5c1cc80831d323a94a7c8e9a87333ea47c394f91ef9020e0198083096a1c2c3808f4c81073d747b786e901050e5e7d38ea31eae1c2c7bc4373857242b216fc28306860a0c026811b06e609ec16385d10b960a0c026811b04c23ecc52d837304f60b1c2e8877105be101a170c2e1072e2cfc1b88b5085c30e645b442df850609840268fb301f2046c07e809f08020b7cbea811f2c9e2cfc5a8837116d10b7e1a082838236001415f80fd05060efc2fc82df01f24134362865e85bf03ec141856d01ee17e417080f901be0b7a1dfc11b081d0a0e08d800502360b2406f811b2bfa03e407e80fb01ee0874112810b19ea04c414f828300b2015c41286c5077e3aec5448a47146d0efe14f85892a3206a40f64283ac1a53ac2c48ee2838b03a40e2414194be1fa445386e909661c9418840ad87b202b43cc4097908a26045b0408f811e025c01641318aba344c14180c70ede35c41e083bf273a0ce46c08cf71b1e04c42c29049107a229c0a0960f03ba1c841da476f9a2635c44018d29128a1dbc9d34803900635c2141cd711b6e0a0c401c34310f1200602b80370af6167452443178bd60c5a2f4c5ab0bd11ee673a81111f2d1eae054809f16251cf625681a500661cf23d2cb6716b6246c5a8477384724e2a3b7c4ab1ae102963b480a48edb15ec9fb476b9f4e19bc7ab408380b2020a1b9c58f081d0bfe31582fe856b0dcc13f82b48ebb158ca88829a8e971d2c74c4753a25a526a3a5c74b1d0e010c345964f1a3621043f688bd1d2d1d2e2bc868b0dce593c3a5857923711d2e9ba83351d291cf6097866f22a911fe2b4847e88e7087c435410581fa04121fdc03727510c365b2830c802b0054239401f803e0fea398c5e311e5065604f81948cbf1da420342958ed2570a032c0651211098e3b48d18845302a432f41d78536158c131855711b60a520ccc2290331004e00981d683b317740ec4723853e22ca384d70d0f5519f6022876a8cb3098c33e4189891a06222b8ca410cb111fe2b8847e87f700441fd46af9436237a212c55d08491a7e2ae8bec8a7f18dc8a1972107ee4af4b5c8a41083a14fc2d182d30baa4d62346c41b030119ce35596ac8cc3212496e44fb8bb613ea32fc7690cba51141d49797024519762c5840e839f1dcc0e7465b8c463aac3304655853e0062320c0671472149c622463f8492) (ReplayFast.packedGroup 6 0x2a4000874d0ae61cec3b5c34308711d3638985910cc51cee2ad86a7141632fa399c7130152000439985630ad2156c47e47338152000438989348e63601c58b837d17e51c4e2f0811483270a340c946ef8fbe2cbc5984355837e0b341aa46d1a52a1f62365cfc72d751afe12887d72e811ac610c89168d3b52a400246538452472a314c251252516968c297790b4e169433b45cb83ae035a2e3c7590eca57022ddc48d0d3a3ad2253c2a3094d0b9e67282e68b5b02a400087a88b533ea41768f3e8adb00d4b24454f9eba3b4c7b6874d1d2d14bebd490ec8a231a14393450d88421432271c0b725dd12ce20e851883570be40d58f20888f4b44174443b885206d2034c7330e7601a424b40d381a60b0221cc2c1059201841c7417f82fe13a42798ca4882f153c59244138d4a1adc7db43fd9a120ff21efc3df18f23b521efc043007e3a621b5c78506d50f660c584b2879308ac00085a8878f00142f18182877710ec8808e84872b02fc5324377875a019a179c21f13ad0b8e34083b4852f16342718572847b164439d861b0b5a15ca10ac57b07d107ce0f9911883671614a6091251072154444b41a18022006c0d9405d8492027c000822700ba040452140e783420b8c62e829716660bcc1bc8bd10bc6039a0d0c2e318ba0854633878105e60a5c599836f18ae068406e8ac7047a039c4f28c6b18362734306837710565974345881686ef1bec07342e3875e31ac1ca81a101ba2b1c0138b9b05c63184075807718350b8e31b80e70bba496a0d0c0dd158e039c0d5846105c6068463342f3852e2ccc7b1852f01ce0374563846108ba319c63086372d750b8e07380dd158e118422e8c67118e31820e9c18d049212cc0e9909e852f039c2bc82f30eca1b4c36882e30ca2454414e82970126111a171c0dd158e085463380e708c20b8c2f1800517a252a44e242e381ce0bcc3af82e30f0a15e41bb873105810bce171971d01cd0b8e06e8ac7042a319c0738461048a306c0d58c6b245e18345cd83a72652319496582e305e6106c4a4894f1f5e095a179c0dd158e039c1228c1b18d60854633922f17360e9c62d84610e0a431428b860d0efe15e462b83bb18c20bcc314841307be317493e80c708221e3435f84390cf21be21bfc5e300090dde5e88a4b01ad085607385dd0cc6039c0d581a18c3211ca073c0e718ba06841e48a091665039e10a80dd158e068463481ab06ee0374563837f01ce06ac0d08c6909ce318c29f8c610efa26c4038800486ff31a43be80e70342037456385e106fe0e4c5cd83d918d61e1c3108c1b21c645ac0758c6086ff068463480dd158e06ac1bbc45d06fe3182073c0e7034231a406e8ac703561174630837716660dfe29f84e718c5039e1bb80e716650dde0d08c6903560df41bf837718ba2f4462b878f299a1c4cab8821b113d039e0d080e714123172073cc690ef6068406e8ac706f60dc45e88c5701463fd460d8b9b22d6033c2f380e701d631948b98c60834331a406e8ac718ce1de41e38c5d183606841be837b06e22ccc5e88c570146062c7fa8b9b08c24744917883118d6221c20b81b88343085406e8c67158e118463383c718ba03746348ac709ce318c52e882f115a06844b386530b8e31842db8bd107ee028c20641a198ce0f1c62e80dd183631a456384e718c6297441888870ef2180c3068c6b034216ec5e8929b082f0374563821904922e6c8b5979901d631948f48c608793066c10a41a181ba2b1c63383c718ba297441888870342145c86a41a181ba2b1c63383c718ba50546308a5d105e22b441688bf18d21de423081a109ce1d4463186ef257a1a2c89643c7875e0e566358c6701ba2b1c60d922f075a2e6a192c5b701ad0bce6358c610c1a105a115c769196d020e041812681bb037455541f9aa2a07e4aab40fb805a11f428840dd845606ac3b580dd01f60d0c2ae40fb8ed203ec14382890b961b2c769829f247e3d7207dc76902461dbc1e3809f05c21a8435886ad05ca15b206eca9d035608ac3b58769268203ec143827d078e027cb0980a90ee20374025959f2c7e04ac179845525a2477c216878b07520fc47b342f3853e0bcc7a683c91eda385c4168341102a0b2476985b7006a161c1398d0d0f4a1fa499a93cc81bb027c9a080fb050e1dc414483c7053e02a406e839505e63db474b8e1701be0364019802d028a3d9419283b5066a1c843e18ed2872b467c1ca92d081bb027c9a080fb050e1e2c06e470b9c2e1c2c7ae47718f163d8a179c3c712ba116c5ad836f18fd03ee84a80c7078e027cb0980fb01524b4c183855d118a0b2c134877105c20f247b1882b05e656fa3c5c3c702ee0b822aec0fb2f421574183476b8562027c2f18214845706ac3c5876b2686317407d80a9193e027c5a8822b0482421c0fc8c951452328c31491dd1742149c61887998c1a46923c5c09f09e62d423b7c0fb050e54cc17d97a1060e256c3b4858f14ed1dae650909718d10c7e5cf831f2769196e0338239046e2ae2098c1310cb51d2e098878a89d704c427543ef82620fba39bc131195502f609880bc817704c405d4069826201a22a6c1310a991c9e0988a3a8deb04c437a41098262042224bc131092d17fe09885fe810304c4040407b826201ea0f9c13103e506ee09881ba827b04c409e4701826228b20fcc13103f1))))) (q (q (q (ReplayFast.packedGroup 6 0x66610d8198821316f408441318c3604c2029c74300a511ae254846a89bb29f426e45f7ae5a263a0f5c23703d5093e0c5824e8ac7158c4b0450b8ece197a0c7c18f27690ca61948e6a8887279c37489e287df182475a84d31d2e3d74b2d8f6482cf0a14b4c8d40821f1d7435e406b84a201ac0dc402b821e059c1f7802a80ef01dc9328211100a220a1f7c1671832043c5c283ef182a02a45588bcd019e4bd43a843ef82ce30640878b85179a1dd438a823b07de1834285845b04a62ff413185f70ed203f485e8a7117aa031c06f81cf2a862f9c609868d083628ac4a78fd680572fc4221810f02ce1c5460c8b8500561a24609416782ce2aac558474f8a6e3baa0b3c167182a14fe230833e82cf02a4558810f170a2f34067925317fa4a1c3dd882f25fe0ebc5f8410f8a7e1dc460a80a915621d3c22e8bfd075a2fc40878167061a558a3a7c771182a02a455883ad17e2091c1d98c1924d220c483f87bd0a36043c609800512a21d3a3b8c22b0a160cfa3a8cbfd0f1e0a2a3a7c07121b22ff229fc3b31831059e4cd8eed0492059c0da410f980e148c0548ab1133641fc277845d162a08bc29f8bfc805707043c180a91562091486b907f005627ac22e810f095a2ff443b8c07061a3032344c0a9156241fc22e8bfd0c6e106c8b98451044a0fdc11795632ee22932221cc1518322fc45c287152dd62ac404f907f2ac6116c14a8bfc833f221c93288270fa608d43fe81c123de067c221821687df08ec293860d0f321d3cbfe40838106048a17bc0cf05ed0a2e31b828b206907be5a0936682af036c195824903de055c1f7457b8af61a223a6c27700920012247c48f1f3612447bb43f3a00a473c1f94673923e14dc33947418ebe1cee19b83668e67154c1a446ef88361c7a34bc0bd18790f4e21a84370e8e14f21aac78505860bd2118c9db1ca600e474640c1a14e20741aa408ba6ae0304118401b812e116c423401180360044457808b2a1a0f4a324cf6127863cb22c3c77d0ef230ca015c7772e6e00aa1fdc3fb29a10d4e0b68a1681db03b44c1433f867e3a7c1a981a71ec50d4e2c38edb06a63e6419f8e9f1ee6010448586490f8a054409783391ea5192641e8d1a8b0f0d4c37744a589920b721a9c4a5067e3a7c2568ce9067e3a7c7b184a51db612b437586491ea6099c7b98a051c3e0d4c345829f138a0064030893d071a18a422c8d1b107a229c18887211479129619f8e9f1ec6069c7b993c9066a3d4a19fc34106a60a4e09d8f91052612447b9429382763e4476d8f6305263e6433685870dd61a5c45c883f0e650a4e76d8f6302763e4419f8f531ee62a3c7bf8a050806387a0cbc5f30e86463a0cac5870dd64de4240413b9db604ec7c981951f2e3d8c1a28f99094a1bac3928311117220fc7b9804307d5065610f813b1f263b6c7b984a3032a48fc14f82930032174c2bc911a832b3b6c4e2923e82770d1409d81951f323b6c7b180011ee6010cbd1858b247e11ac0cb8431138a19ac4b585ab125d065604f87692b06048a09dcf73068a3e6476d813b095248fc9d3829f052627144278a2f0032011c2d58ee703291cce68d8f7286a726b41a943fb90821ebc1fd47058dd206ca377c3431f310f063b48c7a82231d041e08111270d1a26bc292a5042918d605e8fac8163102405893b08c670124bdf45e59e9a3db4a708f5c8b630ae434e457d857600620d5c1ab2051115e20d97208803063493643f38efa1ddc6694389812a049a0a1c1432af90d768a884d707310b4e2c5969680f301e444c82d286471e9c3f7812926a64baa13fc5e1000a0c8c3ab87131a1e24f42d5863911ba02a400085d5013209fa191c21f20d10ba6a4c801885bb588c88542d395622b541b68acc852f24741da428fa6fe1fac00583888517087c333427faa22342c487857305ba46820fac27f0ce21d441ae41398de217ec14b4013822a1c4c09c8733002607d4160828f05160b4c826428b85820a3c14582d386460b4c331428b869205cc65f41f5822a1c4c09c83a70152000413b8279066a064c14582cd081a0adc1b281f50c324d62166d04d080216c42f2428b85f602a400082e92f6225247dc4139874e0b342be8733004e02a44ce87130cc6180c9da8013022a0ecc9688931012e0a2c22e82d31f323e54374813907e623dc38293290d1247e465382e10a2e564a1f9c733004e02a49da845d20fe145c252897105c10b36399802701521c4c3318b9f276a004c08a829f00021bbc3198097074e497c4a4929102ba0b3422b86471e763cfc749854b113620fc8248f2e859b0fcc1668f3b0dd23cfa1f9cb3906fa0fca319c45d1f323e5437483a70dde2e7c92f84571e6915f639980270e262e7c05493b5002618e431b86ef012e0e9c22e95df1f323e5479a86e908af0b3409ccc731915004e389866300261ccc01380a9133a4ed431981150e260ecc1a28139012e0d0c16083a725a24ec4328981708ae1424217842b044a087440541398766117474f834308ba3e5414f82c91db601c42be803f21b21eec37681a7105e04e41e68b78831f117404b4013868a1c4c33183a7022a1c4c17d925f0b2218d419c83430592009c0548001076618645d68227031e52cc215801313fd18d6389811506860b240548001008a036cbd88fb88c6718d43198639022a1ccc3b087590e26) (ReplayFast.packedGroup 6 0x12c23187a917a6475431380e91246302a1b8c36f182e0b8455782450c060dc41d28c110a364964b608bee874b180c1b8836f259618f4312437182420dbc60b877505c22abc1228b8301ee149c8c092f5119e30445fd91d917c90dbe49b836f0d561e14339887f15090dbe29b835d162605b434a435d89e600aa170c7ab0336045211cc2390a3a345a14acbf506f632ca136cae315a20dec554426785c2134c051826716920b82133c2e109a6028c133953919c2134a133c2e1013e14fc4d042598ab215a42f98518849f1234b0c840a846713b42728bb483eb446400240e1849e4dba029cfcf0df600aa00ec2b10ed20dfc0708743153a038412c8053046602743b4842f030202a41d483b3013a1d5c3af84970ca6169c1d785b7013e00741a081f4803b0afc14e801d0b7a1cca12cc25901c108ce11980e1013e0ecc12c805314460984133970d069108ce3a180e18ed202a4b4c84690abe2a7406f80d906fe461432982330686038412994fd253a1d5c7dc8726846702a4b4c8769153a036406f84310abe027c20380e104a653f4add929d21161d5c2b38475045312c4107c11f127d03863b48a9d080e11a405496990b165a441bf91850ca60384474818104521e44380835d253a2dcc15f41f5813e02a4b27811f05c21e920c2c4ab11823562090c185165204842748c46830b0614620812109ca311a0c2c16d030a09440fa8c4f0af21e341d081b7292e171c35983590aa652a44a541f58242139c62341d184da34d20c2cc3302da027c0908c471272061428b907f09ce23fc6278983036e2a6c2019496830b05b40908c4709ce264c627412183a207d4620829500ce0484b8e83b6824314940e886df0da6309c627818506e204820fac1d10766074429b8067041e07d459481d10466312c1b790e908ca0f2cbe581490ffa1f343e788751056562c97f8c2b074a30ca1e5c6b903a10dbe0e889390eae1d7c3b286db026253ca119c1f5165224e4976846f0db64fbc25f84210465083e0fa8b2903a224e41d980670a3a312c97687192a261b6c11941d183ea2ca4628820f0a2e149c291851b00ce31040e88c4a841f07d4594818d013e24e41e58c4106de30cc107907e87970edc0fa8b29031a027c35f972f186623fc83f43b789da313a1b7c1f5165209441a9429583ea2ca41248165142d08b60c8891483eb07d411682950bc60dbc174837f05290dbe2f1822b179630cc1bc819b158201f400c8e16852b525c2778c40845b019c14a8c51045a30cc1db8c2706de149c09043b7852a08b4ab483b4845b066c2778c41045a1b4c359878d0df10a561e281f589e6313a0c2c3af186504860908c4709d22ca404f8ac108ee309c0c284e7189e091c3c183cb206620b441488ff102a429c2d68bcb126607d460e412192720484627822d09da027c0c68c412066083e47f819f87ee083c8e941218da6048462084ef1652027c95e88ff2065048649c9033033e175c36588ff013e04820cfc2b111fe0fdc2024121965213bc620822d048e1e0c1e5903310621bfc62886b316520edc24387691272048414a80672a2630ec0cf8c4a890f1acc56088ff2d76568c243447789ce13a423b8c4e890f2f2c594801900fa0de470b44778af22ca2229c3050be6114a182c4510c760c14229d18f08090c162298227043a0c143a382710d3e10d2182c85107661144229821d0eb242343a38225236604041139311060a000431183d30a321a7cb8492ef09624814aa3849f0e4e27a221dc5930e0110065bb890d1655073e5488a9515022a1c0e78a8287fb05cc20041b9837206d4048863487df532caa291ee87b714b4b9843b188365dda161c2c322590eae19c84c485cf027c0b28249000210ea0e9c29f0b95072e2b083aa8343191423b9552821f33840024051875a01441d983a7130609240d0809f0002074c0da80a32526043c12b81cb06921d2c27586e5045f035c69b802a8397095c2849791131a08ba087cb1b0492068402880a3076610041d3810f0412260c04f800103a60d6494981dd039634f49c4850905ce0ec4117c0d7045d0ec610f8e8502c60ff20e5c983205e0d64949819b0692250c24381c307de087c0e5410f93064a4c49e829b09d6155c2d9834927f2043a028c0510492068494981dd013e00040cd8e63036e260c0e9827b0d3a59e405791410ab6600409f85bb075a0ecc51084d31d2e28d4317814f07623f147de8fc11f863c8c3e0860707b619b412d86dc8803027c00080510492068431f80db0655014604c874d00a2026427f41a1813e00040d041d183a210021a6c41f086d0c8e03f812f069a0c8a0ffc1ff02ae142c00241178d12197c02680a90cc6496c5078667022e1e1c983859b11f22dca2cdc65f0cc6045c8b8829f2f62013405483410002191c06d8fb90d7a004c74b8f5d1ed2010443d97b90b363c3c9d88f5e8d7b02a4026800102ad1a367bc8e991efa3c443968f4e8d1318dc32f80a906820d0c344843105e612c419f84c71a6e4c5a281c94d13be147429385028d13198c32fc5e12159182601b80431be516a62d48ee48b5b028c2e0456d8c6e16b202ec05d0169095e0b28256838b11840e242ab855620022b1c76722f1150e2ab85628103087c040447f8dae11fa118c54304610b7e021856c8053163c16f40158052005200fc01d003d)) (q (ReplayFast.packedGroup 6 0x9c0878115004e0334846878f0f1a0074062806b0962017a062c115004e0a7c1d680cd211a1e341d794a900d60312087c06b098d033612880cd021e0d141c2410f875e086c10e8251022a009c0668337079e043c1a0824d0432007409b88e90b16100c15d84690fe65a44a228363009e144c149813f8a06193a09bc3af043608741288115004e03341d08337079e043cb4c81370682024c126801d058204fc14e92d102b504fe08a809b003a00041b3876502b6240c3f981610856093c02f410f84a2045401380cd0682024c10d801d0002087c30f96c322de043c16095472c0504de1a280cd84a2045401380cd00d6131c1a183cf003a00040668251022a009c03584c70b220444260867b021e0ebc160821d11de5a64347970504321f9cad9824d0bde122c2318434821f1e3c83e40cd84a2045410e821b075e007400080cd0b220444087878f20fa283c8b783432a8e10e2087c1110b224e1c37b88ef0f1a5bc43b540cd875e09441268115004e0e1414f964f00d624fc06282bd1a6e1b647b381a71d410316b27854f019a278a013c2d3003a0ebc20784070222087c4748469050a51140878027086a0314114810384062f82062d5d1098e1cac1a083370406012c4268685057e03cc16693b0804f00742078111018a087c1d7810f053e10c4013804f041e040c29c811f05b6278c1b086eb21e9040e00e840f0222031410f83af021e0b4ca229691050a11a447484070572287409b85170862009c107852d0a72130c19f811f004a1fcc1fb8225069e122c1cf812b039e040c4dc864513161b242b24137898e08a2087c2d3036e094405a90e720f60d044778726819b26f437586d8818b22ac1a183c680d71d1c027842b021e031400c86b11306282412881b5013217e484681870eb201aa062c0cd211a087406240cd809e398c215810f003a00043a384310eae1e3c14280cd0222463c2c594a908060aec09b844b04b22874113956d06d25582066c78f009e398c215810f003a03344fc833e819b10143c787570136013c215810f003a00043a3802708620fdc09f85f50c2e017c261819f079e033405d413f8002184c26f815b0b221ce209bc78f050a10ac3ab809b003a000402784310222463c201844b079e04dc39b8cbe818b026c215810f003a00043a38431211a462c09f8219043e463c20182bb050a112c2cf80c513fe05a452d8ce682d30644480847d07a504fe3a3842b021e024c10d824d027e05a4b6182852d32086404d804f004e1014a37816b0ebe135c36f85150a7a0a8c261416b8436086400e8001085610c418d867909be017c30e819f073a03120b4c01d00021d1c21584310eca11a420295b909be05a430f907d2a9611ec1e941698cf2056a09fc42b021e00743a3804f004e124c14587f323aa100c3b2843b0cf20e0402f410f8f1a0ba484680930bc6087420286fd0d521a4a040cfb50d51013e02784bd0a6e12e4013842b0862020400e8001070a045414f813f008e024c0878169080a087c8c794a90576112c1df4169880605a44c49699203105a6201904106820fe49d897a702b727cc19f410f808e00740008851092611541a0840307f24ec408783a124bd043e185873b0eae1d94087908c827f020408a804f097a0e1400e80010a6e12e421585170c061974927840f080e5114ad99699050a16dc1a082bf021e42343ab813f1386333c8d18356827f101c036865d02660e6426f822711dd043e036821b043a13749c64081809e14dc25c816b29322824128815b211a1d5c3ac90e900d75a6404f8001085610c4481946f231e5de422580a31125013e013842b08621d1c027809f02d25264504815900020d14b4c828500be162cbbc884d014601ac203405f867e34dc40940278e8e1234013842b08620eb429e804f02d252645049183264209441a282850eae1d5402f8507027e428496e85f90806342c0518615045d017e04f80010a2a017c04890e6809f0eb429e85bd2bde5c3402794fd211a0d041d081f50432086c10e945b010214543b085f10e825b0c814918f2d3257ca040d0990a0a0b4c08782bf2b661c04477838f0dbe17fa027c3ad2e1a57bc2de853d0eae1d543ac878d0f1e0a14040912b2c324264027812303060a4cb5c891081031454b9a805f0446011c26f8132804f1d1c246842b010218645b284730c3e009c3c7853d211a593c10c85f681031d1c147878d211a08742af82852d32593c2c8867903a20204369946e85470d0c68e8438851f1d1c24693872c9d08b615184a71eed053e19c87c9029e0524b46419f947e08b2088c01d0bc617843a19387091a0d0c0008111053e0cfc2a289bc820b160c0d2828f2c8d03de0828b1301ee5492082c105170603dc60284ed04ae00aa082c105181603dc2728c04820b041460b80f7180a13b41e2802a820b03dc602818d05c22abc276802b2e5e2a9c03b8bca81ef041407b802b09e62c4c12884e706a6302a082c0f700565f04082836f182e2fbc29380f700560b8449b84e71816063483f819f154d04165c18539020a0ff4589410586ba03de1b7812105c22abc60b80f700ee25f45c140778a4e01da07bc37106de305c3ba82e1155e091449b8aa707b63044381897d170603dc86b81c129261f545f787cd0d1621d41e1963323de2f742328411098610dc4a78455020a) (q (ReplayFast.packedGroup 6 0x118c2b6946f1416063a0edc619015200042398ce101460a7c118864703b6335c43780a90c8e004c0f283e71ef239b437681a721e9079642088390fda1e5ca678ee10dda152a0edce971c8a3a64751958f0dda1f420e7c2c1045d072648284ef004905f67c2943d1e3905ee0bd817d0f3d06f6b468e3d095a37a20d5c3511319067e3518284830f061c7b541919f4a389478e82ab1ef5061e7d282b31c4905e626784ef040105ae3c085871869057e37886a10b32057c0d5416983520e0a0a5c01902961ecc00c898302970c1c0d59511127904fe94e90950e4d04de3b482be826b1c8c28f41318df608ba08dc2df04e90426366830881f71c44b8f406980d25a6207ac63b0fe503c60d28e9681d732041b68c98811f09b422e808e81bb08cc27c40d18ad210744e140cdacaa3a1a060c4b309f502b605c9708811f0a5464a4069aeae01a2041c6d5204501f6831827480ef01dc664807d1996020c07a8b668107066c03b951480fb01dc03e83af193e33240788baf011e03dc1bd87731062217c0418ae11282030408490331986139c28b8711197a063422b92cf1962034407580ad01ba0ffc07d407d811e03dc0418b6700fa0ebc64f4077819a327c03b8136819b03c45d7811b199603344bc411b8d5a250408d80f985865c72047c0f9199603c45d7808315c204840678131193e179c661808f12821ab42f18355212104c609b80f9811e01de0788baf01062b84090872100ee03340b5408faa2a023c66480f581e22ebc090808315c201dc07a80f9193e1f3c41589cc811f33240788baf01062b8409080cf046e25046659515075e327c3be969d1062221c3e987bd02124a1c6618cb10e2204c428b91e9259e06f40ea808f03ca0524875413181062b840788baf046e03e42a44109910e020c0788baf047214740e08131120903c619f813502122d9c078814b02d1042609f8083193e01f408480f682d704fc64f416981062b842998cc30e06091428b80f5193e0f3492e88310c06209c21b841125fa05aa0a5c20901e1041e12289e081e303c41d68c9e81e31e0c0b2808315c20ecc078814b020e330c658957b01d62642078c3b31996020c48280f104ae330c0b4816b874e323a0b4c51b1992020c57081c9026220c44e640f1820e095c0788cc8820f0ecc3c1816501062b844a0814b198655ec06384290d02487c08380e68297332c0418ae1048a4d144458833079904fe09f8cc929321e34041908d120a086cb979556827f1b8c07a95148277178cbb44137875e332a066cccb0eea020c57080cd10625a72066c083120a25040668b672aae01f4b5d80f70bc628ca066c52701062b844828941026e32f4189813b003e330c0668101187a260a09dc7d303d621da09bc18d2e5d03066648083120a046c27380c12e4232f2098c82709ce32f41fb97213046104423284fc8237020c1d98baf15c20ebc64f87830a2e14c466181c1141a310207ac0f5075a2eba07ac5450242526466480f501f3020c57085c5198603c607884e7197903d63e6887501062414a4c8cc909ce32f41fb971901e25c842328179198503c60418457120903763c1808315c20264b138baf22d63102068c08315c2115c65880eb082211141f680d10132101a068c18d09c21d7c211894101f6024420340c1883a25042738cbd031a450c8e983f721be5ae42b8844f080a1d7c098858d0e9102b6298914314ce088c10c871109c21d5c3b281312e8a1d22041c083015a027c0609556815b027c4a0822b03f2330c5d781c1193e048406e809f16ce08fc1de8a55199616fc93483ef0a420344418882924b21f4c85382ef03d249d40a580ad02fa03c410b40c1810603043b480f52bc2046a07ac0dd193e030420883b1196203d43188545289e4bfa060cc41013e2d9c0418c9f047e03741d88cb101ea18c43b480c10a6614c45d78ccb0a6a49a45088c8f1052545413e871d2ad2076c8538c8324ea26a416580f716e60b12060c083193e03741d88cb101ea250407c91d7175e323c97f80c11051020e129801d0ed2020c620411b928203e404f8b67003a1da4a8a86d3027604dc08d87088277069c0d28e32826f37b40d48e9681f3092c8ee914b04c603e40ae410f8bc66002084c19b2a2a555c4a0810904562412084c5e314665aea03ecae100fa0de41219177105a20c43fa87bd021e042209ac3b31995043e570807d03365454aab96bb2e5e5a0c84396171906039c19282b482132b84658890521b1033604f9009120903162fa914d2aea5c42035c3f70609017e2fa8282809f1c3c38685d92ccd009e00e8001075e033484687570eb21e343c7969900be0d1419b802700d6006404d804f119a0d9c2be81351206056a027c027019a42343c6878f075e5a6402f834500d60064049809b06820eb41428755003a000406288e90b16100c15d9445092628740278109128e12fc09f813a818b017c1a28d37004e0334846878d0f1e0ebcb4c805f068a01ac00c8093053e026c1a083ad0eaa0074000804f049e26f447586d9259e15ba035d3210146461488a822e804f009c002405f819a0ebc846878f2d321e343ac801d0002017c73181b70d62260c1ac9185013217e4481946e80bf0eb41d780cd211a1e3c3c6801d00020454013805f0222185c9c3806b098210140b392ef0a5613640e5405f822a) (ReplayFast.packedGroup 6 0x57443b4812301b2037c050809f027e0074037833f0152006c0278aab0ed2057c2ed818701fa157484395bb253a0a249af856f197d03f600e80a9067e04fc050809f00de006c55585db030e03f42a18769254629c409989ed064e0622099c01d01520cfc09f80a1013e01bc00d8aab01fa150c02787690ca20afa037c1330326086454e81910eca0604217970f029a03f406f8aab0ede04fc481806f0bb604f452d413383221b7c0278aab0ed204dc1468132832706443b2875f0ed225b4aa38aab0ede04fc02792a3029a060420e914d11421bd427d859683232aac3b494ad12da0d9c19082ce827f013c555876904a653f409195d1027e1d5c06f88e2814302845554189a53a1c5a0c3c0fd03a10536555876912da551c0f5889e803b00740a6415fab4e2aaa0a6caab0562053415c8f5d15560a7c3b48f0f1ed6136c70b414d9eba2aac14f8332827b2aac3b4963d0b6a037c06c802d11ca0cbc09e8611059a58040e841279eba3b541568e18824b12340a6854d1d2d042e7ae8f2d063a3daa03fcd3700fe179474b407fac9e1a34085804100fe3a9a085c0d702163a8c78d8fa70ff63d5a085c57b0e0a3c7a041c0830b56057a041c0830bd102c63928ccc813b07046464095873602742ee85d50b92178405883b301520254000801313e210b423180f30a6e1e1c02284e3080615b41f08569021618e42e7830e821702a400087350bc247dc047c33f015225345048189011d02c606283b30bc2029e2b18004813b573c04ac0130f0e02a400089f120ca3f54332408781b60954295407f9d1e3a8c3b18e94809f00743b4834306820cd4053804f1d2e3d347b48f6d277e385a027c01d010e1da4091834300fe0ebc1a08335014e025404f810b009e2f7c5838753085a02c406b81250321013e00e80870ed2048c1a1807f075e0d0419a809d014e0ea419f809f0152098413c804f058d029e3b48123215a0dcc14f8126812b00743b4812300fe0d0c0438341066a0ea404a90ab053e029c1b9812783ea07ec0928ea51eb2261c9e48f7a824b07ec3b4857f024a3a6474782011bc904963b4810b024a386478883231e9d04960fd857f0ed2080c100820e814f1da4091809521561c8413082c7014e3a5c7b48f6b1eda385c7a685770e79029e04e83af0ed2048c19f809f0152013e02792d10df6006a027c33f013e02a49d893ad2e1e013c00d40958ed2048c1d7833f013e15642c78279293e24b4425809512e62f7a04ac0d71752029a027c04f06d62dfc47d408780fe00743b481232b760d0c19a809d19f641341b1912d06e610b40c0891280ff1da4091801d03e207e41a180950ed256ec171838706820cd403f8127253a042c1308125030e0a7c13c8087038e565c0c9889f2f0e29c4166840c810f3a947128f591f52261c09797bd2b6a021a0e3c387067e027c0548a630df62e7c4238ff30c961834751880d1f4d061e3b495bb042e061c0e38ef9111d071e19f809f0152071c57e864b0c1a3a8c7d38f790e6259fa10bc7692b76027c05480f7042e3be457e802b1f9e18343984217867e027c054884b1266273a092c7692b76027c054810b058e035c1b181250b8654b4583860d032101fe3b490ad06e60a7c0fd807f0b0a080c1008de5041f208470a42039d1e208478642018216015c26d8a7927c101fe3b4810b1e9e38647888e99025e5ef4ada807e83f71da47d48e271e3e136c7be41f9866a0d0c1a081f59d2e1da47b6870b1e9907c600e876904a60e2454e407580ea20e20f5c41d1145078e0f1907e814f3d747b48f0f1ed6192c3b6400d801a029c82e80e4836b06d4054800100c709240b2806300a103ae2a080eb06ea0dec63a41e782e60d241d383aa80a3059402841e59eb239a41778f2a83b7004c90941b58026484c00c41a18026484c13f84ca82af00044a391f501e5045e18c8436802f005c3068890818b004c33140bf8b22004c3a183a32d320e5a031ceed0369004e10f8157002629941cd4013853e055c08b8a0f2f62186430f80a90002191c207840508e6009c05f80630c66028c0d08329067e18840548013031e031414841a18c660cd41b24157af62186430f80a9000210140ab81db053e338405182c10136018c2da857303420cbc011856d141645420d0c6190c3e02a400085b50ae6009c23993b10c72079c0f281fb0341079e2da889d296a11fc52241a1804e1864054800108e6079400981a103ce0c0410381f123d60fd20d0c639015200040d086452aa6008c8c6830d0a722e9c34241e586c20c7c66b41db82ae5ec430c86210152000420788c908e6009c0ed85d3068a073a0edc165133d055e31097b103b61864202815703ca02a40008473004e103c08a81eb03ea12340fc931b1376402a0fcc0d700561bb44f341f5822a103c4cf85d304ce035c276802a83d71ac48f1805083cb5ec405480010c8e3b4c7b48f5d054a3c3c036931b20165e9c66b82810662260c04c83d9133d055e0ed8405141e1864310861f01520004323842f0862103c08a81e500c601144c18ed31ed23d747b3894702ae5c4415283f10cb23c3a0f2c431085e0bcc19f8a0f0c32187c0548001081e009c08a822d00c601144c1894702ae5c44231808f2f8a51ea0edc4050c32187c0548001053e338405182c10136018c2da8473004e076c19f8cd70026)))) (q (q (ReplayFast.packedGroup 6 0xa2415c80ff049e153c0c7833e8103020414e840e8103002402e804300ca4acc0098791050a5a64164809b010215642cf86af11de1b840b082252fc25f5429c80be8103010c009861702b5019600996990bea511447a8617231e5a5c16082fb01260c0c0328081076a0a5c16c824e810314e40f3407b80260a1402f83f7233e4b444e3839d00f501a6218872b085e004c142805f07ee098c38f876102ad018e377843480870024109805c8013017400480430026164435c95b280870024009805d0b2201a4312944501020024009805d033e010c202833f0b220454002806305be026404881f1014a09344c186af0396087caa681d28103004cb4c8591288a059c29c84bd022a009c358828e80d3002435c805c8087004c37b81f703560d44034400980ba123400980810b1604540028a970d3a100c19f80890af207642e985f30bea09644a68d1f043e34540218d1b054220dc78a8f1f1e261e54421846b08820022044c08100261692040c1470102017404486fb005612340354089866205b4138408180ba1bec0099699022a00140e780272f2202448fe829b039a05b451e406b88860b6a02fc2cf04b2185a02ec013067e0174118805f00d60204103964e8103004c1d98285279e095c0e4406b80260ecc1429699091e168411681430dee085c287405f867e004c02e823100be10bc218824d091e168411697dd0dee012c0ab405f867e004c02e8027046608ec13382310c06017c2c5806b0a2e1d1c29e81fd288a49a441588b70e5e1a2c24c964e80d7004c21a81970b41017e19f8013004e08cc11d8267080a017c24785a10dee19ec11e816680bf004c30185170e8e07f4934882b116e1a443978089038d017619f801300be017403580810b420a4469b858b01420a1416788e92d220fdc50140a180be0204009833f00d616841488d370b1616dc0138077013e098430183b30c3608dc11d80a107ee094ca0f86272d6d01ae02e805f004e0cfc009874708560a149c382cf08aa01ac054912b2c9d017602f8027067e004cb94805d0e8e10ac9c382cf08aa02a4b2780b5081e32fc05186c3026102d6009858b231e03d4b48971b280102a600993870c060a4403b80e71a6e027c31585b7231e03d420180b504ea507a02ed72900be009c19f8013091e0a4403b8261010234dc2c5809f014208dc1d982850f220b3c234969105e601ec02e85fc814316dc00980770c0608ec8e8882b283e1ffc31580e7233e0b2c17b807c813f118404f408180261d0c9c3405f804e0cfc009860300be0204247807708c2027c12380f90d1616443a186172d3202a415183910e06028207cc01301f10206009874708560a14040845102020c1437d41018856004c3a3828501021fcc0808225129e5a6421885910dee08fc1a883d3081e095c0ae81150672026c136405f804e004c180874708560a1422a80812d761fcc241910b043a089c299805f12320ed2180c013060203e637d80f9059e0c1620188aa8603004c2c886f70e86185c33d85f301a2280a179c0130c4a56cc5d942ef84ae05940da81b685d74c4410f42e98dd613d2171c3bd01d21f6a170c7130bc2004c00284030cc106360c6920523a5007e1cd80bd003e0314201898322f502f638980c4814b5bdc0f8401f814a18dc00f828302025c4431b801f014a0a0c05e839a814b18dc00f801324260e6c02380a4811710dc045832c809f0f7c76a804f1e5d000600084148037006c4ee40878036021a006c01b0019018e000806285bf006c4ca41c9803607220abc01b02ad02fe00080be81a3000406840c180020302056c01b01590206000808084b3000412c41038036040a035c01b00d5056e00d815a81f3000407c41678002059a0c7c01b031d06e600081b885a700042aa41ff800207fa167c01b08a50b360008998858b000434b42c3800212ca076c00101d90ad6000874e83bf00040ef42b380365172158c01b09c504e600081388557006c5f042a5803652120f9c01b03e50a8e000850c853b006c1ca42958036196a11ec00104790a4e00084128523006c409428f80020e5a146c00108b1074600081d082bb00040ae428b800213ea141c00118790a0600d844884f3000454d427580362672136c00113e9099e00d868284c700044814261803627f2032c01b00c905c600d817084ab000433e402580360092129c0010b45093e000856e849b006c231424b8036109208ec001023901e600d80788487006c175423f800215aa11cc01b10a503ce00d80f283fb006c0fe423780362a2a0ecc00103b108ce00d864e8463006c482422f80360d5a115c01b12c508a600d97088447006caed421f80362a9a10dc0010655086600d88f88227006c089421780025ed2107c01b11fd073600081cc8407000484c4201800242220fdc01b276907e600d950c83ef00047da41f580364c120f8c01b25dd07ae00d92be838f006c56c419380023aaa0c8c01b0cd106260008ea881cb006c0724187803609520c0c01b1519057e00d8a90805b0004016414d80362a8209fc01b157904f600d8ac4826f006c540413380362ae2091c01b158503f6000857281bf006c55a40d980362a52054c01b15c9028600d8ade813f006c568407d803607da037c01b157d000600d8000809f0bb403e85de803b3a4c7438ea505da1d6a00dcaab0ed2) (q (ReplayFast.packedGroup 6 0x2ac01487210e8a0ea4ac08447009e12d42d440ab80523a1c17683a9088e3a4a04dc063011d016602c80070e8a1cfc1a083a9066a02242238116811332741af978903ca208466240598a6e0cfc0038e850e8a016401283a9088d01660038e85067e0ea4223806d09e20e1402c408781120bfa02ac4610efe5e6444288ad0f76220440e90a71116070428e8245077a18ac07482e305fe43740e280d524c64db4a0880550b3a02ac06585770136021a069c0b508c2037a062c0ed03a10296034833e8027004c05240638026018a061c01305d501de0098076817f004c07b40bd8026100205ac013024102a600987a48143004c4c64099802604d204ac0130501023e00982668117004c0b840258026009203ec013046d01e6009823280db004c11840698026083a032c0132aad01760098cce80b7004c0fa40598026071a029c01302bd011e0098afe806f1ad476b40338c9600a2017c18906c500a67bd802f1f520d14014402f9ed600bc78e84a90066287c771402f89523dac375801300663b8c014802f1c4a0184023923f2c160a7c5098f590032100c49e857910b205940d681af26ae52ecbae824b0116126a017c02f00670d04014402f80e2060c7b58f7b005e12340198a051dc500ce7bd8037005e12341f2883d114e00a401983471f5100ce01485850dd64dd419d8f58805f3dec01b802f0aea163c2c683e71dc63ea442087ed09023daa017c33f005e15147d0402f802601c47bd802900661ee41a0802f1dc6066c9e088410f5e028402996fb0e51014e20385c10af2402a019cf7b005200cc0cd83411dc61624a8c82ad1ed500ce7bd8029005e10dc02e818103523daa017c029040a0aaa014c02f1c4a3a947b5803300523c749d487af10820192014c01300a63e1401781b71d4a38947b58f7b00b2127477180290dc63a940178e250346016419f85b71ef65ecc7ac84ab00da00cc21f84c90a8a1b147d0805b069e293c2c684b7023a3e74105815505723b8a02dc0130302468c03b4059805e103a029cea5005e38947b581a300b2014c77189a51ef5014e00983ed005e3a947128f6b0346014c7d28f7b00ca12ac02d97b3107a0a7c1538f5910e63c742d580290dc61edc87c8f9d0d0e051419e82dc80a70fb4a2b802f9d4a00bc7bd84ab00d100be00980a3005e03dc7bd8ea500a6100c19f8835106e116c1758795071a05f2029cea51ef612ac01789f7005e028c03c8052805f004c7528f7b09560244051819b1ed601f420197b31eb2023c771858905421354b2d8f1d02563e7449e85ab005e1a1c2bc898d05b9023e7528f7b106a20f443988370f2a3dacbd98f59080612ac0cd80790b623ea431682e9028a1a1c252407d9ed63a947bd84ab0122028c020819b1f4a035c5098caf042a1bb403c8841107a3ea43e4887304ba0ba43ae81511f3a132409582dc80f33dec752833d1eb204bc0cd84ab09a901a6752804100320a7c7b597df1dc60adc15e8f1d0af63e92032c8351ef5017625484911f5212ec7ce405b9ef600dc02d8fa90b0a0f9c42087af2f063daa02dc059006e3dac0d49783099a1ebc2c488411dc620d41a38ea48027004c062401fa812447c36b92dc8027023c00f801300ba10dc05e85dd00ca076c323806904fe132c1cd92030806024404c807925ba3dac7358f5f1eba3c3c03e80dd2b1a00f406483d700b6096c0678837062e1e4c796812b018600b2047ca090179007e05e8a090026017421b801f193650ac05e848d087a076c323808f097a01a413f84cb1392480c03c8c9d0215023e17080bd011e01e40d0801300ba10dc0c581b907362cec0d7834e80f3177419f801f03b601e422e80ea811f004c02e8437003e326ca15848d03b6191c34e8f5d19fa02a40854065836a0e6a02ecb1b0736076c00c80c5012a0e6c17085c90baa100c0da801f008a076c032827f1412132c0f882b103f201741da828f01720e7c1a7808e80bb0254025821900b9029606d80e303fe27fc095801100e2082406380a50a8a39c2052c2e7004a036c0ee81a7014a054c7ae40a9807a1ec2052cf5d1c2e29fc1018b4081433894771838b1e39026e8e187a3265a05ec3f8408980ae021e2f580ab006202147f187a70fee223418a82d68103191c0b5407b82ca086a021c559008501a6009884880cb004cb1d405f800e083202ec2a511ad010e2b482c280771bcc09c40098dd61e82003c05f0086002402e8007002604440cf80d2800f009c021861b0e8e188c02f800900ba12fc39580070ba20b042d785b30ced001e8688721053e12340c980fd2b3219ac33f89e30d3222d445c88bb025220fc3f683e31daa3d747a7819504e63864003803b0126028c4ff834b1cda0664043405f868201741388043804e0cfc02e805f0012574c009969900860a7c13380631eba34ec76983431eda14040ad4063838e0df4012405f80ba0024ae9801300861e44142969900be0fdc031806504ee10ec13186e114b60ae41e0840e80cb004c02f83f700ca017400495d304ea010c3018ccf045e05fc36783f30c56507c41485b7214e4b1416040638026017c1fb80650086017400495d3050a56cc23485912d2e01c404d806900c6333c11786cf0a2e0352032c01300861e4400480650c8601ea032c0130086017400495d3050a0a7c03292b30102162c0888a1d11de) (ReplayFast.packedGroup 6 0xa401c80450022008c01680b7007a00340f6819b07be33d4255858107d221043e4943300821c8402385a906720162023c6eb2cfd010601280070052003401c80450022008c01680b719ea160400b83df007a12ac1f488390f2e21043f681ed0402260c0fc8041008e028c0148581002200340eb883b08f24fd477084031a3d011e314818b10c901060128039008a00441e48023804601ec126403d801a033201cc1b7002f003401282a502ca012c10c81eb0166126c00381ed2bfa001414f80b9033600a40068cf50b02234ca8c88371082210c3f6833f068a16a42408ed91d8a11749e1400d86820d0c01c8d6b1d2e3db45d48f5d0b0a0f540209049106e210441e812910861f244538017018e013400683351e9a097c9e4866f025e1c1ca6d88690f36077411a81bf015a088c7b08f2d0c9217b420c80ef0a421b4201cc007004a0d0c19a80292c9e00e40018115053e00f41b994a9023e0e1405e803f0016018a01fc6eb1ef9002e2c09121001604bc2668e14807b00e40018343066a00a47a586fb00fe02f41e0811e807300941a18335036e260c5ae80a300fe450407082e72442088c4d34025800e00e401e8029004a3fec2bf8d270952165401f8251008e0fa441e88a726ea013c5ec932106b233ba01fc03d00723fec014803f007a349c2ca80391ff612a4014857f004a066c02983e9108220f44539375009e2f6419b83b51a4a07740a74053800e00f46938007005200e401e8ffb0afe1c84254859507d220f44538311000e011e014803d00723fec01fc6eb266100e61a2803d00a6001c69280290672013c097819b007e393401c8d270b0212ac91d403f807a001c69280290672013c097803f0052160c029819b030a349a01ec341002f00f4a5481b7002d00f601e8b49002d00f600b819b0092028c0038091015e04c413d86fb1a6e28848a0875d05320d2c146834105520cd4826879d007a232c0978f7d12523db201ed64f1e9e39a489082b30256588a010c8b9107e50d200bc05d00a6001c00b801929520f0414f8d37004239ac7ae8f6929f63c3a010c0211efa3de478883350ec63d3a010c029007a39cc73b8e59004212a4306876c807b00a4531803d2b1a011c7d392a71e3d011e41c8797107a229c01484a926ea011c19a8f56808f152c3068020802f014c00b869d0572017402980470682018e7538de51d323a5c1fd8e8e802f001414f800700a6011c02e802906823a9c6f28ea3002e3a6202ec34300a5011e0238053800e0092023c00700c60d0c02e8149000600a402980cf008e000cb2795030029018e1a1805d007205240d38115023e3d7414f94a9078234dc7b492a71e1d011e581860d008d01760038e6b034e00a4001805d1cee1bac1c280bc80bb001c0148e6d004a39ac2c0833d1cd204bc49440258052000c693881f00ba393401280631a4a069c29780cf00a70364306805280c701747268d2700520094876883d114e207c2c083451ff61bac9ba83371da100960128d2680bb349c02e8025895212ac0128ffa80bb045414f923f1a4d013e76882f11cd100961a28d24803b1bac05e401596d6183403b4003804a001c001805d0682001c0128003002a0ea44af401586860cd4044400380060d0c1d9824d01e600940038015040210ca00ac3b3002a0aac012822d002a01dc00186a50d6e1ab41d982ab018e0014164828b023e06045a88b6916c62d2c0688b5a8007001c01283a9251e009400383b3002a0aac1268029003a013c19a8229015a03ec242806309623e7c75384f71efa3e3c7ad8675000611b2031c0150766093400e8007004a0aac027822901f612140568335005212c403b860b0e42203c34c88b51172219c41f83e31eee3dc474c87e51ee9013e01483df2b9a208c2d480730cd619b48858062803b00941d98015055612c412680070052132400e804f07be573441185a907d601cc41b85510cd619b43ca806300fa122407d81f0809f009400383b3009d0076012800707660074027c0ad0865007601283b3002a0aac258824d000e00a439083df2b9a208c2d4801d07d601cc41e866b0cda229c1888063091203ec0f8804f2bf9018e76e82ed1e6d013e37581a50dce0fdc0544015804a001c0148721091a1ae400a8079009e018cae688230b5218241f58073107a19bc45383112f960cdc3758f4c80fb57f49c0882480c70a94263405d87520eea00ac0250d72018c003802507520eec02e8007004a1a6c19b904d0d7244b4b8e8175002a006414f848d137a0ebca4e802907661c8406380f30562080413195cd0b5207b452b8097095e00844e881fa80bb001c01283b3009e03cc126807900ba08044ac40798d72018e1a084c680bb0ecc027824d000e00941d796130d7252740c185b70d360f440ba82a50d0a07b402e817f0d9e098c031816e80b3597c768404f800e09aa012c51707660cfc29b8059018e0aac2168079004a214422a804f012a08a421382d32c9d01e602c83b30a6e0aac0638531067e145c0038029009e08a405983af075201e4b7b82932c9e01f403b809f0c9a027203cc3b3030e01b403c808f024a018c3a28384809f01641d9853705560cfc027806d0e8a593a027c059018e14c429b833f0a2e001c01483b3009e01f403b864d075e0ea404f809daa160274168404f80b20ecc29b82ab000e))) (q (ReplayFast.packedGroup 6 0x5c0bb8b2b000600fc42a400ba182385c0d38de88013000413481268003005400481af02b206b40b2819b002609a4125800d000e000417c802901760d8469d88d51e5d002600180150026005c049800b075e0eb4004801900be029200cc0131a76001c00c400b802634ec003801704d2007415d800a803b000c05a83f91eba178c29f824280330054134824f069a0cfc4d98ceb00d100560098d3b000e002c00980710076006419f80151a76000c01f805a8033006400f803b0026005c15d833f003a296c2018023013652ec4ff402385760ce4466401d867e006400f803b0026005c001808b00d20ebc1d68111003a00bc21e841f03e1007e009800303de3d7200ec3ad0b1a100c24980c108361a9c29e40198026028c0cd833f0806030c0064013853e000c32a801300e209a400c8061003e001c00a82af003a24f42d5838d0076100c21b833f25be028498882c50386008a00fc019000601c4012801f00390096001838d067e467c0344023936601b200fc2af0029006600c800318a900661348d151eb9004e0098019055e000c00ecc551ef1006614f84030006006419f8091008a008c12a8068802f000c00e80be801b000c0068017003b14fc0a64017802e04ec00195d3003728d419f80a300d200b4b94818d07ee007a00bc017003a0e4c00b8003003a003402495d3003630dc09e87810c82118486a88870049006e0248017000600340338295006226bc09989ab003500c600b800300ce0124006801d2ba600c429482950146532c41888290fa6429c731814903d2084417f827d06821282018c13f188a5bac618401d801a000c01c814d179e0074b758066803b0bbc01e40178092005c05f800312f625fc0a68245075e01345e7401780960f740258049000600340158789000e249c495801d1656117c00b8055164d0076015800d0e4207844958927000e00c41d9806700aa14945938b23003a2c845b7841112b1012e024804f005600340018b2d124e24ac025804d80360dda018c62b13820134a51401b88c21dfc07483bd0a4e499401880d5020e22040df80cb0192006c528404fa932013a018c62b01d2270406a94a321aa18140188881214e0bfc17e805721ee1fe4042404fa56e000cae98a34809b03a431590d52822035444085770b72429c40e808721b9012e12282410055012600180d3067d00ee2f1800306fe00642018091067e0124b91804b058a260c13c803a80970dfc0249723067e100c001845100d101261bf85e30806004400185d70de61bc416682650bf6052c4d1403b8bc617342eb81b70022100c4e9803b0692593c1a7806c80770ce40dd803b010633c2023c1a901e100f608a803d00260d6a01ec0470092014401e4049800605cc02382492526058a023c00315f9010e0018041867e118405a403d80063fd40b14039867e003423080030265009ea88968302da56f406286bb069e00441a4401b821a1e8c0ce812d09a100261d6804b0322039400482ab0166086424d800504a21ed412683410a221d648c14009868a012c1d680e50172009c0c8816d014e00243c685c7021e14ec30081de80130eb402580e501720ebc013800900060234038816d018e006a004c003075a05b4053829f091a0ebc1a28027068200a43638221001206a405e402f804e10ca00dc0b5189a046400d402d88360fdc02194bb2e2a11ec23e828b13fe102200ec531000e0ad4964801c8057000c09b40258c56202445886710cae09f42db802185820044163401d883647a417a853127de075495c8d3c802f1ab417a40159c2e004e7ae8013002a000c9d3401580223b4a009cf5d0022001c2468b470952128c0098fd112423bd47e68015012206bc0d68f5d050602ec2958f4518a900567ae81f32b060a7c2338e8080270d145a34011868652a469b8049002609ec2ab94a90df600ac00880710006045406b80b5024602440b684c705321b04bc881cd0552145c3148067186a016c0f18118802752a437d8071056e000c05a81230026016c1d78c53075a019c624926501aa220460f881d02120b2c1d092611859004ea5486fb0006004400983410d35004e05a8c350246314cb75897500cd004600883412c9d0046a5486fb0006310a005c33f0006002c05a400f800600cc05a400d800602d2005c0331ef1000e0038011022a0a7c012800b091a040c001800d045a593c10487dd095633d415882e4801700940148011001a002c00790d100260cdc15295830b5207b467a86eb286a4564539401380160034008802900060e1408a829f0a9e1f744f181a70039003e005800d004a00a400782a50b5207b441186eb0e4a33d40108310801f002c00680110052003c19889bd0a9e0f7c4f3806b13c606cc76a81411d31003e005800d002200a4001800f00320a7c2f184c7137a278c2a786eb0161003e014800b0022000c263811f0029002e00883450026047c08a8339053e003400783df00521f7400581051da9004e19f8011004a0d1400680450032004c14f857d0806178c19c8017086602e40f8802f074e0eb4880808b03d9005e012800d085a08ac4e58cf4802700442028019053e0cfc00683df002e0094022822b02260ac452c8011067e00a400184710026113492583f7036205e43068064802f00a400695d503da33d410a86ed00e9004600b8025000e) (q (ReplayFast.packedGroup 4 0x400580030d3a045400280090076058c201833f25be01a40138a348003002c0028003016a001c00880008017000c007800b001a56f401d801a801f103c006c0a3001500060008033067d002e005829f001a00247ae80110572385c78785d1000e00a42c0800f1eda0d1c08f8546801f00242808f5c801b003400180410485003601d800b800602d40038b19004209f400180b5001e090c5cf800b0c5619c48538829002634dc376800c8027000c12180b501025a7461a400f8df6001c19f800f001b0d0c000400b85f60122000c0011dc1002676980018012000400240098002002414f8d3b1c31002600380290016000c00483a1067e4b44034400980160be40018009001a0a94009400d853e09a400082bf00160a1c16480031a7600ec2ed8099067e26e411c400b80120d141348001057e0a7c69d80352c8e1fa440c87eb0f5a000c006800a80270a7c69d80352c8e1f8c3fb858304d20ee479782d50c1d00369d8834b077200fc0b4400b87725e0c01b4009805200342c18047006a0a7c13480090692000c13787eb0f8e1eb4042906b091a20fcbe1800b0b1a08b424a964500764e7c7ba400d853e1efa005c26900020b22004c337067209a4003871b0006000408d87eb107e00249d381bd11c229e2004c003000206dc13480090016) (ReplayFast.packedGroup 1 0x2000c02180052932048c12884ed027e05b450b84e700dd00160018043005600142798122800b0004001878d022a0e1435984168003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37411 : (runProg 6 (evenMask 217) (s37411,get4 s37411 0) p37411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z712,Z4466,Z712,Z712⟩,⟨Z1817,Z5292,Z1817,Z1817⟩,⟨Z2750,Z6763,Z2750,Z2750⟩⟩,⟨⟨(R Z163 u36 36),Z3758,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z925,(R Z4735 u86 86),Z925,Z925⟩,⟨Z2128,Z5630,Z2128,Z2128⟩,⟨(R u113 Z2953 113),(R Z6981 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1167,Z4919,Z1167,Z1167⟩,⟨(R Z2319 u47 47),(R (R Z6048 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3124,Z7291,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),(R Z4192 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1417 u26 26),Z5066,(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R u49 Z2547 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),Z4526,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),(R Z5340 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),(R (R Z6802 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u100 Z186 100),Z3813,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z972,(R Z4768 u86 86),Z972,Z972⟩,⟨Z2146,Z5736,Z2146,Z2146⟩,⟨(R u90 Z2995 90),(R (R Z7091 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z401 u104 104),Z4052,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1264 90),(R Z4944 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2358,Z6148,Z2358,Z2358⟩,⟨Z3177,Z7331,Z3177,Z3177⟩⟩,⟨⟨(R u44 Z574 44),(R Z4254 u86 86),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5141,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2609 49),Z6444,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,(R (R Z7562 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4637,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1978,(R Z5400 u86 86),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6873,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4796 u86 86),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R (R Z2184 u98 98) u108 108),Z5842,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u63 Z3019 63),Z7184,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4096,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4985,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6228,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,(R Z7411 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),(R Z4296 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5197 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),Z6628,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3412,(R (R Z7649 u92 92) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4682,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u48 Z2050 48),Z5481,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2907 u88 88),(R Z6934 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z288 102),Z3930,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1070 u86 86),Z4886,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2240 u108 108),(R (R Z5976 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,(R (R Z7212 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u90 Z495 90),Z4146,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1382,Z5034,Z1382,Z1382⟩,⟨(R u113 Z2530 113),(R Z6304 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z680,Z4358,Z680,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5246,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2692 100),Z6731,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3467,(R Z7768 u98 98),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 Z717 94),Z4484,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5297,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2764,(R (R Z6779 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z167 u36 36),Z3763,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z949,Z4740,Z949,Z949⟩,⟨Z2134,Z5650,Z2134,Z2134⟩,⟨Z2961,Z7040,Z2961,Z2961⟩⟩,⟨⟨Z349,Z4022,Z349,Z349⟩,⟨(R Z1177 u88 88),Z4926,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2330,Z6096,Z2330,Z2330⟩,⟨(R u63 Z3137 63),(R Z7295 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4210,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1464,(R Z5075 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2551 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3294 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z752 79),Z4534,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R Z5350 u86 86),Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z6809,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z979,Z4777,Z979,Z979⟩,⟨(R u44 Z2150 44),Z5750,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3002,(R Z7097 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4058 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),(R Z4949 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2367,(R (R Z6178 u24 24) u88 88),Z2367,Z2367⟩,⟨(R Z3199 u30 30),(R Z7342 u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4268 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5169,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2623 113),(R Z6464 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,(R (R Z7566 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z785 79),Z4644,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2002 u47 47),(R Z5406 u86 86),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2862,(R Z6891 u98 98),Z2862,Z2862⟩⟩,⟨⟨Z249,Z3874,Z249,Z249⟩,⟨(R (R Z1022 u88 88) u92 92),Z4827,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2189,Z5850,Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R Z7192 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,Z4110,Z459,Z459⟩,⟨(R (R u90 Z1338 90) u92 92),Z4991,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6240 u24 24) u88 88),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3224,(R Z7451 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R Z4308 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5203 u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u100 Z2679 100),Z6670,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3420,(R Z7674 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z864,Z4692,Z864,Z864⟩,⟨Z2099,Z5492,Z2099,Z2099⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6946 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3976,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1075,Z4901,Z1075,Z1075⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z5992 u98 98),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3086,Z7218,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z499 90),Z4166,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1392 u92 92),Z5040,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2534 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4422,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1736 u36 36),Z5260,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2706 49),(R Z6738 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z7852,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4492,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z5304,Z1871,Z1871⟩,⟨(R Z2774 u38 38),Z6789,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u100 Z176 100),Z3773,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z960,Z4748,Z960,Z960⟩,⟨(R u44 Z2138 44),Z5699,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2977,(R Z7056 u92 92),Z2977,Z2977⟩⟩,⟨⟨Z366,Z4030,Z366,Z366⟩,⟨Z1235,Z4932,Z1235,Z1235⟩,⟨Z2344,Z6108,Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4228,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),(R Z5082 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2572 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R Z3316 u112 112),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4546,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1970 102),(R Z5366 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),(R (R Z6822 u92 92) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z986,Z4782,Z986,Z986⟩,⟨Z2154,Z5820,Z2154,Z2154⟩,⟨(R u90 Z3006 90),(R Z7112 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4070,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1280,Z4955,Z1280,Z1280⟩,⟨(R u102 Z2382 102),(R Z6186 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3203 u30 30),(R (R Z7402 u24 24) u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4272 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u94 Z1542 94),Z5176,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2634 113),(R Z6536 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,(R Z7588 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3663,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u79 Z790 79),Z4654,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2024 u104 104),(R Z5416 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6905 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z264,Z3880,Z264,Z264⟩,⟨Z1032,Z4852,Z1032,Z1032⟩,⟨(R u44 Z2197 44),Z5868,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3049 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4122,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1349,Z5005,Z1349,Z1349⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R (R Z7492 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4322,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5215,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u100 Z2683 100),Z6714,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3455,(R Z7687 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3726,Z141,Z141⟩,⟨Z887,Z4704,Z887,Z887⟩,⟨Z2112,Z5591,Z2112,Z2112⟩,⟨(R u49 Z2927 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3984,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1095,Z4906,Z1095,Z1095⟩,⟨(R u44 Z2258 44),(R Z6002 u104 104),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3099,(R Z7234 u92 92),Z3099,Z3099⟩⟩,⟨⟨Z503,Z4180,Z503,Z503⟩,⟨Z1401,Z5046,Z1401,Z1401⟩,⟨(R u113 Z2538 113),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4442,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1787 u36 36),Z5266,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),Z6747,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),Z4508,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1896 u38 38),Z5312,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u100 Z182 100),Z3797,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z966,(R Z4752 u86 86),Z966,Z966⟩,⟨Z2142,Z5730,Z2142,Z2142⟩,⟨(R Z2990 u26 26),(R (R (R Z7085 u24 24) u88 88) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z379 u24 24),Z4042,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1257 u26 26),(R Z4937 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u48 Z2349 48),Z6120,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3164 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z562,Z4242,Z562,Z562⟩,⟨(R u94 Z1480 94),(R Z5087 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2594,Z6416,Z2594,Z2594⟩,⟨Z3321,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),Z4622,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5390 u86 86),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2841 127),(R Z6844 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1000,(R Z4788 u86 86),Z1000,Z1000⟩,⟨Z2169,Z5836,Z2169,Z2169⟩,⟨(R u90 Z3010 90),Z7173,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4080,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4979,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u102 Z2392 102),Z6204,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u94 Z3213 94),(R (R Z7407 u24 24) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4288 u86 86),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2652,(R Z6568 u98 98),Z2652,Z2652⟩,⟨Z3392,Z7622,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4664,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,Z5441,Z2029,Z2029⟩,⟨(R Z2885 u24 24),(R (R Z6918 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u102 Z277 102),Z3886,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1063,Z4881,Z1063,Z1063⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4128 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1361,Z5011,Z1361,Z1361⟩,⟨(R u113 Z2526 113),Z6292,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4342,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5239,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2688,(R Z6721 u98 98),Z2688,Z2688⟩,⟨Z3462,(R Z7758 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z153,Z3739,Z153,Z153⟩,⟨(R u90 Z905 90),Z4728,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2119,Z5605,Z2119,Z2119⟩,⟨(R u113 Z2943 113),Z6962,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3998,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1129,Z4914,Z1129,Z1129⟩,⟨Z2303,Z6026,Z2303,Z2303⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7255 u98 98),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z512,Z4188,Z512,Z512⟩,⟨Z1411,Z5056,Z1411,Z1411⟩,⟨(R u49 Z2543 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,Z4450,Z708,Z708⟩,⟨(R u100 Z1797 100),Z5287,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R Z6754 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z714 94),Z4470,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1854 100),Z5293,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2753,(R (R Z6765 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z164 u36 36),Z3759,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z926,Z4736,Z926,Z926⟩,⟨Z2130,Z5635,Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R Z6999 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1168,Z4920,Z1168,Z1168⟩,⟨Z2326,Z6052,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7292,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4194,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1418 u26 26),Z5070,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2548 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7536 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),Z4528,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),(R Z5341 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R (R Z6803 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u100 Z187 100),Z3816,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z973,Z4771,Z973,Z973⟩,⟨(R u44 Z2147 44),Z5737,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2997,(R (R Z7092 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4054,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R Z4945 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u48 Z2360 48),Z6164,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3185,(R (R Z7333 u92 92) u98 98),Z3185,Z3185⟩⟩,⟨⟨Z579,(R Z4262 u86 86),Z579,Z579⟩,⟨(R u94 Z1529 94),Z5146,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R (R Z7563 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z766 15),Z4638,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1981,(R Z5401 u86 86),Z1981,Z1981⟩,⟨(R u127 Z2852 127),Z6884,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1019 u88 88),(R Z4797 u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5844,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u63 Z3024 63),Z7187,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4098,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4988,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6232,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3221 94),(R Z7432 u92 92),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4302 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5200 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6632 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3413,(R (R Z7650 u92 92) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4684,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5488,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6936 u98 98),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3955,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1071 u86 86),Z4887,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨Z3071,(R (R Z7213 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z496,Z4148,Z496,Z496⟩,⟨(R Z1388 u92 92),Z5036,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2531 113),Z6328,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4362,Z689,Z689⟩,⟨(R (R Z1733 u36 36) u38 38),Z5253,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2693 100),Z6733,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3488,(R Z7819 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z719,Z4486,Z719,Z719⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5300,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2766,Z6780,Z2766,Z2766⟩⟩,⟨⟨Z173,Z3764,Z173,Z173⟩,⟨Z950,Z4743,Z950,Z950⟩,⟨Z2135,Z5661,Z2135,Z2135⟩,⟨Z2965,(R Z7041 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z353,Z4024,Z353,Z353⟩,⟨(R Z1179 u88 88),Z4929,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2339,Z6100,Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z7305,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4212,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1465,(R Z5077 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2568 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z753 79),Z4536,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1958 102),(R Z5360 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2815 63),Z6812,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z980,Z4778,Z980,Z980⟩,⟨(R u44 Z2151 44),Z5752,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3003,Z7101,Z3003,Z3003⟩⟩,⟨⟨Z406,(R Z4059 u86 86),Z406,Z406⟩,⟨Z1273,(R Z4950 u86 86),Z1273,Z1273⟩,⟨(R Z2373 u38 38),(R (R Z6180 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3200 u30 30),(R (R Z7398 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z586,(R Z4269 u86 86),Z586,Z586⟩,⟨(R u94 Z1536 94),Z5172,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2624 113),(R Z6486 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3355,(R (R Z7568 u92 92) u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4646,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R Z5409 u86 86),Z2015,Z2015⟩,⟨Z2871,Z6902,Z2871,Z2871⟩⟩,⟨⟨Z258,Z3875,Z258,Z258⟩,⟨Z1023,Z4831,Z1023,Z1023⟩,⟨(R u44 Z2191 44),Z5851,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3036 63),Z7194,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,⟨Z1341,Z4995,Z1341,Z1341⟩,⟨(R u49 Z2509 49),Z6244,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3232 63),(R Z7472 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4310 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1629 u30 30),(R Z5205 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2680,Z6672,Z2680,Z2680⟩,⟨Z3433,(R Z7677 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z876,Z4698,Z876,Z876⟩,⟨Z2107,Z5493,Z2107,Z2107⟩,⟨Z2912,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3978,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1082,Z4902,Z1082,Z1082⟩,⟨(R u44 Z2252 44),Z5994,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3087 44),Z7221,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z500,Z4168,Z500,Z500⟩,⟨Z1393,Z5041,Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R (R (R Z6353 u24 24) u88 88) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4426,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1737 u38 38),Z5261,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6741 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z735 15),Z4494,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z5305,Z1885,Z1885⟩,⟨(R Z2776 u38 38),Z6792,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u100 Z177 100),Z3774,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z961,Z4749,Z961,Z961⟩,⟨(R u44 Z2139 44),Z5700,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2986,(R (R Z7068 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R Z374 u24 24),Z4032,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1247,Z4934,Z1247,Z1247⟩,⟨Z2345,(R (R Z6114 u24 24) u88 88),Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4230,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),(R Z5083 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2574 113),(R Z6402 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,Z4548,Z758,Z758⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5370 u86 86),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6825 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z990,Z4783,Z990,Z990⟩,⟨Z2155,Z5821,Z2155,Z2155⟩,⟨(R u90 Z3007 90),(R Z7116 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4072,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,Z4959,Z1287,Z1287⟩,⟨(R u102 Z2383 102),(R Z6188 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3208,(R (R Z7403 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z613 u108 108),(R Z4282 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5177,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2635 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3373,(R Z7591 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R u79 Z792 79),Z4656,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2025 u104 104),(R Z5417 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2882 u24 24),(R Z6907 u98 98),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3881,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1038,Z4856,Z1038,Z1038⟩,⟨(R u44 Z2198 44),Z5872,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3050 127),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4125 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1355,Z5006,Z1355,Z1355⟩,⟨(R u49 Z2518 49),Z6264,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4326,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,Z5219,Z1659,Z1659⟩,⟨Z2684,(R (R Z6717 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3456,(R (R Z7748 u98 98) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z146,Z3729,Z146,Z146⟩,⟨(R Z888 u26 26),Z4706,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2113,Z5596,Z2113,Z2113⟩,⟨(R u49 Z2930 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3986 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4908,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6006,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3108,(R Z7236 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u90 Z504 90),Z4182,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1402,Z5049,Z1402,Z1402⟩,⟨(R u113 Z2540 113),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,Z4444,Z704,Z704⟩,⟨(R Z1788 u36 36),Z5267,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3587,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),Z4510,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R Z5320 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),(R (R Z6797 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u100 Z183 100),Z3799,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z967,Z4760,Z967,Z967⟩,⟨Z2143,Z5732,Z2143,Z2143⟩,⟨(R Z2991 u26 26),(R (R Z7086 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z380,Z4044,Z380,Z380⟩,⟨(R Z1259 u26 26),(R Z4939 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 Z2351 48),(R Z6122 u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3165 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z565,Z4246,Z565,Z565⟩,⟨(R u94 Z1481 94),Z5095,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),Z6420,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R (R Z7553 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4626,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5394 u86 86),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2846 127),(R Z6846 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1006,(R Z4791 u86 86),Z1006,Z1006⟩,⟨Z2172,Z5838,Z2172,Z2172⟩,⟨(R u90 Z3011 90),(R (R Z7174 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4090,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1322 90),Z4980,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u102 Z2394 102),(R Z6206 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R (R Z7408 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4290 u86 86),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5192,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z6580,Z2665,Z2665⟩,⟨Z3395,(R (R (R Z7645 u92 92) u98 98) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4668,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u48 Z2038 48),Z5447,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2886,Z6930,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z282 102),Z3895,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1064,Z4882,Z1064,Z1064⟩,⟨(R Z2236 u108 108),Z5964,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z489,Z4130,Z489,Z489⟩,⟨Z1364,Z5029,Z1364,Z1364⟩,⟨(R u113 Z2527 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4346,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5240,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2689 100),(R Z6724 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3463,(R Z7765 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z155,Z3742,Z155,Z155⟩,⟨(R Z913 u86 86),Z4730,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2121,Z5606,Z2121,Z2121⟩,⟨(R u113 Z2946 113),Z6965,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4000,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1150 u24 24),Z4915,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2304,Z6036,Z2304,Z2304⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7256 u98 98),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4189 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1412,(R Z5057 u86 86),Z1412,Z1412⟩,⟨(R u49 Z2544 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4458,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u100 Z1798 100),Z5289,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),(R Z6757 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z715,Z4472,Z715,Z715⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5295,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨Z2755,(R Z6772 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R Z165 u36 36),Z3761,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z941,Z4738,Z941,Z941⟩,⟨Z2131,Z5636,Z2131,Z2131⟩,⟨(R u113 Z2956 113),(R Z7020 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4018,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1171,(R Z4921 u86 86),Z1171,Z1171⟩,⟨Z2327,(R Z6056 u92 92),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4202,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1420 u26 26),Z5071,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2549 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),Z4530,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1907 102),(R Z5345 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2801 u86 86),(R (R Z6804 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z188,Z3817,Z188,Z188⟩,⟨Z974,Z4773,Z974,Z974⟩,⟨(R u44 Z2148 44),Z5741,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z2998 90),(R (R Z7093 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4056,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R Z4946 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u48 Z2361 48),Z6172,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3194,(R Z7340 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z580 44),(R Z4264 u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u94 Z1530 94),Z5165,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2621 113),(R (R Z6456 u92 92) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,(R (R Z7564 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4640,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1999 u47 47),(R Z5402 u86 86),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2855,(R (R Z6887 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨(R Z1020 u92 92),(R Z4798 u86 86),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z2187 u98 98),Z5845,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3025 63),(R (R Z7188 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4100,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4989,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6236,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨(R u94 Z3222 94),(R Z7433 u92 92),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4304 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5201 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2673 u36 36),(R Z6652 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3417,(R (R Z7651 u92 92) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4686,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,Z5489,Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6939 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3971,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),Z4888,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z5980,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R u44 Z3079 44),(R (R Z7214 u24 24) u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u90 Z497 90),Z4158,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1389 u92 92),Z5037,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2532 113),Z6344,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4364,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5255,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2695,(R (R Z6734 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3489,Z7839,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z726 15),Z4488,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5301,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨Z2768,(R Z6783 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u100 Z174 100),Z3765,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z951,Z4744,Z951,Z951⟩,⟨Z2136,Z5688,Z2136,Z2136⟩,⟨Z2966,(R Z7043 u98 98),Z2966,Z2966⟩⟩,⟨⟨Z354,Z4026,Z354,Z354⟩,⟨(R Z1180 u88 88),Z4930,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2342,Z6102,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4222,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1468 u30 30),(R Z5080 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2569 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),Z4542,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1959 102),(R Z5361 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2821 63),Z6817,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z984,Z4779,Z984,Z984⟩,⟨(R u44 Z2152 44),Z5817,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3004 90),(R (R Z7108 u92 92) u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4060 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1274,(R Z4951 u86 86),Z1274,Z1274⟩,⟨(R u102 Z2379 102),Z6182,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3201 u30 30),(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z593,(R Z4270 u86 86),Z593,Z593⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5173,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2632 113),(R Z6488 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R Z7569 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z787 79),Z4648,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2016,(R Z5411 u86 86),Z2016,Z2016⟩,⟨Z2873,(R (R Z6903 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨Z259,Z3878,Z259,Z259⟩,⟨Z1025,Z4836,Z1025,Z1025⟩,⟨(R u44 Z2192 44),Z5852,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3037 63),(R Z7195 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,⟨Z1343,Z5000,Z1343,Z1343⟩,⟨(R u49 Z2511 49),(R Z6248 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4312 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5206 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u100 Z2681 100),Z6712,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3451,(R Z7684 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z877,Z4700,Z877,Z877⟩,⟨Z2108,Z5497,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3980,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1083,Z4904,Z1083,Z1083⟩,⟨(R u48 (R u44 Z2254 44) 48),Z5996,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u44 Z3091 44),Z7226,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u90 Z501 90),Z4170,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1399,Z5044,Z1399,Z1399⟩,⟨(R u113 Z2536 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4428,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1765,Z5262,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6744,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z738 15),Z4502,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1886,Z5310,Z1886,Z1886⟩,⟨(R Z2778 u38 38),(R (R Z6793 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u100 Z180 100),Z3793,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z964,Z4750,Z964,Z964⟩,⟨(R u44 Z2140 44),Z5725,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2988 u26 26),(R (R Z7082 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z377 u24 24),Z4038,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1254,Z4935,Z1254,Z1254⟩,⟨Z2347,(R (R Z6116 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4232,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1478 94),(R Z5085 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2576 113),(R Z6404 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3318,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z759 15),Z4550,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z5371 u86 86),(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6827 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z995 u24 24),(R Z4784 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2156,Z5826,Z2156,Z2156⟩,⟨Z3008,(R Z7131 u98 98),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4960,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2384,(R Z6196 u98 98),Z2384,Z2384⟩,⟨Z3211,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4284 u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5181,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2636 113),(R Z6548 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R Z7596 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z810 u112 112),Z4661,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z2027 u104 104),Z5432,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2883 u24 24),(R Z6910 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3884,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1046,Z4857,Z1046,Z1046⟩,⟨(R u44 Z2199 44),Z5958,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3051 127),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4126 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1356,Z5009,Z1356,Z1356⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4328,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5220,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2685 100),Z6718,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3458,(R (R Z7750 u98 98) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z147,Z3733,Z147,Z147⟩,⟨(R Z889 u26 26),Z4724,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2115,Z5600,Z2115,Z2115⟩,⟨(R u49 Z2932 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3988 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4909,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6008,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R Z3118 u108 108),(R Z7237 u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u90 Z505 90),Z4184,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1403,Z5050,Z1403,Z1403⟩,⟨Z2541,(R (R Z6366 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4446,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1789 u36 36),Z5285,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),Z6751,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),Z4522,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),(R Z5324 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,(R (R Z6798 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z184,Z3810,Z184,Z184⟩,⟨Z969,Z4761,Z969,Z969⟩,⟨Z2144,Z5733,Z2144,Z2144⟩,⟨Z2992,(R (R Z7087 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z390,Z4046,Z390,Z390⟩,⟨(R Z1260 u26 26),(R Z4940 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 Z2352 48),(R Z6132 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3166 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,Z4248,Z567,Z567⟩,⟨(R u94 Z1482 94),Z5116,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),(R Z6424 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R (R Z7555 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z4628,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z5395 u86 86),(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u127 Z2847 127),(R Z6847 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1012,(R Z4792 u86 86),Z1012,Z1012⟩,⟨Z2181,Z5840,Z2181,Z2181⟩,⟨Z3012,(R Z7181 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),Z4092,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1323 90),Z4983,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2397 u112 112),Z6210,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u94 Z3218 94),(R (R Z7409 u24 24) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z618,(R Z4292 u86 86),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5193 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),Z6600,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3397,(R (R Z7646 u92 92) u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4672,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u48 Z2039 48),Z5457,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2896,(R (R Z6932 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z284,Z3907,Z284,Z284⟩,⟨Z1065,Z4883,Z1065,Z1065⟩,⟨(R Z2237 u108 108),Z5970,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4138,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1366,Z5030,Z1366,Z1366⟩,⟨(R u113 Z2528 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z4348,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5244,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2690 100),Z6727,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3464,(R Z7766 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z158,Z3746,Z158,Z158⟩,⟨Z917,Z4732,Z917,Z917⟩,⟨Z2122,Z5607,Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6969,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4002,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),Z4916,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2317 u47 47),Z6044,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7276 u104 104),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4190 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1413,Z5060,Z1413,Z1413⟩,⟨(R u49 Z2545 49),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z710,Z4460,Z710,Z710⟩,⟨(R u100 Z1799 100),Z5290,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),Z6760,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u94 Z716 94),Z4482,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z5296,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨Z2762,Z6775,Z2762,Z2762⟩⟩,⟨⟨(R Z166 u36 36),Z3762,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z948,Z4739,Z948,Z948⟩,⟨Z2133,Z5646,Z2133,Z2133⟩,⟨(R u113 Z2958 113),(R (R Z7039 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),Z4924,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2328,Z6080,Z2328,Z2328⟩,⟨(R u63 Z3136 63),Z7294,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4206,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,(R Z5073 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),Z4532,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,(R Z5349 u86 86),Z1913,Z1913⟩,⟨Z2806,(R (R Z6805 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z978,Z4776,Z978,Z978⟩,⟨(R u44 Z2149 44),Z5745,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z3001 90),(R (R Z7094 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4057 u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R Z4947 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u48 Z2364 48),Z6176,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3198,(R Z7341 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u44 Z581 44),(R Z4266 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5167,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2622 113),(R Z6460 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3351,(R (R Z7565 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4642,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z2001 u47 47),(R Z5405 u86 86),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,(R Z6889 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R (R Z1021 u88 88) u92 92),Z4806,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5846,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u63 Z3030 63),(R Z7190 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,⟨(R u90 Z1334 90),Z4990,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u48 (R u44 Z2471 44) 48),(R (R Z6238 u24 24) u88 88),(R u48 (R u44 Z2471 44) 48),(R u48 (R u44 Z2471 44) 48)⟩,⟨(R u94 Z3223 94),(R Z7449 u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4306 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1606,(R Z5202 u86 86),Z1606,Z1606⟩,⟨Z2678,Z6668,Z2678,Z2678⟩,⟨Z3418,(R Z7656 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4688,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,Z5491,Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u104 104),Z6944,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z300,Z3974,Z300,Z300⟩,⟨(R Z1074 u86 86),Z4892,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z5982 u92 92),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u44 Z3085 44),(R Z7215 u92 92),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z498,Z4164,Z498,Z498⟩,⟨(R Z1390 u92 92),Z5039,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2533 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,Z4366,Z693,Z693⟩,⟨(R (R Z1735 u36 36) u38 38),Z5256,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,Z6735,Z2700,Z2700⟩,⟨Z3491,Z7842,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z728 15),Z4490,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5302,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨Z2771,(R Z6786 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z175,Z3767,Z175,Z175⟩,⟨Z952,Z4745,Z952,Z952⟩,⟨(R u44 Z2137 44),Z5690,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2976,(R (R Z7054 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z357,Z4028,Z357,Z357⟩,⟨Z1181,Z4931,Z1181,Z1181⟩,⟨Z2343,Z6104,Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4226,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1469 u30 30),(R Z5081 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2571 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3299 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨(R u79 Z755 79),Z4544,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1960 102),(R Z5365 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2824 63),(R (R Z6819 u92 92) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3830,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z985,Z4781,Z985,Z985⟩,⟨Z2153,Z5818,Z2153,Z2153⟩,⟨Z3005,(R (R Z7111 u92 92) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),Z4062,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1277,Z4953,Z1277,Z1277⟩,⟨Z2381,Z6184,Z2381,Z2381⟩,⟨(R Z3202 u30 30),(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z602,(R Z4271 u86 86),Z602,Z602⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5175,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2633 113),(R Z6492 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R Z7572 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z789 79),Z4652,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2019,(R Z5415 u86 86),Z2019,Z2019⟩,⟨Z2880,Z6904,Z2880,Z2880⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨Z1031,Z4851,Z1031,Z1031⟩,⟨(R u44 Z2193 44),Z5860,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3045 127),Z7198,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4116,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1344,Z5004,Z1344,Z1344⟩,⟨(R u49 Z2513 49),(R Z6256 u98 98),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4318,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1648 94),(R Z5207 u86 86),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2682,Z6713,Z2682,Z2682⟩,⟨Z3452,(R Z7685 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3706,Z139,Z139⟩,⟨(R Z885 u26 26),Z4702,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2110,Z5587,Z2110,Z2110⟩,⟨(R u49 Z2921 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3982,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1086,(R Z4905 u86 86),Z1086,Z1086⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5998,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3093,(R (R Z7231 u92 92) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u90 Z502 90),Z4178,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1400,Z5045,Z1400,Z1400⟩,⟨(R u113 Z2537 113),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4438,Z702,Z702⟩,⟨(R Z1786 u36 36),Z5265,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),Z6746,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u15 Z741 15) u47 47),Z4506,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1894 u38 38),Z5311,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2781,Z2781⟩⟩,⟨⟨Z181,Z3794,Z181,Z181⟩,⟨Z965,Z4751,Z965,Z965⟩,⟨Z2141,Z5729,Z2141,Z2141⟩,⟨(R Z2989 u26 26),(R (R (R Z7083 u24 24) u88 88) u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z378 u24 24),Z4040,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1256 u26 26),Z4936,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2348,Z6118,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4234,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1479 94),(R Z5086 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2593 u98 98),(R Z6412 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3320,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4552,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z5372 u86 86),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6841 u98 98) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z999,(R Z4786 u86 86),Z999,Z999⟩,⟨Z2168,Z5835,Z2168,Z2168⟩,⟨(R u90 Z3009 90),Z7159,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4078,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4964,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u102 Z2391 102),Z6200,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u94 Z3212 94),(R (R Z7405 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4286 u86 86),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5185,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R Z6566 u98 98),Z2647,Z2647⟩,⟨Z3380,Z7604,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z811,Z4662,Z811,Z811⟩,⟨(R Z2028 u104 104),Z5436,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2884 u24 24),Z6917,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨Z1048,Z4876,Z1048,Z1048⟩,⟨Z2229,Z5960,Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z486,(R Z4127 u86 86),Z486,Z486⟩,⟨Z1357,Z5010,Z1357,Z1357⟩,⟨(R u113 Z2525 113),Z6284,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4338,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2687 100),(R Z6719 u92 92),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3460,(R Z7755 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3735,Z152,Z152⟩,⟨(R u90 Z904 90),Z4726,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2116,Z5601,Z2116,Z2116⟩,⟨(R u113 Z2940 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3990,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4910,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2300,Z6022,Z2300,Z2300⟩,⟨(R Z3119 u92 92),(R Z7254 u98 98),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z507,Z4186,Z507,Z507⟩,⟨Z1404,Z5054,Z1404,Z1404⟩,⟨(R u49 Z2542 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z706,Z4448,Z706,Z706⟩,⟨(R u100 Z1796 100),Z5286,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),(R Z6752 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z745 79),Z4524,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),(R Z5325 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u100 Z185 100),Z3811,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z970,Z4765,Z970,Z970⟩,⟨Z2145,Z5735,Z2145,Z2145⟩,⟨Z2994,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2994,Z2994⟩⟩,⟨⟨(R Z400 u88 88),Z4048,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1262 90),(R Z4941 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2355,Z6136,Z2355,Z2355⟩,⟨Z3175,(R (R Z7319 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u44 Z569 44),Z4250,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1499,Z5125,Z1499,Z1499⟩,⟨(R u49 Z2608 49),Z6428,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,(R (R Z7556 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z764 15),Z4630,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R Z5397 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6867 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4793 u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5841,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3018,Z7182,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4094,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),Z4984,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6212,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3219 94),(R (R Z7410 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4294 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5195 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),Z6608,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3399,(R (R Z7648 u92 92) u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2040,Z5462,Z2040,Z2040⟩,⟨(R Z2906 u104 104),Z6933,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u102 Z286 102),(R Z3911 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1069,Z4884,Z1069,Z1069⟩,⟨(R Z2238 u108 108),(R (R Z5974 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7211 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z492,Z4142,Z492,Z492⟩,⟨Z1381,Z5033,Z1381,Z1381⟩,⟨(R u113 Z2529 113),Z6300,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,Z4350,Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5245,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2691,Z6730,Z2691,Z2691⟩,⟨Z3465,(R Z7767 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z162,Z3756,Z162,Z162⟩,⟨Z922,Z4734,Z922,Z922⟩,⟨Z2125,Z5625,Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6980 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4004,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),Z4918,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2318 u47 47),(R (R Z6046 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R (R Z3123 u92 92) u108 108),Z7289,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4191 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,Z5062,Z1414,Z1414⟩,⟨(R u49 Z2546 49),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u94 Z711 94),Z4464,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u100 Z1800 100),Z5291,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),Z6762,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3528⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37411 ok37411)
