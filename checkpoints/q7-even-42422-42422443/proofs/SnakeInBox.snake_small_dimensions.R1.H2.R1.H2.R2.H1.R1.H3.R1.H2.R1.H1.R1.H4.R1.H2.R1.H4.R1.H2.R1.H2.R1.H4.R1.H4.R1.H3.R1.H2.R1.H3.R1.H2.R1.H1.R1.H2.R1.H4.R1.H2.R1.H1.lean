import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s25999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 352291) (lf 138546787385384) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 119853210615892) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194319) (lf 990866690986704904) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3228021) (lf 5033271307) (lf 5033271307)) (node (lf 92487031319406406334308386) (lf 810743596075876398) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 999917328870719638) (lf 891789698409218060) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1135041812513980596) (lf 9003074034455920082956) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187977) (lf 1134986279256752144) (lf 1187977) (lf 1187977)) (node (lf 106115288719541) (lf 1116991671688233012) (lf 106115288719541) (lf 106115288719541)) (node (lf 16913244378) (lf 1062972119015325738) (lf 16913244378) (lf 16913244378)) (node (lf 141304224719069) (lf 8560118005998136262698) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 85768350105628) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 1116998268757901376) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 1099000918718709842) (lf 66527500754985) (lf 66527500754985)) (lf 3408145))) (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 100067236438150) (lf 1116992771199516716) (lf 100067236438150) (lf 100067236438150)) (node (lf 16107815112) (lf 1135026961187078234) (lf 16107815112) (lf 16107815112)) (node (lf 132507192107241) (lf 6124985642184786214924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740152582155) (lf 3506559) (lf 24740152582155) (lf 24740152582155)) (node (lf 64325524299827) (lf 1116988373153251374) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967241) (lf 765693306889125908) (lf 8120967241) (lf 8120967241)) (node (lf 8121131113) (lf 7453286327881157722132) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013756563) (lf 85767007600668) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 100062001266742) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 1004411580903374904) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 8707854092572713254962) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 6442811432) (lf 121506572230797) (lf 121506572230797)) (node (lf 118211393167559) (lf 109957605916744) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080992019110461640) (lf 6567671468958578475016) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522845))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 102266259726474) (lf 1116998268757737516) (lf 102266259726474) (lf 102266259726474)) (node (lf 12470512453668972421138) (lf 1004400582565707784) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 111830139851395719213236274) (lf 6567806579146423091212) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1140973579) (lf 79169937801232) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 864790089602433076) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 990873288258060308) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186360) (lf 1062930883168141332) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 810733704834072708) (lf 7084387479601361141788) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860061) (lf 900822185693216826) (lf 68723570860061) (lf 68723570860061)) (node (lf 860261) (lf 129749620613180) (lf 860261) (lf 860261)) (node (lf 8658067569) (lf 9003074058645175894072) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 100061195714600) (lf 188431) (lf 188431)) (node (lf 598025) (lf 117653516222540) (lf 598025) (lf 598025)) (node (lf 16846250187) (lf 7453151213295266594824) (lf 16846250187) (lf 16846250187)) (lf 3359023))) (node (node (node (lf 1140924421) (lf 3260777) (lf 1140924421) (lf 1140924421)) (node (lf 11745419407) (lf 119852807913516) (lf 11745419407) (lf 11745419407)) (node (lf 6241820693) (lf 1062924286098661384) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389332) (lf 891789696731414540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 18143082815497) (lf 9297969740255699828752) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 1116991671688069172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 122606687060006) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 9003074038853966594068) (lf 2072701) (lf 2072701))) (node (node (lf 466965) (lf 900805692481929244) (lf 466965) (lf 466965)) (node (lf 516151) (lf 900825484228100160) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 990902975072010314) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 9003074068540780544074) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627507527822) (lf 131948912148520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 1135043453861691468) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 9002776794681489833992) (lf 139104396091621) (lf 139104396091621)) (lf 3440955)))) (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 1867956) (lf 95663954444332) (lf 1867956) (lf 1867956)) (node (lf 12322920488879339913230) (lf 131948912312404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 8560181037701221892104) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 3252619) (lf 5033517067) (lf 5033517067)) (node (lf 100617462112403) (lf 819750796135940142) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510272597) (lf 945832893937762316) (lf 6510272597) (lf 6510272597)) (node (lf 16712130803) (lf 747678906030800916) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 1116971880478933008) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897460) (lf 9298276004821570879540) (lf 105565532897460) (lf 105565532897460)) (node (lf 138553297944732) (lf 122607492366386) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609606975724) (lf 1098971775351881770) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18143888187405) (lf 963856088607408156) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221260487196744) (lf 9298140903429819285568) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 108807751488355205487820872) (lf 1062972122370768988) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522833))) (node (node (node (lf 106501) (lf 3277139) (lf 106501) (lf 106501)) (node (lf 31338833174537) (lf 927843783054671916) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 1135043453861691488) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 666609714691473420) (lf 16175177961) (lf 16175177961))) (node (node (lf 42334217707533) (lf 5100634147) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 9150666020136072118318) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900407449786155080) (lf 828743699524943892) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 113643749955258445950943288) (lf 828743699323617300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946329107) (lf 1080949679992438812) (lf 1946329107) (lf 1946329107)) (node (lf 1126004372998078634) (lf 1080963973644025910) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13060808272824844976162) (lf 1004418177973239864) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105567) (lf 9003074055346641010738) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 95663149137960) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489772093634) (lf 8043744296414825070664) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227)) (lf 3490079))) (node (node (node (lf 79187223900077411688054791) (lf 3473761) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 33538124898317) (lf 963880277192015916) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089988771729391762) (lf 105012487749640) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 6789203536828359393292) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 900799095143497744) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 864790090944610356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1062954525352886292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 9002902902068126203924) (lf 8389615675) (lf 8389615675))) (node (node (lf 712727) (lf 837755299040804892) (lf 712727) (lf 712727)) (node (lf 35738221912093) (lf 1116994970222952506) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 909835982755938374) (lf 15906709733) (lf 15906709733)) (node (lf 8658034785) (lf 1044946171204288572) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 102260219002920) (lf 1319063) (lf 1319063)) (node (lf 13490512009) (lf 136347495596108) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712141) (lf 8707529810309797806088) (lf 62129722712141) (lf 62129722712141)) (lf 3506479))) (node (node (node (lf 40134926016521) (lf 3260781) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174817455) (lf 138546787287084) (lf 16174817455) (lf 16174817455)) (node (lf 7852499029) (lf 1004384090159480844) (lf 7852499029) (lf 7852499029)) (node (lf 112434676543674628493180980) (lf 1062926485121630220) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971784712) (lf 864770299735310352) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4362543159) (lf 963869282075836468) (lf 4362543159) (lf 4362543159)) (node (lf 53332555767837) (lf 990883183862710310) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 9002812839971183280166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428900450144256008) (lf 9298059818845317169180) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1564855) (lf 9298059838636526469184) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 1044957722653294666) (lf 15638257863) (lf 15638257863)) (lf 3285391)) (node (node (lf 6509830173) (lf 113256140750888) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 1135020364117213262) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168874) (lf 8117369107938839773192) (lf 138554573168874) (lf 138554573168874)) (lf 3326269)))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 98961147199532) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 1135039055815114836) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 9002920909869565952008) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177462849682) (lf 95663149383726) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 712777) (lf 1044912086343999500) (lf 712777) (lf 712777)) (node (lf 16577880279) (lf 6789167512429386874900) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 85767007567900) (lf 5570453523) (lf 5570453523)) (node (lf 136352328261812) (lf 864791189650931766) (lf 136352328261812) (lf 136352328261812)) (node (lf 778331) (lf 990889780932476978) (lf 778331) (lf 778331)) (node (lf 1153060609204256988) (lf 828760191998033970) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51131384569877) (lf 1134992876326617116) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 9298239982621621616704) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 1062977070374420584) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3293461))) (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 1333122668064743432) (lf 1116994970222805036) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 63227623530515) (lf 630578720997998600) (lf 63227623530515) (lf 63227623530515)) (node (lf 1974505) (lf 8707529812508821061644) (lf 1974505) (lf 1974505))) (node (node (lf 81000834017453136196747268) (lf 702640709391581200) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148170901) (lf 7896026217641687826484) (lf 12148170901) (lf 12148170901)) (node (lf 51133398212635) (lf 105013293056020) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283625) (lf 8117396136133673811988) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5704687637) (lf 6862999529118679597084) (lf 5704687637) (lf 5704687637)) (node (lf 35738222026797) (lf 9298276005921082507318) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 1099000916973879352) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 1062950674377441336) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084556) (lf 98961147199528) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 1080973869248675912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 8707493781512778776584) (lf 8255266891) (lf 8255266891)) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 1351139264859291660) (lf 113254932774956) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 7852433491) (lf 1004411577682149384) (lf 7852433491) (lf 7852433491)) (node (lf 16846315699) (lf 9002812825677532119052) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 1116971880478507024) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 900818887158333492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1099000914557960212) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 9002920916466635718676) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 7379562406379015110684) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810925) (lf 1135009369000935482) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941733) (lf 1004423676470984774) (lf 1941733) (lf 1941733)) (node (lf 8657838145) (lf 1062970465587003452) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 105558753935400) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1117010363385823308) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 6789167505832317108232) (lf 68727060930637) (lf 68727060930637)) (lf 3309875))) (node (node (node (lf 900799099506311300) (lf 3408241) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107700398) (lf 1135026961187029036) (lf 16107700398) (lf 16107700398)) (node (lf 1761367) (lf 765688908842614796) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 8560199054298754662412) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956873) (lf 79170474967056) (lf 9731956873) (lf 9731956873)) (node (lf 8120639543) (lf 1116991671688134708) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556749) (lf 1062954526560845862) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658419804) (lf 1062940778772791334) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 1080949679992700956) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 1080969471202000960) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959)) (lf 3350935)) (node (node (lf 4362346513) (lf 131948912214056) (lf 4362346513) (lf 4362346513)) (node (lf 7315497035) (lf 1080977167783559246) (lf 7315497035) (lf 7315497035)) (node (lf 7584211051) (lf 7453313342881852227592) (lf 7584211051) (lf 7584211051)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1135006070465789996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174932169) (lf 1117010363385905238) (lf 16174932169) (lf 16174932169)) (node (lf 1657386792662171752) (lf 9003001974662858768392) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286643) (lf 9150512897748741242926) (lf 33538930286643) (lf 33538930286643)) (node (lf 794709) (lf 1098955282677751820) (lf 794709) (lf 794709)) (node (lf 9150697582724241866934) (lf 8560054943508725055508) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 819740897712635932) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 100062001201206) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 1062972119552196658) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 1062947375842558002) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663780156267462668) (lf 105557411594280) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027664488512367419398) (lf 1135017065582264392) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136904835899593) (lf 1099008066416705644) (lf 136904835899593) (lf 136904835899593)) (lf 3391773))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 927847081589604396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512453668972429395) (lf 747672311309844488) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679219) (lf 747674507984289804) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571798154) (lf 702640712344371216) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443187381) (lf 837768491838160948) (lf 16443187381) (lf 16443187381)) (node (lf 121510733439131) (lf 1004411578487455764) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 891794094777925652) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 810733704834072708) (lf 8855247889082935050268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504349) (lf 864793389479493690) (lf 33539064504349) (lf 33539064504349)) (node (lf 1089999768121016514) (lf 120952655151164) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2023615) (lf 8707809059874974351416) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 1116991671687872552) (lf 270351) (lf 270351)) (node (lf 4899528713) (lf 113255335444556) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 6567707497755597504520) (lf 15906726091) (lf 15906726091)) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 138546787221548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933397) (lf 990866691188293640) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867093) (lf 8117396131735627300876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 7896017190651223769104) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 927840484519936052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004400584578973734) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 8707854076080038838292) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214764553) (lf 864776896805077020) (lf 2214764553) (lf 2214764553)) (node (lf 95509714830349899919687724) (lf 1116994970223116346) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7986815079) (lf 1098987168514957382) (lf 7986815079) (lf 7986815079)) (node (lf 17249018097) (lf 8707908146763358076998) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 963880277192015912) (lf 1237135) (lf 1237135)) (node (lf 12175256455500821782538) (lf 136347495694412) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 110016824881924623630630988) (lf 7748398197666958622728) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3424567))) (node (node (node (lf 109960827576452) (lf 3506545) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466419) (lf 1117024657037197356) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 828739303625916428) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 8560280119092047478796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805715085) (lf 963849490866536464) (lf 10805715085) (lf 10805715085)) (node (lf 4362543145) (lf 9150548929844295155764) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715726983244) (lf 122606955495466) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067245805) (lf 801734196187250730) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 927827291588378652) (lf 14698127515) (lf 14698127515)) (node (lf 12953526433) (lf 963875879145603136) (lf 12953526433) (lf 12953526433)) (node (lf 1908841) (lf 1044957723190165586) (lf 1908841) (lf 1908841)) (lf 3293449)) (node (node (lf 12953329821) (lf 119853210615848) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710733) (lf 117654187327572) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927727) (lf 9002839845076273135624) (lf 7449927727) (lf 7449927727)) (lf 3178821))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 417827) (lf 1135039055815114792) (lf 417827) (lf 417827)) (node (lf 12249124504285601153036) (lf 1080983764853276756) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194287) (lf 1044909887320457224) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 7896017207143898185774) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 1004411577950584844) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982748852) (lf 6272640663966070390804) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1319057) (lf 963849491537641488) (lf 1319057) (lf 1319057)) (node (lf 136901614297269) (lf 1135006070466150452) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832844956) (lf 1098971775352168490) (lf 14832844956) (lf 14832844956)) (node (lf 141304224653533) (lf 8707691958588081111082) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618171440365453450) (lf 1080949679992766492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 1135012667535818816) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 1044956066809110620) (lf 66528037642313) (lf 66528037642313)) (lf 3440913))) (node (node (node (lf 1409359877) (lf 3162451) (lf 1409359877) (lf 1409359877)) (node (lf 126456052433063) (lf 864793387331960876) (lf 126456052433063) (lf 126456052433063)) (node (lf 13826064528) (lf 9298276025712291807322) (lf 13826064528) (lf 13826064528)) (node (lf 16175194349) (lf 6272559594774731063308) (lf 16175194349) (lf 16175194349))) (node (node (lf 42332338626571) (lf 3539327) (lf 42332338626571) (lf 42332338626571)) (node (lf 64324987412501) (lf 1135002771931168814) (lf 64324987412501) (lf 64324987412501)) (node (lf 794697) (lf 1004396185324437524) (lf 794697) (lf 794697)) (node (lf 66528306077753) (lf 8560090972305744085012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161240211) (lf 927827290380140572) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 1116992771199762486) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 909828286174543928) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 9003001997752602951730) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 131948911886376) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023060679) (lf 1080973869248577608) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 6789032397843495747592) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 128655344124075) (lf 1135012667535654956) (lf 128655344124075) (lf 128655344124075)) (node (lf 120410953375891) (lf 828737104602660872) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 6789167508031340363788) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 79170474672144) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796967) (lf 7600923348458071916596) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 1004423673115541524) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153058410180968632) (lf 1098959680723976212) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 98966516703364) (lf 7379535384781250838556) (lf 98966516703364) (lf 98966516703364)) (node (lf 35738221977645) (lf 9298059835337991585850) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852630117) (lf 129757338239036) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 1044943972181000252) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 100062001020968) (lf 778255) (lf 778255)) (node (lf 7047028745) (lf 119852807913548) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 7748299118475156291592) (lf 16846250155) (lf 16846250155)) (lf 3408175))) (node (node (node (lf 2751537157) (lf 3309929) (lf 2751537157) (lf 2751537157)) (node (lf 16040452263) (lf 6443139116) (lf 16040452263) (lf 16040452263)) (node (lf 958549) (lf 1098953083654496264) (lf 958549) (lf 958549)) (node (lf 112434676557187077582389300) (lf 909804095509331980) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10035172900632860393480) (lf 819734302656217104) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515577) (lf 1135006070465986612) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1004411579695415334) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 765703200144965670) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270345) (lf 900805693018800156) (lf 270345) (lf 270345)) (node (lf 516143) (lf 7896107289032050409536) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 1004423676739420234) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 9003002015344788996178) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 136347495530536) (lf 270365) (lf 270365)) (node (lf 120410416439435) (lf 963883575726997582) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 801715504489578504) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 1867908) (lf 819754091852234796) (lf 1867908) (lf 1867908)) (node (lf 100949364644899552838074382) (lf 136347495694420) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 8707754990291166740488) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 133603213615283) (lf 837765193840148526) (lf 133603213615283) (lf 133603213615283)) (node (lf 712789) (lf 1004418175020449804) (lf 712789) (lf 712789)) (node (lf 16712130791) (lf 8707610881700160389140) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 85764860084252) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780468) (lf 837769592691966006) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16913244316) (lf 1004411580500721714) (lf 16913244316) (lf 16913244316)) (node (lf 1153060609606975708) (lf 8560181056392919564330) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129505521677) (lf 981870487116922908) (lf 51129505521677) (lf 51129505521677)) (node (lf 1459221259950292996) (lf 1080969471202164800) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 108807456308923179341512744) (lf 1098999263142862940) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522835))) (node (node (node (lf 172037) (lf 3178841) (lf 172037) (lf 172037)) (node (lf 57728185999399) (lf 102260219002924) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618231379) (lf 9298276037806919712880) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 7453151215494289850380) (lf 16175177961) (lf 16175177961))) (node (node (lf 42334217805837) (lf 5637767203) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299797) (lf 7084369478396991160372) (lf 64325524299797) (lf 64325524299797)) (node (lf 1794139) (lf 828743701672427540) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 7305739396888977145876) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3556941843) (lf 1116978477548273692) (lf 3556941843) (lf 3556941843)) (node (lf 1126004372998078618) (lf 1116992771199860790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 990893079467360312) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 909828284765143096) (lf 2105535) (lf 2105535))) (node (node (lf 720662262378037388) (lf 95663954444328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7896134315035445444742) (lf 963880277863219272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 7748263089678137262088) (lf 7449976939) (lf 7449976939)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723179) (lf 109957605818412) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089990970752647314) (lf 74773166522376) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 801717703512834060) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 79169937834000) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 8855301945472603127860) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1062930883168428052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 8117477200926966628372) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 8855274910680699322396) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311917) (lf 1135009369000869946) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 945864779774967878) (lf 16443580645) (lf 16443580645)) (node (lf 8658034753) (lf 1062960569982206012) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 102261024309288) (lf 1319055) (lf 1319055)) (node (lf 128106595147913) (lf 138546787287116) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712109) (lf 9002677715489687502856) (lf 62129722712109) (lf 62129722712109)) (lf 3162419))) (node (node (node (lf 4899282953) (lf 3309933) (lf 4899282953) (lf 4899282953)) (node (lf 16174669969) (lf 117654187327532) (lf 16174669969) (lf 16174669969)) (node (lf 6241820693) (lf 860278797688422412) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187076642734132) (lf 1098955282677465100) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1224996691971768328) (lf 900799095412162576) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023607) (lf 981883680853753908) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057741) (lf 1004423674323501094) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 828753594928267302) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 85767544733724) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 105558754033728) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 1062960569982378058) (lf 15638257831) (lf 15638257831)) (lf 3293443)) (node (node (lf 270353) (lf 117653516222504) (lf 270353) (lf 270353)) (node (lf 1053962173196812426) (lf 8043744299713359953998) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554371817700) (lf 8707664918298619166728) (lf 138554371817700) (lf 138554371817700)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 98961684070444) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714439) (lf 1135043453861691476) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946281) (lf 8707809033486695284744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376486105234) (lf 95663954690094) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 991319) (lf 1044957718492545036) (lf 991319) (lf 991319)) (node (lf 16577781975) (lf 765693304540315668) (lf 16577781975) (lf 16577781975))) (node (node (lf 82814444134824463330082835) (lf 85767544438812) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1531963) (lf 864791190456238134) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 1004423675128807474) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 8707691962986127622194) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 9150666010240467468316) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687899719) (lf 109956800544840) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 1099005860212703327) (lf 136905372803303) (lf 136905372803303)) (lf 3326229))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1135009369000722476) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 1004379691844468744) (lf 63228026216531) (lf 63228026216531)) (node (lf 2105585) (lf 9002677717688710758412) (lf 2105585) (lf 2105585))) (node (node (lf 702640716170477700) (lf 6641530507245635469328) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443154611) (lf 8043600170231632674868) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825608357357961242) (lf 81370236289044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 8560117993903508357140) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980840616371454885892) (lf 7084360458003596869660) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026781) (lf 7379562422871689527354) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 111057050353724) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 1098979471933276216) (lf 2056383) (lf 2056383))) (node (node (lf 990878240020267148) (lf 98961684070440) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 1117002666804510792) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 9002641686692668473352) (lf 7181262891) (lf 7181262891)) (lf 3522857))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865949196) (lf 5637767212) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 6241820755) (lf 909801897895477256) (lf 6241820755) (lf 6241820755)) (node (lf 16309182643) (lf 828739301277106188) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 783705505637187600) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 900818887963639860) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 860280998456541222) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599003) (lf 8117513229723985657876) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 864776895462899740) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 963872581281824826) (lf 68723570810909) (lf 68723570810909)) (node (lf 2007269) (lf 1044957722384859206) (lf 2007269) (lf 2007269)) (node (lf 17249050873) (lf 1062977062656868412) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 105559559241768) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 119853210615884) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 765686707470549000) (lf 68727060930605) (lf 68727060930605)) (lf 3326259))) (node (node (node (lf 900799099506311300) (lf 3441009) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107552912) (lf 131948912312364) (lf 16107552912) (lf 16107552912)) (node (lf 5839151175) (lf 801717705861644300) (lf 5839151175) (lf 5839151175)) (node (lf 139104933028069) (lf 8707773006888699510796) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187983) (lf 79171280273424) (lf 1187983) (lf 1187983)) (node (lf 4362543157) (lf 1135006070466052148) (lf 4362543157) (lf 4362543157)) (node (lf 51132995575837) (lf 1062972118746890278) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658419772) (lf 1098969576328626214) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 1116978477548535836) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 1116998268757835840) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 990907373118521426) (lf 16577781927) (lf 16577781927)) (lf 3424519)) (node (node (lf 6509830161) (lf 136347495596072) (lf 6509830161) (lf 6509830161)) (node (lf 5167996941) (lf 1117005965339394126) (lf 5167996941) (lf 5167996941)) (node (lf 7584211047) (lf 7748461248061741924360) (lf 7584211047) (lf 7584211047)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 864791188308672556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893181585) (lf 1135024762163822678) (lf 13893181585) (lf 13893181585)) (node (lf 1657395039200723052) (lf 8707908112678497615880) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 963865983540953134) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120868937) (lf 1099000914021089292) (lf 8120868937) (lf 8120868937)) (node (lf 2039929) (lf 8707628896098669903892) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 837755296490553372) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 1116992771199696950) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 1098983324385181746) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 1098976173398392882) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 109955994976296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736546106405347334) (lf 927851480038883400) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136905372803273) (lf 5460866824533992112136) (lf 136905372803273) (lf 136905372803273)) (lf 3440925))) (node (node (node (lf 1543577607) (lf 3178845) (lf 1543577607) (lf 1543577607)) (node (lf 90068884532266470469812234) (lf 105558753935404) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470404365078758055954) (lf 1004393985495842824) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7986896947) (lf 7453232280287582666764) (lf 7986896947) (lf 7986896947))) (node (node (lf 85771370446980) (lf 702640713149677584) (lf 85771370446980) (lf 85771370446980)) (node (lf 134702591025301) (lf 9150422829054728552500) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139083) (lf 909808494965243924) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 909808493555843092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85771907383428) (lf 9150395794262824747036) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860085) (lf 8855301948771138011194) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 122610311200828) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 9002956965054864048184) (lf 1958111) (lf 1958111))) (node (node (lf 778273) (lf 864791188308672552) (lf 778273) (lf 778273)) (node (lf 7047028807) (lf 981897974504865868) (lf 7047028807) (lf 7047028807)) (node (lf 15906726059) (lf 6789068426640514777096) (lf 15906726059) (lf 15906726059)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 113255335444524) (lf 11745452199) (lf 11745452199)) (node (lf 64327135158293) (lf 1004423672310235144) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 8560117989505461846028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892968591) (lf 810727104206766096) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 98961684267060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294605) (lf 860288695038050342) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846250203) (lf 9003001981259928535060) (lf 16846250203) (lf 16846250203))) (node (node (lf 270357) (lf 8855301932278463594524) (lf 270357) (lf 270357)) (node (lf 95509714816837451367415836) (lf 9150666026733141884986) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047274567) (lf 1099000917913403462) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 8560280153176907939914) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564823) (lf 109957605818408) (lf 1564823) (lf 1564823)) (node (lf 12175328513094859710474) (lf 138546787385420) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 110016382146554406048989228) (lf 8117333079141820743688) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473719))) (node (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 1135039055815114796) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 1004403881369075724) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 8707854071681992327180) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805715085) (lf 79171280338960) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023593) (lf 9150566944242804670516) (lf 66524816023593) (lf 66524816023593)) (node (lf 105180088500219139439820828) (lf 909820589593149482) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139105067245789) (lf 8707664936990316838954) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627475) (lf 9150512887853136592924) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 981890277923520576) (lf 17248559289) (lf 17248559289)) (node (lf 66528037642343) (lf 1062964968028889170) (lf 66528037642343) (lf 66528037642343)) (lf 3244301)) (node (node (lf 12953329809) (lf 1135026961187029032) (lf 12953329809) (lf 12953329809)) (node (lf 7315628109) (lf 1080981565829988436) (lf 7315628109) (lf 7315628109)) (node (lf 7449731119) (lf 891787497708158984) (lf 7449731119) (lf 7449731119)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 15369412741) (lf 900815587817930796) (lf 15369412741) (lf 15369412741)) (node (lf 1695823) (lf 1117012562409111636) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1062924286098374664) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885902347) (lf 3309941) (lf 2885902347) (lf 2885902347)) (node (lf 92487031319405306755432466) (lf 9150395804158429397038) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 909804096918732812) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 6567788569145960087572) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 9150548910053085855760) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 9150666023434607001652) (lf 136902151184567) (lf 136902151184567)) (node (lf 138553297944732) (lf 1099000916034355242) (lf 138553297944732) (lf 138553297944732)) (node (lf 139104664527069) (lf 9002839863767970807850) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 1116978477548601372) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 963875879816708160) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 1044957723861254236) (lf 66528037642281) (lf 66528037642281)) (lf 3457297))) (node (node (node (lf 73733) (lf 3195219) (lf 73733) (lf 73733)) (node (lf 126455515504774) (lf 900822184887795756) (lf 126455515504774) (lf 126455515504774)) (node (lf 16107815056) (lf 1117024657037197408) (lf 16107815056) (lf 16107815056)) (node (lf 16175194345) (lf 6567707499954620760076) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957921293) (lf 85764591607836) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286613) (lf 1080959575597514798) (lf 33538930286613) (lf 33538930286613)) (node (lf 991329) (lf 860285395295158292) (lf 991329) (lf 991329)) (node (lf 8121131065) (lf 8707664924895688933396) (lf 8121131065) (lf 8121131065))) (node (node (lf 14161436819) (lf 85767544471580) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 963870382258569270) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 1004413779926663224) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 8707908135768241799218) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 138546786959400) (lf 121506840682645) (lf 121506840682645)) (node (lf 118210990497927) (lf 1117002666804412488) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621465800) (lf 630578718649188360) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3408159))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 128654538793098) (lf 109956263641132) (lf 128654538793098) (lf 128654538793098)) (node (lf 1089990970954113218) (lf 1004403881100640264) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 8560054939110678544396) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 79171279978512) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 864790090139303988) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 1044916484390510612) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 8560181044298291658772) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 837755297698627612) (lf 1237015) (lf 1237015)) (node (lf 35738221977629) (lf 102260219150394) (lf 35738221977629) (lf 35738221977629)) (node (lf 893029) (lf 134148203995196) (lf 893029) (lf 893029)) (node (lf 8658067521) (lf 1062958370958917692) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 1116992771199516712) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047028745) (lf 6443139148) (lf 7047028745) (lf 7047028745)) (node (lf 15772246187) (lf 8117233999950018412552) (lf 15772246187) (lf 15772246187)) (lf 3440943))) (node (node (node (lf 2751602697) (lf 3178861) (lf 2751602697) (lf 2751602697)) (node (lf 8781505959233624260750) (lf 131948912214060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 696341) (lf 1099000913752653832) (lf 696341) (lf 696341)) (node (lf 112434676557187077582258228) (lf 990868890009960460) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1224988445433233416) (lf 837748701165731856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825655861) (lf 927840485727911988) (lf 3825655861) (lf 3825655861)) (node (lf 53332555767885) (lf 1004413778718703654) (lf 53332555767885) (lf 53332555767885)) (node (lf 70926889558125) (lf 8707628905994274553894) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 466977) (lf 8043681221830785957916) (lf 466977) (lf 466977)) (node (lf 1581247) (lf 900825485033406528) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 1044946177043005514) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 8707908158857985982556) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 138546787221544) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 113256140800078) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 7453286321284087955464) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522875)))) (node (node (node (node (lf 9518673074317735018500) (lf 3342663) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15302295684) (lf 837768490630152236) (lf 15302295684) (lf 15302295684)) (node (lf 13893198023) (lf 138546787385428) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 8560199052099731406856) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 837769598330101906) (lf 864786791604420654) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8120967255) (lf 990868890211549196) (lf 8120967255) (lf 8120967255)) (node (lf 16712130775) (lf 9002758786880050085908) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422740499) (lf 810733698323644444) (lf 3422740499) (lf 3422740499)) (node (lf 136351858475188) (lf 7379562420672666271798) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826911) (lf 909824987639660594) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 8707908131370195288106) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537050976269) (lf 9298140883638609985564) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487163908) (lf 1116998268757999680) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 108807751456828358694338600) (lf 1099000919389798492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3211609) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 102261024309292) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026200147) (lf 122610311200831) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 7748299120674179547148) (lf 17248952557) (lf 17248952557))) (node (node (lf 81000833945388945089052676) (lf 136347495530531) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337364) (lf 819754093328646196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 1004403881905946644) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 7453313349478921994260) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3557007381) (lf 1134992876326191132) (lf 3557007381) (lf 3557007381)) (node (lf 1126004372998013082) (lf 1135007169977778230) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 1004423675531460664) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 990893079265771576) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 819754091852234792) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 9150548940839411433544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 8117197971152999383048) (lf 7315742795) (lf 7315742795)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 1080973869248479276) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 122604673794056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 8560090967907697573900) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 79170474704912) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 9150449850652492824628) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1062972117538930708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 8560199058696801173524) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 9150422815860589019164) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 927843784262795322) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908965) (lf 1004418178912763974) (lf 1908965) (lf 1908965)) (node (lf 8657969249) (lf 1044950569250865212) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 900825483422728232) (lf 1564833) (lf 1564833)) (node (lf 15638012041) (lf 981902372551442508) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478765) (lf 747672308961034248) (lf 68726792478765) (lf 68726792478765)) (lf 3227955))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174817425) (lf 1117010363385823276) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045589) (lf 747674510333100044) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 8560181039900245147660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956877) (lf 900799095949033488) (lf 9731956877) (lf 9731956877)) (node (lf 3825655849) (lf 98962489638964) (lf 3825655849) (lf 3825655849)) (node (lf 53332555702301) (lf 1044940128051331110) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 990883183661121574) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 981870486714155036) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 981890277923455040) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1062972121162809418) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 532513) (lf 119852807913512) (lf 532513) (lf 532513)) (node (lf 8634058124478159274122) (lf 963883576398102606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554573168868) (lf 9002812823478508863496) (lf 138554573168868) (lf 138554573168868)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 98962489376812) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893165199) (lf 981902372954128470) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 9002956938666584981512) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322962) (lf 1116988373153185838) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510256201) (lf 1062926485121916940) (lf 6510256201) (lf 6510256201)) (node (lf 16577781943) (lf 7453250299084138692628) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 85768349745180) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 9150449851752004452406) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1044957721042681906) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 9002839868166017318962) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 9298275991627431346204) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834057990151) (lf 109957605851208) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835915977) (lf 1099005867393450088) (lf 136904835915977) (lf 136904835915977)) (lf 3424537))) (node (node (node (lf 1155205) (lf 3440987) (lf 1155205) (lf 1155205)) (node (lf 32438747504683) (lf 900825483422728236) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618214931) (lf 666607518017028104) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 6272640659568023879692) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 7084252365015470014480) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702322573461) (lf 9150404814656219037748) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439179) (lf 122605479100436) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 8707691946493453205524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99516339626131) (lf 810733700471226396) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311931) (lf 864793388137316410) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 122609103093820) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 8117477220718175928376) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489035404) (lf 963869282075574312) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 598087) (lf 1135017065582428232) (lf 598087) (lf 598087)) (node (lf 16040960235) (lf 6124985639985762959368) (lf 16040960235) (lf 16040960235)) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 6443073580) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 1004413776705437704) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 7453313345080875483148) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 7084360451406527102992) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 9150485879449511854132) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1004396186532397094) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 8707809040083765051412) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675913) (lf 7600923335263932383260) (lf 1543675913) (lf 1543675913)) (node (lf 68723570745373) (lf 981886979791339578) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 1062958370959122502) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 1099005860212703292) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 1116998268757737512) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 1135026961187029068) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722466349) (lf 7305676339897124077576) (lf 62129722466349) (lf 62129722466349)) (lf 3522869))) (node (node (node (lf 109960357789828) (lf 3457393) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281660560) (lf 136347495694380) (lf 131954281660560) (lf 131954281660560)) (node (lf 7986667603) (lf 1004400582834143244) (lf 7986667603) (lf 7986667603)) (node (lf 139104933028021) (lf 9002920912068589207564) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731940489) (lf 1116971880478769168) (lf 9731940489) (lf 9731940489)) (node (lf 3825639465) (lf 963869282746941492) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 1098983323579875366) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 9003074048749571244070) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 1134992876326453276) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 1135012667535753280) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 1004423677276291154) (lf 15503777959) (lf 15503777959)) (lf 3178761)) (node (node (lf 6510092321) (lf 138546787287080) (lf 6510092321) (lf 6510092321)) (node (lf 59929625469003) (lf 9150666037728258162766) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 8560117987306438590472) (lf 7584211023) (lf 7584211023)) (lf 3522881)))) (node (node (node (node (lf 873778601320824964) (lf 3359055) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 100617059360903) (lf 900819985864507436) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174932113) (lf 1080983764853325914) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723048) (lf 9003056017858387312648) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 981880382318870574) (lf 64325255864371) (lf 64325255864371)) (node (lf 696393) (lf 860278798225293332) (lf 696393) (lf 696393)) (node (lf 66528440393833) (lf 9002776801278559600660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013723795) (lf 864776894657429532) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 927841585239539766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 1099000916571226162) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 8707773027779420438578) (lf 974959) (lf 974959))) (node (node (lf 86322065875085) (lf 5100634152) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504451858438) (lf 963880277192114248) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9150666052579048063176) (lf 6124949611188743929864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473693))) (node (node (node (lf 2617319431) (lf 3244381) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 105559559241772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470512451469814947858) (lf 860280996443275272) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8255332403) (lf 8560036924712169029644) (lf 8255332403) (lf 8255332403))) (node (node (lf 85771571798148) (lf 9150287701274697891856) (lf 85771571798148) (lf 85771571798148)) (node (lf 16443154581) (lf 9297996781644673400884) (lf 16443154581) (lf 16443154581)) (node (lf 121510733373595) (lf 945837291984273428) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284664) (lf 990873288056471572) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 98966516703378) (lf 9297969746852769595420) (lf 98966516703378) (lf 98966516703378)) (node (lf 33539064438813) (lf 9150449853951027707962) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 127550328660028) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 8707854095871248138296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 900819985864507432) (lf 221199) (lf 221199)) (node (lf 57729259986953) (lf 113256140750924) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 666607515668217864) (lf 16040943819) (lf 16040943819)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 113256140750892) (lf 11745452175) (lf 11745452175)) (node (lf 761941) (lf 1044909887320743944) (lf 761941) (lf 761941)) (node (lf 66528305913909) (lf 8707691942095406694412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 8855247882485865283600) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 98962489573428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 1004403883113906214) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 8707908119275567382548) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825377289) (lf 9150449837458353291292) (lf 3825377289) (lf 3825377289)) (node (lf 532543) (lf 9298276008120105762874) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 945866978798223434) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 8707854105766852788298) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826967) (lf 5637767208) (lf 1826967) (lf 1826967)) (node (lf 12175328519691929477130) (lf 1117024657037197388) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 110016824868412175078228012) (lf 8560054936911655288840) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3359035))) (node (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 63225878470707) (lf 1135043453861691436) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 76972189777932) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863540) (lf 8707908114877520871436) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1187981) (lf 1080943082922999824) (lf 1187981) (lf 1187981)) (node (lf 8120705081) (lf 9298140896832749518900) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715324264476) (lf 1004418177033715754) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 139105067180253) (lf 9002812842170206535722) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698111123) (lf 963856087936303132) (lf 14698111123) (lf 14698111123)) (node (lf 17248559265) (lf 105559559405632) (lf 17248559265) (lf 17248559265)) (node (lf 62129454243881) (lf 1062972121699680338) (lf 62129454243881) (lf 62129454243881)) (lf 3326221)) (node (node (lf 105563922071696) (lf 131948912312360) (lf 105563922071696) (lf 105563922071696)) (node (lf 6241755149) (lf 1117010363385823316) (lf 6241755149) (lf 6241755149)) (node (lf 16175194347) (lf 909801896486076424) (lf 16175194347) (lf 16175194347)) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 1474692) (lf 95663149137964) (lf 1474692) (lf 1474692)) (node (lf 12322920488879339945998) (lf 1135026961187029076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 1098953083654209544) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033385995) (lf 3342709) (lf 5033385995) (lf 5033385995)) (node (lf 102816619602099) (lf 819750795330633774) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 1004413776973873164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 6789149498030877360148) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 981863890047156240) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184565) (lf 9298239976024551850036) (lf 136902151184565) (lf 136902151184565)) (node (lf 138553297944732) (lf 1004403883919212594) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345131228) (lf 1044928579018129450) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15944730714125) (lf 1134992876326518812) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704884297) (lf 981890278326222912) (lf 5704884297) (lf 5704884297)) (node (lf 62129453998121) (lf 1062970465587028060) (lf 62129453998121) (lf 62129453998121)) (lf 3490065))) (node (node (node (lf 1409392645) (lf 3227987) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375686) (lf 102259682132012) (lf 126456052375686) (lf 126456052375686)) (node (lf 16107765904) (lf 1135039055815114848) (lf 16107765904) (lf 16107765904)) (node (lf 1974511) (lf 6789068428839538032652) (lf 1974511) (lf 1974511))) (node (node (lf 42333143965709) (lf 85768349704220) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325524332597) (lf 1116988373153349678) (lf 64325524332597) (lf 64325524332597)) (node (lf 991305) (lf 1004400583371014164) (lf 991305) (lf 991305)) (node (lf 8121032761) (lf 9002812830075578630164) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 85768349777948) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 981884780768084022) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942187) (lf 945857083193573432) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 9003056040948131495986) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 927837185984806952) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 1135017065582329928) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621449416) (lf 7305541231908302716936) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473695))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 128655344099466) (lf 109956800512044) (lf 128655344099466) (lf 128655344099466)) (node (lf 981902380672499858) (lf 74771019038728) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 9002776796880513089548) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 1116971880478474256) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 7896071253637961613364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1044957719029415956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 8707754996888236507156) (lf 8389615707) (lf 8389615707))) (node (node (lf 450583) (lf 7600896313666168111132) (lf 450583) (lf 450583)) (node (lf 68723839311925) (lf 102261024456762) (lf 68723839311925) (lf 68723839311925)) (node (lf 958565) (lf 134155384815676) (lf 958565) (lf 958565)) (node (lf 8658034801) (lf 1098987168514752572) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 102259682132008) (lf 1319067) (lf 1319067)) (node (lf 15638012103) (lf 131948912214092) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8559955857719852957704) (lf 1941613) (lf 1941613)) (lf 3457327))) (node (node (node (lf 4899086345) (lf 3244397) (lf 4899086345) (lf 4899086345)) (node (lf 12953444497) (lf 136347495596076) (lf 12953444497) (lf 12953444497)) (node (lf 7852433429) (lf 666609717040283660) (lf 7852433429) (lf 7852433429)) (node (lf 112434528969722038816768052) (lf 1044912086343712780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971784716) (lf 7379562399781945344016) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558569) (lf 9150512901047276126260) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 1004418176765280294) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889361469) (lf 801731997163995174) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 466953) (lf 900805693824106524) (lf 466953) (lf 466953)) (node (lf 1564859) (lf 9150485886046581620800) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 1044946171204460618) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 9003074085033454960744) (lf 3260675) (lf 3260675))) (node (node (lf 4362346525) (lf 113255335444520) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 1117005965339295822) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302051044) (lf 7748434226463977652232) (lf 131957302051044) (lf 131957302051044)) (lf 3178813)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 15302295684) (lf 864790088797028396) (lf 15302295684) (lf 15302295684)) (node (lf 16040714443) (lf 1117024657037197396) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 8707773004689676255240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620331187) (lf 900815588623450158) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 794711) (lf 1004423672578670604) (lf 794711) (lf 794711)) (node (lf 16712130743) (lf 6567806583544469602324) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 864776894657396764) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261814) (lf 864791189114060854) (lf 136352328261814) (lf 136352328261814)) (node (lf 794719) (lf 1004418177570586674) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 9003074050948594499626) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237020685) (lf 1116978477548699676) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221260487196676) (lf 1135012667535917120) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 108807751488355205487591464) (lf 1062977062656868447) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3277145) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 1080966172666970156) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033483997203) (lf 127558314950719) (lf 50033483997203) (lf 50033483997203)) (node (lf 1974509) (lf 8559955859918876213260) (lf 1974509) (lf 1974509))) (node (node (lf 81000834017446539126980612) (lf 6443139107) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416622771) (lf 819754093865517108) (lf 12416622771) (lf 12416622771)) (node (lf 67626206978123) (lf 81368088805396) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 7748461254658811691028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704491029) (lf 783712102706954268) (lf 5704491029) (lf 5704491029)) (node (lf 35738222026805) (lf 9150666024534118629430) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990885) (lf 1044957721445335096) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 1044936275599523896) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084564) (lf 864790088797028392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 981894676372734024) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 8559919828922833928200) (lf 7315742763) (lf 7315742763)) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 1135017065582231596) (lf 59927477723149) (lf 59927477723149)) (node (lf 696403) (lf 891787499385962504) (lf 696403) (lf 696403)) (node (lf 16846315731) (lf 8707664920497642422284) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 79171280011280) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 9298023803242437673012) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1098983322371915796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 8707773011286746021908) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 9297996768450533867548) (lf 12282159239) (lf 12282159239)) (node (lf 33538661785629) (lf 102261024522298) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443613413) (lf 990900776048754758) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 1044956066809086012) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 105558217064488) (lf 1826977) (lf 1826977)) (node (lf 127556839325832) (lf 117654187327564) (lf 127556839325832) (lf 127556839325832)) (node (lf 59930564993069) (lf 6567806576947399835656) (lf 59930564993069) (lf 59930564993069)) (lf 3277107))) (node (node (node (lf 79174032212100) (lf 3375473) (lf 79174032212100) (lf 79174032212100)) (node (lf 12886327440) (lf 119853210615852) (lf 12886327440) (lf 12886327440)) (node (lf 7852433429) (lf 1004393985764278284) (lf 7852433429) (lf 7852433429)) (node (lf 136905641320629) (lf 8117477196528920117260) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956877) (lf 900799096754339856) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136297) (lf 1080962874132299828) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 1044957720237375526) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 1044926379994873894) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 85768350040092) (lf 3959644179) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 105559559340096) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 1098989367538212938) (lf 16040911015) (lf 16040911015)) (lf 3326211)) (node (node (lf 794657) (lf 6443139112) (lf 794657) (lf 794657)) (node (lf 6241755211) (lf 981897974907617358) (lf 6241755211) (lf 6241755211)) (node (lf 1957999) (lf 828737102253850632) (lf 1957999) (lf 1957999)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 56628540137479) (lf 1116991671687872556) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092016033906830) (lf 1080981565830070358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 8707854069482969071624) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 927837186387722286) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 1062972117002059788) (lf 8120967253) (lf 8120967253)) (node (lf 16577650871) (lf 8117333085738890510356) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 810733698323677212) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232307) (lf 100061195894838) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827035) (lf 1062947375842844722) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 1044932977064640562) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 100059182366760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504854519879) (lf 1080973869248512072) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803301) (lf 1099008059235991647) (lf 136905372803301) (lf 136905372803301)) (lf 3375389))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 105558217064492) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026183699) (lf 1004384089891045384) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 6789149493632830849036) (lf 7852679251) (lf 7852679251))) (node (node (lf 79174300680324) (lf 7379400270195359711248) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416622741) (lf 7084387492795500675124) (lf 12416622741) (lf 12416622741)) (node (lf 138003542139091) (lf 891794096455729172) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 9002839851673342902292) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 99516339626117) (lf 810733701276532764) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064504365) (lf 7600923351756606799930) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 122609640030268) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 8707773031077955321912) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 98962489376808) (lf 270363) (lf 270363)) (node (lf 7047028807) (lf 9298239987019668127816) (lf 7047028807) (lf 7047028807)) (node (lf 16846266603) (lf 6272559592575707807752) (lf 16846266603) (lf 16846266603)) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3260771) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 136347495530540) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433491) (lf 945830694914506760) (lf 7852433491) (lf 7852433491)) (node (lf 68727329415253) (lf 7748461250260765179916) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222791) (lf 810727103401459728) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 9298059832039456702516) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 860285396503117862) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 9002956945263654748180) (lf 16846315739) (lf 16846315739))) (node (node (lf 188437) (lf 864776895999770652) (lf 188437) (lf 188437)) (node (lf 95507501207548606221221916) (lf 9150566947541339553850) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449944167) (lf 1062972120894373958) (lf 7449944167) (lf 7449944167)) (node (lf 17249050817) (lf 1099008059235991612) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826971) (lf 109956800512040) (lf 1826971) (lf 1826971)) (node (lf 12175328519692063703115) (lf 131948912312396) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 68726792233005) (lf 7453250292487068925960) (lf 68726792233005) (lf 68726792233005)) (lf 3359031))) (node (node (node (lf 109960827576454) (lf 3482023) (lf 109960827576454) (lf 109960827576454)) (node (lf 16107700368) (lf 138546787385388) (lf 16107700368) (lf 16107700368)) (node (lf 65426781003799) (lf 828739301478432780) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641205941) (lf 9002956940865608237068) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731940489) (lf 927820694518611984) (lf 9731940489) (lf 9731940489)) (node (lf 8120639541) (lf 8855401024664405458996) (lf 8120639541) (lf 8120639541)) (node (lf 68725718491165) (lf 1099000915765919782) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672121417788) (lf 6789203553321033809962) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 927827290783072284) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 927847081992372288) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 1044950569250971730) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211529)) (node (node (lf 10805813393) (lf 117654187327528) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688525) (lf 981902372551442516) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 8707691939896383438856) (lf 7584210991) (lf 7584210991)) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 100062001020972) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174882961) (lf 1117012562409160794) (lf 16174882961) (lf 16174882961)) (node (lf 1657395039200706664) (lf 9003074032256896827400) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 95663954755630) (lf 33538661834773) (lf 33538661834773)) (node (lf 991317) (lf 860280997248581652) (lf 991317) (lf 991317)) (node (lf 70926621122665) (lf 801722101559345172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161207443) (lf 900805692213264412) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 963870381587464246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 122607895019576) (lf 843877) (lf 843877)) (node (lf 909407) (lf 9002920932959310135346) (lf 909407) (lf 909407))) (node (node (lf 121506572230805) (lf 5637505064) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511622) (lf 981894675970031688) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1117024664621465828) (lf 6272523563778688778248) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 1080969471201902636) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668838203410) (lf 860285394489851912) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7718199347) (lf 8707610877302113878028) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 79167790317584) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319124) (lf 7379562419573154644020) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 1004418175557320724) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933496) (lf 1044916484390223892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 98966046916740) (lf 819740899725983772) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860077) (lf 9298023806540972556346) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852597349) (lf 127558314950716) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 8707908139066776682552) (lf 8658067577) (lf 8658067577))) (node (node (lf 778267) (lf 100060658843688) (lf 778267) (lf 778267)) (node (lf 860233) (lf 1117005965339246668) (lf 860233) (lf 860233)) (node (lf 16040943787) (lf 7305577260705321746440) (lf 16040943787) (lf 16040943787)) (lf 3506477))) (node (node (node (lf 22541129293831) (lf 3211625) (lf 22541129293831) (lf 22541129293831)) (node (lf 16040452267) (lf 117653516222508) (lf 16040452267) (lf 16040452267)) (node (lf 7852499029) (lf 1044957718224109576) (lf 7852499029) (lf 7852499029)) (node (lf 68727329169461) (lf 9002839847275296391180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 9150395787665754980368) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 1080962874132234292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 105014501015590) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846119099) (lf 9003056024455457079316) (lf 16846119099) (lf 16846119099))) (node (node (lf 172041) (lf 9298023790048298139676) (lf 172041) (lf 172041)) (node (lf 516155) (lf 900825483691229248) (lf 516155) (lf 516155)) (node (lf 7449927719) (lf 1004418179181199434) (lf 7449927719) (lf 7449927719)) (node (lf 1157563659344281792) (lf 8707908148962381332554) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1826959) (lf 6443073576) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694858) (lf 1135039055815114828) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 139104396091627) (lf 8707628889501600137224) (lf 139104396091627) (lf 139104396091627)) (lf 3391803))) (node (node (node (lf 2885787659) (lf 3178869) (lf 2885787659) (lf 2885787659)) (node (lf 63225878437907) (lf 810743595539005486) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951430) (lf 122604942229516) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117027414004498612) (lf 9003056020057410568204) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10805715081) (lf 1116971880478834704) (lf 10805715081) (lf 10805715081)) (node (lf 8120639529) (lf 1080962874132398132) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 1004423674591936554) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 828755793951522858) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 981870486714220572) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 1080969471202066496) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500755017) (lf 1098993765584724050) (lf 66527500755017) (lf 66527500755017)) (lf 3375377)) (node (node (lf 319523) (lf 136347495694376) (lf 319523) (lf 319523)) (node (lf 7315496973) (lf 1135024762163740756) (lf 7315496973) (lf 7315496973)) (node (lf 16175194343) (lf 945830694041911304) (lf 16175194343) (lf 16175194343)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p25999 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea61c083a887570e041d543e987060fa21f5c38307d5112e1c2844a88ff146423f44818a321202267c517099d132e28b84ca8993145c26444cd8a2e13327b6c3831ed9035e1c080d6a0fb15447f14f93870a3e4a80bc553202d3eb628c8fac9f770da47dd4139805e414409c507b82120a0c80981328f2b222c3ca50798d06089c2b583cea00715d480147a58f4a071283bc02b071941d6099902507191f6644587d8a0e705dc0d550718442088c007852b041941be333838d20db2004442409384ba024c122506b81523dca2f0c7911109177e2ef85e10a712c360bf8fa88a63013c02d83ce81af016c2ba83b081a7035c069801c802b0054298820a937b2c3417c82e9137941a636984ff0e152c3658682ed139911261c28448a09f00c4827852b0415419e2b58f7d001e089a3d0c7f70f41419636a8328a0c708fc19445ff8ad6168a2fec5ff0bfa14e27b1c2ff05fa0bc44dd4dc59ec637140c881931b3537166e2818d1b5941862b5859e9ec736f46d2818f1c0139d61f883ff1ce92cf63e587f892bb3b6c22c8f628893194c224492b967a25744a683311255417e28c86930746121282eccd108b23602224c1250891416e4f9806511fd416682c898f09ca25ca82cc4e909e62f6259ecb3d14820ccc518432b86ce0caa82bc031009e01ba3ddc7eb0f752c5658a82f905d2271258ac9d505da2c5282ac11b0895414e017813b20a30064037504f809e089a7c9c5170a3211122b7c5730ade1cf2141c20305052cf619e83491679218e1c2811b08911f0636a832a86ff1d5c1bf4779870a11223b8c86310821de203ac02f00e918ee7c987c08ac3031412c42c58ac218ec162852904361dc442d432d86ce0cb2826c3670daa0cb2825c177036141262e2809b048d411e2a0858ca08b182c3038538a087080403f823a91d723ac4b080a514891ed612687b4a0832424052898ea07f129c5d5503d8926123c2488bb2a077059c0af8e269cdf39bc81d83f11cf540ee1f78e6ea0730f0c739c541071939be73983fb1cdd40de6e8815f1d2140d601b8138a0671cb439186c0a06300a4816502f8402022411d502d8a8a0e3a3dac3ff0a8a16bc100807f005208ec3da838e90032104400479190821e42815c035040d40a601a820ea04f0ff40c78fb11faa409640187938fd61e4a811c3fb07fa36c2341c5750d0540863ab870ca03f17dc1b180c504ad21c6449889510e140762fb85d30c35406e3a28372a033143c3a6851ca02f0af480450158a861bac2ee50138f961e32808c0bd0ea61cf235bc3810a3614641d846af8d5e1adc39e500f811208e27cdc63908ce04243348f9b05091f2e44787caa01b40342e985d517b5403652a85d114ed402e15b9009806e0832803c12508990b1e1b082c68eef1ddc3fd4fe186ba3f82802c0250715400e02d82630449400604883e69fff05e40ba83e69ffb226c3e04ffb908a3fe644a87989fbf1a147ef40bd8da21b3c29c40b98172004405e4ff781220fa27fac36506fd3fce2a586b50b3d3fc636984ff0e193fbe2fb861c9fdb17dc10982589fd702441f54fe98a9216e42f34fe78a1e07d47f0851d0fe6212e426884a9fcb15347f1c03504153f860fa83769fbf0d8410985f704b207041644fdd80663e7400e4fdb8d9a05c418e4fd986ce1b742fe873c9faf145c1b386df0e7906d63298125052106ce0d981c703693f1e2948fc70bb93f56151846f021204ca7e9c2f905da2c3a7e8c563008e0e723bbc8910eed3f3e07b83cd00e51b0e2e98a568d7f1b0c39286be9f9b061409c4fcb8dd210042ee4fc98ec61fe27e3c865111e21427dfc02d1f7d3f162d7824d0bb53f0e080806e9f8303dc0374fbf81ee02da7dec38b0bba3ede3fe88679112219a3dacfb70f693ece0168fb28ed31da444186689f771a5c0a982dc9f730404039480f901e3ede44787f89f6b005c00880729f6703dc0384fb18a8e00ac237838e9f5f116c08581329f5b1a5c0a984828f1f21b43c74fab8d561ac439e4fa98da6132a0a1c54d041104f60a18013027901e604780b280ef01e400780769f470e0c7d14fa785a23e9602b82269f47171404d83e89f433b0c15c8ea89f0f1b741944007800e00147c34f9f811e096c1224f9d822e04540f04f9b8f96223c43f4f8b8b1a1eb67c587ac9f33154410547118a36183420b470f8e1e1c8c3884f9780b200727cac2b51ee13e1e31c82828f63092c7c347718ee21ec27bdcf7b0f693e4e44d886e9f23223c40748058aa608323b1c76310093e3e08c813e9f1b001c000855d04313e06003800505423e027c5c88f10b93e2644787b49f0f001c00185af047120a63b4882890bf156c1cd47658eca217a7c2c11b02753e0e00d813a9f030c5431c82848f9f1da43e748078eca201a7bfc2b7040d3df62a6820a9ef7223c43248178c6216823b6c76d102d3de644787ac9eef1f343dbc8890f6d3dd62ae858c9ee707bc28780650a3a1e1607585ed909217a643b878482a305340a8801c829f17b429685e88297053c0a5801c8d07016c113437586ba0dd2071c0a501c519f6341852f0cf93dc608c8f6f8c920a4279ac3fd07e63cd25e8cbd9091e2f427b6c17502f20faa79bc3f307fe3cda7a8c72b0e52067c0d281e09ccb399473483fd1ea139961ff83fb1cc93dae395872302ee0caa7b4c1f506e5) (q (ReplayFast.packedGroup 6 0x21d450b85d50c3618642fa8ae7083626e2566c17302ea0072542ca85159a13b48374a858e9a01a40fd8af1127603f41338a85142e17dc2ea861b10f2212c28e8afb89a2135480e4af18e9a13b428e884910ea099c5428a170bee175430d4abb8682432a55ac179036126e656a85871371237e32388628f17078416a82648e2b17a43c5448990de186a034cab511be2c040f984890c6618bc50b8ae101522bc438a8a8504d22b344dc87510a3a1e1442480690bd22b54073841920fd1c560f980c501ce1dfc2f48ffd1092147438a874304ae2c24119823515762be60bb904c95e313ac26a8b091fe22bea244cb01084a109c13980db0c1a2b8450b8b0515e2175446f80a9205e211440d840307a2105c1d0848915f1407e2fb80c5108621247fe85e910ea407c86d80e6a1cb046c09f50e38d221cf2870c3d321bf17ec203464d8c9a1cf286ec5fb04ad436e126861aa1b300a405850d78dba0cb280ed01d0361435617c8376a1a703142fb8fce956b237c49d8ae1014e079458084ed21a62c143198627156a2b34837d06f0692285a55ac1e506ca09a454289b9142e0314073877f0bd23ff442490cf0a3a2c2438a82570ac208cc11a821315762ad436a904d0652071c0eb837f059e1cf2869c0a709da1d347b989b88bf30d042fc50d18e6a0992867c4ef0e8614727f7cfef0ac208b407450cd82d6432e364831ea19316ec12150c78e8a0dd4862c6f7218721b43f750b383e202a485950c183ea41ba85fc7950f0542f67fe877ea177052c16f4ffb89de3fea85cc6df099d3fee0f480a5205e3fec42481bd0bd2039a44dc50b099917e6364816b06be13bc3a181e90a1e210c42287dd1ff221b418f831d032a065c37b86f5113601fc2d786390212029c2ed88651f121f2c3d4823905061a1c2fc8852a16f14bc14850b5806602d2859c375214a039a858d0990c351e967fc87a4a15f1e8444b50ad82e21b3418f5083a1061472855c5510411429e0bc84cc9ff707a47fd50938e82429c81748938d92224c2fb823510de3ff43ee909304ad187e0c086df0999186630f87150c31429e422884910da21d485350a98e9e0dd2853c6f70e32186a852c7870fe52bc62728af0a14700c41064ffba05e3fec0cb50a190961f22837c75120dd427e43a861ca13b024405d509b8da6133284cc7f510f5425e3b087f8a04f00c48135095892a2bc2849c1bd063d42462fa861ca11f1474846c84b10f1422e0808076a11317ec12c47b38f6621ea843c8290ffd421636384b2a1071bdc4368844a10340bc2f680e8a0ff031c573506f86ea418e3f9884b0a3940e640087a2a06300dc813c54d041940760bc8afaa037019405280ea8f0b07cc05487850a39403e025804d03c13f9e3b587a29fbf15242cf448989122bc27eac785205d21560e288549f9f039c30d87898f1221ea7e5c02d1f3702cc7b4c01700dd3d8e2a3906e962b0e8424248a3818e03a2450c031040d227e3f2884e913b0494329829291371bd42a186f6858b07fc162489984063e6a44ac2ef1fbd224e3a0901c9123150c7e5435d86ba3f9a071c1e501c5223e1b5906291170ffc8184889804a40e22b0c3630ac1220e7b18b1490fb0d7480d48778056409a426c5b3201d21060158fd4906f00b47e7437786ba0dda12bc36304ad08ee100823a847b080411e4239840208e228ec50f0a390b261b082c8843707fc10d421983fe086212cc36304b10a1610182848503080c14047f786ba3da21b9c35d06e50dc61ae837086df0d741b744078a2a101a3b9c7f70ee5044e3fb81128feb1fdc3fa47e58fee1f923eac7f70fa91ece3fb87b28f131fdc3c441c5909a07123cfc84d0f3d208642688208fd7213441b4787909a1e1a006c7eb00191fa63f587e88efb1fac3be47d38fd61f4a3b5c8410ed521d643b8874903f21dc40f47c790ee1f1a320c88b0c810126445804890db22544494833912a20ca40dc89510351f7e44a87de8f7b22543de48539136214a3b7c89b0edd20c644d8830903b226c40e47dd91361f723ebc89b0fad216e4368882907f21b441f482f90da20ba41ec8891079204e44488128ef722243bd482d912220b23d4c88f0f511d8644787609047223c4114721913e1c8242cc8a30e41215e44e872090ab2284390485391321c82320c87d0c8114a642b852890a3215429447ab90a614a23d4c8510a511e9e42d85288f47216429441c58f5207123c5c7a703891dce3d581c48edf1e8c0e241138f16044a024c773009100363b7800c8ed71dac00647678ece00323b0c76100191e660f4850f0a3a211444a879902d6065444986c90dea210c44d87dd05460c761af831c863f0d7c18f44b38a2212ca205c5150815102628a8408961b145c586506586ce41927d4c5171f510dfe1b2837e8f830d9c3e05055870a4152817c1f320313f863a88fe09fff16cc817438387063ffa800c3832001401e32990069fd70e0c7f54fdb86be3f6a7fbc3831fed3e1e1b38f869eff00dc7bf426586d6099220bc51b082d131e28b84c687db0e0c1f643e787060f9a1f2c38307c90b6e1b482da85bf0da416f42e186d20b82222c38508890ca61b38328864f0d9c193444d870a1132223c385088d0ebe1c083ae890f146424344858a321212241c51909050b661b482d885bb0da416e43b187020ec21d6c3810759) (ReplayFast.packedGroup 6 0x4140858109191631d4329844ca357153c33e867f0e0a191c3248c8f191631d40c8810b053e04ca8d3c5190a2e469a81ac119206946a63238f92a34f046c2235159852e0adc15c82af18d2326c63a802b08de18e4084838d0ff2200c3ff87cb0f2645628d2c385200d468e2a890a2986708bc61991a180623e62804c5512011467e28b851b233b16e41f2519b8a32146c1d983c3076e30cc641919980a20eaa886c5410a32146c8868c8301ae31bc2ae858d07660f0c1d580511865465e4c384d712fd465636f8181065918f631e86c90509464e3ac86c0a027404c142519195e2162a482c3bf0a821a9c115858c9207240c4824c9d8a7e32728c7c313048d46362b483ac898f1b4c263518b8b76179a8c4c25b21d1461e31785e6a30b16e41f45183894a2f128c0c6a10b1145fe2e283eaa2fb096c112517b81020fe405751798a0205e4285517782f2133a8b6c0810b5a45b21dec55b077a00fc1cd51758b5e093482151738596089a8b8c6d50e1145be2ae821aa2db0fe41ed516b85960a428b4c3b522cf0ffc1c551658e5a1c948b1c6790e1143f634b90fca2c314b4295840d075a457e00b83e88b4f0ad42d3515d8c8e456e25a9054a2b3216c1428841068219a28abc0fd01714556088863f087d454e38291518a9e1a028a7c3f10b5a17728a6c00b0509452e19a8a0ea227153c889488d8fea22323d3c2850fa61e9a8a4c74b06ed451e1a68a328107103404884b507cd01060ff8083008200328a2c5370cf5450e2d785daa283005c05b45a38a6a14bc2d15121805a448289fc013003602d289ec5af0bba0d047ff513b877e0e3289cc05100e122462d788908ee301b43b8858aa253191c3bc41cda252073289bc4710ef144d611787fb0eca0bc4823512986d20dac894420f8aa60af41075129a2520da41b582212267003c10551318a66178a897c493073944b62a787050cf5446642d8666935b44644d6512b80fe02ba894c52b0445449e2d787a8a1ef2f4487b8bce97a311c42498bd0a24b14cc1f449098a7e0a8c8924903892612944814905920a123c48451258c723272891c59b0d713fae2dc8feaa24301c4864c017016933d62068fa299e311cc5fe4ced8ab60e5a66fc4b51fd5336e04485b307b9335e315814e99a706b40c78980993b1a84233866698d7191c33d4a21824a194c14a49198b72178a284c4b50a11242e437861c839b44740e6472b8aa6082a185c243048214b4008820a839b31ac66b8cdb06160d9c0e681d506d20d9466f8cd30e560af464e81ab031a246448d891d05d60cd4495867512591cae6358cdf19a6335c66d81cd03aa0da41b2872b193a06ac0c68919123a0b9c485472b99ea31ac6698cd719b61cac39c80371efa33b435d86a31441334e127824919a528861b4836514820ba45104cd786160ae415782b719be33d466b8c9d223a31ac0c6863902120c2c14b846f10821e343c787cb0ffe0a14445831519a733c48648cd2a23b0dac1b280fd04dd43261b3836b2191445e2a89028a22b01fc05851138c8e1c143405111877a156c01f839ca21b0edc2ad9046a17f18fc088843c86172b548868cd72242444c1b4836519ea0c2c64e911d08de42fc555863905061f2c43f866705fa444285fd10d0546335a185ccf506ce0da41b290bf006e445c66b820d053a153466d91150615448629d8208a2270da41b283092225447e31c8666a23b0d9c1b4810502120a3466b5113a2260d9488c8cdaa237191c82a511985da0ba44d7511799ea0da41b28037041a1534676911500d20c2c3518cdaa22b1cac1b4873906ca0c2435d5113a21a335c1b48365222633d414e9110a227443466b836906ca405c64e829b22230c2466d510f80622012886c36706d20a3c146852f10fb004c1064651868e21f2326c6510c991bde36486f6a21716ec2f150df819e437a7cbc1e1023e3e5a884c1810dbe132a18ec16b0d920c7234ac69505c1441e1aa823521990a260a5801d05120b727eec08f1fb944166fb815f1d6943fe87f900d14e5440e27184df1819440617881470d0a0b2287fd00d184e175c5eb4f3fa1fe3cfc3528f66a1ff1a843538f40a07f124c24f8bf8a07b40f481f8c18975b128c5d650918b0a424287ec153090d43ee3639082975b123c2528baca1f305cc0d54f5d9cde0fcc1ff8f5ca1ef12945e8411f8246047c0f050f58baa174453e50f3894612645d250f189d613b42728986a1df0d9c0bb81e0a1db05dc19650eb856240223f7c31f06ea1f7c3f74afb95f60e2a874c5bb0489439e0bb87c08b4f192433f448990a612222d2c5a50a56169a7f7c5f7018a1e5c3ce8ffd0bd221d47f750cfa19e17b62f680e68e2b1c54073421b807a086a86dc1e9219d432e36386f6a0df41bc0ca4fdb84f63f6a3eac7d5112d42fe08c828ca12b054c24250838e86420a849d0bf02d12d5e36486c716ad41fe8578196a0df1e7c3f147a58f4a065280ec5d321251e6627787988f571d943d54b0982de0c72582c0af16031df44014afb8b1a2bc63b287fa95cf403c0374ae18a5a14dc33f4ad58aa6082255dc207041200442968244950b1b441234a178a9619fa49dd0a51fc101a6034893b083e2b5484a8b00937305ac55d493b960207bc49d463b8bee3fb431d861a92772b845828b010e9a01a4542893b03ee03f457d851d1092))) (q (q (ReplayFast.packedGroup 6 0x34fa6b4c5af040214f444886b71aea115c31b90391115340606486a11a01224623488911f6e222a680c0c90d4e34046c68d2d1aaf154c8054d018192471480b8d009a3316bc100853d07161fe43fe87a910ce15ec2ed4d01880214f46828029077e09342d78fbd19731bbc6a34bfd819233345fe853f1aad2ff60648395199a469c6be91c51a0232e45fe85170a360f942d4852d005234643fc838d08ae355e80b8d989a3308043d4863f21d634625fec5190a3615742ad8bfc99730ecc8d983bb1aad12be25783b71971354e401877d225534fe7e691149a5f29dc26c8a709a2b013c7e14cc782220a12619c51718651f963f287fa992715f43d44c5f87864012619c8030ffa1df443380b10bba06148e04c058aba00f4116821897fb355c06b8cf287f30f0c89a439597fa0fe46028394985f261405288fe980b1cc43948517006e083c8e64bfd96020fe25e8cd810d4634a2588c5bb048d2c0601b8f9892fb040421148af8c920ad48a9483987e60efc1c544b196020e2a21bc761086e1ea21fcc3f9072912be28c851b07660f0c1d58051186d0fe60e781d7013e06ac1fbc5170a050e5604f81cf03ae0fdc1ca8cc3035a0fe20c5c18b18090fe666880c90e521cdc35c86a108be0fe40c5cc0b09b22612056c3fd0052062c07080ac891b019405643f98a2e30121eac4b1095e21521cac73707ee1ca435c839501920fe435083d487f3032422e8d710e6e1ca435c83d50d4e34c424683f90a5e402a246c5190a2e36042568c01091a2fda21ac5190a3633dc06b8d5a87ab0f546b8845d234e145c6c084ad18090fe628c851718650f5639887290a2e11a46028c0b09ae1c2c609439587ee00a46c691a71aea18dc064853f1ac602041fc883908ae0fcc28c85170a362f045e18bb9071e10d41ea83950ff10fe68d38d751b120fe46c680c90e521cdc35c84510d422f2241cc2031a26154487546b78a32146c2ae855b086733ac06b8d5087ef22bc1fb843287b700e428c851b01ae0eac67583c9007a316a1cacf91072a0f6a219c3f3005203242a091a91aea020428c85170a3620e45e08bc3177222ac1c78433086a0f543fc83958ec21ea401c83950d6d20e68d4844f1ae90fde457845d07ee027c41c48afa352027c6af8d6307fa114c41cc1cf03ae145c5e18bc509b206c44b5481f8dde32d23f2c7650b111ade2aa86b71aa11dce3248119056a0a4a39dc5170a364002390c39b0a321b9e3f28bfc8737146431e40cd89322f8a064c0cd235235e422780cd073603240159017198d0e6e29d85450736364227ec97d091e26021cdc0cd073611d615c82088737077439481cf0e6e34bc1cd82dd1fea102e20582ed05f22c42205c9d105d227021cdc0cd039e075c32482b322a6445c6c28c931a7e06c40c990351269077e0238563073503268de838d0ee603348d48d790a3220e45fc84731aa60324663815f0792317a064c7370e5220e428c903f18161b0428d8be5019a46a46bc88af0ff2145c6008bf9086a032423a84730ffe20fc15d813d030a077c370840b1b0a1c148dc8bc4881712b427e919b1ad1077e066851b0a32354c06b8be50a2e30048d48d79185e1cec0ef850d181a1b1c8dd8d85095a35a48e28265153e17ec205881f0e421b9c69f48398a32145c2478bf710722ffc26b85011b0920e62478519094a2ff4066867515d220e4663812d12fa033428c81cf03ae06bc8e491b9178120e680b80cc8ee714642f0cb9d091e2e82066c5190a2e36543b9919b0a8e03346b48d9107de0fcc6c28c93237e140c280818503521b84663802b239620d46bc8385200e3e4c68a86350bc120d631b91af1f5d1f962478c0a8ecf20a43b347738ee614645e88bc08ee736543b98467198d1dce6ca91a708a235e231ec4a5207d010631c87930a8e0a8c42081090cd2199c0f1816d0c7a0a1414184e309660d040a3883510721f643f287732202010486651d38a5a091a8e8c0510d6d46fe2378457237e331a8e7c7310e52145c8e6c7090a011da63b487fea37b46f41da8d52a3970a5c88b45e18546145c23785010a061b840c285470cd2178442051c98e0a46ea8e3c3f3071d22461268890a38b145c28d809b0b8a0fb28e1c649052547063708504a37f469c6bc51bd8a32146c1d983c10756014462f51bb8a2e14028dccd91019b466c1f88d68819303240668760a36f41b41c74bd18e521cdc35c8bd0a36b146428b91a4a367146428b851b07520eac299801707d946c61fe838ea35f178433451ad8e621ca43865035852e0a9414c8cc7206a345286ec0cf21b946ae41687faa337145c28d9001233e324c1ff8d90a13f427c1bb51598e9e0dc284fd09f0fe121868d5901710c14436027802f1f8521868d58c931936118c350900910c231fa619c11b0899218614b919b0a8245641588c7b18ea30cc31c910d0cce216c43051ab9926466c2a087290e6e31a40158465071a1ffc3fd885b0eca46ac64d86b90d4244346198c7b235a01a41558c7ea35b24241578c74a35731a40158c9323361504232838d10061e4c8d681cf03ae145c8d591af052e19d40998c7f035614140c88c8ea35f153c10451ab98d200ac8cd854108ca0e343fd876510061e4c8d7910d186646aa8d7cc690056466c2a08465071a200c3c986a7235731ec15c8c7f235631a28d6c5190a2e) (ReplayFast.packedGroup 6 0x12746064cdd894612645d34cd98aba086266ac64d0525334e0988984999b3334097812d15893336499813112ad32e624c848b18310ab613d82ac9947181429c4c7b818a17b4817435d8ea20d7263ac5d30e82186a204c0c70bea1022637c099097a0faa35bc08f048d16263a986b8889b07e47fa44079ae24714682439d8c720a0a1cdc3b720ed0e5e0c68d3a82b7122c5d540438af2083c41c8c6f0a32145c0218647089a004c68a404398de119440f83bb0a8200ac1c687fb0eca10d402184930b12184428d81010849010e35b8465103e0eec2a0802b071a1fec3b2815b0ff21d8c21a8397073a010c2a083bb086a146428b839b17ee2fe42c4874d0bea1474421881d080e0f4c5e046b798de119440f83bb0a8200ac1c687ff105e146428b839b0d6e12a45fb84d517811ade2688465024e20e440f81cf03ae123c23986b719a6322a637c465103e0eec1c885190af20f3c2f04c3ba32e2602619c55308e9308e2a98c22907315e410785791866150441c881f07761464232838d0ffe216c61d8ce718d311cc5ce4c3b8a32145c63a4c338056083a000c001071920e641c8c3b18dd20e62a0881f0af230cc67285190a2e0d7c013883907e611943ff885b18d2339c63ac385200e46a466c890919ed31a62398bc09877150440f83910af20f3c1dd84350a3603dc2128611041e1194015838d0ff61d941cd85889867207c1dd85791866467c679853d238a33548cf8cf30b5e1cec637824d06be009c1ff8d68986715e439d8c6f06be33ac8e28cd5103e0eec232854100560e3439d880318de1df41fe807f095e33825fec7090a09207e2bc820f17fa207a611c2b90419207e0af881e97fb2d5c6718bd18202415a5abc3c907ed2ace22c91c68eeb1f2c10187a9050a16a48c747218572443a35bc04f005a3f0221ac5790aaa15742ad8859103e4744107855d0ab6216440f86b7052e1554851910f0a5e10d415482a30eea2acc390485982be2162559cce313f70b2c148801922e521662bc820e8e43146428d89fa8d6f1cdc2bc87290d6e1ae455987208d6f156c2ae86b723522162598c48f15d11ade1df8ab30a3e14942bc8b310d6e2d5c1074b898ffa219c2ec4b578a3e1494085802b071a1c843fc880310461e4c21e843f0266123c576867522052cc628b820f021600ac1c687210ff2200c4118793087a04cc247818515da19d42824ab38ab6157455984352352113c42c4ab38af2119c10749fb9a16035c66c48598a32146c67380d71a99207e28c851b18a2035c61d47758a32146c69080d719b911567bc87748857023c12243f78a32146c8cc42998a3618bc1fb420f8532184c1618299041e41f4666420f8b8e473c10743f781fa1092161c20f053206a41fb4299841e0d7c634829910c2473a14ccd5701920774394873718f6115416f8c6f05321aec64d86a30532326c8d38c8b08a22c8c1618c75056201a41538c7e8533469c64585190a2e0af47b88c7f18ea0a641618ab3156210ac557445598f6032439485190e6e146c06b8c83202e1aec22a461583e63f5222ad01719361a8c8d38c8b0a32115c6784395840214f4893420f8e621ca41ca870d0c2a0e5422a8037041e207c6cc8cb91b19207e40f86e90dda350a40fcd890f431bac69d44558c2a00dc1ca835f01921ca439b820f1efe1aec22a8c8f1b12363469686a314fa1e847f1852d1f3e33fc1258d3a8f4334b40ee873705be33ac59882c31a26046415890b721d511563948737006e083c7bf86bb01921e8440f91a710b211545e88c2909a6304a22ac4ad0192115439d8d7088ab1a8c22a8c1290b334a439d84ad1a49207e0e78f7f0e523fd401b820f0a2e308c5c491a717a2207c6988455180d207e28b82fb13f51e860e781d70a2e326c63d81b10d4630a461184d9132918566618395199a185466886e90e621ca4383835f18d200d46618ccd06be31a40e781d7035e32d43d0824b19461ed607e80788f43145c697892c8c2b0d7c6348613806a1caa1cac35f20fa21821afc395233e0d7a257c249032602c21afc39501922ff41af8613238a328c29e802907fe12bc619838a8c2703245fe835f072a47146518cc3080216bc126853d005212bc40f8fbc86bf03241ca8bfd0f6a35e48d391c506be184c2278cfc8c27471480b8d050a7a00a41ff83bf07161ffc42d91c50d4234021afc0c917fa14f401483ff072a1ed41df838b0ffa219c401877d0ff23e246bc84d10e52143439b8517040201fc12685af202e34648ba80af1f7a44542ed87a90d720d7c1898b5702d60d040f286130c2a15640ca87a110b135e68d3853d238a149c31a802907fe0efc1c587f91f1235e431b863f202e34746828119056245d418982929af314f401483ff238a33f41268d699f7a1b848dd4c338b5e093403f83ff005230ca69fcaf1208d340633086eb19f11ed6064853d238a34043da8cff234e33f4229888b0ffe216c6b486371a7d35a68e290171a0934fe374866095f70efc57d47b58192469c6b48d7d0b5e093429e802907fe34fc6bc86351b0a3604229863f0f6a3474189811905620a4a6c2c553057a46b43404d7d819215742ad9017086935e61ff80290b5e093410088510f523f1c3bd87f9222a13d44454d3f840200dc06485170a361adc6c68553057a46b434086350a6e21441f6877b0036)) (q (ReplayFast.packedGroup 6 0x159631085648dcf1b9c5ee4d53a4760bfc17c8b729973354c1c546e7894a2f5a31eccb90c7a1b9a8e8d1d1148d2486531848f14bd1ece51b921b124108c63d98230a4930cf44c75247874233f2921c46308ca113c76b4bfb97f6302290bd05509fe3e1241ec83d0ff9483e04c84c1030536be3138daea133426490c4bfb89322fea847c74d211e186a906d20f2431475e24589f69dd732e44f984a513dd36be9218eeb247a00548eb4d9d9b5e08ac6ce49cf939e0ba44df42eb93c6273c17589bea3af48341384eeb8e5e1c9c8eb4a259bde3bac1168f2e894324ac48f84a1129325245125099a132485a922d20f2151369e6d383b71b5d490e2a890cca4831a8480d520fa132483a51fc929147d48fe51d8925066628aa586cb0d230948f60fd837ea477278c17e89cea4733adc22b8eaea46f009480d5235804a3d8a22ac22d08a948ce23784591e7548c631b86391bcd48be9178dc308ae372a917c46f08b23852916c0331f0948ae31b86688acb1594914c5490b41489e24c8b60a44b1cbc393870922c619c42fe52238e4e1cd49085221805611bc7b152098ca64822512ca2512b1247e48f8951146a0cf459951ff83da47fa512cb39067a28f24a1c4d91785247e48f83490666289248fc91f0662250a90fd21f17b147be2ea920ea29f47bc8a751ff83de47fa90fc49f1789487624c896aa4370ccc1a48a26945f0cf459a494b823e111a494ca2f12520cc44a550dd846a4372769c4571da548663a78376a41f1d3c30d508da11a1862736c3b91cd9252690789490662249a90bc74f0c2d48560af8ea8a42719d435d52118cea1af2517c349066628ba907c349066628b2906c72f0e4e1c248b186712089227e86d889f1371226e0be889a9ebb13ac28e4e6f8b7a103c1f247db9cde0ff47ae46f78ba21bda3e3c7c70fb522d60f681e31169482e43686f0a413049422551f3850e47cc195439f808e0e7a038c02d00e147c66b491f1094e127c5d050c9801e4322663c639198d472e39787352395481e1f783fd1ce148163a4874b1715480e1df83c11c05480626c84e9173d473e67e8baca07b15b41d4460f8a56183a5d6cbad20790e161c291cea3ff078c4ac51dd8a924772307c52d0c1d47f627b84e317a547ee2a2806ca3f3023404581e0a3ef16fc12251f589da27728f9c1d105b947c66b48c0b093a2eca8f7c4a5093e2df28f6c5d30baa2b8a8f5c12f136547a601a8078a3cf0bcc034491b9236245c1998a0c92370d14197891a8deb13d437a5197a3ce465c53a51e7893e465c53151e58b6a17928f1c177050e0caa8f0c5bf0855477e39787270e1120ce4198856863b0c741a0816b20dd47762b2859ca19b16d42f34ca38c12328a7a5d0cd1e95476e2278ed4a3b30d4c48e51d785721c228eac03302750e161c2838108fd1b360d080ba82e31b340b884b2a3a3128c53151cf82a21212831c48520c611fa8e6cb95094e2f628e5c4cf03a2121a857c13112251bd637a90af0329472632f8068a33302ac8cc51c789fe429a8e0c0a7123d46fe1438fbaa37b054c1704939a37e46f449c51bf825a04bc57751bd8262260a8dcc7270e6a1ae2870d1b921c2245a8dcc12d025e284a8d9c7270e6a0c1c35d51b1860a1aea8d6c1ef03d62312669c12d19a5418e0a6844a8fef1d4483187f6970f136c5c3519b8fb20b228ccc12d03312fee2478bfaa32f12642528a6694170bcc1748a0a8ac73cdc72e83f11ca90e7e2b1839ea1f70fc4816417b830205ec22550cb82a60b7a7acce1b07723d62536d0fb14d941fe7af83f31cf9066e0b6907f219506660cc81b70335458e397872722c51e663a1879895e3411c5788388a3232274170518f93e212644fe518d978e174c5e5517d8ba62dd28b7c5d30baa2e628b4d103181e1264612514f971a12645c0405b80b6089289ac5d30baa2792893c03d00d91eb62ae8c050f5a162a881c4a5093e302242ac685028e215287dc4a5092629aa536ca75091e29b2879c3f12009196e5098a690cb6299a870c131124901b6012806c8eef0f2c028918c80db01b43bb90049467200462f433b86760d1c1978a328677288c19d8a429cc70fc473150cd87e639a285bc08f016d425652c8a27066a28da32ec65f0cba29f27b0cf6107e63a0222ac025078600f4602845500d940fe01680b6940707dc0d549e1934627842eb8a02a073103c7fb5035805611bc80dc6391ec5401e12a8c049ff701441d64fed8f960a127eac63902120a127e6d19107153ef6084839c9f5f005c1224f9f8a5e14ac165917300320a5241ac45b10692bee2a08afa9f27079480d4f718a8a3ef2257c07f095d2ace0158ab29b2b00a48b44d9189ae43ea449c33f11251e6619d879891330a8c44c4d1988c63462672c54519c932e624f8cb898f707cc63d4d858052471a1cdc541073524162ae89049afb00a48d84d798a8a453a6b4c4a521e5355e06790e09a5f0d547fd4d2586c63fb211cc24d0471223e116916e863b0d0418e46dd8dba223a426c20110991fde3a887f699df00c47be42c3824e0b0a41cc83919dd317e2a08c5e847301fc2d782389a33151c1e0838c9a2b12d41f54d01805e04fa67ec697212933ce2b285670e7933c62b5917c99d71a141634ce78036004c07d81a7016933961f8838899c715b41d6405580aa0782670ccdd176a) (ReplayFast.packedGroup 6 0xd4480e50938eb61132846d08d205d3e4e7ab824d1e1136363ad929a9b1318bc0a74d7582f23e5c27f81af24f206c26b1cf7f0365354610980c50bee158485e80e8850318e418a82809a770c1c33a86be9a5b0c1434786c09a270bd403281eb025a424c7c94cffa46648e2661c2fd23cd0a0e0888282991f39f43518e80866b323c52c8335144d323e1a583311695316e2a285410a8e3d9a616c6a11ec529e622784631ced22ae2ea85d718211e8687a8a790bae30aa3bbc5330a5a167a38ac5330a5a1672333cfad0d05162e67e805b161d143634782dc88672b340d543f7881a1dda1edc55d0b150e5e23291da846f16bc2ee415992d62f2c2778bc4810f00dc7be4079872e032403c92b307ee316a03cc087072e083c01580c9086a15041c680790ff208dc0218d8d255605646b191c5233e33fc1ca8d88846f145c28d83db00f60f9c6b1815987e60fc49564087872e083c95884592572363203cc39701921504107802b07161ff443388030efa1fe40438c5b02b2358c2198c8f01ee01e467f8089046d01e601882c3039e075c0d7807888670e5c0648541041e00ac1c587f910061df43fe886702b2358c018843501020f6c0218d8d25563e646c485ad11561ea21edc397041e00ac95481ff0ec20f6c0238d50846f0e5c107802b2552032421a8541040216cc3b087a907b64aac6a88d8d008e010a0accf89072e083c01580c90a82471439d919f0cce33fc6478d8922ea08e411b91150bba0d0469d4087872e03242a0820f00560e2c3fc92a90866021c6b191c50e7633fc6478155840201fc3b0408788660e5c0648541041e00ac1c587f91ef24aa421a8c2d0a1a1e8402181ff045a08643b0806d02aa05640628081010e1c523d0cd8d072e083c3d082ab1a751e866c692ab0ffe216c1cb820f193a0322333d1c50e76467c67f8c8f049a36221cbc143256e35d43338d63238a1cec67f8c8f00fe467c6c483ff0a8a222c12685af072e1ff46618867057a17743d08d8c8ccf35d495b82971fca323c04083f3072e330c15e82b71b1a34b42a392ab1b0a1ffc42d86a50ccd0e5e6ba82972552344c6c68fb110061e4c1cb81329a274aa414b82b31a2634ec101818d02661e343b0843319de316a6bad2b11b1a0af48d48cc308b235d295cd1a91ae94ade2a680291fc6323a95ac51b01ee10921fbc3b3076e0fdc6a852b188de115c9588cc2960b2c1480244338a32146c01e803f08654ace1d985190a360f0c1dc80c902fe3542958d1a71ae94abe22b8d8520da48aa956cc8f05323622954c10b02124aa2955c6390c6e4aa668991b51ae9495e3a285d324ae42c221fc10b08b618dc21f52a783f206ba952c0c50e294a8e346847ea5430c1c7fa460b86d6182c39e417f8ad20ea20bec17f02f949ce016927286eb0dd43794d399a7211ac659529f825a2bb294ec54f0bc54a6e182844c912f060436f832a86eb225c3fa8374a53311646bd49f785f227da446c68d16291aa644686a8a18b152c33d417d82fa00721b9d0c506e54a5e18f873ca52b00bc7c2448783b2121a85cc18121714a4e8658d5ca5231b5c36d8538a4ef151c93b4f8380223e0a947c03704154a3601a80b2a51700a41ec880f07154a268758cbaa50f0ac47c752858a2a144404485b307bd4a0e29985e6a5031d6434686b8a4ff006409d527d9af6432c665527b84aa09ca93cc091006602da1ecc5150a220f62938c5110a1e49c293bc457071a421c93ac5110a2618dc21c527381220072937c5110a26115c31b926f205949c637484f8a4df421c21c526d8ec60e62935c82f10150f5e28a85110b5a0f5a676c5150a2633b21ecc08107b105be2888513021610ea042cf89010a08ec0b78760850718fc14143f98aba1fe41fc8f79043517ee06785fa8fef07d43fb52698062013c03952678cda19cc651526586d21a3c39e517f813645fa931c5970b2614e2930c68d0d75470605491c0a4bf1a4c242506f8c9a0a3a0b5c16b20de26e28e4ced907de3b3a32cc6592391192e327864b0e7919161fe8c5e8c871914321873c83cb07941aa80a5032d49762a98680a4b70d2c1ba5089819e422292cc68b0d1214e292bc7190de549563ad83070899177e3ac85df0d1219b435d525389a20d72928c59b2325492e2ca924aa49f1b4c367872d0b1219cc83183a30179493601b820687c70f8c20b524b8b3202f291dc7530e0d48b63468484a323151c4208639235d40f61d4903d21bf15c439e50d1a1a20b822fdc5fb21be48b412c51458a9e45142f24ad7a3222afc1a58ad6a3230d0c1a88b68a29717d492251318bea42c2854c52b22612836506914b1431066e0f28355014a066a1f2c5c107c91fbe0a98cfd1f5a016c8c847c38d360c3218fc5970b2602f20dbc331046a1d3c2fb81b704ae06e40de87ee836f1f0c7fe87df0fda0c7c0db90a8a45b20843e4404380860322858c74f21620dc290dc56907961682902c5490a6616dc357859ea3bb45e4501850aa38f103c7d1513d8b0e18626cac5451b29432e0d4922c916b07ac45a50398e8e4812310c62123b934660128d189f2f1b4c8e34b0f8d2e432a02dc57500b51e9e2de903887ab14441ea438187023e5a3c5c2030f4d18ee125913c85df0d8c31d42eb86d61e2a173c2eb05ce0bbc5b942e785ce0bec58d42ef85de2c3a671c41319c5)))) (q (q (ReplayFast.packedGroup 6 0x1ffc1789118986f00ac0128c368ad715ac2d0537fa5560b0a8c0c43523013f7e3158fde82ff146428d817ea6fb11cc7e850158cd2149c80a5191854646429bdc15f189949fe007927ea6f3146431e86b526ee32b40b38c36a6ef057c622c1611889322e1af8c8aa283031c2fa85d31f9d2f5635e863c94c329a426b8a6094e3139c2698a7096e7330c5b982f7158101ce016914100e50a6614c8bd50a324dd624784991781467e28c90f69adb127c5ec4bd58a322f3c2458bc492db25b427384d317a925b65e584d71785136626c84ef17a9250e4b684e9128525b64b684d312d5321e29b852f0bcd0a661f78c870531325e39485190e6e1ae431e4c87a33e325a14cc3fb1ada0ff414c8c86a6e700f401f881ea6e3003c8a04c978a2e146c80083fb07fa325a9b7c4eb06b9182626a90188c0b1cd439386090c0a4c9633b86bca3e70c0497c91f305ba1c8c992450d8eb64c94286536d860e48f27b4c0111ed14dae0168ae68cef19dc3378538954312642528aa0a6d34da496bd2d7093227ca9b4c9ff093e27ba9b3c05b19f94d9608c82b5027d4d8e31c85430dd616bc334887f1f121f2c8a646e98a8e11a41fd86e90ed240b29b0d19505291a46348814d0901433e05290cea6bf13ac860535d8d1a1af29adc74d0c394d6635a8a1698f713b463d41e59ff207929abc54b0d0145468a886b924c64cba490c9210932122c535405580b201529aac5990b2a14e20cdc4e303354d4e2759018a693026c2e28244a3c7478c143814b26914bc62fa85d52489448e2cd9122a10307cc840469188fe33f43488290a59f1b4c38446f183d21bc28e1c7350e4e1aea7cfc2af1f3e08322c8c4eb25e1163e43e91c28a3f164428f858ea1bf15b486f4015802a4b3a2cbc0150b2d49ce00a9272a5230054948417d802a05f2219c01508652b3600a8acca4970054925524f802a493a18fc015063d177e00a85dea4b3005492c50bb802a42ea933c01524cd498e00a9262a44b00549124ca3802a328a144c01505113f7600a8fdca08b005482245fd802a17f2808c015202102f600a80bc829700540a54151802a054200ec015003914e600a8538809301243fc5351821218e43c5534f8b364d363469192a633075498c533985f64ce2140c2a105014a2e1f9928a87f308a41fc40eb8ae203aa1cec54707394d2e018820a81a7005406940418a22010242ac36110a94d2639682e0a68f02a42ea8fcea68b1b4c8104ab583f22ad29a1c5f5241907c60f89218a13f0bec2c2909ea6830764132533f8bea07d4922533d89da430299dc1eb00ca05a2303c60704c93abe22784651d5d4ce62c29334a247448c35f868f06114cde180844c8c4b0054312431d83c613bc0b0831ca5f31cb439292f906554cd60fa85f5213d42d612d8270971306a404890b48a47148c5c45231a46237b431f8e14a667137c27a84e918414cc626784c90da6142a84fc74f213d4cbe2a485e2a65b0ee41db8e02a657151c1c6532989ca0d72891c75922454c9e3ad8ff4a4271d4c909532583923fd2785c3c31e153d8679a8e589ceb39d47b0532383da48628ccc34f23314c8617a82ff00d14c7e3ae844ca63b071c196520ba416211279dc463089e3cea98dc1eb1aa301946a84c7b814e31ea0f3c1e702da065298cc1d70e794c5e31782769eef0c541428f771ffd4c560bb83268883144c2888440a627003440c83dea62318bc2f1530f8b5a0fc42ed51e7850e0b6c16c872d23cd43ce2a290f2a61b3f241c6530b8a8a09342ed8fb720094c2639687230d7948463a9921099b7142c3ed44ad895a336a983d01703654c163968708a60707cc2f6c5ed0a394c062fb908ea5ff17d42ea908ea5fb0b4c11352fb83e6423a97cc1c71fe91e660fc837e8bf3436c3cc85f8a5ef21e43c380e4a5eb072c132471181b61c42957c547255d4bce0b98135035d4bc62e8908ea5df13d44b752ed860646fa975c54f0bcd4ba639e84bf08214b9e38186fd0e794b9633b86bea5c710348c252e18a0e1f6a4bfc4d509da13944bf508389de07a484152df89d613944fa49bb85e60b944dd52dd8b6a16dc39e52db85ee26ba96cc9b7092e26ca96bc49725a54b5647a88f1092e23ca969c4a513e5305e24c8c16a5a31cd439386c0a59f19b433985389a5b1d6c69652cd88ca118c76152cb8d1a1a5c18652c98eae45c2963c46508c63b82962c553057a1a0257dc02915f54b0e34684829137226c28352c180560e2a95fc63905094af62a0855d1f994aee0a983b0a29b0c548a6823a809301243b052b98e0a2462438c70525391bc62ea84ed211d185e37888710c2d4ace95992b780ce01ac45f52b39336019446451bd8d2e46f269fc3c31a7e317a958c4b524114ab615c82b31f75199e33380d6a557153480551c1a382232225dc5c109760faa2cbc59724b11046325844a812b025420883e6a55312ec1f252a18c62169294dc00f002244941d65297881a0eb293cc647096a112a91cc4e906b9429685280e49ef7092c2ee8f7b1ffd18963a98625252d35f6082844a873b11a46be42178f9607fc31c81090f521d8410b839ca1c7146487152338c9a0a5223ec52f0bc506e6130822481d711f41d840e581ca06e407551e783a20caa8edd0a91fbd1bde3a086f6a22b1d6c0fd8ff4a1eb1d6c9504faf844608842998faea17b) (q (ReplayFast.packedGroup 6 0xfb2261c4c326312a0e2d78f7a949f46549044a4d850e47ca522c6290a92486a4fbc0d304c926d612d934880af015c02980c892fb14fc7ba494b961e112246cc0310e5522962a3907690fb3c64430c2a31f7921662378841204a4caa41cc01b027d12b61f784ac88a720e422984691dad20e67698eda903f1a3c8d8480583f241ca3e1c7c3149a29142e88a4e8f8745bc5cb85d7176d1dae34686c080ab0f2424240238046015239ec02315cd1cee011936a8e6f008c86f462580461892398c02320dd1ca601192dc8d6b008c974441180461042357c02325cd193601192328c17008c305464b8046252a321c02319a918d601191f88b1f008c325456f8046190a28dc0232079146601192048a2f008c9324505804633ca223c0230c990e060118380886b008c87743d380463f7208fc023023d0bae01182ea875b008c807435f804615ba14cc0230d5d083e011901083c3008c7d541dd80463f620e7c0231f390336011873c8193008c0f040af815e27bc24789ea815f12648eb4079804601541d6404380160014057402380f233bc0648023019a11cc03c820f08ca0e6c3fd8765192e46a40218721120a34a2011c07903ba03241df8541103e008c14c81cf19064ad4107861100560e343fd8765120a460469087211ab50a665ab80788047077403c8b570192207c1df85410052027c21a838d0ff61d944828d210ffe216c1af807900461ca439b87210d72356c350890900d20abc68541dd8a3601e41e6897c839f111c2278504819b01e428c83b5019a0f4c0e78bab079a14640ee873b086a2fe20eec51903ba46a46af844f17f1077606487290a321cdc35c8d710d4230620e7c5190c7a0ed403c87290a321cdc0e786c1079a12645ce41cf819a0f4c0118519039e0a645638305136a2ac428b8a8304d2099c57b81dd11b1145e10985fa85330b8c28b41cf85c60a6428c8307039e0d745bc451785320d72066c5190a3603345f643d38a320f4c31e4435888e113c23291a919150f4e1e985191782073e21a87290e6e111c2278465235232fc15d86c1039e34a221ac0230a3210d424c8af487a70f4c28c8517182a12645fb41dd80f2017414c80c72101073e39481cf0d6a3fd40ee8519093227dc5c241dd8e52073c7fa802303ba146439b8ae916f20ad417482dd163d14168d48d4c891b14bc2cf444788ca118c668844f234e360221ac0230a32101e5988aec872b12640ad417f891e2d8a03cc17f00f21ca428c873717a905fe80b817f26f203220bfc0790af2083c42c8c4480f301e483e817f10c2146c28b919d041e0e541f9815f18a90e563948737233e1ae415c90aa853730cc35c4079986601e40e7937f0535075e350922080f300d461187310e521c2414c91bb00f105fe7f2817f02860ae49bf829900f21cc439481cf03ae145c0d58bfd0587153431587770bcd0a6e0eb81ab053201e439887290a2e2ff20bfc143039e4dfc0eb854d1fc606ac15782b905c605fc14d829900f21cc439485190a2e490c28284470e12004c7cc429b85360e54161815f18c90e5631c8ca702be310214dcc370d360a6c0118f6302be0b0a165c5350cfd05fe1da817e8537008c7b18c6482ff0ecc1df80c902fe0f04628421b80564c32011c87d0596008c8d491b51a39008e165829b10fa008c68e8d0f0e42310415280c900861cdc0ee821105c208b421a829b26fe21f465382970a8211641e188890ff61d943e1858c80470a5c0a1873103ae008c19682cb0436083c013839501920a6c9bf84071b023414632905d0216080403f9373212e22221cac2971141086e14b88a10e62075c011832d0596032421a829b26fe0a5c2038c9b1a0a319482e8035222e22247cf8d990ff233dc7bc8395045a086c31a82c1051d101e14b85530b1d008e01182cb05364dfc14b81cf03ae20e40d582a50192083c56a883904660a5c2038c9b091a2284632448d831a0a6c9bf9373004e02046c0810b20ba0fcc44487f910061d843be848d1149008e165829b26fe0a5c69b8cb51a8e042c3249359156620e463f91c51a6a020414d937f196a0b2c6a38721189a008c32482970192010c21a9373045a07fc3b587af04360b044024ab38596351c2a982970e62075c196858e85970a9410782ab059631fc41cc29720550b2e28b851905364dfc65691a5054a083c1558d3708b6042c31b80c90a7e10d414b8027059633e4100807f10721ea43d187f90ed64dcc62691a31116350a41cc5170a3616bc2d98d43233a34d2165c5170a320a6c9bf8cad234a0a9410782ab238a34d404080271a6e032429f829715660b2c4508c4c85970a9406493730ff2145c28c829b26fe32b48d282a5041e0aac69b810b052e1d840ff88390596096c8384cad90fa34241558ca685370a6c14b8d071a62347c1558cad2062083a813c01b048d341e14d887d1a0e192414b873703ba409c021821105be201614880131009409e14d9017195a0a5c813937690fb0a5c43e829f26f50b0e668938305854dee0a1820e90fb0a6c43e82a31a3e351c390937aa7074aac698487d8536347c65a92ab041d0a6e14b814305350a9614b81428537083c15482a50536010c6a3429b841e0a941548d47041e0a6c152829704220b8c68485530e6e077416f864910fa0a429c0c531044d44667d887f90f9618e47de85471f62) (ReplayFast.packedGroup 6 0x165e22e84631ba90b762cb89de8297052c16e49e5971a2792112c533002e089217ec9f305fa27425c6c2f905fe2e324f2c9d305fa27fa44fc1210191165e44f89e48b27164c3ac85972649425e96f8c0ca0ef0ffc6fb44f789e613dc60643738e8a0dca838c70f259e140a837c15109050c7e18f8ec4a0bb41746d483f11b6141761ff83f31c1d40ee878903aa07b047c208503b82b2139c2748974a06b1d0c905851c81ff13ac2728be881e303fc07880c89a6f34dc06650319f2e29ba1a6ca19069a283a506c33b1419107e20f91d914853dd601b92868443088c7ba8220a02302641f345df99fa177a3e3c435048d177e2ef87c6a01f474424c849d14953f761a08a22922f0ccc8a3434d869a245a496c6d30199177e7ee849114d50d7e10985df220104de1af8c54826b04d409b801c883f0d1c1a2892c82ff107c0bf900f14961274531500f883e05fc24c91d09fbb128c3e34fd9893228ea4cdc4a3133537364d089998932267a4cbc9971c0608a47774997845e08ac6e647c79496123c52442e993320ba44cb45df8f8e42221afc5df0d16484a0e6c1cd06bd3f369b391bc927b137453749339cee24cc1a5893c9f7b0cf4499494586620d244a24f7b8892490a498c331069224c2771c54f0cf53b4e22590fc92ff12644eb494393a60ba44e144df92862f4c5e284df12dd250e4bf89428d271a4c48884e512251a4e27491f48cf715bc33d45eb8a6e17aa0bfc62f02fd15de29c86930aed398e1b380c897333d5478b90351d7d2636269898c9683154c33b820896671c9416fc2df05c20abc18849d9a3062f224b4c22d1dc525861268f06929f052c1874771845a1dc228dce430496394a23ac52b0a6a19ea20ec5c3048509b65a1894f12820cfc4af417f8c622e640bf868f0eb209b410485530d7109b634783030d8105fe07e817f0412154c3188b990d7e09b4184426b9e0606061ff8e6282ff146c15c82af1efe2e6418382e308ea18c40808759083e107435c92810e5a1a2c13581031846088c0c0832916664b344ec817f1e0607b41b787ed0fba258426881b316822a3c5d3910712c5258659a835d0bae2ed20c0cfa3061641cc195896912c20604970451b88ea18c45cc841f04da1afc80b867523ba26f498389691da6258223ac63102022e643ac841f083a3ef47ac8f7b0a361a342a984750d813ef6081826d04d604045cc841f083a0c2c55d8fbd0572480c28d8c97049e356a7dec6bf057a19d49019073093a2e0a28dc7590d721ce428d49d993b6123c4ec451b8eb21ae4940851a9f571a5c0a982df055e46f27cfd1612536082a7cece7d1b6208b471f4e35849e092c7228d9f045a38d2722c24f049639127bdc3a907563dd629591329e073bc4702822d1ea53bfe77f824f04923c0a77fcf31049a3bfa7accd5b1916093464b4f2b8a064b3c2854f0b8412081c296801107d13b4e79883ff1ca52e6620f91f08a371cb428d4961972a2e644b084ef166b2e548608b5e929f0cc41a5894e866b0cd459a833f16e92d0e1a48355067a2cfa599cb4316d20cfc5994ec58eaa1c225a1c34b06622d0a73bc343069e0d444af4e6d978a0d745b54d2983d622ea685cd291a1538b623c80cc9c17025c1234ddd8a92179a613c9cb0d92280239fc7490e7e309a6eac4651db536fe69891049b4f1cd439386bc8db315a492f41dd86ce03340ee86d89b331ca42f24d818eb6145a40fc75b103d35c601183ae835b07dc0d64d5fa6ea2f126adcda7078639b244dc89b003935363478303242531363a98516938f081c104800f1899227e488889f138d351e1af82269a870b4c066469185a203220dac1b50d212dee5bd8b6b09aa2df2229c46b08a52576229846f12b91b6636c85389a6f438c3498538970b14dc1234b79970a2de42478b7c8aef0e8c2bb4b858932122c5c24d35806a42da2f5c52f0bd5035e20c80d69a63059c0b08dc89a5340ec0b08d9a9a433b741e18dc89a3f11642378e769a3b047c3bc4d0f9c66115c7164d0ba076368a684c6a11cb5341e1f98ece9a0b38c41f88e2a99f3302c60984ef1309263e4ca84e7131d33de67b8dc707723b1267bc3c3076e36fa679c5c10199335629686b68d671ab435980cc99a316ec29c417f82fe2d92215c42b0a5a3f8a65fcdaf23c92cee4ad833d167531fe63f86a70d4a3d5265ac029172d32b62068382994f0ed41df8f42993746bc0994c979eb20f0c1db8e0a9917322c7858dd499170edc1dc8ddc99072e849008962916f02ac05488b697fb4cb45fe4c7f9e661a847974c658e521abc2f54c5598461cb490940b3811a02ca59ece291cd6392c7de846f167a4caa628c551221531362958226988b15cc97e4bf797ee1792620d2151bdd1b3610881cd088e0b5c39485388c6b023436642898d2e054c31a8288986f3cac1f78f2c984719d45dbc7530e112b361138acd0296032235dc72d0e461aea4b4c969176e25424b4c34b069225a260cc1a7034203225c1cb8306960d244c34b8397060d544ab4bfd9e860f0c6fd4bf7a4b2083a5eac56f0a712ede1aa8b68972f15047e64771807a15743b84b638c6a02da5abc091016d03e68c986bf0a9e4962076c0f901da0322459cb57025e04c44594b5791ae04b445c4af78132032257ac15109012b9e93584a8956720bc2544ab1888e0a421f6c4c50b82))) (q (q (ReplayFast.packedGroup 6 0x368a0f8cbfb02c6019447d923d083646bc2fa8be4833719ac290866482cb37dc68c8f4081cf2e3c6c08b2c817f4da402480bf01ce066c35f80af0d1a1b043ad86751ede12640b38161081605944e8419b81ce463c0f880490336475c908419b8b3202fc89a814f251e34c2073c0bf0092059c0b080e70d7e19d40578a010d1a1b043ad894313a605969768fbb06961dcc6de40e781ce15e405f816702ca27f402489df0baa0cac30c887b0fea0e44911923d2496066a1c8c9fd13be1754500814f0e82496c07e89d31b621d6c22680ab12290cae4fe85d5118a02a497b8618833731344a141578ba61d040cd40bf809202fc35f86550cea02bc8c7868d0d821d6c0ab8f6f2186482a0abd18f1402274c0f69091243102fe05f815703e3128c4bf4157817e039e84c89da817f15e402483c702ae03742128605017e463c24c89dd0baa4234275832a817f03742bc89fd13be46b405485d50c3221e443d87870fea039c0f880bf13a6105c3ad844d1fd202e472e41578092055c8c7849903de01244ee85d50c3221e4425901926a60cae057868d2422425a0abc9fd118a277c2ea861910f61fd499189d30eb611349b68915029e03f40558e5c825709246204049a3c601248cb40a19a12397a024ccd323c6162c669832b0092129424f8419040e40ac10480110a5a15441f48563178901264e28cd302fe18448f1832b076601a490a82072056082492683cf0022007c29d852d0aa2342c1c8841907d2158c5ec88f5177e22b40f7849900ca02840638df501d236ec3c187e5071a055c095855d009127163188cd28b1727549908eeb24262714134858a99a7478c8cb91e319a6486e03491f3894a127c5764cd399a6478c8b4504184ce106c2c583b099a7478c90a9321242a47cc6694f378baa2f12669d21b23c60cac9268207205608240088d0b0a5a1544669827708360fa479b8bd909322f22669d23d0f3240ac68591e320821264669905b1b7548ce3bb8ddca437485490d91f38b0a050c92691f2a437478c195921b093248cc103902b041209dc008852d0aa2106c1f48563179148ce919924d040e40ac10480111a1620142968551048e40dc1269104a467486c24c91e3027a08242a88c1319a6174c75a521ba3c630a42e98209249a15448825215a3c64da24e2c2f71389484e96c8068a41712644e851f784be47da902c41b04ed2aae17a82f905da2aaa8fcc68d12413e963418fa52459478e56a91e2a3eb4454137499b933626828f9cdf502be3aca84cc49d13dd0dce84c871906e5478e0a186bea3b33eb4341847f090215cc7d250c39fc242468619090a3af1a34057436b86ca0dac137432b95aa0caa868c5d30c3140e61e083bf1be93eae3ad8faa9f7f15a42d04fab8eb209da6eac68d22310a4e08e829293c310342ef494fa26a2782195c1430d7e47c2138c6310d7d07f6845810106560c3c137836b11420abc9a5852d1efe1c8401891a11ed2414413b90571baa253c06984191f5645948688fa31f7e091c44b91e30a0e07f4138432b91420abc7bf872106060cac6afc0f516750cae8d088a100623df43918c23209e4d2c296908b02021c8c8dc826f06d63da4828827701a64a0420c826507d2091c44b832b038e45e4138c7db04e1263690c837720723092325d33309ce2632138cd5f0c96490a137c26f02fe09c247cc8f9092623fa8e2c48b18352c7e0a38b1ea37700bc0d2819f0e7946d651d835d14c546c65328a5b14764cd453151af97f642645bc51a99abe4dd42458bcea34f2de41a58bff981a123c5ff51a58e9a1d0460650df83a2437a83ac5b918dd2cee0168a3f9ed202da44fc02b20e9047608e889e925324a459d8a3ea2df05fc8b7814e92bb073c09f445388a625727b0c68f0d71341e79a8f6107de39524ddc2f5137534166828c1787fe341a5fdcc1717f53dbe24c89f49cc7130c81e428f9ede1924090c121023a398c14751a399e60faa4e2d32105ca27122e0c5ef241916f62de85c105321dda496c757125933ce2de8cf29fe73fcc3ab86f90a09110e22192c293ab4c8466192db13a9467e6268308a3231bec3914d478a2e351a8c1c35506922b3a1b4c3690d1e1ca28c0c14f0ea643c435c50c78e32431a892d25924213fee20691251ff5226e3a9870a813b1f6c04e8506899b418c31e417d912e45fa04ec17d099a027444d516f9b5e1aba3bcc7792485458627f81b29cef14646ee4b2385fe0bb45914a1b88de39da25cc4b908950ba650d82e8a28f14cc29685a0a26712742518bc4a2332de417c80ae94370be41768a1a982f122c60b51179292126491f47238e5a1c8c35c5107890a11fc0a692789fa706343e9448d8a6a12324e7cfd3139d44064b8858512e543c62a786ff0e52179a877c52b250511f629b847ca0a3004c82847e58a821f941c650df839206aa73bc2a3223132fe150936292630ffc86f44f789da13da48dc9311235107e73b841e92630d0c498485982fe32fa3e9c02b10b1136627684d88e7f492c927450d88de4642108c7470e7d03ae182850c80b3016407541cd84220732020c7d30081438e3a08616960b009458250df8b5e4c2a848c34b24ad021610080848fdf1d1c84845b58d2e1fba0b5c34102d514662da85188f5b08b43d64dd5861e3da40189057129e0b7a5c6c4f1132127ce81d84f71301) (ReplayFast.packedGroup 6 0x2fc04d90170566018c8c9868d22324be4134830b02c502fe02c804906d609c43958613202e003c00980bf232640e4345868d225208fc75785e0847f0f3c20c83b0817f1d6435585930e520a2c095409b8d7e018e3188059809202fc04d806300b208fc31e92ad092908fe02c823f00c602fc02483731a5a4ab417c8b7886e70dac04d8063047e4b4481980590e56003c2058613009219d41c8857718a20dca205cd4720f21d6c2054391a02e016611f86bf0b42140c2d0804900b20afc11f86bf00c602fc16a91f10c7a491c82f83cf0a620b6c820842482c70b6483e816285b70be48a742d982ce05846df8db7049636f202cc5a1047e1afc0248391161e0ac45d682db05b20f3c39281c900b23fd490245a1847e02fc04d80630d7e125229dc4830c79146e1bf81c720990e4611f86bf00920ac41c844cd84b63eba24ac4991645123606687370d3108fe0318049047e123424a854b20c2167c2b382b305b6220c31e90c50db207241bf4495817e018c28d8495047e01240438f7d002214ec3bb809b099a091c8f392c90b4236fc2ea8539093e27622d0c4a505da2cba266c23f092a15342cf85690ace012404382bf1efa004c246863d099a2c3c9b0453b9106140e587863c892b08fc2a69060847f3f9428d8f7d0022021c2a680490a06026c1b58495047e1aac33782b30b4241142bb828b16824d54123856919ba225c831853b17f516868fa8272847f12547be8013010e15341b580492612369c15f85770b421d6c88a86bd0a2e09cc92c823f0c99168613b80630a36021c0248503013647740d9849902ce05845c18dbc8aef117c3ad91151fea4bd4139449580c63df4007808719e2058a205c9bd092a102a29dc5d31b7d146e91980490a92146c031836b0a7616549848da717ee3df40438013057e15dc2d0814e82c7059c0b081631a1516866d38dd5041d15de2dd875b1fea0da498e864c8a77152c35586b10cea366228dc5a5228e449499743d388c6119475b428b8b7e170c0f0428799fa3e920b2c1650b32093c2318f3282cb0f4c127853a82b7396c6d1822d1c6d04ae77f851b1cb9018e1b5804900c60a1c0958dbf02b63104125824f206e342c04780351fc610ac395852d04ba0afc35b83210c7a054407680c9251a07e413b415ba5ca0592095c28700c60dac024907d1f32154468580110b4204ac62885bb23122c448fb815b057e0a2c8f885770c79168635f867518a204aa143c0631fca342c2d082868c0b45f45b845a180c63f94685854d231604aa031c09b0932129425180bf00920a5c80b82b1006e3df41058f990d7e0f4c29d824b049e1994031808f0b4245a42e98c128b431c3c8b286050c79018e6d18e5f00c639222c5c11d0529018e031901a8a731b9c2e98be08a0748443a986752609117e13b858b04dd039e8ca90ed0a05026e05f804901ce14e404d89e508be0bfc0b3816105da36fc6128b2b0ba629346148b590f3249246de445f85620bfc176845f165505966208fe3049e342a04dc09b0a7236fc620824b049e40dc685803501fa42da04dc165207214e40738049052e405c158809b0b42166429d46659ba23c047828ef700c649021e9cf331bde31fc91b8f10813700dc105852f0092405c29c80e706d61c3c8b19165242e3cec31e91d920de120c00b81c903b20dfc137826501360f4c2b189d88a773cfc6fb853b1e8116868b485d303e114e607380bf009214e44f28f99006e004483e82ff02ce05841768d0b1656293458881628a73039c1b5907d1f32154400880371a1614e40958c5121d216ec12f815a8a7341f47cc80371a1600442a8816501ce01248f8863d079e0e8c0958b110b7614e414582be8b1703cc132445f9f7618f21c8d1f10c7a0f3c7dd868286571ffc3508ab282cb3df401b8fe502ca0cac1b9cd0b1b7e059c0b0824f1b790cae7be80371fca059468582879b7e093c62041f1981a127c614416581ce48ca0adc6f90dfe34dc31e40e78092039c35f867521fe056a0b1cdb7049236f2095c12b206d056e07386bf0092056c80b8dbe82b71afc33a814e81cf07c405f804902ca451c670932f050e174c0ad8d3105f2059c176832b202e039a0adc1f102ca338414385d3228e4cbc2bc80bf02b61a348829017050e174c35e875b02c50a1e5d8849d1811058e6fb8f4100d6058c5d88ba116ca117c1a5837282b7162c6fb806b02b62e820b2c1f1017e01240b282f902ce0bb40a7832b01ce405c69892ad165a174c59440e78d1a4c246d386bd01ce1d6c5c58b130ba63eec1438b39067e3812195c2ed05f2162c69890172612369c5bc875b0a2e0caa0b2c1f10722168480b81648c0b432c8374165872207c40b285a1a1fe44122c5cbfb0ba64714606416587220ecc0f880490b1611c40b28c0921fe16620b2c3b30d360594806859882cb303425485d3105e1ffc0b2458b8d360a5c5fd85a117fe162c2e9875b1bee3d0435e92350d1218dc4318f388b43122c60d85d30b33118c7a0458b97fe469c2e98f308a7748d431c8f1283e30124908868b03e216842a491648723053c0f8c0bf00924844346868f03e20bb4195cb2109162c920f8c04924221cb4611804924221a343448599017e07c49aa85bb206e3f8c0958d0a83e3171c33a86e10b3215e414b88631e764d542dc81f11bf237cc6f892af1fc6)) (q (ReplayFast.packedGroup 6 0xd9c55849c59d120a8c77349bf85420aac742466b8cd642aa4dec343248926ee87782268cd718bc335830704ed26b66d2822d1c71269e2d9823c933b44fc8ea4671981a1294609466ba62e26b44ce862f04e60d94335830d0a9e10948c590f105a6018a335c9ad133a18bc4d3854f04e60c0433890ef2702334433549ad8c5e45144ce49a786ca3fcc8ed460b8a1e144c28a8bec802b005492c860a86e70dcc4db48eb91d62b2226ec48b16a511d623a8c6b0a45136626c84dc8fef2b043fb8adc9347268c5768b0309e22b724d1c9a315b6139c57149a389ca13ac579499d8c5e035a07cc62b01f1264626a84eb180d20e63a0914089c3432441c44d989b2138216ccfa305b10ace7d182b2931f0f247fd4911849632fa19dc911067524b61b2892c8887053422143ed81320fb24bfc4d10fb501060158040842f0a8c10b4973881a3e7a345c2a326a1192e3458b7a89bb30ec32584dc92b317c42f987a892a7216c0cd494d97ca12945f349458f66064c0c88e2692870d3c1a98a6892830d3c48d8337128124461a1833706a22cfa3d9cea91e5a063c72946cd8d9a0d3c1a28a3c8d9b249c1a189588a0314043d940d79602035a2bbc0a711991236053899c81af48cc06b90ab21de321c0a78551234202f413b83650eae0c04246451b8aee033206bd0ab057e15447cc801304ee462c86690ef029e0d943ab851b06fe19340e580d704e512361e7842508260e8424640d78d9a035a481c91b156e3ef450748ed88ae48aa475c1f311a923061e38416916f074c99844e1a3fa1382458c01322d614d48b948ad8a822bc243dd19507d50d9e1b3828c907344fc93947f583d6434a36ec74105dd13865ed84e1184113d638c908e89d333e44c784e909ea30a230dc7470c35163e2c786dc8eef11ac2348fa08e8b074c0e581aa864b0b34167832526320322108c2110e861d346154739961a467239bc5f70bea269a2e1c5f72161120e2e184828e633c7c1f98e508dcf15247df419f834a067c06445e1a37a17847d646af802220e22b3c5670d5d1b7682a84b71c5a1af2345c68b09ca134c5b6432581920c9414946d9831a39e235ec58f10c5135e57984d715d51ac62fa8be88d57134c2738afc8d33275c03288ec8ccb1c94332464f9f5a18f2194d19524120ca4193864f02f51a2e5c38b6e8d13161430c46779cf20fcc7ad44c982f2132226ec99109ba262a0acc9f302b119be36a87308cd7018c21246658e5a1cd469b45e1a412465444e41238246483a1b1c3632549176e05380e48b871cb439a87391a6d048609082908b7f0c040fe45a180c61a0c3884599949e28822cac3f307fe3d7a174c2e90bb5164e4c080a511f515de2e18323204e1932291d291099d140e68f8d0e8a032514517895289bf28dc1ae8a54899b0fc4738449591e602944b7440b8d4a1a9c73f43e583e6433a1d5d03b25de2f6a1d4c26f0c4e09921d2c02b004a36f21d1c0bd0e110e56124912a86eb0dd4475408b8116278a1c8c3a9075614cc8af4375916e4702172c9c305ca26da1b9c9d3068e280219ac74506e90bf644b8500817f02fc48880a511810bc683b8da285d33edc1c542db85b60ff41ff8f3c85b739741fd8e5885b343b48ca83e4856741348ca901085630cd484a428b8716148c5cb4289867a2d72143c355067e2532138c9d90932487a121c35106862dd2120c2fd05f20bfc5c0423f872a17820f8caab137626b20adc9a302b626920e4c8cb00ca26720b2c705029d058e0b180ab015222e20b1c96b014a23c2043c1a9017101667498e29049a3b02024c165010e016402481c902c61afc33a8921201e373413b826f255a0acc80b8613079e0ba48ee83a30d064c1c33b8a250dba445a0e4c08700b2058c3ad91f90d810596043805902c647e48c9415b8ba22672043c059201e021c0ad805906d615e402481630b2a24841e38287245a33f40e481d9264e09dc13782e9083646c41e986770516181a0b1c059232d056e02c91970b36403a06bd18b219a099205fc0ab015222c204ecc0508aa1ebc0548a3281371e648ab40638c1a018a045c2f1137d018e06d826480b3026c8f88049011608941b58063013601640bf83cf01ae14c431784190d06016c134809d05b64da204ecfbb056246fc956812b1fc600d405c852d05123fdc0d3870f229e02741a58331066a07c49948b50813b4b3461b89d88117026c8f8808b00c6026c02c817f013a3bac48190f70152056c6ce822f045238f204ec05900c6106431986270c5e0f3c045809b00922c3c1d280bf26d204ac0b28883089a3fd40e58163006e3e0c1058f850a5a41bc1f4872d22ca02740ee416382c60afc23c8a211fae48220b2d01705b102fe04d936900b2018c1e78cf507462c3c31986270c5e0ecc045836b0136012414b80bf089a220c2b1815b13b208fc2cc824f259a0ac40b2423f8aa61cac80b856f0cf6004c8b0844b1d5d02fe317817f017e220c2b1815b25aa02944b984a512dd02fe31986270c5e0dac134830b017e4b2428587db0c3e276426f81dd08ca3cec758811b0821077617f82ed163502fe18586330c4e154c15980bf03b9022e02c803502fe189c3198d35017202dc226808b047d089612d84cd04de293412182250481035e06b83ce847f09941374163a4862c8a05fc30b25f209ba04dc0590092) (ReplayFast.packedGroup 6 0x24498f870f1e464c5478f83f505611cc61858b01057d0c2e536830b1e4e346c398817f1ced1cc61d18a6c86172aac78d82b71d4e29b43bd8ded20fa39440c683c30a820fb477e824900fe21f439880dd06151cc60d98e510ef637b41858b05140641d43984aaba15629b65368ded07823dfc78d8aab1d4e2ccc5368ded1e5239441ff824f031a151425890050012020403f87f91e3e3bf47bc89b502862aec7748f27166b09541168cd896670adc7538a6d02be37b2589c4b522fd2aae07e803514da37b478d8f290392092c85b8efc839300d405b80911e3e0fc40e44a6d9e52346c0188f1b14da092c127820b1efe3bf4728852d011e1adc07a928d02ee2a640d3873c95334a9c0fe4a6d91423ca40188a6d147f03d451f4a6d856e3a9c0188f1b1ca206346778f271a36082c43e852d21be29b454c82471c1603c47b44a99900a07f2536c3ff0a7a3bf403f84b10766422a3bdd08b020219aa058c07f0f6e1dec433917501620d0411b4a4f87820efc70e489d913a46f2510c38b200a2882519c02b005238ca00dd1a300361042517c40d079d0a5610e82948e671c3c0cf8f510e65288e3929304941f158c13849fb8596154c5ea40bd8e1e1c3416585530179278e4f191c8935b0fc475049758a2614445e6483d93ee09ca1c1c38301fa06c208ac83d071d03b608a80ec8e1713fc36987570e1525c693187228aef15dc52949698bea17dc54c496182020122192c1d302ee2c4a090c3250241253e297852b13f5252e3a184eb20d525263828ee2928f040401891389253236402449278c523772211c17f00ed10862118420924b18e40848c9a90fb249c24c89248f9f16e497547cda2662e4a34ad24b176d08ee2d7823a896300a425890d88d2307bc0f68b6e8bb32dbc1798adc8a53150c3e687cf0f96219c294887f0bb218162bd86628b3301dc02445838dde1772211c17f08450a0e07e8426842b18fc14182150f4514ee4a5859889b30a8c7ea44a184b6089455d43ed947205fc1d1c66b07450cce1e08332874718bc213430b8c5e0c2a199c3b51c110c2e2139317060e035a16fc2d3044509ae2c1920282eb18142eb894682b7253c0ad417384d607dc07e8a0320e6437c0ba83ed060209bc1858daf055e1a5448e8173044a382c16f852d074505ce501818502e647c41d9833304e10c2e13580fd06150fb613580fd140605e486f874503ee0c3c1bd830b1b5e1c2481e872d0a750cce0c08e75149e3412185ca0322f206ca0b9c1730706106c5d6426b86160c0413782af232e09ac6d7830b01fa034418091ff0e1e13440bf810309b20fb4250841b0d2206044a4833325fe24a2348cfa315e21a4422f44a182fe108443e84a1030121f620691ce87db0c0426c82c10e1e134414b850107da0ecc43e8225237a43da43ec0590056316c1c58b3d0ff21f2c4b0824d10fa3d5a4b0cef910c23c223afc9611ea513663e090650daa07441128b330e110fb69018b34861709ac387830f0eae3caa135c2af04d60c04133822101fa465c9b483ed09b23c0c51793490616283c3ed44d982fe43fc25287a087db08840bf875f1e0628bc185889709b2141c1f68b3922011d7e110817f21fe25c43af896906aa12945f04969935a09344b4830b112e13642838a228ebf0fb444b830b155625d478343ed89b2141c73c8a23049e3d92135c2af02fe0c3c3af826f01fa03cc08191f108360fb48de8a6d1dd643dc1358fa3145e3c0c1ff89ac92eb09344d6426b946609ac3ed825f04da0a24283409d813a3bc21f6c26f02fe1d7c18782d1064203241f68974942307bc0f68ac88b071404494892b0b0619da507c8970a0d25d628587db04e1129e2538bc88cdf1d4c8ef866f176d24768cb891d124122ae455918c92e325d42e98970928f17545c84941942a283c508936f1431025e1668097019114e63d08538923b1a342c4491b8302294a199c3331236251c198895492370cf41a48b369207246c4a0891d12052ce673d818d1db1290e7ee8a42965b41740af8d04964b36841ff8dea96472b744d190c115810bf687382fc82e705e40b98f6d195a14dc7694b219cea06041558d049627382c13243a38e4a0e8a588d3570df6078233bd2070ced248e04c8923263119762d7841e8cb3196432e8a18961b2d845d08ba517464ce45cd4a398aa2462a514c09907d1248e26283ea866728e4491833314510b2e29582ca95fb2ff464582491ab50c861318d42812f025c1908b85052524ce1518f54883f150c2ee8fb71f610d3620f893306992bc625e901094473d3c700822d1dd9133683f859509992476511833912392bae5648a15069224da0c0c1811e9525a64b48dd28ed3151c3b44ab3956639f41fd8e7895670ffc1fe8f649283250448146618a7e1982558cbd90fde2ef2330c6a10cc11cce399870891d307b40f588e8932b277c2e88a00827346ec09c42899fae0b3c44b4287850e0a244ca46958a66087c34a824726812aae19e835516950d8e0f58362949f293c124824f0fa63bea527c7d31c82092c72744c189820f9a51bc7d31e3928ce1358a2f9c6a28bc1248f9c945f3c34772822d1bbd26b64d68e66944b37241ff8d9a944300a46cd49f39c3e0fec70c49e59bd60fec6f449e387f60fc476541b599fa06d24ecc0b9034e2d8a4e8c541071124ce8c1893286cf))))) (q (q (q (ReplayFast.packedGroup 6 0x83c6198f7f02e5083e1868cfd1f9a104c08e41a3a3e207ec1bf8307215607ec1bf8757031203cc1b2859d0d5a499c339892d041e40f40d1823e8b3b07ec1bf83070eae288c0a186b8875f0c1c88a4189a01e47c407e810104ce445418381891576050c57e418983f60dec079836508260474133805b1866050c1038209001e14ac1d792cb237a0334391830c81c7051c10980c500ca038c3c1877f0fb23ff4164871d04b1041e3aa9070807701fc2a285af0312061c0108f7105d2401458287410ff2037c7c482390bee187443c81c5020e00ec0aa45958b2a06840d383ad1f81165607b8f9a80670fc401941a981fa067209dc2ab021218e47bb40338b8e00cc2ca8e70822f0ed463440ed8e02142a019c0fd017203f41fd8f5b00663b346b281a1034e057c39d8e0c8067359401981a90276045c076913e83ab07542ce46ef8a8a4c3a355c1ed21a918862728990859f1cd416741b9986624a2029c05303710f8e06a83e2898307bc4744099813213021e5c3cb128d14f60bf8a38808311bc020428b8a7a0a2a2f2cfe113190ba62a282e88b3b071c73144d78d56135a2b3c17f14723e1c83285e48a6f0cdc856448d817e21f424688be8a330c2402443ab928a1ecc72c818d1d610e561b58e76802b1be400a430b81d21e249ad421994b6174c5f44215842a1d243a58b64842b2ecc3a88b66823f0eac0ac409599be12d429b80950896339c08f40938126372c10a81670ace3ada10ac3951dc238cc10a824f1d8508560498dcb1c66059c10c8edf02863e840498dcb072a3b8471981671d6e086476f8143055e3df4008859d1d3a08542d485ad048e3b4444b83ea842b1ec474680931b961bbc1e083951dc2151471983ff0716200c0b38eb704323b7c0a182af010e0a5c7be80110b3a3a743fe88670efa1fe43e5880103fe18847b8830b0dc23b6c0ad82151dae01948bd8ed10b8a345210cc0931b960f0437783951dc215141ff838b0f623a34116821901ba14623d8c4a11d3a024c02485670b3b0e5477080931b960f042a28e33049a1672377c0250126372a338c03501fa2d5a2cec3f51d8514661e185410ce10e562ce809300921bbc0498dcb0a323b7c62f88030efa009417190ab1f420e8c1f680dd072914660498621199e14621cac3951d391bbe2a8862107e6179c2dc8ed08a33377428c80488ce301b40048b048c431ec474e86710c4238ca338c62f1dc2024c6e5861112620f0c37746218c5e3b843d88e9d0b5e15140498dcb004a05fc3088fe5006a3b7c31083c30ce11ec60498dcb0c623b7c1e1862f1dc2151401287b10c22128474687ad257a09541ff842b1c651ec637780931b9608bc1168e8d1d6e18bc77080931b9618442508e9d078624c42b38e328ddf18c476f423b8aa2179a049ccef1dbe333c0188f991dc208ec080934b04e609dc296852f04aa422c1d983c91abe3b247198d950ff21fec7c487630eca08e474e809309423a347e8937d120a11c476b8eb706f234721faca3307fe0fd211dc0311f323b840bf823b0c430ffc1f88e3316ae3b4211dc0311f323b846778edf0a7a184421183b3269614b411d8e9d09423a342ae86211d6e08ac5cb83db146621742158f7904aa3e32310c17f1ed2091413481fc847700c47cc8ee119de3b7c29e861111421bbc00186211d6e3e84157824b010e450c18a88651f1208ea310c6ef00623e647708cef1dbe14f43088423076618840bf82e31d86092c8a188651f121ec412a826f0eba11347e546ef80623e647708cef1dbe14f43088423076616bc338c2e904963b0a310c5af1c6628cc12682e88b3b41f47194567806a03f45ab8ed11fca3b7c83e8ee118b63b0c2ce8611147e372c1e183f10b5a3f9476f80250ace0ba412a824b08563a722cecec3006a03f45ab8ed11fca3b7c83e8ee104e609542ce83c30acd167681580fd04ee0de41838ec320fa3b846678dcb1f961cec0d08edb0b2e1c3c37786708acf0fc487987f904323e2474684a11d3a092c42642198ff23de4012855d007a08b495e861124f60862243d1cb22ee105c396848683470e9c95140718a9218842ce85672151012e03891210096013460c419d933a40ac15b911d033a068c39d804887530ea4226931f0e4e20f21d4c3a904ed1b2e538893d14ed162e1168f8b111d120e365827f161111ae0c8844988d6111e0158133204a0e3a0dac1b508910cee35b8e0b03550b5619d82d5159e28641988abc85ab1b84506833f06962ada0edc5470cd1073616981cd04ce0c3a090c48303b634da08ec4470241007608e82d515ee007229ac2270a6a162a2b5c56b215e24322b5c12d23d50d9e5958a4d16b10b7e2a6856a839b1cb439281cd05bd0b3e39282cf06cd254e33a869518a90c7e33a831e914b19d43a990708ccb199423f42a99f620aa44a987fe902f11bc452477b87fe47ea398c18d10f9160e08083cb22710c2e1fd8582809f013c7d9408786163c5404388a11bda49340ae8ea687eb0e2c05887fc810f021c6f6830b02ce3c52158c54d1f7d07262b48816810f04046778f27010e39443988f2907fe0c2c78a90571dd2157411586a715f5021e07e80b9010e00d43988f290616346c7f182770a5a11340fc8f1b057e3dac0ce86b70e7a3bf46f6824b0391021e18582bf006a1cc4794830b1e3602dc05c80871a6a) (q (ReplayFast.packedGroup 6 0x216c334866308ae1a7c2c0857b0afe0a2c0018005000e0f7495f8361062e20cc0b8417d8dd6150c2d7823710ca3e243e5817c83133a8c7668e99062a2a0a0bec639229905ae15c8671056e002c07885c70e1e024c37589e314b1010e01a909c80170adc0058043021b19c475d40458b8a05f435b4043856e010c6de800b006a01147be83c31d7d0116021800b05720adc04982af1d3e18e410180f10b5a36f401a85431efa3afc1d283f121e60ba47b887f90c221b843d4857d02b5010e6af800b8016422c15b8e290052002c15c8093055e3a7c31c829707660f3475f92cd1859002e15b8e2900863a4c6de80210572024c1578e9f0c7203c414b86e900160c6c18c807f0a860ffc6578cb307822c1407080df00fe150c1ff85af004218e410190051ee212c417487f90dca06544ac8f890f2e08e47fe876f10a63fbc2b080450589010e15b8e291b7a008415c8093055e3a7c31c80f10a860a5c119804307fe1ba400590491d7616b4040810d01ba038495b8f7102d612c2086c3c11609010e189800b856e38a46de80210572024c1578e9f0c7232bc65980f1052e0ffc374800b259a222a005c7f910061f2c3be828500160434021810f21b2037c07087a481e30ae415b80930a860abc14b80f11d3e080c31c81891d7e33bc2a68dbd0c624b3468c83c1246a1fe43ff869b10b6167c33485550b9a1ea20c4c2b701e20ae404982af1d3e18e41018cb103320a5c1108dbd269614b40c482570d6d062615b80f1052e0ae40498199055e3a7c1018639044236f42a18e2900520ffc14d838b076607f40c4807685370adc07882970572024c0cc82af1d3e080c31c84a11d1215742a187f90ffe1ea442d85cd259a076a110c4a11d1215742a18025078608b403680dd1a6a38a405482210ba64af2078c19909420dac12782b9056e024c2a182af01e218e47128e8508563f947f182551d4614b435b82571b7230141e187af0f5a20042ea8c5e81e30664250836b05720adc04986eb049e150c157829701e23894742842b1fca3f8c0ff82551d4614b435b82571b720f0c17787ac82f719a4836888881e30ae415b809308c60adc07882b901261bac2a182970cd222144008d1881e3093c0cc82b701e205ec6778fe51b3505ee1b582b71b8e38bc07a8f691fc6095c8e940f18332128415c82b701261bac12782af052e0a6c6cd8e2100624d2c2ae852d0a5e03c40a8c1011ed103c61b58247112e0d7c281817b088a112c0a880f120a10d7e10185430cd221fc44287a90eea20042e7800520590a6e0cc84a106d60ae415b80930dd6150c15782971fc6023c296852f048e0c4c44b82571b6a157414d835f0b5a19c46e0435f9afa1e2a14dc093245e370c33481110eea21fa12bc2b701ea47a40bb8a99034e1cea110c3c3004a0bbc5cb4199856e099c04f82b90126150c157829705c63f947f182570a560884100824b0b5e32cc6578e9f196218e46af8dbd074a1ba475e92cd11121fe43ff87a90aba156c7448eb91f4e014c3418c190602216c2ab86390a8619a488f86e50dc61a742c088530f2e1fb40cc8371121d088615b82670442357c6db422185720adc04982af1d1e18e41018e930dd6099c7f1852b1fca095c2a18297004a088437482551d2e0bbc07e829a85df150c2ea85cb18be1fe43ff87a910b6181214dc3c3193e1eb47418fa700a6306405c4221856e00941338fe504ae0f0c15c8093055e3a3c31c82030a860884116855d00da03741398611257a0f6c2e787aa80db00f4116802507861dc42ea806c84cf171c02c824b049e388a110c2b71d0609bc180822084af3afc1258e98846b37246f587d31c3d07ee067814301e6033c4b0837b0312106c080826703f605fc1b283cf00b6081c104800f0a56183c1d8811d259646f4107830c8423158c82e815d1a09033e0c4841b04ce05fc10882ef019e27f45f88aa512c20c041af8b28819f04042ce810100920b8c17782110d5a062420d826705361cdc4f489ab13be270c06785d5028e186c439887910de1f644108ffd19d6355c12b827913f208d444b89ca85370bbc108869b0d5a062420d826706ce0a6c2ea8a930e462ac214dc21104ce062420d86ad05de0d9c344886f0536127c54f436796322c7454485f50fde033c43c886f10423ff46ab8257164e08cc11a919516150bbe2528211875e4da43568189083603f4133817f05de0b045268301247a1b741b3821103de1ecc28e884310923ff443a874b15522fd486e8b5a8e9725a43a58c7517c10d9e6128aa71852224c1b346dd86024452177c1890836099c0bf878905de43fc1d78c25154e2cac5f98c29019e1b72177c7890d5a062420d826703f605fc87a923d17b230945538b2b17e60b8c2ea81470426033c84482ef0f8a1c4c8cd478981fa1e243d887b3247a13443e49059179213b44c247c981fa358a3d9c4d109d22ad4310c62112d91ec692a936d20751e2635681890836099c0bf83af03de1e243a58aa9165e2fd40a382ed042642243e287c90fb2212c16487130a391e265ee8a95177e2c6c80c80cf214234923a5c5d512d2423a391c29b10dd1ab61d791968b3b0c04024429b9ffa1f5c44a41a382020b8c02441898842062411f81010092068c183837b0d1a083e0a1829a83474a84080804906f605fc0d1814f01e6099c0fd8365175a) (ReplayFast.packedGroup 6 0xc54809813280ab357c10d81fd06f20c1c1b281990062082c296810f057233bc00182af052e015407881011ed2091412380770e7a09a4189817725920ecc0bd806f02b644040e6835517c1056e0ad80bf02f907362c2910106aa2f7a037ce75039a1a840c680a911790156845821b021e07f41bc830706ca0884018820b0a5e14b42df904f00060abc15c82b702023da4828873d00aa1064138863d07d21f6c25c8af480ab00c4080806f009a41447b48cef0766082c297852d052e09cc03189f707d21cd48b180550ef243dc47c80a90399086e0fe8307232d073673a84cd0d421e840be4199833200c4105852d0b7e413c677810f00060abc15c82b7052e07f41108307020206249668c5b00de3da401c937104463d547a3821b0399088e1118f451e86398435083ff14ad088e9668c5b00560e343fc8763039a2e641118eee839b4b3442f840507d2246a0ccc5bf209e33bc018810f00060abc15c82b7052e07f4183822103320626080818883334b3462d802b071a1ffc42d87f90ec607340cc8b991dde3d0c111c4931fa10736015838d0ff21d8c0438f551de63d5c7a3855d1fa2124c0e642218062075e0288fc2839b080c1c687f90fca17542e585d316361ea45f0827d25922d220ccc02b0d42242464e819b1e3214942e987e483130ecc89c8ca682fb393c740863903ad05ee62d817b049e393473f86eb113105ee73e8f671fa63c920b5ce070fa6378a087c0cf0aa2000c15782b9056e0e8c0bf853d10b2159c7cc907d23420dac0fd800f08be31148b781b31b8a05ac0878e071b4a378c43b8e0082d7367c6f08dcf10ee376a087c87d04da09243708da10a1a36ca067c15f000501ee3b4932a800701ec00183ed0aa23e64007830704de0c0c1d1862f01e621644dd8264808f1544005c5b9230d000e15c82b70126000c1578ea50c7201ec18381fd1b92002c34d82971a42011a00dc4b51cde006a03dc17d006a082c29580cf056e000c15c8cc9001605ac0b98b571d9e34840c4809f01263b7429f82af1d4a18e41018dc919963b0414b817b033234d405b81451f4e3a6c03d8e8b062a16cc2ae878b10a2043c3db8363047905ee012853f07161fe43fd8f891ef205ec3b282c1039a3a2c116897d257a301434f87f4839b12841118e9b04aa0c5404489a68313033c15c82b700063324005816b02e605f401a80931dba14fc6e48ec1055e3a947f186710a5634847678025031208b474584a11f4e3a6c18a80890b6606641c587f91f1205ec11e82c104aa088a0ccc9d913c5062635088c682fb000c06782b71c620ae4049800b1dba14fc0b58dc9055e34840be8189044a3a2c2ae822d0332288465a87f90c223de48038272833303c460b4189856e033c0b5800b000634846e480210572024c76e82af1d4a3b0414b8189058205ec3fc81988313024c010818903334b1c9954189861e3b047528e9b062a024c3fc87cb198e3b541248f891ffe3b3c40187e906da0d5c1ac818503261b842848ed882fb0adc067816b0016000c15c8cc902e505ee3e58f79111e0a0474584a11d35033e2a88f9902fa19ac42c82af0ace05fc1b583ed002241f40b5800b05720adc049829705c6106c067814f230a117c18786e105a645bc0d981891d3e3afc75e86390a821ddc0bd8dbc831324ac28086a10ced05f61b583ed20fa154415b817d036606641d1417d856e0abc005816b0aa241f47cc800f00220fb40be82b9031106660bf885922de07340fd845e8313024c14b83a30c5e033c2b3814f123e1b8474f8dbd1d7e4b3431c854102f505f61b583b319ee0e8c31780cf19c64b8c2b3830f08be0b4c8b781b304d505ae005800305720adc04982af052e46847528ec11dba316c31c86a1077e4b1c88f8f6310fe001401487cb050a38c47c083131d36023e66a8fe28017002c161800b0c561534183830307da023c833866b10b2117a047c62b0aca0b7c22f400b80060ae415b8093055e0a5c7528639001605ac34d808f211637220b5c00b2541023e1e08046801718c41d982b9056e024c00182af1d4a18e414b800b0d360c1c0fe8dc9008f4b1c91a400b856e000c0058cef1b91002e00182b70a9a4184745859f0ad23b1c023855507660ae404982af1d4a18e414b92c71a3248d43fc8763225d000e15c82b701260a5c00586eb011e000c231800681773ed44c740078a8619a4836888a80070adc15780031c4a0ae4049800b0176001c71140bb855e02ec078d17f112e4122047c00305720adc049800b0dd603c42a182af0a4e18e471283ff0bba21ac400808f111502ee00182b9056e024c00586eb01e2150c2e382af1a0a02ec29386390bba3894750886b0052200423190fa81770adc2e380031a0a0ae4049800b0dd603c42a18297011e19a444288811002219c2ee85ad111638aa047c2b70572118c04940039fca19c401a82b9056e024c00586eb01e2150c1578297000600cc4d682030c7205ac0478d351fc602ec0bf852d030a1adc18990e706b6269453d87e70b92324a0b5c3f11d2a001e2318910800705ac2688671006a0ae415b809300161bac0788543055e0a5c0038189000608dc0be886b194a200462f85951b71000e6508e8f00063a52003c035055e3f8c31a8a590a5a1f0435b40038c72080c37585430b5a35e42948fc710ca21a42ab85591f22))) (q (q (ReplayFast.packedGroup 6 0x17403d804880db03c4760854500da1284749826704023f94309807b20563afc0498ea9052e1a8c117810d0ff61d9428f858d0ba61494177410d81e23b0403684a104ce43cc086406d9d12058c036817382e63afa036c02501e23b042a2806d039a02a41f8817b821a38a20b9c05d00ce01220b1c0f11d82151430885d5200a1fe47bc816302ce3aa20b1c03d00b2019c75f8b3504e5016602c80f11d8203f41ff8e2880b303c4760854502fe037408080fd1b7a38a40b18a210ff23e2402c8ea90196019c12a8ebf0472115474984a11d1101660bf81011b7a058c07e8e2903f603c4760854501ba05cc582805909423a2401e82290ef505ce0bf80dd01e23b04004807f0ef63a4c11490b51d11058e1d983c307723afc1588eb882ab103c21040f181e246846de413b892a2952087d1391d7103c602e80ef816a0122067c5b90475032e13781fb04e5010e0218f0f04923a0205ac0032155023e0b1857710f901f62ae858a80f7000c815406f80060c22035c29d223d019e0018142808b019c03588c28087092c1278e46800f15340e44003819e000c078810900aa0abc15c829705c601bc03d8e071896311c2a3846f008608cc0038da5008a08946fe818507e2111a003c46f005618e408483ff000e222c22386e50dc61fe43ff81e3030e1f2c42d886109b2447c0a389b90d0a1f843f187df0fb2071442b82c900fa16ac10b404380aa01ec03782b91c0e000c015829701e218e4374846f0a8e311c625810904060b8c6e985af00863ec422387f90ffe1ff40f18f890f961ea442d886710c21364334911f028e0c6c18c86e5011e065c0aa8fc50472032c4ac8854811f1a1c3cd87970fb2214c2af82c8808701bc03d80551ba616bc02182b91c0e000c015829701e218e43748e01021e151c62482af056e0ffc1f88da51bfa1e9c01a80910976023c6ff813b02e603bc05a41739c0e11bc31c8c49040606140d381a102d621043c688230f5242fc2aa8471072635c46fd413b8d360a64901922081df05fc2d28172811f015403d806f0572381c001802b052e03c431c86e91c02312404a407b80de010c00180f100aa043c15782b9052e023c03d80ef027638440bd83ff0ce236ca0bdc05505720adc00180f1008601bc047807b052e043c0848de1055e03bc18a824b0a8a111c9178329144d04ee2a2810907e205ea077c07b052e06346d981851bc20c54084813b049600d4122407b852e18e42a186eb005611bc374807b0a1a244411181db030a376c61e8d9f10fe221401a87cb1046200426c90fb0626375c04880b502fe03bc07d81911bb2124485f41918122048c66f8381228e322a047c06f000603c40848055021e0ae415b8297011e04ec375850d030a08946e2413b9c3227cc2a2846a811f01bc00180f10212015415c8297027615140478db3031a0ffc0bdc465088d023e02a82b900de010c157808f1a6a08947f2817f21ce293c3e1413b80de03c400182970c72150c375813b10fe119c334413b80de03c402a8003052e1f2c41184d90626023c375863908de076c003850d11020cf44338d791b5245fc58984ab087e36aa037c0f100aa043c00182b91c3e38140378ddf02f6143442086ed0f1a1e3c70b87cb10461ffc26c8fb10626023c82e917f162612ac21f8e1280df0ae408780551c3e000c23780f10c72381414b831500de13646d887d10f9600d43c8887f1082076c0c2835502764274707404381e20154087800305720ecc0218e1f1c0a06446ef831509b206643e84191821e01540218e050766000c15782b9056e08d40bdc185031a08946d84043857201540218e0701e218e41d98003055e0a5c0b5802b0dd201ec0c28e010dc2142a021c3b301e2000c14b80430c721bac03dc02b08de01ea021c1fd0766000c078810900aa0ae415b829702f600d41d98545043606140c88e19044a378412b92c10ff21ff47c488670c76010a12bc3f11c22024425a83e7083602d2122c635213a0c9c70883f1144d089601a87b4843715141d98109052e119444f417b9b660634127817b1bc215141ff8449096238640408b131c2107f61d9821b03f9088e013818d1249010e0218e1083fb0ae402a82af2462000c0788109021e0adc14b8c5b245e07f4015838d113e1fe41a08fec83fb0ae402a82b7245e0abc918800301e2042414b81fd1c2a00ac1c6889f0ff21ff43e5882310ce0a148aa8315067a12ac6f08d7922fe38420fec2b900aa0adc91782af2462000c14b81fc84370ae402a82af24620ecc00182b7052e48bc11186eb0435088e00180f10212015415c82970a8a227c0c68fe51b65086e2a181fd8cd222140ccc801102d056e1ff819881e30abc02a810f000603c40af8dea81e30abc15c8087043607f402a810f00060a5c06780f101fa00d40158c3f010e1bac2a18d351b9e092c32e83f11bca024405a8185012a20d46f340f188de1bac0ad8da1164a03c20fec1fd0437000c02a82af02be378a0fec2af0006043c02a81fd02be27920fec10f05721c3c1578087000607f479086eb08de2f2a0fec2af0572021c087870f000611b43768bca839b0f0c11692bc8333093c099418f833206440c78e6683331b647a7417d8c7241ea0a4c149163d05ee2a283f482b736841278dea82671bac2a1901481e3001c293841e80df063401381090c72) (ReplayFast.packedGroup 6 0x318a1abc3b3128e00e66ac803906ae0edc6c943579ab200e467783b918c50d1e014833280730d1c63180390ec61fe41ab8d95193100e601885150a260e6467680391b260f347dc4357868e318c28a851301ee067404983570ff21d8c1cc8ced007220dc6c94357805615141c5838d07e20fec22c8d6f1b1602546bf43478a2a144c01f83991012204c1a38c99064e19c46b743478a2a144c01f83990ec61fe401083338a8a459a198c5150a2600fc1dc8398864f0fc41eb431da3524d3c138431b879a109a18cc2e31aa6273c347925084f3386c0ae8edc84eb10d41494229877e0cca111c25500b105a60b4827502d2088c13c831913520bd41768a81150e1a3c1148d4c86330164139427984461d6c0b482e3089a2a8c111892f13520bd41768a81150e29345458a9f063a09e40754275951a0be44d44169953e05a42518a8e82d305a45484241869e01520b4ca9f044609d4546805911a60904497925503f22a040b48aa30f320c146ba89a9150e2a74032814709aa281c054878501ca1c4c3c187d9058e09e413d90e7151505a654f805911a607ac111874309d6147442388490f2a17a44d480651ee6123c45180e9013e2a6c54b81c1111a05a409390de84832a7c13a8a8d0446016446984ed014e0904540831915461d0c7b989a8863334ec2cd8272848301644698a9f063209042ed431989da1e047fc9199140d09d654f805911a60c642518a070ea209d454b80c721662a4213aca8f00b20db420c827486330c645408343140d0c661118a0706960cc45518a8b153e19d436a92531135090603289a884472a8454f40ffa53e260202cc059063603fc4f7822313ea09041a18349066226cc48989c90daa2be429e8c2325a509064f781ed02fe27c425189d713ba4bc420d89e6844727bc0bf89f10696174c99f89e70946106c4eb40ff86360164111832703da090407f8c0d0696174c20d914b17c903fe12080590636088c193834703da106c07f834b0d620c6207fd0c1267e03fc5dc434782fe0d5a18cc17f05f20d5c90642418482016418d8223064e07b408083190baa0d1c17c841b03da48342fa8be3091e2f921a3c7530d1a1cfc02480cd05c6170218cc2410ea60164111810102fe0db45e282f91cda13449ba804906321a3439f83468483016418d8223064e07b40bf836d048217943f88875083625342fa87ef23de2f221abc5d523190c9e0bf805905f2088c0808c0906ba45a45fd84d100921a341938c1106321cfc3a983478e0e0e542c4432782fe4dbc5e3422382fe088c604832189462e8a111c05903da0be40bf805924321fc443a831b06da0c845478ba104462c345cd85f5266a08fc63a85790d1a2e9c18c858884472e8490c87f3109618341938ba71726406430484d109da2e7c8f8823f12c605e4221909b1f521a343a98222864f4d4c5c9432180b248643f888750636128c79b913c863701648e8831b133e05fc532874f0d561fcc42581ed05f2298c193832114d10c9e0bf841b14c6299452d93350af2247218dc17f14ca1d3c4cf86ab0fe6212c0f6831b14d2298c190d35314a50c6e8cb83198cea2b5218bc31706860d2c579431794d20d1c50940d182da25aa02cc1fb05de2a345628a3b01a2255c09e8ccd069e0162068cb7d062e2de40bf8b7f147603445b585d5020207bc0fb841b00922ddc18485f502a6423c06481790c950c5e2518b608627174c84742ef8202000c024414d8d1a183458a83a10e22053411192a280370dac00d409586d60252174c36b0a690b7e1b5895c803b0dac00e404b86d6012a038c36b00e10b161b589fa85870dac4a442b986d6199215bc36b0cdd025e1b58096823b0dac08e42b186d62c42157c36b064104e61b58138853b0dac28d429b86d61af214cc36b0b1d067e1b5819e85270dac149428b86d646ea142c36b23450a061b585bc84fb0dac8c0426d86d633ca135c36b1a8d099e1b58d3684cb0dac33d425986d635c212bc36b0d65015e1b5805684970dac632424586d62b3203cc36b00f1008e1b58022846f0dac39d422986d61892112c36b0e51088e1b586b484370dac208421786d61932106c36b0c85080e1b5856e83fb0dac28241e186d60eb20edc36b0531073e1b581e083930dac0e740cd86d60332064c36b0191071611f849d09222fe20d3c5a32189068692680031fe9066619c8054832f245c5214191853e0a8404941878b764c420bdc34f02e704b402a416d825a04bc56d4163881a0e42087c46308ca024a086c003129e0832078c003057d01b600190a280ab01b46de805920ae01b46de8cef00da36f401880591d7e01541d983b7021d01567448ebf0aba03c40368dbd1142236402a8c7f259a3aa411588ac81e303c476083f107fe05ea036c3c101e23b042a2810d1c520ffc80287fd10ce200c3be87f91f221d8c0368025195e32cc0b18ebb0b5a02048b6917b0dde35e41ee84b1018e17d4070874109c605b436381950f2e1e7440e88310ede214c43a8409210a11dc888861c82c703c47608545021a38a41ff90050ffa219c401877d0ff21d8c7c4806d004a0f440b18e8909423a4c11c8fc5225608dc12a80c50bee17ec3a0805b04b23ae47fe83bd1215058e0b980f11d8215140868e2907fe40143fd87650ff23de4116855d07f2223c8238ea905821a6c001830c821b)) (q (ReplayFast.packedGroup 6 0x20e04a805106b2020c6298b89186a0ca41d983b512e6313a194c00708c600ac0e18c5d0a26143c40b92770ff21ffc62b8763105e12d466f84a9200214b434d86a5081a310c627836b187217fc20c82808107001c0128d190782057c3fc92770ec60cc4194835b1976020c65e435b97124a4a1acc00708c600041ac80250782057c08c927724f90d660038463000231841f880271fca3172194cd49171232da04ac05101ee02541d9804a822f160c6aa409580a203dc0ce8329000e118c0008ccb012a32ec193880f19c90256003846300a200b4048898f012a32dc65e8af506ce045c1e68cc48653001c231805101ee000401592770386012c1e68d8f1aee046404a8d6680a300e4003805118ce00ac23781c31922076e0af81da82330c9c40790fa80a300e40288c890072046463e42a788ae49d4412882d0a26143c1ad4119800e115c93a882310fe20a43ff8039000232542a186eb24560a5c15382a118f231cc9558119192222246808c3080a300e4194805119090ca601c8c7d0a22143c25a8b13256231c41948c73062a2d52028c0390002325428783f104962f1201cc00700720d842a1824b00520ffc937835900a20e046ae40518496001c1b0854307fe0d6401c838b06be0e4c65d8b930a860d641e083b518a601446a4435f8052150c1ff838f0ffe20fc1af882f0ff21d8c66085130a1e009c6c192ab072234ac62c86a5078212a21c5c00706c200e4125838a872714441ca438b8052150c1ff838f0ffe20fc1af87f90ec614441c58393072b12d45e14393804e360c1c8815f18b10e461e5810124d2353c1b58ce8871700a42a183ff071e0d643fe88670ffe216c1c5815b1a650e2e1558d32870314542898bc117262ee420692a3094d0dc6289850f179d0dae28a8513073d0d9e289850f07761a845738cec86c300e400080070a8e00a4231807506b2363c6b5836306c235521b2c3c124ed0d8e000800708c60ed499587f90ec60cc48458c6086c314541fb840d18c20f045cd435f880249c209dc5130a1e20a4417927509521a846bb40cf82be331201cc007005201d40038463007200a41d98001000e4cac3fc8763019e0ffc6c78d55079a0cc463040cf8a1e2f1201cc0390766001c2a3928b0052000428a8511078e092c995813b0ffe363c6b3883f07fe49c420680cf1b0504ee00380290385033e25a8bba80730ecc003802924ee00046bd83330ff21d8c01c8d4b078e01d46bb4039876633b41988d77079a315a000c00700720004067862f076604ec3358c790a26143c2a88a390bce31c423186a50b7212a4642882b1f224a1209dc5150a1e106c2318be4819f000409d80cf05331454287817f016210645de80a911ed04ee31780070a8e00041d9928b0052053c699824b26561fe47c485510bce462c2d48cfb0492410c09d831510fa34340c692888497118c003407588c6070a038c101186100060388039000e1544000854708c60d6464683ef004e324431480751a32076e6778c3080eb144428787f90ffe3e4441f928506c213e2013c5130a1e1a841df84a923562742000c007007201c401381db0aa2151c03a8463076a0004942836518e1000628a851310223e4440387f900020e620edc0751901009e1b1855106be001c01c802700e20d9c14c824b0ae201d46448a7924ea076c41386e1102617ac9428cd118e10d9e03a8c6686c718b4381814e86bf188c86641db800e118c01c863724ea20a441187ff10fe34643308c31148a324203ac54708c60d62038c027008e00e40038513190a32ec014835f1ac20d8c6a4855108c6070c6b3862919ae291403890cd14721bf43818c5303b634cc67d935d07820924524405180a201d21b1c047000e00e4642802719760d7c6b080290aa2118c0e183b51ace49dc3148cd700e2357464390cd0dfa1c0c0ed935d10c50d7e288850f073a0ff423487f90ffe1d8c411883f24ea13ec6ae818506be3524198929518a50d7e23480290aa2070c6b386291f7d009e0238039000e0d7c1b1802708de070e289850f03850d96317918a86c70d7c237802b0a7e0d8c3ff913a86c718bc42d846f029e1b8463e82ab0d42066a1afc35f192215243148927219a16dc38a81db02c231e21b0cc710dc2442a1afc46706be359c3148549124e43342db871503b60584691435f8a8e0d621adc6a1077e12a21acc3f307b2203c6c240bb876e0f0c6a780bb18b10d5e1db932b06573f2467641c3877e0cac995403981fa00e209dc5110a1e40c201cc62f0072027c2e39157029e1c7c28881bb03861c5c2878f97183a3f3c48340398c5e3fac0a780b90e1609da003c0071b2e00e409d8c99050718bc141413b827635bc00380471b2d05be0b7810b0ecd04ee09d8c630072001c6cb83f307b220447c8862f100e1fe41988c5f1ab21b9c6c9413b8072422a058c5150a1e106452e4039800e365c2a8850f0c5e41f40058c990072106c0a780b11f2e04ec0038d970aa2002c6b7907d07e63262058c71f0a2206ec0e187170a1e2f4c5378907268e307201cc0071b2e41f464c8551001618bc28a85110a1e2fbc52e8bbd029e02ac7cb8978800f001c01c83571ade19c464c802906661ff41ff854519ea340c12680b11a890d5e003854525160fc41938c9910261ff496080fd033a024a003c0390766001c6c983570786) (ReplayFast.packedGroup 6 0x1c6c0df81bb0e2e2f6c02780010162191c067850f0a2a2ef44318091004a429c39780f901aa105a07cc0010162191c43185150a1e2ef41d080d9a2662e52067c0010162191c06792c481ab076406c80d5082a04d4916867c819f02c404884b70a1e14545de80010c8e218c01287050e023e5c06780cd0d1a09c2067cca322c604f2058c091004a049c000850f06e22f1405880cf0df6133c0e8850f0a2a2ef4961848117b20e8424d8b94819f049c01280910a1e2f140588515177a0dc42858487074212745ca40b1a172143c5a380010caa1c6c0df81bb0e2e131c2648bdb009f013c4b7409180f21444287851517de009420c802b17a501e6288850f180201c65d7838717a500b600283f307fa3582015c00500020fcc1ff83fd1ad605946b04025805600b404a85150a1e2ef4206840f005600b404a83710002143c012911b097e0f8c138868d039e0e140178a2f04522e52012c40d005600b404a83710a22143c23f92a309021cb40e884cb004a3002016c0010b7201e42a7802d0c8e218c88d84bf04ce17f4866402d800216e403c802b00e200b420c87ce80f3153c37f862d0bc500b6000802b00e2103c03a85b90a9e00b437c826680eb144c2878075175501c62dc854f0e724c42015c0910002457400285110a26143c0158bcf182a2fe403a83ff07c22eac20c887100f100ae048840d081e00048ae8071000a441c95187250e5a0b0c01583ff04e100ae20780010a22143c6bd802b0a96113c09083e118010246000915d00e2182c048850f0a2a2f94951849f17e5024600080050a2a143c2108bbd078e0ffc0158705010716e414c929c809f0d0437a402b800a00a46bd8d171b1e013c2279087005501d6289850f179e0e1c5fc4071800a0004289850f1f2a0ad43b9807122ba22bc7c7801100ea103487e8bcf17f20ffc03cc44f1af501d657883e91f46435a038c0011f2a1dcc03885110a2601e40419109012201d45d440838106000203cc0011f2a1dcc9b28011056a01e405881b525c6025428a850f177902c60008f950c921dcc03c924710c5025600283ff07fa361a03cc5110a26143c8848091081a0252038c07100021dcc15a86491f2a4d940078011005e01e434780b10d021b543a98c4d04da103c1f440b18002153c2a58d8f0786318203cc3b3056a19242d38a170596153c94b8c9680e30ecc0008071000a0ffc03c4095a1fa3052048c5150a22144c7d68bea80f300043b98f9500f2020e3248f9510c61a5c0a98421081a121203cc5150a2244244ba8bbb00eb103487e407187660ad43248f9522ba3e3c017807104523eb40b14071942e05541584009801249b2036c0a7120d01463149228804b127c60f40078a9e02c495c4005800a320403a8c8d00da01c46448051000e319c00085110a26143c01283c70792324461888890ff21ffc411882f22aa12a4639869b0c9e3e5203ac051000a32040038c67000214542878037057a04f409f81a5039210545f24071800e319c00082bd000e319c01b90e480a30014640800718ce000428a850f08ba113c6468c8911be191c23d915b190a01c48a9813d192a01440cf4071800e319c15e8000800b001c633800100e22024409800508ba113c6468c890c8e456c6428327250a3254638854f0e0a44b48a985bb22160aec07c400580e21d8c3fc880b10520ed40038c67000214442898037057a4394644843908761484002838c80e3001c633836b066231b48868c3080db0efc1e08c91079630c2028c3f1082a2ef2027c63f02221102016c0010a9e18bc48c402b877e39ca012c5150049001e0038c8d0a2a11840ed8c91077e00e4640815f18620f24012cb9317360fbc2068c84800f1194000802b02be30c40128c81005a3254382800719220edc01c40078a9e18a41e691e5000d00e6195839a805b151401683b3079a0e341958c90805b143c013c3b51741009628a850f004a325408c802d1909009600087051b11001e31481a7265e16dc0e740018496009c0388051004a020c0ce8051004e00940af8001000e330403c8cca805b10345f24027800e118c01c807100a2009c62c802d033a3302016c00100a2361c03880070a2200ac08c8d61012213844c781851a9e0d5c6c183cd009e33a41b5880d10161e4c4148841087e34446b9854d1a6a01b429d4027807200040038027005601e4630802d00ea363c1e68363022d01d6003802b00e9009e01c80710002009c0ce8cca804f001c2a383fb019e009c41f87ff07120ed404a80fb033a30d207dc19d079632da04ac19d198900e6003854700e2014401c8001192a323461883fb08d249c441d883f0ec63e443ff8327071232141d9926918da0dac640802707ee3242038c09501fa00e4038409580a2025203cc54700f10256012800708c60252067c3fb24e1025607e8083800e151c01c8001192a323403cc3fb022a49c2028c09500a2001c289850f08c6020c07d8359019e432c0e1813b18ae49d4153882500f2317441684a90d4a4aac621413b88c6009468c83c10ffe49dc0b3813b2556349a0e1cc531aba00941b240cf86b2070c0678c5302be32ea0e1c025005630d2067c0fb02fe001c23185130a1e070c03c927726561ffc41784a90d4a0ca40af80cf197a32ac1408cde86530ca461a407987660f041da8c5d189e10342b48af100f1)))) (q (q (q (ReplayFast.packedGroup 6 0xdfc0e5854904e6183400588c081f707ec21240a7836637140484073814e02a443e40518e0a014435f862f00e647c207ccae526862bfa028c62b00e61c0c37e81fd00a103de49c813d00a903be07a823681db4b7c50084f113dd037e1e4804881b3467c188407380e602b608080ee80e70594039866b0d7e0c6c024407382ca035a025c6cb14c2298a013c1f30615001e00380fb1d69001e0248007004e389c07b80731d660f340254073804e389c2bc80f70b8e03b403940279d52093c1ff8029000e009c6dd8cef1d6603e419987ff0ffa2364450885b10ce024c15f82970dd604cc6bc80d919fd009e02e8048800f001c71380271d6a3aa41278114804f009c03c8eb2804f15440058ead234236ec2e380071c4e00a475883fd195203e432288030efa009c08b8e86804f020432288030efa02b43fc8f911ef2150401483fd0aba08b401e81cd224e223c66c8d3f0e8e037c0a386850bee009c1ea85b107b9045e2508e91095e3aa208ac007075606cc43e4111875606cc0484007800e03ec0248fe501d903ee8d08048800f0a0c00340f987860edc6dd82211d55001e0038fe51d65001e7588eb507f6117400340ed9d6a0f2475580ed1c4e3acc2a083b30ce23f8c8158ead0aa60a5c1f8809307a61a841c487ff10b6066c3758ea881db36543ff87fd10b6219c018872b040e024c1e9829702b63aa206cd2b11d59035609e8092819f084c2b0871d059102ee31c82a3244102c609b862b063d028e002870e812b1d540dc9068812348744b740838286271c781407999de0122016c0370aa60af4962802d028101d6815800302fe2cec02440718c62464a036c3010b69015e31380cc809f08948a8403f877e396a01dc0cd25220a1201cc6730cda4114626402382020f3c08180f30836008c95d80c8805b19fc002c005009219d4887402b8612087c22f400580561bec0029306805719b43398257208a17f40654001800200ea013c0010911009602b822680131aec13540058ce619d48144001800a184c0004007877e2e4a002c009000e1444287800500e10026288850f000e3002002c5110a1e0024003898b0a2a2fbc002841b00da2f4a003c0270a2a143c0038bbd004a106c20c88f317ae00ac25a850f0a262f3c28a8bbd07421c44549850f0a2a2ef42898bcf248e2c6498d89de8057144c2878bcf0a2a2ef41d092a3243d00960008009004e144c2878007179e00ac28a8bbd082600e40128b95178a142c07693310da600b498c4039896e11e407680cc805714542878007177a009c0048001005612dc5e2850b01da00e49338d6c8073143c5ca8513179e0334016c68d01a900ae01285150a1e001c5de8513179e00248e588b7082d009628780070a2a2ef42898bcf004e12d420692a32399001e0168009000a143c053800702fe01e420c88ef070e23ea003c005005a029c1ff8027004a0004287800702ca00ac66584b5253223ea003c005005a02ac1ff8027004a00e4210804f000e332c0c68d40800f001c0004039800a00b41ff85130a1e106c01f804f00722eaa027c00507e6009465d818d1a6500e60138025000212d41f0840d10e235546658397057200e42a58d8e807f00141ff8027000200fc1f0840d10e2020a01fc00507fe0fcc00480011ad61c14285402d80121454287896f12f200b445d841b009d00b6002850f001225bc1ff851512f2229c2898989004e0094014800101ba028c016842700560ecc0b283a1096a332c6bd8d55253205bc01c803f1b1e0f34630402d8012143c28a89790832013a013c009000a143c03a817f00f21064048802712de00b44b34091800a00240bf80790832143c47988ef005b0ff40168095017618a46c14027804e0014012850f014e34e45e240798a2a143c4bc8bbd014e23da03ac50f00ea2f14287800912de009c0128d3880eb000401687cf0129013e4b383871301009e0128005031a064c6604009804a06cc027800100121c1406780010012013c0128075004e1c148ee8426804f1c142a7817f0c5a1804315826507464d32004c04f0a1e002403c80d9004a001428783f307fe35ac665840d096a355494c802681070ed46aa4009804a0014288850f00122f4c1ff8ccb08ca3002004c04f08320ecc2688185000a000432a871f0e36144c28784ff010600ac5e78bd717b60e840048d6b21c615049454009800a00a428a85130a8a0ccc2e9928b0ff212c40048d48810713fc027841907661344287840d096a43fc01280010caa1c7c38d87170a1e332c6aa92990072302430b8c0c809f009400285150a22143c5f7804f177a10841ff8091096a13fc5f280832532332a041c00501060002048c4210a2a143c2888bef02f2009400281ad05321092027c50f0a2a00940028bbd07e632ec2328be4804b001400085150a1e009402783f307fe00b46b588af0a9e1c14686850b05fa34cc0488b4d030e0c5467d4091804a013c0168001000a0fcc1ff8d6b0e0a45e42858091016201d4067c419029d02c62a780b10a460e9c24340b18e0a153c23a868d0c8e12dc8898ca3039e0aec8c9827c809f0004058864710c6024401285150a1e2ef45e280cf009e426c7cb80f90c8e328c33c813c81f3074c28a850f177a105c23c83a109862e543a980d589362f62027c50f01220094067861f168e2f1409380010caa) (ReplayFast.packedGroup 6 0x2b44557873f007205aa06fc13d133e15ac12089b28107012c09e804f008e020c69780f715e6250c02a40839426038c534404f919a012c45c88fb009e240409d8046809f013c36a8083022a308a041c04b117204f445988d700aa0d3c466404f809622e447281e5027a22cc0cc88d68097012c461804b008e495446b88cd0eb6424c6c680b5009e24041a885d303c60174041404f91c6235c0029171056e08a4472404b83f24954023804f044a08c484982e3016a012c06f84d1035e028c31040df80ca40bc8408615108e070404f87952676049c83981b301be2bcc5348237066e2d4206fc0050d2a037a025c047009e0894118875b04e6424c171806503f24954370804b205e420430a88470382031c04f87952676049c0d5907321f2437c0bc82370492174c10c814d1241092602381eb0eb64bec38c85ef206a086c15592c3080d012e370909324aa13440d7804b09ae174c1a881e2846f01943a6902f108a21b411b8785011d08de5348a2b0dee023a118c04703d649543ad90931b1a02d44cf89b3046227d42e98351203a364426881af13d908c64d989c1000a45c415b89c90453023c19b827b0baa3c62112d25515da1d6c0238a6313de019411280050f3202d48b88b4f011e0cdc2ea81e2844b49545768a63008e27bc0328c0d0ba60d4484981e3816a045c702404f809e27bc02784a313ad013e02380d100ca01dc1128229008e2e8492a848f173a1a343ad8a470ba6078c23e804e84534954068822500ca161c2518aed14c60bd411890d0844b30342518ba683c72b441a88e0481ef261c0968af2808f078c4c1804715de03dc1a7813483c305a430680cc808f45a460481e116fe0c1c0238c110cea05ac19040479812011c47e81e31306055453242238cea05aa0f1c22303c62992111cb7f03c3011c0f0421389d61e120fec74309d617b20f1c08f231e078c3cc80b5008e23f4604875701523fc460184d51ee61d2460780d1000a07a65db870f0d2a46420f1d18f03d22bbc02388fd011e02a460888ab06a2094c3df8787008e078a0f4d255181e1294604404783f6011a0f0d18f11fa023c0f080a914c9078e47e806501c9078603282f9181242947f041db92061b541a64173a48601620b5d115002a2edc34a86ba81c70d4c0b940dd83c607bc69440d1884e026e31880050ea618bc35c80051445023e3e680e3022e026c071808f13ba294c06881f9030a03744788065052e0ecc81582091efe30cc86f88050a5e1d145a28275066e05ac02a40e3811e0a5c0df40dd83f6026a068c2970122034409e8240811f023c04dc26f04aa016413b89dd04aa0164478806516d60be40f68bc51fc21fcc3c3841903b5023e5298adb13ba07843ab80dd02fe09a44788169178a038c58b8301149a4cdc058809b168a02440478bc9067a0bfc72940e3894a038c0f440dd81ba23c49b6827081bb2f1406e84a51792079692a8115114907865298adb179607845e38bc503ca23c42528d2f03d32f2492a809083cb0ebc13841e195b609c4183831c83b723c44518bb8808b011434c404383b6010c73541199df6092472740d5823203520edc0431f2504761bc811c83b3031c2fa8026822b0c1c08a8d3a82ab13bc0aa40e385da038a0eac6d70db640cc9aa859883a73cfc0e7c6bf02b507360fd8310839717dc02c410d8006043400788b0826b299424c8a72823f40ec09a811e8393072435182788393024c0ae8e1e82c71e840b141bf91420122076c2fb0b0a427c1bb871d0d5102560df80ed012a1d5c0fc81a109a206fc07681c9037e134483e81b283931c3c0029368812b06fc07681c913de13544f68047012907260df80ed09a2139426d89f90da64da4002889a83870bdc0ad41af83f205e455a81a9035d06fe34981bf09e627ba0dfc693122906ee0018310836b408c0da405b84c2016a0dacdad07fe385a0d6c191034e40ac73541a783220a8c02a41a5834a024c02a82a11d4506960d28f170556021a0d2c29f1265066e30189f6832f093c3984193868a0d0c43e418d9686065a0c3c26d124503d607a8fca82df074c0ea416d80ce01e20b3c46f05510596229805880e701cc46880ab1179058e29c8a5682b74b5c4ff4159a18e49120aac3e521b606f40f28844812b025413b41418e863d7209fc1e11f8504ee1aa81e909de174c1898719210504de3ab92c9150a1c2209ac4f7171a0562099d1371fa1048631b845108e610f2088c10120a1022609e81f705bd014600880170d5e10ca023c22304dd0106048813d02da015201fc62f0849002e095800b1602001a005c00b025600fc0238f35024e044201fc12b00a23622005c12b0c5e002c028814e801704ac72181211cbe151c1008e5908d215440058e551a0e16cc020803f0ff21ffc42d90eb1cbe151c72486390f52155404482972011022672f8547223e1a6c7ef80a0807f0e3c1c4801f1efa00fa020c5b30112396472f8c77000e3ec43fc88030ffe3e4442d83dd095a12ac72b920900823922090c62f02ca153c0058d07202e044208dc63304ed035687080d48233196432d41178006228207dc4010121037e8c88bb681af058402a402d8236191c016401581f609cc00a80d70a9e179c2dc80df0e21005613980fb0eae00542dd85b906d2168200ac2730eae045c2a78014822f1afc08ac0fb084e)) (q (ReplayFast.packedGroup 6 0x1f743f987eb05de2b7452a8343003e1d4c00280ad005645c407e80f3168e00e491d86c50da606dc5e9853702e208cc214800b1efe059201cc4ff011e2f4c098848b1fb62f3c58c8153013100ae0d18023003605fc5eb93230fe61e7c1778add14aa0d0c00f8753000a02b4048812d03ce4b3c5e9401b800a007c056870f007200ac056810101fa006c003815f05e1006e002801f03f60bbc0bf83090622032c3a9868f04aa006c0b94039805602b408080fd16590016011801f03f60bbc0bf8079000a47fc020803900960d7499484ed008e016443e89350baa17dc4de404b803e01e400282ef027a008c0fd804a807307ec00f8079000a0bbc09e80230072012e02580a300a900e601182f3008207ec00f8079000a0bbc01180ad020200e417c890c80730014171813d0ea64cf41a4890303b61c340738a0b0a2e00e48e391e1042101060fd82ef011e010424c85d88083007c03c80050122023c01181fb05de48e4051804080f309c403e802302fe01e4044835d012a13b408f408982fe30940bf910280f301f48f8841b0caa008c044807922b21fc443a80ab0baa44c430c8bf30b0a27a2055c0230e9e29d40f680ed134101e6044807d23e2106c011801f03f60bbc05181f701e601e450a8a75065e124c5168a6b21ce10d40a9828e80f3008c0fd82ef02fe17541a18a1100f1028e0c98aea811301f48f8841b0046007c0fd80ad05de0d7409784ed012a02241598902812b02b403e802306ba04bc26891f1083607dc1c1408983ea21f497884a512f501f601182ef1985012e02580fe8047007c01181fb147a2df403e8089005703cc177802a811305fc0fd8b8b16de175407e81a305de2b2409880ad000e3414718838707fa2d9476c841b09fe4aa473780d880fb07ec177813d00462b245be81310d9a0152015c0370111008e0f78023017200ac268849900f9020e127811880fb023c2ea80f6805702b404a8083003e1d4c17780ad03f600ac268813d199a1c340ed8054805707bc05c9019109221d43a6807d0106007c3a98023093200ac7b085790396187204cc73300a9025600f80a3010707ec8a7407d83f60bbc0808518805707ec0bf8005008e01644ab85f70de22daa011c1fb1fb1007e0d181fb05de008c1a6801f0081008e00f81fb0d22008c0bf808f226612645ca8b6f17ae43fc20d92450bea2ef2011c10301fa008c00f81fb05de0b5482584d10486137a011c02b003e07ec17789a3004501e607c8ac8805707ec177894080471fdc560834b15c5007e4b082ef0286007c07e80ad0046133200fc1fb05de007c171894101fa02b42bc80231efe2b545904023803e07ec17783090056106c7d1802280572784210402383f60bbc184817f019603cc080841b079e00ac01180991452199c03c402b82fe032c0fd82ef0ada00aa00fc10301e605fc08a90ff03f602b4177810100ce0c2404a82090a5e007c166810d04ea0d34781401f85de081c00f81fb06120b0456a80ad02fe045487f8f7f01fa040403e8db1164a387c51280ab054611bc0be407d85de081c00882090a5a14ac0bf811521fe02b40338ad518b605340fd83090d1e0b047bf810301fa1a6c08080bb05c246f40e8815701063d9c03e8ef482af0ecc12c8c9681770bbc1038011041214b456a81fb015a05fc08a90ff00ce3dfc07e814d0d36040485a804301060ecc57e83c312e61332041c0ad010638c405d8e4e810702b41f980ab07fa020c20d83e9146e3412041c1fb05de05fc5b28bb517622b5c041409583f60bbc0bf837313a6280404a8083231d04560ab81150f9207ec0ab8b79022a45e40fb81fb05de03cc0648153061104560bf81fb02ea02b4177834d01fa39a4055811512bd055e17182ef2652055c18b82e3265205fc02c85c3008d055e0bf88aa829b0bbc0e641498d46056a097c0fd12fd02e60bf80b8823f12944c94115a3fe05fc08a890f12b6174c048859126a617d4424895510ea106c89e8950822b0d2c86084eb012103de0bf804726020162071c4dd169d037e5ff84992389037624c808e8173126402340af86f60de414e825d0602025a045d1c324c20a6a041c1ed02b100fe08082db007e0b6c68385b900ee106411d402f805e49fc7e140798b8a181a027c1dd0115012e0978131126d01168458048804f0114531804b008a164c4c08027060e013c06e875b008e01e434681c5009601142c98027008e02bc60685d30172020a057c3070445020e08f850b029e39ea03cd211234a30340ab85d3107230048698be503aa0782022c027060e1d6c022868d00f21b02022c921009613f40138307009e011c69780a501061854032804513ea00544a94083804e013c02384d1010619d408a870e810734bc5ff40278096009c27e804b009e009c041813d015e04b459840af815e0c14247814913d62ba46898a5e815f001c24780af05ea2ba2041c13d0105009e025813d004e020e4c08aed025a01541a78a62804f013c02580dd0eb6011c041891300ca128c4b1802702d205344bb80c703b242042bc84d10ed602d481d873f0e19009e3ad80df018a17dc03280270af21daa06fc3051226354449f4083809e011c041816918f6023a041c68d0eb6083c027804b027a020c06f8065008e038c870812d014a128c30a8ad109a21cfc00a902081c7001c25182f505da) (ReplayFast.packedGroup 6 0x1be07680031e15010631888d90d7d009e03780750c5e18c40228117000630cc10482070a5a00441f48419081a3d64013928100810116022841901db01249a5852d02a20fa2037d34904d23e8c20c904922fe1b7c8e38cf50c6618c402280ed04ae3d8403740eda39e0c3a05bc0b705fe01fa019c033061103ae10b83010419039e44e8fac80af12dc02b40dd94aa296403588a90bf2289a06cc1b90d7d033e06c84cc818f1e0c3bf87d91ffa033a05cc0dd16dd026e0638ac301da2b0407380b9159213ac0798acb0ba2006c32a809b211a15e4075848f158e1afc923830881e7031c561841901d5031e560809b03d62b2407b8acf028221242f480c701e603a207bc0d101d903ce03289ae81db2b24252806881d72afc2518ac881cf2b3c068c1b901a200540f440d1837203443a980de81cb151c47640e38e86084a070c655034d037e05a907080af18cc02b40d9878a4172045c08b0995028620580a080ff01cc0488a57014a01fa05ac62f00420056317814f0c5e02d400a8052804f00cc1864005800a009a068c00501a101ce0028072802b001400a40d7800a30ba066c0051f5502fe002848c817700141d440b9800a23aa05bc005017d02ce00293708163001414540af800a02ca056c005256502ae00291ac814f001482d40a3800a235a04fc00511c1026e00288d48133001446d4095800a233a044c0051191021600288c28103001447f407f800a23d203bc00511b901c600288c480db0014212406b800a232a02fc5e107610156000822f005b017c6d28049016a3814044844f08ca118c6ff8055005a381a02fc05f00d619c41f88dfc80d705b4000807b1bde00140ce805500d601d43098e070d462f74361816680d701ec0b686130d7d017e83e8e0480a7001413b404b836a029a01ec1b9009200fc3178106804706e431792c90eaa05fc011803d244a03c4511804b009200c48288f6917a242ec10b404b800600f6134862f25923b1436786d112e206fc186806d0c79008e7bf80228067001401982e30b3100ce01e8033000a012c4e688e716ca28d403284a516ce026c5b4874304262d7a025c04b007a4c7c5d68fad0eba09a4313806d1f9a0a24904404b807a0c1498f403d807a47c418280750eba001402592b3001609a43138517083a0c8c075404b807a47c4182800500ee01d41ba8da2807b00cc9138b64806700141b68033008a0b8c02588b513b623bc4b38065007a17a43f8836f06ee0d1410a830315a5012e0198b950066276c00288ef00ca07b402282e306da014c1888ad301362ed4025865080a700cc4ed800511de01940f6804505c60c0c5d9914900971fcc3c380e50152292a01ec9670bb62e52019c03d1ad200cc11f403da3e21a3c01e82e300e100f6670835d09ce4dbc3e64033813618c434685892326189c171825706ba1b4c9008c8309a62592014c0a903f900860028426800300847a7801f1e5e02d47a9804b07fe001400180010e423d5409c80328003480c0008eef1c0600f40ff801f1e5e000c05a8f53009600a400283470ff2017c3b0810500a61d7c92682071576082402a801104be14b408482471e2e0c8c16780af02360332029c04b1c06007c79780b51ea60d1c1ff80011dde017c0ff87f9005200f43b0854500a604a4258405f8096007c79780b51ea60d1c3fc8763010201fc7a48f071f4633d420281df1e85014e00f8f2f1efe0152000c01f1e5e000c0108f4f0002402c29580531f4e067c09e400180be380c02584a11e0e007c79780b50ebe3d4c69e8055240601fc1ff8545000212c202fc01f1e5e000c05a8f5300960ffc887910d00663d52010c01f1e5e000c010924d00a90086268812700aa012c04f801f1e5e02d47a980211e9d012e733801f00f63cba00fc01f01ad00860c781b301f5007e1719017009602541d990171eaa151c0358e03000a0674733802116023d4c093899709423c1c3af807f0b5e0ffc44883471262007c2588f710ff2038402f86e51f1202140ca8fef047102560358b01012a265c002819d1cce12843af80052566380a04ac2e3202e012a035c00523423d4c2a2819d202e399c7aa802907fe01ac7ba8f16806700cc08b8f2e806700cc02a406b85c6195463f8463236e01aa019c0331f62286c7a687f91e2e1d8c3298125000a2f4403b82211dde0ecc0998f428067042c04a8e03006605847974033806600c405a8f530312075c1a38f430ff2208c090409588b6057479780b500663d4c044c3ff011d01f60af8054809731fc0e740339cce012c83e867100663d4a025c0051cce067402a846f011d00fe98f817f1ed240fc02584230c5e106403e8563007e3e8c1f384d10516002c25a8eaf236901f613880798c66108c1e6876b2351012e02586310c4e18cc98f89d503e240cc28b405983e624ec451404ba63e09bc0bf842300b23da48288bd1161e4c7c02588830c5e1064018819b016e3e8c50740598c7a012e98f817f0c5e1d6405884230b3610643b580750d7e1954260892101be2de48d4804b06960b640c0404b81be2de48d485d706964d7c19a86c901c501060e284a3047d00e657082c48047008c024402b8ef2023a011c17f263e414a00fc0291971006e27a9034800b068c00d82710346006c06e801f000a02b401184d10e1d008e0d18023003605fc5eb93230fda))) (q (q (ReplayFast.packedGroup 6 0x5600c8f6f1401000e0018085093201c2001c02b00062684252815b09320012001c023000e029400e802b0066036c306804903723dfc001800d002a06b41a78e4a803b06148ab401981a24da200bc0d10a15004e533849314bd000605a8001005a004c734401586f60472005c00d03f202d456a8209249a14b429780110e8a0cec149800b0085004e05a80090139004601c88048017038400580831e32093477c400b81c2392c1558e248013002c05a802b02da004434180070012008c01083a11a5a01247bf8b2d21ed004600480230e2200ca005c02b001607e48ab400b8066098401580391fc614bc2958613205600d40d480110016023405792f301e20a54122400b835240ac019826104c63f8c29586130942002c0124011806609841318fe30a56184c8158035035212840598635044e002e17580f0801306e40b680070022081c001820b0a5a19c4005803304c600ac05a89b50256004c7fa81c7002a034435d8009065a005c00c802f07d603c4285808a802b02d40218015003a037c03f80b5050e014c27491950a0e39ea00ec0b50d460bfc72280bf191d005600080550291004e0158011040e000c33889b5016a04ac021820b0a5a14ac005803304c21c941be8013043a00740a58f8301e1004e0158757019a0df433880b5136a089c012801718de0fac8ca804f002a2acc3518286802319c4005803304c2098c0158007136a003c0088013006e00ec1bd837d019a00f44e3822701e214cc43d82e8807b02d40958033005600fc0788a4d05d6048c0c184bd007a012c22980a6807f0104006403b806e004c008800f0ce200cc1308263005602d44da803f043e00ec104852d008e0b4415783eb06f213140644047801a00cc131812b0012010699081c2807700dc00880f1040a0b5c01d403f938e089c07885330ae6085c7eb83ea8017001c0058048807b010c35180011c8a0722005c02b03f200cc131807b06f6002c1698f7f030e06aa017c75b236600ba01cc03902ee455a01cc07b0092455c0fc80ee805319f406a401f8006003600f800d1425007e24c803e801b0034020803f00ae00e48f9806901a2252c01e400d803e47b400f89a30019007e068921a801b00fc014902f109221d4006801f15c603440348689136100a600f8029007d003601f801f001a00a604f80d1008e01a2006c74d03e640bc97d908d01521e144238843108a213c80f871d0e3217d42f985f126061f7441887bd103606f40e080c10186018420183c30a82016402684b307be4c4c40c876d00521e8c13f8483001a1902026c04d07be4c4c7c8876d0ff21e8c218838c80b30804128404d886e1fe41c6842f085a3f9a006c54107860134014825104020c54006805907be20547c8885b0ff2039440b811280b312cc21b887f01c9013640c888707be039425940298f7608f4128401f807e1d3409d85d3009a07cc02c805d205e407497d908d0036211c4228849203e0cfc38e85f50be617c429f87950fb21ef443a801f0152038c01480c100c20f0c1288201047a1ee43db880110a2195c1c6401f812229fc55c801f03f2036c4d884350d12051403490931b1a0b8c556933b0d160b1a02ec6e11345016601f86e101360d2c9af8b22809b00fc24c80a2808f125c051403f800e00c401f8099016a26dc8158a1500562b540338207002201340348585000201642e980471c89016603380651c35013650a82070026082429780311efe019c56a802b136e001c01083b3007e026405a80d1060a2c0c4e382910ba6019478183550469011e09b8b028063001c024402f903e085a003c007211500568ab8e64800f23640188117008e33bc00a8f3f005e03d400380a1032e31fa023c047006200bc0874031822e00c4105852d17a205440888fc3005600cc06980bb009a07e43e34047822e33bc35f8031002a0174533803300564d2c2968047089a07e4393813f17a20c92023cc0b0102011c4c280d702aa185460984d1268a062a003c0070d4a024a005c003138d00160058004808f002c02340578016463a029c00b02c5011600581348083002c03b403f80162bfa01ec00b160d00e60058ade8067002c065402b8016014a013c19310fa290419c835314624b2453e402180160082011c06d0017002c00186330c4e002c0118f7f1866082429782070026009c186808f0b2e490c3bc821b19fa11e402b40278c624a0401540238c4e008c31982030072034492e4023804601d4013862f0c6200f484580cf006500f60059123037500ce019800a804701d4005862f004e18cc1bc81a1022e2cb200fca5106a22b62005c049003e002c5e8803c8017008c845841900ba01d418c800a803f008c137825b003e00f684583cd007e009c06c8044803f008c8458419079a00fc02e80750172024400f80590692394c02081b918fe01fa00fc233008200fc048802321160f3403a861105ce2dcc8f3803d031a037416e801f016e08ac71c404580ea18bc2b184cd0d4e056c039822b0089002e0058058804701ac011827080d701e4011c023007e009c03a862f19b5011671d83f11c7d009e022800300de10341718419004e177c0358269133602b404484a3012a282450f81eb018902265258089143a28140f780c5828e031406380e880d7009c0378419081a177c184405994aa02e4035805914a1) (ReplayFast.packedGroup 3 0x26fc1168db8801b00b411689c51de5001600f8297249a007c14b802b001a2b542cb8004801b007c015837b052e02f414b8ad50052165c0bd8981094a2612004c01f052e04f4004801f052e04341e7868300560c140008ad5008a06942c2802700fa00b2001c25d012d00069b4801d0036268402b8019132a000c48a80150e8200ac92a816d001a34b41a8865f0262270c17280011396309c15687d50de50006019825503f205dc01c8011036202c4000401d93de006e00a801b09ce00ac252800502b5006e00d84990109006e00a802b016a02ac4cc8057205e212443a90bd0ba64344006801b0af219540e9830725ad)) (q (ReplayFast.packedGroup 2 0x144002800106f60de414b880521f20034075828d01ce3dec8dc8012800b0dec1bc8297138e14c4801857500b609146c682d105a6032401b816f2486476400940039efe001400b8c33003e0024000800d0066007c14b802b06f20c341e780090412081c001852b001e018c02f400d834a00340c880870556) (ReplayFast.packedGroup 1 0x602d401882a50001000e00f803080030084003807b0056000c00f8c33052e0de4926800b079e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25999 : (runProg 6 (evenMask 217) (s25999,get4 s25999 0) p25999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h34 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s25999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5309 u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,(R (R Z5843 u106 106) u112 112),Z1944,Z1944⟩,⟨(R u127 Z2840 127),(R Z6835 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3845,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1257,(R Z5424 u106 106),Z1257,Z1257⟩,⟨(R Z2237 u108 108),Z6067,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3016 u106 106),Z7036,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4888 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1421,(R Z5582 u112 112),Z1421,Z1421⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6344,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3215,Z7431,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5174 u106 106) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5736 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2656,Z6672,Z2656,Z2656⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5350 u86 86),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5865 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2886,Z6885,Z2886,Z2886⟩⟩,⟨⟨Z250,Z3885,Z250,Z250⟩,⟨Z1295,(R Z5492 u106 106),Z1295,Z1295⟩,⟨(R u44 Z2259 44),Z6111,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3085 44),Z7099,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5079 u86 86) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R (R Z5634 u106 106) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2511 49),Z6460,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z7628,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,(R (R (R Z5204 u84 84) u86 86) u112 112),Z706,Z706⟩,⟨Z1796,(R (R Z5770 u106 106) u112 112),Z1796,Z1796⟩,⟨(R Z2696 u84 84),Z6718,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5371 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2109 u33 33),Z5980,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2935,Z6933,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4775 u84 84) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,(R Z5533 u102 102),Z1341,Z1341⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨(R Z3122 u108 108),(R Z7126 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z510 u106 106),Z5127,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1510,(R Z5665 u106 106),Z1510,Z1510⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6527 u94 94),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u63 Z3266 63),Z7687,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5240 u84 84) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 (R u34 Z1833 34) 44),(R (R Z5796 u102 102) u106 106),(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨(R u113 Z2743 113),Z6740,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3797,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u88 Z1161 88),(R (R Z5398 u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2149 44),Z6023,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2986,(R Z6983 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z364,Z4825,Z364,Z364⟩,⟨Z1393,(R Z5557 u102 102),Z1393,Z1393⟩,⟨Z2357,(R Z6252 u94 94),Z2357,Z2357⟩,⟨Z3177,Z7172,Z3177,Z3177⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z5148 u102 102),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5710 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),Z6615,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3317,Z7817,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5282 u84 84) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z5816 u102 102),Z1911,Z1911⟩,⟨Z2790,Z6792,Z2790,Z2790⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R Z5323 u86 86) u112 112),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z2002 u40 40),(R (R Z5847 u106 106) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),Z6853,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1264,(R Z5439 u112 112),Z1264,Z1264⟩,⟨(R u44 Z2243 44),Z6079,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3045 127),(R Z7057 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4899 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5586,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6408 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R Z3225 u94 94),(R Z7443 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z682,(R Z5179 u112 112),Z682,Z682⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5746,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2668,Z6696,Z2668,Z2668⟩,Z3399⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3703,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z978,(R Z5355 u86 86),Z978,Z978⟩,⟨Z2083,(R Z5871 u112 112),Z2083,Z2083⟩,⟨(R u104 Z2897 104),(R Z6890 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z263,(R (R Z4277 u86 86) u102 102),Z263,Z263⟩,⟨Z1304,Z5506,Z1304,Z1304⟩,⟨(R u44 Z2263 44),Z6121,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3093,(R Z7107 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u12 Z460 12),(R Z5085 u86 86),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1495 u94 94),(R Z5647 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6472,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3251 127),Z7632,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,(R (R Z5215 u84 84) u106 106),Z715,Z715⟩,⟨Z1812,Z5774,Z1812,Z1812⟩,⟨Z2700,Z6723,Z2700,Z2700⟩,Z3465⟩⟩,⟨⟨⟨Z113,Z3761,Z113,Z113⟩,⟨Z1084,(R Z5376 u86 86),Z1084,Z1084⟩,⟨(R Z2133 u106 106),(R Z5986 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),Z6959,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4789 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1366,(R Z5538 u112 112),Z1366,Z1366⟩,⟨Z2343,Z6162,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z7144,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5134 u112 112),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1514,(R Z5678 u102 102),Z1514,Z1514⟩,⟨(R u113 Z2568 113),Z6571,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3270 63),(R Z7709 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5251 u84 84) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1851 104),(R (R Z5800 u102 102) u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2756,Z6746,Z2756,Z2756⟩,Z3542⟩⟩,⟨⟨⟨Z160,Z3814,Z160,Z160⟩,⟨(R u88 Z1217 88),(R (R Z5402 u86 86) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u34 Z2153 34),Z6032,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2990,(R Z6990 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4855 u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u12 Z1400 12),(R Z5566 u106 106),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2361,Z6279,Z2361,Z2361⟩,⟨Z3194,Z7331,Z3194,Z3194⟩⟩,⟨⟨(R u12 Z586 12),Z5156,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5716,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z6620,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3324⟩,⟨⟨(R u15 Z762 15),(R (R Z5288 u84 84) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R Z5822 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6814,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5331 u86 86) u102 102),Z917,Z917⟩,⟨(R u104 Z2007 104),(R Z5851 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,Z6862,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u81 81),(R (R Z5474 u102 102) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6091,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u127 Z3056 127),Z7070,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5064 u84 84) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5601 u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6435,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u94 94),(R Z7567 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z690,(R Z5189 u112 112),Z690,Z690⟩,⟨Z1765,Z5751,Z1765,Z1765⟩,⟨Z2673,Z6704,Z2673,Z2673⟩,Z3418⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3733,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5361 u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2093,Z5955,Z2093,Z2093⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6899,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z272,(R Z4751 u84 84),Z272,Z272⟩,⟨(R u82 Z1322 82),Z5515,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2304,(R Z6126 u94 94),Z2304,Z2304⟩,⟨Z3108,Z7114,Z3108,Z3108⟩⟩,⟨⟨(R u12 Z475 12),Z5103,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1502,Z5652,Z1502,Z1502⟩,⟨(R u113 Z2528 113),Z6492,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),(R Z7641 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5226 u84 84) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1817,(R Z5783 u112 112),Z1817,Z1817⟩,⟨(R u49 Z2717 49),Z6729,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z5382 u86 86) u102 102),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u44 Z2139 44),Z5996,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2956 113),Z6970,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4797 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,(R Z5544 u106 106),Z1375,Z1375⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z7151,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5138,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1518,(R Z5692 u106 106),Z1518,Z1518⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6588,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3274 63),(R Z7728 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5261 u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z5805 u102 102),Z1871,Z1871⟩,⟨Z2767,Z6781,Z2767,Z2767⟩,Z3560⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3827,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5411 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2189,Z6043,Z2189,Z2189⟩,⟨Z2998,Z7013,Z2998,Z2998⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4869 u102 102) u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u12 Z1404 12),(R Z5570 u106 106),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2365,Z6286,Z2365,Z2365⟩,⟨Z3198,(R Z7351 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R Z5162 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R Z5722 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3328⟩,⟨⟨(R u15 Z766 15),(R (R Z5295 u84 84) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1930 34),(R Z5832 u112 112),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u63 Z2808 63),Z6821,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R Z5339 u86 86),Z940,Z940⟩,⟨(R u104 Z2062 104),(R Z5858 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6880,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1289,Z5486,Z1289,Z1289⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6099,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3068,Z7079,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),(R Z5075 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,(R (R Z5621 u102 102) u112 112),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6444,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7586 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z696,(R (R Z5197 u84 84) u86 86),Z696,Z696⟩,⟨(R Z1787 u33 33),(R Z5760 u102 102),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2687,Z6712,Z2687,Z2687⟩,Z3452⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z1046,(R Z5365 u86 86),Z1046,Z1046⟩,⟨(R Z2104 u33 33),Z5967,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2921 49),(R Z6921 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4761 u106 106),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u82 Z1329 82),(R Z5523 u102 102),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2328,Z6136,Z2328,Z2328⟩,⟨(R Z3118 u108 108),(R Z7119 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z506 u76 76),Z5112,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1506,(R Z5659 u112 112),Z1506,Z1506⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6519 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3259 127),Z7676,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5233 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u34 Z1822 34),(R (R Z5789 u102 102) u106 106),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2732 113),Z6735,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R (R Z5389 u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u34 Z2145 34),Z6015,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2977,Z6978,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),Z4820,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z5551 u102 102),Z1388,Z1388⟩,⟨Z2352,Z6244,Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z7168,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u12 Z576 12),(R Z5144 u112 112),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1522,(R Z5703 u112 112),Z1522,Z1522⟩,⟨(R u49 Z2596 49),Z6599,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3295 127),Z7794,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5271 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1893 u33 33),(R (R Z5812 u102 102) u112 112),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2774,Z6787,Z2774,Z2774⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3831,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1235,(R Z5415 u86 86),Z1235,Z1235⟩,⟨Z2229,Z6055,Z2229,Z2229⟩,⟨Z3009,Z7031,Z3009,Z3009⟩⟩,⟨⟨(R u88 Z393 88),(R Z4883 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u12 Z1411 12),Z5575,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2369,(R Z6308 u94 94),Z2369,Z2369⟩,⟨Z3208,(R Z7412 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),(R Z5168 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),(R Z5732 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2647,Z6664,Z2647,Z2647⟩,Z3357⟩,⟨⟨(R u79 Z787 79),(R (R Z5303 u84 84) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1934,(R (R Z5839 u106 106) u112 112),Z1934,Z1934⟩,⟨(R u63 Z2824 63),Z6828,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1948 u40 40),(R Z5844 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2841 127),(R Z6836 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1259,Z5425,Z1259,Z1259⟩,⟨(R Z2238 u108 108),Z6068,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3017 u106 106),Z7053,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4890 u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1424,(R Z5583 u112 112),Z1424,Z1424⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6347,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3217,Z7432,Z3217,Z3217⟩⟩,⟨⟨Z669,(R Z5175 u106 106),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z6691,Z2664,Z2664⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5352 u86 86),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5868,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u104 Z2888 104),Z6886,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨Z1298,(R Z5493 u106 106),Z1298,Z1298⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6112,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3086,Z7104,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z450 65),(R Z5080 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R Z5636 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2514 49),Z6463,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z7629,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,(R (R Z5205 u84 84) u86 86),Z708,Z708⟩,⟨Z1799,(R Z5771 u106 106),Z1799,Z1799⟩,⟨(R Z2697 u84 84),Z6719,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5372 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2122,Z5983,Z2122,Z2122⟩,⟨(R u113 Z2940 113),Z6934,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4777 u84 84) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1343,Z5534,Z1343,Z1343⟩,⟨Z2340,Z6156,Z2340,Z2340⟩,⟨(R Z3123 u108 108),(R Z7127 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5128,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1511,Z5671,Z1511,Z1511⟩,⟨(R u49 Z2546 49),(R Z6528 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),(R Z7702 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5243 u84 84) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u34 Z1834 34),(R (R Z5797 u102 102) u106 106),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2744 113),Z6742,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3799,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u88 Z1162 88),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u34 Z2150 34) 44),Z6027,(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨Z2987,(R Z6984 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R Z374 u24 24),(R Z4831 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1394,(R Z5558 u102 102),Z1394,Z1394⟩,⟨Z2358,Z6260,Z2358,Z2358⟩,⟨Z3182,(R Z7296 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R Z5150 u106 106),(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5711,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6616,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,Z7839,Z3318,Z3318⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5283 u84 84) u102 102),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1912,(R Z5817 u106 106),Z1912,Z1912⟩,⟨(R Z2800 u102 102),(R Z6807 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5327 u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z2003,(R (R Z5848 u106 106) u112 112),Z2003,Z2003⟩,⟨(R u127 Z2850 127),Z6854,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1268,(R Z5447 u106 106),Z1268,Z1268⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6080,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u127 Z3049 127),Z7066,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5057 u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1442 u84 84),(R Z5594 u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6416,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R Z3226 u94 94),Z7458,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z686,(R Z5183 u112 112),Z686,Z686⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5747 u112 112),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2670,Z6699,Z2670,Z2670⟩,Z3410⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3725,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z979,(R (R Z5356 u86 86) u106 106),Z979,Z979⟩,⟨Z2084,Z5872,Z2084,Z2084⟩,⟨(R u88 Z2898 88),Z6893,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z267,(R (R Z4593 u102 102) u106 106),Z267,Z267⟩,⟨Z1307,Z5510,Z1307,Z1307⟩,⟨Z2295,Z6123,Z2295,Z2295⟩,⟨Z3099,Z7109,Z3099,Z3099⟩⟩,⟨⟨(R u12 Z462 12),(R Z5086 u86 86),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1496 u94 94),(R Z5648 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2525 113),Z6479,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R Z7635 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5218 u84 84) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1813,(R Z5775 u112 112),Z1813,Z1813⟩,⟨(R u49 Z2701 49),Z6725,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1085,(R (R Z5378 u86 86) u112 112),Z1085,Z1085⟩,⟨(R Z2134 u106 106),(R Z5987 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),(R Z6960 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4790 u86 86) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1369,Z5539,Z1369,Z1369⟩,⟨Z2344,Z6163,Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z7148,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),Z5135,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1515,(R Z5679 u102 102),Z1515,Z1515⟩,⟨(R u113 Z2569 113),Z6579,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3271 63),(R Z7710 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5254 u84 84) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1854,(R (R Z5801 u102 102) u106 106),Z1854,Z1854⟩,⟨Z2757,Z6747,Z2757,Z2757⟩,Z3553⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3816,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 Z1218 88),(R (R Z5404 u86 86) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u34 Z2154 34),Z6038,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2991,(R Z6991 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4859 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1401,(R Z5567 u106 106),Z1401,Z1401⟩,⟨Z2362,Z6280,Z2362,Z2362⟩,⟨Z3195,(R Z7332 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5158 u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5718 u102 102) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z6623,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3325⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5292 u84 84) u106 106),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1922 u102 102),Z5823,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6816,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R (R Z5333 u86 86) u106 106),Z922,Z922⟩,⟨(R u104 Z2009 104),(R Z5852 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2860,Z6872,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1286 u81 81),(R (R Z5477 u102 102) u112 112),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6092,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u127 Z3061 127),(R Z7071 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z429,(R (R Z5066 u84 84) u106 106),Z429,Z429⟩,⟨Z1447,(R Z5604 u112 112),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6436,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),Z7576,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,Z5190,Z691,Z691⟩,⟨Z1773,(R (R Z5754 u102 102) u106 106),Z1773,Z1773⟩,⟨Z2678,Z6707,Z2678,Z2678⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z5362 u86 86),Z1023,Z1023⟩,⟨Z2095,Z5956,Z2095,Z2095⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6900,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),Z4754,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u82 Z1323 82),Z5516,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2318,(R Z6127 u94 94),Z2318,Z2318⟩,⟨Z3110,Z7115,Z3110,Z3110⟩⟩,⟨⟨Z484,Z5104,Z484,Z484⟩,⟨Z1503,Z5653,Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R Z6503 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R Z7642 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5228 u84 84) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1818,(R Z5784 u112 112),Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6730,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5383 u86 86) u102 102) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u34 Z2141 34),Z5999,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u113 Z2958 113),(R Z6971 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4806 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R Z5547 u112 112),Z1376,Z1376⟩,⟨Z2349,Z6234,Z2349,Z2349⟩,⟨(R u127 Z3153 127),Z7159,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5139 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,(R Z5694 u112 112),Z1519,Z1519⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6592,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3291 127),(R Z7730 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5264 u84 84) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,(R (R Z5807 u102 102) u112 112),Z1873,Z1873⟩,⟨Z2768,(R Z6782 u94 94),Z2768,Z2768⟩,Z3561⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3828,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5412 u86 86) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u44 Z2191 44),Z6051,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3002,Z7014,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4872 u102 102) u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u12 Z1406 12),(R Z5571 u106 106),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2366,Z6288,Z2366,Z2366⟩,⟨Z3199,(R Z7352 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R Z5163 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z5723 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6659,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3343⟩,⟨⟨(R u15 Z767 15),(R (R Z5296 u84 84) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u34 Z1931 34),(R Z5833 u112 112),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u63 Z2811 63),Z6823,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z5341 u86 86),Z941,Z941⟩,⟨(R u104 Z2063 104),(R Z5859 u112 112),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6881,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1291,(R Z5488 u106 106),Z1291,Z1291⟩,⟨(R u44 Z2256 44),Z6100,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3071,Z7080,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R Z5076 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,(R Z5623 u102 102),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6446,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7587 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,(R (R Z5198 u84 84) u86 86),Z697,Z697⟩,⟨(R Z1788 u33 33),(R Z5761 u106 106),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2690,Z6713,Z2690,Z2690⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3742,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1048,(R (R Z5366 u86 86) u106 106),Z1048,Z1048⟩,⟨(R Z2105 u33 33),Z5968,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2927 49),Z6924,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4764 u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1330,Z5530,Z1330,Z1330⟩,⟨Z2329,Z6139,Z2329,Z2329⟩,⟨Z3119,(R Z7120 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5113,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1507,Z5660,Z1507,Z1507⟩,⟨Z2541,(R Z6520 u94 94),Z2541,Z2541⟩,⟨(R u127 Z3260 127),Z7677,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5236 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1826 44),(R Z5791 u102 102),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2733 113),Z6736,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R (R Z5390 u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2146,Z6016,Z2146,Z2146⟩,⟨Z2978,Z6979,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z346 79),(R Z4822 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R (R Z5552 u102 102) u106 106),Z1389,Z1389⟩,⟨Z2353,Z6246,Z2353,Z2353⟩,⟨(R u127 Z3164 127),Z7169,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z5145,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨Z1525,Z5705,Z1525,Z1525⟩,⟨(R u49 Z2597 49),Z6600,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),Z7812,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5273 u84 84) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1894 u33 33),(R (R Z5813 u102 102) u112 112),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2776,Z6789,Z2776,Z2776⟩,Z3577⟩⟩,⟨⟨⟨Z194,Z3832,Z194,Z194⟩,⟨Z1236,(R Z5416 u86 86),Z1236,Z1236⟩,⟨Z2230,Z6056,Z2230,Z2230⟩,⟨(R Z3012 u106 106),Z7032,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4885 u106 106) u112 112),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1412,Z5579,Z1412,Z1412⟩,⟨Z2370,Z6319,Z2370,Z2370⟩,⟨Z3209,Z7421,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z656 79),Z5170,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),(R Z5733 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2652,Z6667,Z2652,Z2652⟩,Z3375⟩,⟨⟨(R u79 Z792 79),(R Z5306 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 Z1941 34),(R Z5840 u106 106),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u63 Z2826 63),(R Z6830 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z910 82),(R Z5317 u86 86),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1977,(R Z5845 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6837 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3848,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1260,Z5429,Z1260,Z1260⟩,⟨(R Z2240 u108 108),Z6071,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3025 63),Z7055,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4892,Z406,Z406⟩,⟨Z1427,Z5584,Z1427,Z1427⟩,⟨(R (R Z2397 u106 106) u112 112),Z6348,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3220,Z7433,Z3220,Z3220⟩⟩,⟨⟨Z671,(R Z5176 u106 106),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5739 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z6692,Z2665,Z2665⟩,Z3395⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3699,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5353 u86 86),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5869 u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u104 Z2891 104),Z6888,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z261,(R Z4121 u84 84),Z261,Z261⟩,⟨Z1300,(R Z5503 u112 112),Z1300,Z1300⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6118,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u44 Z3087 44),Z7105,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5081 u86 86) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,(R Z5639 u112 112),Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z6464,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z7630,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,(R (R Z5207 u84 84) u86 86),Z710,Z710⟩,⟨Z1800,(R Z5772 u106 106),Z1800,Z1800⟩,⟨(R Z2698 u84 84),(R Z6720 u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5373 u86 86) u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2130 u106 106),Z5984,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),Z6943,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4780 u84 84) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,(R Z5535 u106 106),Z1356,Z1356⟩,⟨Z2341,Z6159,Z2341,Z2341⟩,⟨Z3124,Z7142,Z3124,Z3124⟩⟩,⟨⟨Z512,(R Z5129 u102 102),Z512,Z512⟩,⟨Z1512,(R (R Z5673 u102 102) u106 106),Z1512,Z1512⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6531 u94 94),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3268 63),(R Z7703 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5245 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z1838 44),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2745 113),Z6744,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3810,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1181,(R (R Z5400 u86 86) u106 106),Z1181,Z1181⟩,⟨(R u44 (R u34 Z2151 34) 44),Z6028,(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨Z2988,(R Z6988 u94 94),Z2988,Z2988⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4842 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u12 Z1397 12),(R Z5562 u112 112),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2359,Z6264,Z2359,Z2359⟩,⟨Z3188,Z7305,Z3188,Z3188⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),Z5152,(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5713 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z6618,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,Z7849,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5284 u84 84) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),(R (R Z5819 u106 106) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2801 u86 86),Z6810,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3651,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5328 u86 86),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z2004 104),(R (R Z5849 u106 106) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2852 127),Z6860,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u81 81),(R Z5457 u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u44 Z2248 44),Z6087,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3050 127),Z7067,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z5059 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5598,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2401,Z6419,Z2401,Z2401⟩,⟨(R Z3227 u94 94),Z7486,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z688,Z5186,Z688,Z688⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5748 u112 112),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2671,Z6700,Z2671,Z2671⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R Z5359 u86 86) u112 112),Z980,Z980⟩,⟨Z2089,Z5938,Z2089,Z2089⟩,⟨(R u104 Z2899 104),Z6895,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z269,(R Z4613 u102 102),Z269,Z269⟩,⟨Z1311,(R Z5512 u102 102),Z1311,Z1311⟩,⟨Z2300,Z6124,Z2300,Z2300⟩,⟨Z3101,Z7110,Z3101,Z3101⟩⟩,⟨⟨(R u12 Z471 12),(R Z5087 u86 86),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1497 u94 94),(R Z5649 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2526 113),Z6480,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R Z7639 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,(R Z5222 u84 84),Z719,Z719⟩,⟨Z1814,Z5777,Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6727,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1086,(R Z5379 u86 86),Z1086,Z1086⟩,⟨Z2135,(R Z5988 u94 94),Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6968,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4792 u86 86) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,Z5540,Z1370,Z1370⟩,⟨Z2345,Z6164,Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z7149,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5136,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,(R Z5683 u112 112),Z1516,Z1516⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6580,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3272 63),(R Z7720 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5258 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1863 104),(R Z5802 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2762,(R Z6768 u94 94),Z2762,Z2762⟩,Z3557⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,⟨(R u88 Z1228 88),(R Z5406 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2155,Z6039,Z2155,Z2155⟩,⟨Z2992,Z7006,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z382 88),(R Z4861 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u12 Z1402 12),(R (R Z5568 u106 106) u112 112),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2363,Z6282,Z2363,Z2363⟩,⟨Z3196,(R Z7349 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R Z5160 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,(R Z5720 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z6624,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3326⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5293 u84 84) u106 106),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1923,(R Z5824 u112 112),Z1923,Z1923⟩,⟨(R (R Z2805 u86 86) u102 102),Z6817,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R (R Z5336 u86 86) u112 112),Z926,Z926⟩,⟨(R u104 Z2010 104),(R Z5853 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2870,Z6873,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1287 u81 81),(R Z5479 u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2253 44),Z6095,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u127 Z3062 127),Z7074,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5069 u84 84) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z5606,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6440,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z7577,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,Z5192,Z694,Z694⟩,⟨Z1783,(R (R Z5757 u102 102) u112 112),Z1783,Z1783⟩,⟨Z2681,Z6708,Z2681,Z2681⟩,Z3434⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3737,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1025,(R Z5363 u86 86),Z1025,Z1025⟩,⟨Z2096,Z5959,Z2096,Z2096⟩,⟨Z2912,Z6917,Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z4757,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1324,Z5519,Z1324,Z1324⟩,⟨Z2326,(R Z6128 u94 94),Z2326,Z2326⟩,⟨Z3112,Z7116,Z3112,Z3112⟩⟩,⟨⟨Z491,(R Z5108 u106 106),Z491,Z491⟩,⟨Z1504,(R Z5654 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z6504 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z7663,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z5229 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u44 (R u34 Z1820 34) 44),(R Z5785 u112 112),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨(R u113 Z2727 113),Z6732,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R (R Z5386 u86 86) u102 102) u112 112),Z1129,Z1129⟩,⟨Z2142,Z6000,Z2142,Z2142⟩,⟨Z2965,Z6974,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4815,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,Z5549,Z1381,Z1381⟩,⟨Z2350,Z6236,Z2350,Z2350⟩,⟨(R u127 Z3154 127),Z7161,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u12 Z567 12),Z5140,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1520,(R Z5698 u112 112),Z1520,Z1520⟩,⟨Z2594,Z6595,Z2594,Z2594⟩,⟨(R u127 Z3292 127),(R Z7731 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5266 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z5810 u102 102),Z1885,Z1885⟩,⟨Z2769,Z6784,Z2769,Z2769⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3829,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5413 u86 86) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2192 44),Z6052,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3004,Z7015,Z3004,Z3004⟩⟩,⟨⟨(R u88 Z391 88),(R Z4874 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u12 Z1408 12),(R Z5573 u112 112),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2367,Z6290,Z2367,Z2367⟩,⟨Z3200,Z7397,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R Z5164 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z5724 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),Z6660,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3351⟩,⟨⟨(R u15 Z768 15),(R (R Z5297 u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1932,Z5835,Z1932,Z1932⟩,⟨(R u63 Z2814 63),Z6826,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3680,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z960,(R Z5342 u86 86),Z960,Z960⟩,⟨(R u104 Z2066 104),(R Z5863 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6882,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨Z1292,(R Z5489 u106 106),Z1292,Z1292⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6106,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3073,Z7081,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z446 65),(R Z5077 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z5628 u112 112),Z1470,Z1470⟩,⟨(R Z2478 u40 40),Z6448,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3241 63),Z7610,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z702,(R (R (R Z5199 u84 84) u86 86) u102 102),Z702,Z702⟩,⟨(R Z1789 u33 33),(R Z5768 u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2694,Z6715,Z2694,Z2694⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1049,(R (R Z5369 u86 86) u112 112),Z1049,Z1049⟩,⟨(R Z2107 u33 33),Z5970,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u49 Z2930 49),Z6929,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4766,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u82 Z1334 82),Z5531,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2330,Z6147,Z2330,Z2330⟩,⟨(R Z3120 u108 108),(R Z7124 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5114,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1508,Z5661,Z1508,Z1508⟩,⟨(R u49 Z2542 49),(R Z6521 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z7683,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5237 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1828,(R (R Z5792 u102 102) u112 112),Z1828,Z1828⟩,⟨(R u113 Z2738 113),(R Z6737 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨(R u88 Z1158 88),(R (R Z5393 u86 86) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 (R u34 Z2147 34) 44),Z6019,(R u44 (R u34 Z2147 34) 44),(R u44 (R u34 Z2147 34) 44)⟩,⟨Z2981,Z6980,Z2981,Z2981⟩⟩,⟨⟨Z353,Z4823,Z353,Z353⟩,⟨Z1390,(R (R Z5555 u102 102) u112 112),Z1390,Z1390⟩,⟨Z2354,Z6248,Z2354,Z2354⟩,⟨(R u127 Z3165 127),Z7170,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 Z579 12),Z5146,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5707,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6607,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),Z7813,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5278 u84 84) u102 102) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1896 u33 33),(R Z5814 u102 102),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2778,Z6790,Z2778,Z2778⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3837,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1248,(R Z5417 u86 86),Z1248,Z1248⟩,⟨Z2235,(R Z6059 u94 94),Z2235,Z2235⟩,⟨(R Z3014 u106 106),Z7034,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4886 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u12 Z1413 12),Z5580,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2374,Z6328,Z2374,Z2374⟩,⟨Z3211,Z7422,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z657 79),(R Z5172 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1652 88),(R (R Z5734 u106 106) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2654,Z6668,Z2654,Z2654⟩,Z3380⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5307 u84 84) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u34 Z1942 34),(R Z5841 u106 106),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u127 Z2834 127),(R Z6831 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z5320 u86 86) u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z2001 u40 40),(R Z5846 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6838 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3849,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1262,(R Z5436 u106 106),Z1262,Z1262⟩,⟨Z2241,Z6072,Z2241,Z2241⟩,⟨(R u63 Z3036 63),Z7056,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4894 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1433,Z5585,Z1433,Z1433⟩,⟨(R (R Z2398 u102 102) u112 112),Z6404,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3224,(R Z7441 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z676,(R Z5177 u106 106),Z676,Z676⟩,⟨(R u34 Z1723 34),(R Z5743 u112 112),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2666,Z6695,Z2666,Z2666⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5354 u86 86) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5870 u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6889,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z262,(R Z4173 u112 112),Z262,Z262⟩,⟨Z1301,(R Z5504 u112 112),Z1301,Z1301⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6120,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u44 Z3091 44),Z7106,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z459,(R (R Z5084 u86 86) u112 112),Z459,Z459⟩,⟨(R Z1494 u94 94),(R Z5643 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2518 49),Z6471,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z7631,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,(R Z5214 u84 84),Z712,Z712⟩,⟨Z1808,(R Z5773 u106 106),Z1808,Z1808⟩,⟨(R Z2699 u84 84),Z6722,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5375 u86 86) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2131 u106 106),(R Z5985 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),Z6945,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4782 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z5536,Z1364,Z1364⟩,⟨Z2342,Z6160,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z7143,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5130,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1513,(R (R Z5676 u102 102) u112 112),Z1513,Z1513⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6532 u94 94),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3269 63),(R Z7704 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5249 u84 84) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1850 104),(R (R Z5799 u102 102) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,Z6745,Z2753,Z2753⟩,Z3540⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3813,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 Z1216 88),(R (R Z5401 u86 86) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 Z2152 44),Z6031,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2989,(R Z6989 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4849,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1399,Z5564,Z1399,Z1399⟩,⟨Z2360,Z6272,Z2360,Z2360⟩,⟨Z3193,(R Z7321 u94 94),Z3193,Z3193⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z5153 u112 112),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5715,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z6619,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3323,Z7852,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5285 u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),(R Z5821 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6812,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5329 u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u104 Z2006 104),(R Z5850 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2855,Z6861,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u81 81),(R Z5466 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6088,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u127 Z3051 127),Z7069,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z5062 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5599 u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6428,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u94 94),Z7488,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z689,(R Z5188 u112 112),Z689,Z689⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5749 u112 112),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2672,Z6703,Z2672,Z2672⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R Z5360 u86 86),Z990,Z990⟩,⟨Z2090,Z5942,Z2090,Z2090⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6898,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z270,(R (R Z4657 u106 106) u112 112),Z270,Z270⟩,⟨(R u82 Z1316 82),(R Z5514 u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2303,(R Z6125 u94 94),Z2303,Z2303⟩,⟨Z3106,Z7112,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z472 12),(R Z5095 u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1501,Z5650,Z1501,Z1501⟩,⟨(R u113 Z2527 113),Z6484,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R Z7640 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z5224 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1815,(R Z5779 u112 112),Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6728,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,(R Z5381 u86 86),Z1096,Z1096⟩,⟨(R u44 (R u34 Z2138 34) 44),Z5995,(R u44 (R u34 Z2138 34) 44),(R u44 (R u34 Z2138 34) 44)⟩,⟨(R u113 Z2955 113),Z6969,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4795 u86 86) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,Z5541,Z1371,Z1371⟩,⟨Z2347,Z6166,Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z7150,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5137,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1517,(R (R Z5689 u106 106) u112 112),Z1517,Z1517⟩,⟨(R u113 Z2572 113),Z6587,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),(R Z7727 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5259 u84 84) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5803 u102 102) u112 112),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2763,Z6780,Z2763,Z2763⟩,Z3559⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3826,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5408 u86 86) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u34 Z2156 34),Z6040,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2995,Z7012,Z2995,Z2995⟩⟩,⟨⟨(R u104 Z383 104),(R Z4864 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1403,(R Z5569 u106 106),Z1403,Z1403⟩,⟨Z2364,Z6284,Z2364,Z2364⟩,⟨Z3197,(R Z7350 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5161 u102 102) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),(R (R Z5721 u102 102) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z6627,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3327⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u34 Z1929 34),(R Z5828 u112 112),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2806,(R Z6818 u94 94),Z2806,Z2806⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z937,(R Z5338 u86 86),Z937,Z937⟩,⟨Z2029,(R Z5857 u112 112),Z2029,Z2029⟩,⟨(R Z2881 u24 24),Z6879,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R Z5481 u106 106),Z1288,Z1288⟩,⟨(R u44 Z2254 44),Z6096,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3063 127),Z7078,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5074 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1454,(R (R Z5618 u102 102) u106 106),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6443,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7585 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,(R (R Z5195 u84 84) u86 86),Z695,Z695⟩,⟨(R Z1786 u33 33),(R Z5758 u102 102),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2684,Z6711,Z2684,Z2684⟩,Z3451⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3739,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1038,(R (R Z5364 u86 86) u102 102),Z1038,Z1038⟩,⟨Z2102,Z5960,Z2102,Z2102⟩,⟨(R u49 Z2920 49),Z6920,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4758,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u82 Z1328 82),Z5521,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2327,Z6135,Z2327,Z2327⟩,⟨Z3115,Z7117,Z3115,Z3115⟩⟩,⟨⟨Z502,(R Z5111 u112 112),Z502,Z502⟩,⟨Z1505,Z5655,Z1505,Z1505⟩,⟨(R u113 Z2534 113),(R Z6512 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z7665,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5231 u84 84) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u34 Z1821 34),Z5787,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2731 113),Z6733,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R (R Z5388 u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u34 Z2144 34),Z6007,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2971,Z6976,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z343 79),(R Z4819 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,Z5550,Z1382,Z1382⟩,⟨Z2351,Z6242,Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z7162,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z5141 u106 106),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1521,Z5700,Z1521,Z1521⟩,⟨(R u49 Z2595 49),Z6596,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3294 127),(R Z7732 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5270 u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1892 u33 33),(R (R Z5811 u102 102) u112 112),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2773,Z6785,Z2773,Z2773⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3830,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5414 u86 86) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2205,Z6053,Z2205,Z2205⟩,⟨Z3006,Z7026,Z3006,Z3006⟩⟩,⟨⟨(R u104 Z392 104),(R Z4879 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u12 Z1410 12),Z5574,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2368,Z6292,Z2368,Z2368⟩,⟨Z3201,Z7411,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z5165 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R Z5725 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z6663,Z2645,Z2645⟩,Z3352⟩,⟨⟨(R u79 Z786 79),(R (R Z5299 u84 84) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1933,(R Z5838 u106 106),Z1933,Z1933⟩,⟨(R u63 Z2815 63),Z6827,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z961,(R (R Z5348 u86 86) u112 112),Z961,Z961⟩,⟨(R u104 Z2075 104),(R Z5864 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6883,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1294,(R (R Z5490 u106 106) u112 112),Z1294,Z1294⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6110,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3082,(R Z7096 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),(R Z5078 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R Z5632 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2509 49),(R Z6452 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),Z7611,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z704,(R (R (R Z5201 u84 84) u86 86) u106 106),Z704,Z704⟩,⟨(R Z1791 u33 33),(R Z5769 u106 106),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2695 u84 84),Z6716,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,(R Z5370 u86 86),Z1064,Z1064⟩,⟨(R Z2108 u33 33),Z5978,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2932 49),Z6930,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,(R (R Z4768 u84 84) u86 86),Z300,Z300⟩,⟨(R Z1337 u94 94),Z5532,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2338,Z6148,Z2338,Z2338⟩,⟨(R Z3121 u108 108),(R Z7125 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5120 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1509,Z5662,Z1509,Z1509⟩,⟨(R u49 Z2543 49),(R Z6524 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z7685,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5238 u84 84) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 (R u34 Z1832 34) 44),(R Z5794 u102 102),(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨(R u113 Z2739 113),Z6739,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3533⟩⟩,⟨⟨⟨Z147,Z3794,Z147,Z147⟩,⟨(R u88 Z1159 88),(R (R Z5397 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2148 44),Z6020,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2984,Z6981,Z2984,Z2984⟩⟩,⟨⟨Z354,Z4824,Z354,Z354⟩,⟨Z1392,(R Z5556 u102 102),Z1392,Z1392⟩,⟨Z2355,(R Z6250 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3166 127),Z7171,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5147,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5708 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),Z6608,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R Z3316 u112 112),Z7815,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5281 u84 84) u102 102) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1897 u33 33),(R Z5815 u102 102),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2781,Z6791,Z2781,Z2781⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3842,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,(R Z5422 u102 102),Z1254,Z1254⟩,⟨(R Z2236 u108 108),(R Z6060 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3015 u106 106),Z7035,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4887 u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u12 Z1414 12),(R Z5581 u112 112),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2384,Z6336,Z2384,Z2384⟩,⟨Z3214,(R Z7423 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R Z5173 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),(R Z5735 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2655,Z6671,Z2655,Z2655⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5308 u84 84) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1943 34),(R Z5842 u106 106),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u127 Z2837 127),(R Z6833 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25999 ok25999)
