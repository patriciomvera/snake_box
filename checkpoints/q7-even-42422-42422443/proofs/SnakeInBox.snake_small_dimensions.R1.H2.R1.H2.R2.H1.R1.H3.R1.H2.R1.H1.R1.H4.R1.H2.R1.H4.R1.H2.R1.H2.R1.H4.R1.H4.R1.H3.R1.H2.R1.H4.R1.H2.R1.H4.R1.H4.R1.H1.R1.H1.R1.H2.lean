import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s26617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214463729692) (lf 57349) (lf 57349)) (node (lf 11745452175) (lf 1008908577555300380) (lf 11745452175) (lf 11745452175)) (node (lf 14698602707) (lf 122608834625572) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 1062942977795899428) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268844169) (lf 136352864952392) (lf 10268844169) (lf 10268844169)) (node (lf 93696104730989123407855638) (lf 7896071253637961613364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 111057050353720) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 945849385739550762) (lf 3285391) (lf 3285391))) (node (node (lf 12147925139) (lf 8264961079325340647440) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 9298239982621621616704) (lf 516151) (lf 516151)) (node (lf 16712016101) (lf 1099005865245966440) (lf 16712016101) (lf 16712016101)) (node (lf 3293509) (lf 7453376421863937851452) (lf 3293509) (lf 3293509))) (node (node (lf 2214830097) (lf 8264979098121896673304) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 105012487716872) (lf 13490512069) (lf 13490512069)) (node (lf 16175177961) (lf 801722100888141844) (lf 16175177961) (lf 16175177961)) (lf 3342709))) (node (node (node (lf 1597579) (lf 138551552344092) (lf 1597579) (lf 1597579)) (node (lf 32439284441139) (lf 136352864206876) (lf 32439284441139) (lf 32439284441139)) (node (lf 7986667603) (lf 860280998456541222) (lf 7986667603) (lf 7986667603)) (node (lf 17249050813) (lf 127550328602660) (lf 17249050813) (lf 17249050813))) (node (node (lf 237585) (lf 136353804738646) (lf 237585) (lf 237585)) (node (lf 94905178124558541550665754) (lf 8043744285419708792884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 1004418178241675324) (lf 1892515) (lf 1892515)) (node (lf 3391763) (lf 891810587452309554) (lf 3391763) (lf 3391763))) (node (node (lf 14429642887) (lf 8265069165716397735952) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 8855446071655795523656) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 846751500763168776) (lf 16040943819) (lf 16040943819)) (node (lf 3539279) (lf 7748542345840383574084) (lf 3539279) (lf 3539279))) (node (node (lf 303139) (lf 8855337958876459368472) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 1062954524547579912) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315699) (lf 7748398204264028389396) (lf 16846315699) (lf 16846315699)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 107214598144054) (lf 13221568645) (lf 13221568645)) (node (lf 31339638579237) (lf 1135030259721961500) (lf 31339638579237) (lf 31339638579237)) (node (lf 189122443133000) (lf 860290894329774122) (lf 189122443133000) (lf 189122443133000)) (node (lf 2105567) (lf 945864778902454308) (lf 2105567) (lf 2105567))) (node (node (lf 11745222791) (lf 6715299469142098378768) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026805) (lf 1008906378532192310) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564517) (lf 1062957271447494724) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 9002902918560800620594) (lf 3260709) (lf 3260709))) (node (node (lf 87971199090824) (lf 900803493189877784) (lf 87971199090824) (lf 87971199090824)) (node (lf 15369543813) (lf 136354475016268) (lf 15369543813) (lf 15369543813)) (node (lf 1135039063399416036) (lf 7231925392399170682888) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473755)) (node (node (lf 1368201) (lf 1117012564556595224) (lf 1368201) (lf 1368201)) (node (lf 43435743043599) (lf 891794096455729172) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712114405) (lf 7231970434992514236436) (lf 16712114405) (lf 16712114405)) (lf 981891930814890000))) (node (node (node (lf 13356032135) (lf 107215269232704) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299813) (lf 1008901980485681198) (lf 64325524299813) (lf 64325524299813)) (node (lf 2072801) (lf 882810542271004722) (lf 2072801) (lf 2072801)) (node (lf 8657969249) (lf 846767993437749286) (lf 8657969249) (lf 8657969249))) (node (node (lf 82814444134824463330082835) (lf 136349105750032) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094074909) (lf 900825483691229248) (lf 4094074909) (lf 4094074909)) (node (lf 15638257831) (lf 945866978798223434) (lf 15638257831) (lf 15638257831)) (node (lf 3277113) (lf 891820483057057848) (lf 3277113) (lf 3277113))) (node (node (lf 221199) (lf 810731500911099928) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 1135043459901522006) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 8560136001704948105224) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 1053944578863022218) (lf 837768490630152220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16175079625) (lf 105014769303588) (lf 16175079625) (lf 16175079625)) (node (lf 16577781943) (lf 9003074038853966594068) (lf 16577781943) (lf 16577781943)) (lf 89620398833688)))) (node (node (node (node (lf 286739) (lf 109964249595932) (lf 286739) (lf 286739)) (node (lf 131403384971431) (lf 900825483422728220) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728709) (lf 115461539381284) (lf 1728709) (lf 1728709)) (node (lf 16846250203) (lf 882803388063301668) (lf 16846250203) (lf 16846250203))) (node (node (lf 7379382255801213173892) (lf 119859854393420) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 135801968320663) (lf 9298023803242437673012) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 127556167467064) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 8707709972986590625834) (lf 3383707) (lf 3383707))) (node (node (lf 810731505810817156) (lf 8265006115321614434320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564855) (lf 981894675969966152) (lf 1564855) (lf 1564855)) (node (lf 16712016073) (lf 1099008066416705644) (lf 16712016073) (lf 16712016073)) (node (lf 3227975) (lf 7748542341442337062972) (lf 3227975) (lf 3227975))) (node (node (lf 4362346521) (lf 864774696439644184) (lf 4362346521) (lf 4362346521)) (node (lf 13490512009) (lf 1004410478170505224) (lf 13490512009) (lf 13490512009)) (node (lf 2105585) (lf 891794094777729044) (lf 2105585) (lf 2105585)) (lf 3219847))) (node (node (node (lf 1089541) (lf 963877534318641198) (lf 1089541) (lf 1089541)) (node (lf 102816619602099) (lf 119852807847964) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 860290894061338662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980484285) (lf 891816085010481188) (lf 16980484285) (lf 16980484285))) (node (node (lf 9887797112474236436484) (lf 1135026963804553306) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 138001394393267) (lf 1117015864970575924) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 1099000917242314812) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1062947375842525234) (lf 3293461) (lf 3293461))) (node (node (lf 31337759285257) (lf 1117010364996435984) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 1135043458961997896) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 945830694041714696) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 9003074065242245660740) (lf 3277139) (lf 3277139))) (node (node (lf 1368227) (lf 963853888912982040) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 105013292859412) (lf 129206509461643) (lf 129206509461643)) (node (lf 1675407238955417700) (lf 6936777493816350752788) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 810737552788455440))) (node (node (node (lf 2617319431) (lf 864793393975787578) (lf 2617319431) (lf 2617319431)) (node (lf 33538661834773) (lf 7084360467899201519662) (lf 33538661834773) (lf 33538661834773)) (node (lf 189122443018264) (lf 891806191083634730) (lf 189122443018264) (lf 189122443018264)) (node (lf 2056415) (lf 945866977925742628) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 8043465042451602014224) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 1117024661197946934) (lf 4094124085) (lf 4094124085)) (node (lf 15638241477) (lf 909835989198389318) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 8560235103986494619698) (lf 3309863) (lf 3309863))) (node (node (lf 6107127827) (lf 1008889885857382424) (lf 6107127827) (lf 6107127827)) (node (lf 56630687948871) (lf 8043744299713359953998) (lf 56630687948871) (lf 56630687948871)) (node (lf 138554371817700) (lf 8560090965708674318344) (lf 138554371817700) (lf 138554371817700)) (lf 3375457)) (node (node (lf 15570616456) (lf 9298167903037351002136) (lf 15570616456) (lf 15570616456)) (node (lf 13893198023) (lf 945860935041040404) (lf 13893198023) (lf 13893198023)) (node (lf 16980549813) (lf 8560136008302017871892) (lf 16980549813) (lf 16980549813)) (lf 136352529252368))) (node (node (node (lf 40133852274697) (lf 1008913531800387648) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915996995733) (lf 1117015864567922734) (lf 103915996995733) (lf 103915996995733)) (node (lf 778331) (lf 1044940128856637490) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 8707709970787567370278) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013723795) (lf 7895990169053459496976) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187765) (lf 1117002671636152384) (lf 106115557187765) (lf 106115557187765)) (node (lf 16577781927) (lf 1044957722653294666) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 1098986069003108408) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1116991673835356184) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 1135043460572610656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385)) (lf 3244397)) (node (node (lf 7315218469) (lf 981883680853491740) (lf 7315218469) (lf 7315218469)) (node (lf 131956429406408) (lf 122607492284452) (lf 131956429406408) (lf 131956429406408)) (node (lf 141303956283625) (lf 846767993437601828) (lf 141303956283625) (lf 141303956283625)) (lf 963877532842246168)))) (node (node (node (node (lf 1204357) (lf 117660831105052) (lf 1204357) (lf 1204357)) (node (lf 1974447) (lf 1080969471201902620) (lf 1974447) (lf 1974447)) (node (lf 16443400341) (lf 127550328922148) (lf 16443400341) (lf 16443400341)) (node (lf 2072701) (lf 1044932977064558628) (lf 2072701) (lf 2072701))) (node (node (lf 11476787339) (lf 16644595788) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 963869282075770932) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892581) (lf 129757338239032) (lf 1892581) (lf 1892581)) (node (lf 3260681) (lf 8707755008982864412714) (lf 3260681) (lf 3260681))) (node (node (lf 5838921751) (lf 8043681215233716191248) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601592) (lf 1135017065582264392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 6936642379230459625480) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 8560235109484052758588) (lf 3162443) (lf 3162443))) (node (node (lf 6510092321) (lf 8265006119719660945432) (lf 6510092321) (lf 6510092321)) (node (lf 128106595131529) (lf 909832137216704520) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986896979) (lf 1098959680723779604) (lf 7986896979) (lf 7986896979)) (lf 3441021))) (node (node (node (lf 4630585349) (lf 900827139937992756) (lf 4630585349) (lf 4630585349)) (node (lf 133603213631667) (lf 138546787221532) (lf 133603213631667) (lf 133603213631667)) (node (lf 999917328870719638) (lf 1004418176765280294) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056863) (lf 1098981670956531748) (lf 1056863) (lf 1056863))) (node (node (lf 3154239495) (lf 136354475827296) (lf 3154239495) (lf 3154239495)) (node (lf 138001260109995) (lf 7379562420672666271798) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 909834883244310596) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 7453367409167124955186) (lf 3490077) (lf 3490077))) (node (node (lf 3825410057) (lf 1117015862554656784) (lf 3825410057) (lf 3825410057)) (node (lf 1613893) (lf 136353266909260) (lf 1613893) (lf 1613893)) (node (lf 7584194667) (lf 7231871349203642138632) (lf 7584194667) (lf 7584194667)) (node (lf 3539287) (lf 9003074066341757288518) (lf 3539287) (lf 3539287))) (node (node (lf 1368103) (lf 136349643014168) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 860280997248581652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1675407238955302964) (lf 8560090972305744085012) (lf 1675407238955302964) (lf 1675407238955302964)) (lf 864780748316999696))) (node (node (node (lf 9597689991) (lf 963877535123947578) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412501) (lf 9297969756748374245422) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844702937114) (lf 1062954526829281322) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023615) (lf 1098993765584617508) (lf 2023615) (lf 2023615))) (node (node (lf 1187983) (lf 9297843639466133225488) (lf 1187983) (lf 1187983)) (node (lf 8389107771) (lf 8855301948771138011194) (lf 8389107771) (lf 8389107771)) (node (lf 1099008067021611204) (lf 1004418178912763974) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3506479) (lf 9003074055346641010738) (lf 3506479) (lf 3506479))) (node (node (lf 14698373275) (lf 7084333434206809341976) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 1117015866715406414) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 882780298319167496) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 90068884532267569981440010) (lf 810743593928343580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165199) (lf 1044916484390510612) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 7453367392674450538516) (lf 7986667575) (lf 7986667575)) (lf 878297595049787416))) (node (node (node (lf 9740205143286557491204) (lf 1135014321366990912) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103366241173652) (lf 819754093328646196) (lf 103366241173652) (lf 103366241173652)) (node (lf 1827035) (lf 1099000916571226162) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 8707809049979369701414) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004497941) (lf 7084360451406527102992) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565801365684) (lf 136352327368768) (lf 105565801365684) (lf 105565801365684)) (node (lf 13282160193960349040712) (lf 1044950569250971730) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473729) (lf 1062964968028782648) (lf 3473729) (lf 3473729))) (node (node (lf 1269911) (lf 7600878297068635340824) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 666607518017028104) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723052) (lf 8707754990291166740488) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3457393)) (node (node (lf 7315365925) (lf 1135006070465789980) (lf 7315365925) (lf 7315365925)) (node (lf 131956429357200) (lf 105015977410596) (lf 131956429357200) (lf 131956429357200)) (node (lf 136905708437736) (lf 1062940778772611108) (lf 136905708437736) (lf 136905708437736)) (lf 1080971123154092056)))) (node (node (node (node (lf 1204359) (lf 131954482479132) (lf 1204359) (lf 1204359)) (node (lf 1974417) (lf 963880277192015900) (lf 1974417) (lf 1974417)) (node (lf 16443285653) (lf 129757338239012) (lf 16443285653) (lf 16443285653)) (node (lf 14020088513050675347516) (lf 107756703383588) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13624500363) (lf 136353267867726) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558553) (lf 1135006070465986612) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876131) (lf 882808887433527356) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 8707908131370195288106) (lf 3375377) (lf 3375377))) (node (node (lf 14429659287) (lf 1008885487811264528) (lf 14429659287) (lf 14429659287)) (node (lf 12953559201) (lf 8043744296414825070664) (lf 12953559201) (lf 12953559201)) (node (lf 16040960235) (lf 9002677715489687502856) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 9003074060844199149628) (lf 3359055) (lf 3359055))) (node (node (lf 12953329809) (lf 900803493458673688) (lf 12953329809) (lf 12953329809)) (node (lf 50033081294923) (lf 1004418174752014344) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846332147) (lf 6567806583544469602324) (lf 16846332147) (lf 16846332147)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 1008913530995081268) (lf 2483200005) (lf 2483200005)) (node (lf 8929061900174174208146) (lf 136353803845660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510272585) (lf 1099000915765919782) (lf 6510272585) (lf 6510272585)) (node (lf 115457138689183988937637950) (lf 1044942872669356068) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731956871) (lf 138555109695612) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029082) (lf 1116998272918487094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 1044942878508122180) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 7453376416366379712562) (lf 3490079) (lf 3490079))) (node (node (lf 720660063086346376) (lf 783709901133414424) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953940559313576148996) (lf 1008926169741606988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8389533805) (lf 8707628889501600137224) (lf 8389533805) (lf 8389533805)) (node (lf 3293529) (lf 9003074072938827055186) (lf 3293529) (lf 3293529))) (node (node (lf 12282355879) (lf 1117005967486730264) (lf 12282355879) (lf 12282355879)) (node (lf 5167996997) (lf 1004406080929234964) (lf 5167996997) (lf 5167996997)) (node (lf 16443662517) (lf 882786895388934164) (lf 16443662517) (lf 16443662517)) (lf 107212048007184))) (node (node (node (lf 11208351879) (lf 136352529596474) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 900815588086579246) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 1099000916034355242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 6936741474914936373286) (lf 2105473) (lf 2105473))) (node (node (lf 3422724115) (lf 900799095143366672) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311925) (lf 1117002671233499194) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 1062958376529264710) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 945859281344233528) (lf 3359031) (lf 3359031))) (node (node (lf 10478020867438799962132) (lf 1116988375300423704) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127008023060679) (lf 8855446079352376918102) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194319) (lf 1098953083654176776) (lf 16175194319) (lf 16175194319)) (lf 3260771)) (node (node (lf 129205167022219) (lf 1008901980485435420) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893181585) (lf 1098983322371915796) (lf 13893181585) (lf 13893181585)) (node (lf 16712130743) (lf 9002902902068126203924) (lf 16712130743) (lf 16712130743)) (lf 864780748853870616))) (node (node (node (lf 10268778631) (lf 981894683016511560) (lf 10268778631) (lf 10268778631)) (node (lf 134153036538004) (lf 9297978767246163886132) (lf 134153036538004) (lf 134153036538004)) (node (lf 1585337444088922144) (lf 122608700391480) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9482761497348356702400) (lf 6936777505910978658346) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10182836931262867980292) (lf 1116991673298485264) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138551150198964) (lf 1117010368217661504) (lf 138551150198964) (lf 138551150198964)) (node (lf 1621357445551800392) (lf 1098993770618060882) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3178821) (lf 7748515319844572790844) (lf 3178821) (lf 3178821))) (node (node (lf 1564823) (lf 1116992773347000344) (lf 1564823) (lf 1564823)) (node (lf 7047028805) (lf 122604673597448) (lf 7047028805) (lf 7047028805)) (node (lf 16175194349) (lf 8707908112678497615880) (lf 16175194349) (lf 16175194349)) (lf 3178869)) (node (node (lf 25841409253391) (lf 1135007169977434140) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972421186) (lf 107758515421220) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615707) (lf 882798990016725028) (lf 8389615707) (lf 8389615707)) (lf 1135014318682636312))))) (node (node (node (node (node (lf 155653) (lf 102265520603164) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 1080966172666970140) (lf 16040452267) (lf 16040452267)) (node (lf 16309215443) (lf 111063492804644) (lf 16309215443) (lf 16309215443)) (node (lf 16980598971) (lf 1098971775351734308) (lf 16980598971) (lf 16980598971))) (node (node (lf 110511187435657) (lf 1135017070347386952) (lf 110511187435657) (lf 110511187435657)) (node (lf 93696104730989123407757334) (lf 8265006135112823734324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 115461539381304) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 1062942977796014122) (lf 3318163) (lf 3318163))) (node (node (lf 10268876933) (lf 1116992772810129424) (lf 10268876933) (lf 10268876933)) (node (lf 516143) (lf 1135043458425126976) (lf 516143) (lf 516143)) (node (lf 15638241481) (lf 1099005867393450088) (lf 15638241481) (lf 15638241481)) (node (lf 3342661) (lf 8560181066288524214332) (lf 3342661) (lf 3342661))) (node (node (lf 4362346525) (lf 1116994972370288664) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147973) (lf 122604673761288) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974509) (lf 81367618846740) (lf 1974509) (lf 1974509)) (lf 3252619))) (node (node (node (lf 1335443) (lf 878307492130979886) (lf 1335443) (lf 1335443)) (node (lf 63225878470707) (lf 1135017065582231580) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151127) (lf 1004396186532397094) (lf 5839151127) (lf 5839151127)) (node (lf 16980549869) (lf 129749620293668) (lf 16980549869) (lf 16980549869))) (node (node (lf 5167620113) (lf 1135024766928781398) (lf 5167620113) (lf 5167620113)) (node (lf 94905178124558541550600218) (lf 8265105214304626065460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 1044940129527726140) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 909824986230226994) (lf 3178773) (lf 3178773))) (node (node (lf 14429905047) (lf 1117005966949859344) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 1117015866312753224) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 882780298319003656) (lf 16040943787) (lf 16040943787)) (node (lf 3162451) (lf 9002920942854914785348) (lf 3162451) (lf 3162451))) (node (node (lf 319523) (lf 1117002668951797784) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 1062924286098661384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 8707628896098669903892) (lf 16309182643) (lf 16309182643)) (lf 107214463729699))) (node (node (node (lf 13221666949) (lf 963877534855512118) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 136355548889116) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549291054145536024) (lf 882810541734133802) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2105535) (lf 1044943972181000228) (lf 2105535) (lf 2105535))) (node (node (lf 13892706439) (lf 6862873421732043227152) (lf 13892706439) (lf 13892706439)) (node (lf 4362575931) (lf 136351656280118) (lf 4362575931) (lf 4362575931)) (node (lf 6778560549) (lf 1062972120760156228) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 7748542335944778924082) (lf 3309861) (lf 3309861))) (node (node (lf 1269787) (lf 83567984214040) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 1135030259721961548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135039063399416036) (lf 7305712368694143107080) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490139)) (node (node (lf 1908903) (lf 9298140881439586730008) (lf 1908903) (lf 1908903)) (node (lf 12322920488879339946054) (lf 1004411578487455764) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905641205941) (lf 7305757411287486660628) (lf 136905641205941) (lf 136905641205941)) (lf 1008913528579162128))) (node (node (node (lf 7305658333200028598407) (lf 927848738507571264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299797) (lf 136351119409198) (lf 64325524299797) (lf 64325524299797)) (node (lf 16913268954) (lf 1004410480989077554) (lf 16913268954) (lf 16913268954)) (node (lf 8657969217) (lf 882796790993584166) (lf 8657969217) (lf 8657969217))) (node (node (lf 10134659219) (lf 1134986279256293392) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 7896107289032050409536) (lf 8389107765) (lf 8389107765)) (node (lf 16040911047) (lf 1004418179181199434) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 909834881834975288) (lf 3359035) (lf 3359035))) (node (node (lf 778255) (lf 7896017195049270280216) (lf 778255) (lf 778255)) (node (lf 7896134315035445444742) (lf 1117015867520712794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911023) (lf 8707709954294892953608) (lf 16040911023) (lf 16040911023)) (lf 3260777)) (node (node (lf 8633913991695749628042) (lf 864790088797028380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101141137) (lf 93464864047140) (lf 15101141137) (lf 15101141137)) (node (lf 16577650871) (lf 765703198936973348) (lf 16577650871) (lf 16577650871)) (lf 107212584878104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939367452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 105558217064476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007251) (lf 115455096930340) (lf 2007251) (lf 2007251)) (node (lf 16846250171) (lf 891810587452260388) (lf 16846250171) (lf 16846250171))) (node (node (lf 352267) (lf 123158389325900) (lf 352267) (lf 352267)) (node (lf 855784546461073558) (lf 900818886621462580) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 876579) (lf 127558314950712) (lf 876579) (lf 876579)) (node (lf 3490055) (lf 7305793452179133595690) (lf 3490055) (lf 3490055))) (node (node (lf 1237015) (lf 1116998270368350224) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1008916274136842312) (lf 1564847) (lf 1564847)) (node (lf 9150666052579048063176) (lf 666607514057605128) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 8560199080687033729084) (lf 3260743) (lf 3260743))) (node (node (lf 6509830169) (lf 7600923333064909127704) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147913) (lf 891817738707189768) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990771) (lf 945837291111481364) (lf 1990771) (lf 1990771)) (lf 3375485))) (node (node (node (lf 73733) (lf 1008913530592428078) (lf 73733) (lf 73733)) (node (lf 100617462112403) (lf 123151745384476) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 1004410480183771174) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 909830483788398628) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154255887) (lf 1080987068958376032) (lf 3154255887) (lf 3154255887)) (node (lf 103916399583387) (lf 9298167918430513791028) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 891820491177246788) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 1098976173398360114) (lf 3326229) (lf 3326229))) (node (node (lf 1677893641) (lf 8265123208911926280208) (lf 1677893641) (lf 1677893641)) (node (lf 1630403) (lf 963883575726948428) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1044909887320260616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293523) (lf 8560199086184591867974) (lf 3293523) (lf 3293523))) (node (node (lf 1400995) (lf 981868287690899480) (lf 1400995) (lf 1400995)) (node (lf 129207314768011) (lf 81370236092436) (lf 129207314768011) (lf 129207314768011)) (node (lf 1675407238955417652) (lf 7231925398996240449556) (lf 1675407238955417652) (lf 1675407238955417652)) (lf 878300893047848976))) (node (node (node (lf 4764803079) (lf 878307492936286266) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299827) (lf 810743595539005486) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 909820589593149482) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 1044946171204288548) (lf 2056383) (lf 2056383))) (node (node (lf 1224996691971784712) (lf 8264825971336519286800) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33539064504349) (lf 864793388137316410) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 909835982755938374) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 9002956961756329164850) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 136349642620952) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 8265105228598277226574) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554573168868) (lf 8707664918298619166728) (lf 138554573168868) (lf 138554573168868)) (lf 3408225)) (node (node (lf 1400875) (lf 1117024659184680984) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 945837291984273428) (lf 16040714443) (lf 16040714443)) (node (lf 16443547829) (lf 8707709960891962720276) (lf 16443547829) (lf 16443547829)) (lf 1134996725959720976))) (node (node (node (lf 9739988966106397196292) (lf 1080971125838446656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 134702859460787) (lf 9298167915131978907694) (lf 134702859460787) (lf 134702859460787)) (node (lf 778327) (lf 1044957721042681906) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 7305793449980110340134) (lf 17249050817) (lf 17249050817))) (node (node (lf 12013756563) (lf 8264925050528321617936) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 9298059838636526469184) (lf 139101174472891) (lf 139101174472891)) (node (lf 15503777959) (lf 1062960575552520266) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1044943972181000248) (lf 3375425) (lf 3375425))) (node (node (lf 1319055) (lf 9297969744653746339864) (lf 1319055) (lf 1319055)) (node (lf 1646665) (lf 1135043461646352496) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323242088) (lf 8560172030501967134728) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391)) (node (node (lf 499755) (lf 1008905279020367900) (lf 499755) (lf 499755)) (node (lf 123159128375440) (lf 12818251812) (lf 123159128375440) (lf 123159128375440)) (node (lf 1153058410315284712) (lf 882796790993436708) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 981891931351760920)))) (node (node (node (node (lf 1335429) (lf 119859854393372) (lf 1335429) (lf 1335429)) (node (lf 16174817455) (lf 136352327270428) (lf 16174817455) (lf 16174817455)) (node (lf 2007237) (lf 127558314950692) (lf 2007237) (lf 2007237)) (node (lf 114852675792889672658419772) (lf 1062947375842476068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13624270987) (lf 138551552344140) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1008905279020564532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 134153237332024) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 9002902914162754109482) (lf 3293449) (lf 3293449))) (node (node (lf 10268893331) (lf 8855337954478412857360) (lf 10268893331) (lf 10268893331)) (node (lf 96718788228421268288241696) (lf 7896134315027861192776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960523) (lf 7231790284410349322248) (lf 7449960523) (lf 7449960523)) (node (lf 3244363) (lf 9002956967253887303740) (lf 3244363) (lf 3244363))) (node (node (lf 10805780625) (lf 8855301930079440338968) (lf 10805780625) (lf 10805780625)) (node (lf 15638012041) (lf 1004413776705437704) (lf 15638012041) (lf 15638012041)) (node (lf 8255332435) (lf 6936723450620822208532) (lf 8255332435) (lf 8255332435)) (lf 3473789))) (node (node (node (lf 172037) (lf 107214463926324) (lf 172037) (lf 172037)) (node (lf 6863008549520194945170) (lf 1008919572671741980) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951382) (lf 1044957720237375526) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 891820483057057828) (lf 1007727) (lf 1007727))) (node (node (lf 5301723143) (lf 1135030264486920288) (lf 5301723143) (lf 5301723143)) (node (lf 138001260044443) (lf 864791189114060854) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852597349) (lf 1004413780731969604) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 7748515314347014651954) (lf 3522845) (lf 3522845))) (node (node (lf 84122774184073) (lf 9298167898639304491024) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940561512800755778) (lf 981902372551442508) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68726792478797) (lf 6567806576947399835656) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178841) (lf 8707809069770579001418) (lf 3178841) (lf 3178841))) (node (node (lf 56628540203047) (lf 1134990677303197720) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 765693306889125908) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028083) (lf 8707664924895688933396) (lf 139104933028083) (lf 139104933028083)) (lf 878307490117713936))) (node (node (node (lf 10134560903) (lf 1008908582051905594) (lf 10134560903) (lf 10134560903)) (node (lf 33538930286629) (lf 1116992774823395374) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569931) (lf 1062972119015325738) (lf 14698569931) (lf 14698569931)) (node (lf 1958111) (lf 1062977062656868388) (lf 1958111) (lf 1958111))) (node (node (lf 1187977) (lf 783705503086903312) (lf 1187977) (lf 1187977)) (node (lf 68723570860061) (lf 1116998273186922554) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 1044943978019749958) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 882808885621522488) (lf 3522863) (lf 3522863))) (node (node (lf 981886983751221386) (lf 7379481339386699038744) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821732469624815622) (lf 8265123247394833252438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 891787497708126216) (lf 7449731119) (lf 7449731119)) (lf 3539297)) (node (node (lf 102816082649227) (lf 864786790262095900) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1044957719029415956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 8560172037099036901396) (lf 16712130803) (lf 16712130803)) (lf 878300893584719896))) (node (node (node (lf 9740205143287027277830) (lf 109964249628744) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 134153036538034) (lf 8264961099116549947444) (lf 134153036538034) (lf 134153036538034)) (node (lf 1827031) (lf 105015977410616) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 8707908129171172032550) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182728842672787832836) (lf 810727102864588816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1135012671898730676) (lf 1135012667535753280) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1621357445551800420) (lf 1044957723190165586) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3506497) (lf 1062977062656868408) (lf 3506497) (lf 3506497))) (node (node (lf 1269903) (lf 7896026202248525037592) (lf 1269903) (lf 1269903)) (node (lf 7047028807) (lf 1004384089891045384) (lf 7047028807) (lf 7047028807)) (node (lf 1657395039200723048) (lf 8560199052099731406856) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3482023)) (node (node (lf 892965) (lf 864791188308672540) (lf 892965) (lf 892965)) (node (lf 1728595) (lf 103360468844580) (lf 1728595) (lf 1728595)) (node (lf 140754200477928) (lf 801734195516096548) (lf 140754200477928) (lf 140754200477928)) (lf 136350381834264)))) (node (node (node (node (lf 1597575) (lf 16644333596) (lf 1597575) (lf 1597575)) (node (lf 16174817425) (lf 981894675969933340) (lf 16174817425) (lf 16174817425)) (node (lf 134154513055892) (lf 134153237332004) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599021) (lf 108856349229092) (lf 16980599021) (lf 16980599021))) (node (node (lf 909820593553129611) (lf 981902379597906006) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737953542169) (lf 7896134304032744914996) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 891816085010505788) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 9003074050948594499626) (lf 3457297) (lf 3457297))) (node (node (lf 12282159251) (lf 1080943082922934288) (lf 12282159251) (lf 12282159251)) (node (lf 17248559293) (lf 8265105225299742343240) (lf 17248559293) (lf 17248559293)) (node (lf 16846266603) (lf 765686706262540296) (lf 16846266603) (lf 16846266603)) (node (lf 3408207) (lf 7453376426261984362564) (lf 3408207) (lf 3408207))) (node (node (lf 15100813457) (lf 7600959361861928157208) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 1044940126038065160) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 765693304271880212) (lf 16443662547) (lf 16443662547)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 1080971125033140276) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 1008926169741606940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272537) (lf 860285396771553322) (lf 6510272537) (lf 6510272537)) (node (lf 2105595) (lf 1062957271447273508) (lf 2105595) (lf 2105595))) (node (node (lf 13892722831) (lf 684626310076760080) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150619963546) (lf 9298023804341949300790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 1044942872669577284) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 7748524321546269409330) (lf 3522847) (lf 3522847))) (node (node (lf 87971199107220) (lf 810731499300290584) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940561512599404548) (lf 1080983764853276748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584194637) (lf 9002776794681489833992) (lf 7584194637) (lf 7584194637)) (node (lf 3342681) (lf 9003074085033454960744) (lf 3342681) (lf 3342681))) (node (node (lf 12282290311) (lf 9298086838244058185752) (lf 12282290311) (lf 12282290311)) (node (lf 7315497035) (lf 882786897200971796) (lf 7315497035) (lf 7315497035)) (node (lf 139104933028069) (lf 1044916484390191124) (lf 139104933028069) (lf 139104933028069)) (lf 927831143100301328))) (node (node (node (lf 13355835527) (lf 1135009371618508858) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 8265042160611307880494) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843419) (lf 105015306289202) (lf 1843419) (lf 1843419)) (node (lf 8658067569) (lf 8707628905994274553894) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570207763) (lf 79169937702928) (lf 5570207763) (lf 5570207763)) (node (lf 4362575901) (lf 1008908577555447866) (lf 4362575901) (lf 4362575901)) (node (lf 16040927463) (lf 1062958370959122502) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 1044938474622779448) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 9297942723055982067736) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 1117015867252277334) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194287) (lf 7231970428395444469768) (lf 16175194287) (lf 16175194287)) (lf 3309923)) (node (node (lf 837765199679471754) (lf 136351119163420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079631) (lf 1099000914557960212) (lf 16175079631) (lf 16175079631)) (node (lf 16577880279) (lf 8707773011286746021908) (lf 16577880279) (lf 16577880279)) (lf 878307490654584856))) (node (node (node (lf 13490004103) (lf 1008916280780783688) (lf 13490004103) (lf 13490004103)) (node (lf 1499191) (lf 7084387492795500675124) (lf 1499191) (lf 1499191)) (node (lf 2105569) (lf 108864469516344) (lf 2105569) (lf 2105569)) (node (lf 3162371) (lf 9002812842170206535722) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931263069331460) (lf 9297969740255699828752) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138551351550132) (lf 1117015865775882304) (lf 138551351550132) (lf 138551351550132)) (node (lf 1621357445551784008) (lf 1062977068226936936) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3195205) (lf 8560172059089269456956) (lf 3195205) (lf 3195205))) (node (node (lf 1826967) (lf 9297978751853001097240) (lf 1826967) (lf 1826967)) (node (lf 4899512329) (lf 1004393985495842824) (lf 4899512329) (lf 4899512329)) (node (lf 16175194345) (lf 9003074032256896827400) (lf 16175194345) (lf 16175194345)) (lf 3195253)) (node (node (lf 11142328850567594852366) (lf 864793387331960860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 122608700391460) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 891806189405683748) (lf 8389615675) (lf 8389615675)) (lf 95668450738204))))) (node (node (node (node (node (lf 286725) (lf 105564055535644) (lf 286725) (lf 286725)) (node (lf 11745419407) (lf 136351924568092) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 111057050353700) (lf 14430134419) (lf 14430134419)) (node (lf 16846315739) (lf 97860293378084) (lf 16846315739) (lf 16846315739))) (node (node (lf 13490069641) (lf 113262784528460) (lf 13490069641) (lf 13490069641)) (node (lf 135801968418983) (lf 8855301945472603127860) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 115455096930360) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 1098971775351849002) (lf 3326211) (lf 3326211))) (node (node (lf 12147957909) (lf 864770298393133072) (lf 12147957909) (lf 12147957909)) (node (lf 1581247) (lf 927851479636213832) (lf 1581247) (lf 1581247)) (node (lf 136905372803273) (lf 1099008064269221996) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 8707755018878469062716) (lf 3162439) (lf 3162439))) (node (node (lf 6509830173) (lf 9297996766251510611992) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 882810539452432392) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248952553) (lf 846758097832935444) (lf 17248952553) (lf 17248952553)) (lf 3449251))) (node (node (node (lf 1597587) (lf 95668450983982) (lf 1597587) (lf 1597587)) (node (lf 92487031301390908245950482) (lf 113254932774940) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839052823) (lf 1004400584578973734) (lf 5839052823) (lf 5839052823)) (node (lf 139104664527037) (lf 134148203675684) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 630801) (lf 1008926176385433690) (lf 630801) (lf 630801)) (node (lf 103916399648939) (lf 1117010367412355124) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 1044957721713770556) (lf 1925315) (lf 1925315)) (node (lf 3195157) (lf 945853783786061874) (lf 3195157) (lf 3195157))) (node (node (lf 7896026202252887867526) (lf 8265105194513416765456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 1117024662405906504) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 891787497707962376) (lf 16846250187) (lf 16846250187)) (node (lf 3195219) (lf 8707809066472044118084) (lf 3195219) (lf 3195219))) (node (node (lf 352291) (lf 9298059816646293913624) (lf 352291) (lf 352291)) (node (lf 129207314800843) (lf 1098983321566609416) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 9002776801278559600660) (lf 2007157) (lf 2007157)) (lf 878285499884830736))) (node (node (node (lf 107762072748165) (lf 136352529563702) (lf 107762072748165) (lf 107762072748165)) (node (lf 64325255864371) (lf 1135039055815114780) (lf 64325255864371) (lf 64325255864371)) (node (lf 189122443132952) (lf 882798991828877354) (lf 189122443132952) (lf 189122443132952)) (node (lf 2056439) (lf 1062958370958917668) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 7084234350616960499728) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026781) (lf 1117005969499996214) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906709733) (lf 1098986074036666436) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 8560199075189475590194) (lf 3326245) (lf 3326245))) (node (node (lf 3959660571) (lf 963853888912588824) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 136355548889164) (lf 1630279) (lf 1630279)) (node (lf 131957302051044) (lf 7453286321284087955464) (lf 131957302051044) (lf 131957302051044)) (lf 3539291)) (node (node (lf 15637733513) (lf 8855446045267516456984) (lf 15637733513) (lf 15637733513)) (node (lf 12322920488879339945998) (lf 909808494965243924) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114357) (lf 7453331363877431509012) (lf 16712114357) (lf 16712114357)) (lf 1080953530431176720))) (node (node (node (lf 1122313) (lf 963877535526600768) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 8265069182209072152622) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 891817741525762098) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 1062940778772758566) (lf 8657838145) (lf 8657838145))) (node (node (lf 10403094675) (lf 6641611572038928285712) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810909) (lf 8265042170506912530496) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 1044946177043005514) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 1044942872669356088) (lf 3391803) (lf 3391803))) (node (node (lf 86441664369572614215221262) (lf 8264952076524132401176) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 1117024664016519264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040714415) (lf 9002857859474782650376) (lf 16040714415) (lf 16040714415)) (lf 3309929)) (node (node (lf 4093992997) (lf 98961147199516) (lf 4093992997) (lf 4093992997)) (node (lf 16174882961) (lf 122606955348004) (lf 16174882961) (lf 16174882961)) (node (lf 9150697582724241866934) (lf 801731996492808228) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 927848735823216664)))) (node (node (node (node (lf 1106053) (lf 13086851100) (lf 1106053) (lf 1106053)) (node (lf 1581231) (lf 927847081589604380) (lf 1581231) (lf 1581231)) (node (lf 1728661) (lf 122609640030244) (lf 1728661) (lf 1728661)) (node (lf 16846119099) (lf 909824986230177828) (lf 16846119099) (lf 16846119099))) (node (node (lf 614411) (lf 131954482479180) (lf 614411) (lf 614411)) (node (lf 1107989974220161190) (lf 7896107282434980642868) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 942115) (lf 129755190755384) (lf 942115) (lf 942115)) (node (lf 3178761) (lf 7748515309948968140842) (lf 3178761) (lf 3178761))) (node (node (lf 3691192343) (lf 9298023783451228373008) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 1080973869248512072) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 6272559592575707807752) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 8707773033276978577468) (lf 3293511) (lf 3293511))) (node (node (lf 4362346513) (lf 7896071238244798824472) (lf 4362346513) (lf 4362346513)) (node (lf 15638012101) (lf 891787499385962504) (lf 15638012101) (lf 15638012101)) (node (lf 7852679251) (lf 1044916484390027284) (lf 7852679251) (lf 7852679251)) (lf 3391869))) (node (node (node (lf 1409359877) (lf 136352529498158) (lf 1409359877) (lf 1409359877)) (node (lf 133602945179827) (lf 131948912148508) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804116066455) (lf 1004411579695415334) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056891) (lf 1044938474622779428) (lf 1056891) (lf 1056891))) (node (node (lf 5301739535) (lf 136354475016227) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393259) (lf 1117024661063729204) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 891820484734795844) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 9002857882564526833714) (lf 3375389) (lf 3375389))) (node (node (lf 3825410069) (lf 1117012564019724304) (lf 3825410069) (lf 3825410069)) (node (lf 1663171) (lf 981897974504865868) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1062924286098178056) (lf 1941613) (lf 1941613)) (node (lf 3342675) (lf 8707773038774536716358) (lf 3342675) (lf 3342675))) (node (node (lf 1466531) (lf 1008889885857775640) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 122605478903828) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1675403390463279156) (lf 7305712375291212873748) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 819744752043212816))) (node (node (node (lf 4765048839) (lf 102265520750650) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 8264952088618760306734) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765570287405265141786) (lf 1044940128319766570) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2023663) (lf 1062960569982205988) (lf 2023663) (lf 2023663))) (node (node (lf 9731956873) (lf 8855121781696298680336) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860085) (lf 7600923351756606799930) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676933) (lf 945864786217418822) (lf 15906676933) (lf 15906676933)) (node (lf 3359023) (lf 8707908135768241799218) (lf 3359023) (lf 3359023))) (node (node (lf 12550627475) (lf 1134990677302804504) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 1117010369157185614) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1957999) (lf 9002812823478508863496) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 3959808043) (lf 9298239960631389061144) (lf 3959808043) (lf 3959808043)) (node (lf 13893197967) (lf 1004418175557320724) (lf 13893197967) (lf 13893197967)) (node (lf 9298276040563618513076) (lf 9002857866071852417044) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1135014318145765392))) (node (node (node (lf 79791760533807327459983364) (lf 136352529645632) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 134702322573461) (lf 7084369478396991160372) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 1062954527366152242) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 8707745999584586399782) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161436819) (lf 1116988374763552784) (lf 14161436819) (lf 14161436819)) (node (lf 139100906021045) (lf 1008911876090331200) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266164902) (lf 1062960569982378058) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 1062958370958917688) (lf 3408193) (lf 3408193))) (node (node (lf 1564833) (lf 7379517368183718068248) (lf 1564833) (lf 1564833)) (node (lf 4899528773) (lf 122604673818632) (lf 4899528773) (lf 4899528773)) (node (lf 13577380161132323242088) (lf 8707745983091911983112) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375473)) (node (node (lf 892971) (lf 1080962874132037660) (lf 892971) (lf 892971)) (node (lf 131955221397648) (lf 6375800868) (lf 131955221397648) (lf 131955221397648)) (node (lf 1153058410315284712) (lf 891803990382395428) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1008895936929988632)))) (node (node (node (node (lf 1597573) (lf 123156241842204) (lf 1597573) (lf 1597573)) (node (lf 1581201) (lf 1135012667535654940) (lf 1581201) (lf 1581201)) (node (lf 1613973) (lf 129755190755364) (lf 1613973) (lf 1613973)) (node (lf 14020102025499227619388) (lf 1098976173398310948) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 11476885643) (lf 963883583041880142) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558581) (lf 1080962874132234292) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 134155384815672) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 8707809052178392956970) (lf 3326217) (lf 3326217))) (node (node (lf 10268893319) (lf 1117002668414926864) (lf 10268893319) (lf 10268893319)) (node (lf 11806492703664705601568) (lf 8043708267617806041160) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 7305577260705321746440) (lf 8255266891) (lf 8255266891)) (node (lf 3260747) (lf 8707908141265799938108) (lf 3260747) (lf 3260747))) (node (node (lf 12953329817) (lf 1116998270905221144) (lf 12953329817) (lf 12953329817)) (node (lf 1044945627757707400) (lf 945860934235734024) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7718199347) (lf 7231871355800711905300) (lf 7718199347) (lf 7718199347)) (lf 3506557))) (node (node (node (lf 303109) (lf 963877534721294388) (lf 303109) (lf 303109)) (node (lf 8929061901273753084066) (lf 136353266909212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553853078) (lf 1062954526560845862) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007711) (lf 909834881834975268) (lf 1007711) (lf 1007711))) (node (node (lf 5301985295) (lf 136355549569136) (lf 5301985295) (lf 5301985295)) (node (lf 7010609527555859234970) (lf 8265006136212335362102) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 945863680263340100) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 8707746006181656166450) (lf 3359007) (lf 3359007))) (node (node (lf 88520954912905) (lf 1117024658647810064) (lf 88520954912905) (lf 88520954912905)) (node (lf 11953832472922519257092) (lf 1008923970718318668) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584194661) (lf 6936741458422261956616) (lf 7584194661) (lf 7584194661)) (node (lf 3211609) (lf 8707908148962381332554) (lf 3211609) (lf 3211609))) (node (node (lf 10847144907794593103878) (lf 7896134288639582126104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 1004400583371014164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114419) (lf 9002812830075578630164) (lf 16712114419) (lf 16712114419)) (lf 900827137522073616))) (node (node (node (lf 11208302727) (lf 1008913531397734458) (lf 11208302727) (lf 11208302727)) (node (lf 33538930286613) (lf 1116998272381616174) (lf 33538930286613) (lf 33538930286613)) (node (lf 16846119115) (lf 1098983323848310826) (lf 16846119115) (lf 16846119115)) (node (lf 1958079) (lf 1099005860212703268) (lf 1958079) (lf 1958079))) (node (node (lf 1319057) (lf 810727101253779472) (lf 1319057) (lf 1319057)) (node (lf 4362575925) (lf 9298023806540972556346) (lf 4362575925) (lf 4362575925)) (node (lf 7047274567) (lf 1044943972181205062) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 891816085010481208) (lf 3162419) (lf 3162419))) (node (node (lf 4093878299) (lf 783709903146827800) (lf 4093878299) (lf 4093878299)) (node (lf 118211393167559) (lf 8855419057754612645974) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194347) (lf 1044909887320424456) (lf 16175194347) (lf 16175194347)) (lf 3162467)) (node (node (lf 129205167055019) (lf 95662612267036) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101190345) (lf 1062930883168428052) (lf 15101190345) (lf 15101190345)) (node (lf 16712130791) (lf 8707745989688981749780) (lf 16712130791) (lf 16712130791)) (lf 819738699561877528))) (node (node (node (lf 9740205143287027277828) (lf 927851487487967304) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1098981675319574676) (lf 8855256909476329340980) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827023) (lf 122608163455032) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 9003074048749571244070) (lf 17248952513) (lf 17248952513))) (node (node (lf 10182836931263069331474) (lf 8264952072126085890064) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1135012671898730676) (lf 1117005970171084864) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 13282160193960349040712) (lf 1062964968028889170) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522881) (lf 1099008059235991608) (lf 3522881) (lf 3522881))) (node (node (lf 1564827) (lf 8264961083723387158552) (lf 1564827) (lf 1564827)) (node (lf 4899528713) (lf 105012487553032) (lf 4899528713) (lf 4899528713)) (node (lf 1657395039200706664) (lf 8707773004689676255240) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3506545)) (node (node (lf 892989) (lf 100060658843676) (lf 892989) (lf 892989)) (node (lf 63228026216531) (lf 122608163455012) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200461544) (lf 93462246801444) (lf 140754200461544) (lf 140754200461544)) (lf 136352529317912)))) (node (node (node (node (lf 1204363) (lf 16644595740) (lf 1204363) (lf 1204363)) (node (lf 131954281660560) (lf 1008916274136809500) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 134148203995172) (lf 1761367) (lf 1761367)) (node (lf 16980598973) (lf 111055640920100) (lf 16980598973) (lf 16980598973))) (node (node (lf 1946296331) (lf 1008923977362178134) (lf 1946296331) (lf 1946296331)) (node (lf 1405154423445291032) (lf 8265069185507607035956) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1990887) (lf 891817742196850748) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 846774590507515954) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 136349106143248) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231151776) (lf 1117010368754532424) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726091) (lf 801715503818375176) (lf 15906726091) (lf 15906726091)) (node (lf 3457359) (lf 8560181070686570725444) (lf 3457359) (lf 3457359))) (node (node (lf 15101075617) (lf 7896107267041817853976) (lf 15101075617) (lf 15101075617)) (node (lf 99739700883462732043010058) (lf 1044909887320743944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662515) (lf 6936741465019331723284) (lf 16443662515) (lf 16443662515)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 1135006073083625524) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 1080987063388209180) (lf 1482805) (lf 1482805)) (node (lf 5839069209) (lf 105014769418282) (lf 5839069209) (lf 5839069209)) (node (lf 2105591) (lf 1098986069003108388) (lf 2105591) (lf 2105591))) (node (node (lf 11745222795) (lf 6420151563962208682000) (lf 11745222795) (lf 11745222795)) (node (lf 9224227823600260169882) (lf 900819986133090358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 1044957722250641476) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 8560181060790966075442) (lf 3178789) (lf 3178789))) (node (node (lf 84122707067016) (lf 837753097467166744) (lf 84122707067016) (lf 84122707067016)) (node (lf 15369576645) (lf 1135026961187029068) (lf 15369576645) (lf 15369576645)) (node (lf 8389501005) (lf 801715504221143048) (lf 8389501005) (lf 8389501005)) (lf 3359067)) (node (node (lf 127005875364007) (lf 8043744270026546003992) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315497029) (lf 1004410478975811604) (lf 7315497029) (lf 7315497029)) (node (lf 16980582645) (lf 1062930883168108564) (lf 16980582645) (lf 16980582645)) (lf 927848735286345744))) (node (node (node (lf 11208417415) (lf 900827140743299136) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 1117002670428192814) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980386011) (lf 122607492333618) (lf 16980386011) (lf 16980386011)) (node (lf 8658067553) (lf 801731996895559718) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570256915) (lf 927820693310242832) (lf 5570256915) (lf 5570256915)) (node (lf 8389140541) (lf 1135009369000869946) (lf 8389140541) (lf 8389140541)) (node (lf 16577798375) (lf 1098987173548294214) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 1062952873400696888) (lf 3506487) (lf 3506487))) (node (node (lf 270351) (lf 7084360455804573614104) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 9298167937122211463254) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 7305757404690416893960) (lf 16040943823) (lf 16040943823)) (lf 3342691)) (node (node (lf 1053944579064422562) (lf 1135002771930857500) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101190289) (lf 105014500835364) (lf 15101190289) (lf 15101190289)) (node (lf 16577880247) (lf 8707908119275567382548) (lf 16577880247) (lf 16577880247)) (lf 900809545872900120))) (node (node (node (lf 10268778629) (lf 1080973874818842696) (lf 10268778629) (lf 10268778629)) (node (lf 31339772796967) (lf 7379562419573154644020) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843361) (lf 122608834625592) (lf 1843361) (lf 1843361)) (node (lf 3187075) (lf 846770192461004842) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190675) (lf 819734302119346192) (lf 99516071190675) (lf 99516071190675)) (node (lf 532543) (lf 9298167925027583557696) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 1062977062656868447) (lf 16712016103) (lf 16712016103)) (node (lf 3227973) (lf 8707746011679214305340) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627507527822) (lf 7084387477402337886232) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 860280996443275272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974511) (lf 747678904554389524) (lf 1974511) (lf 1974511)) (lf 3277173)) (node (node (lf 11142328850567594819598) (lf 102259682131996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 108864469516324) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255135803) (lf 945849385739436068) (lf 8255135803) (lf 8255135803)) (lf 107214061027356))))) (node (node (node (node (node (lf 155655) (lf 107215269134364) (lf 155655) (lf 155655)) (node (lf 96218744414351) (lf 1135009369000722460) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 122609103093796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 846774590507466788) (lf 16846315707) (lf 16846315707))) (node (node (lf 13490135177) (lf 117660831105100) (lf 13490135177) (lf 13490135177)) (node (lf 135801968418967) (lf 1116998272784269364) (lf 135801968418967) (lf 135801968418967)) (node (lf 942183) (lf 122609640030264) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 8560136020396645777450) (lf 3482023) (lf 3482023))) (node (node (lf 12147925125) (lf 7600923328666862616592) (lf 12147925125) (lf 12147925125)) (node (lf 1564859) (lf 963880277192048712) (lf 1564859) (lf 1564859)) (node (lf 16712081641) (lf 1099008059235991647) (lf 16712081641) (lf 16712081641)) (node (lf 3211591) (lf 9002902924058358759484) (lf 3211591) (lf 3211591))) (node (node (lf 2214797329) (lf 7379562404179991855128) (lf 2214797329) (lf 2214797329)) (node (lf 15638012103) (lf 882780300131205128) (lf 15638012103) (lf 15638012103)) (node (lf 1974505) (lf 882786895388770324) (lf 1974505) (lf 1974505)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 107214061273134) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92487031319405306755432466) (lf 117653516156956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7986667543) (lf 122606687027238) (lf 7986667543) (lf 7986667543)) (node (lf 16980549821) (lf 882808885621522468) (lf 16980549821) (lf 16980549821))) (node (node (lf 630813) (lf 136354073174106) (lf 630813) (lf 630813)) (node (lf 103916399648923) (lf 8855446060660679245876) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 1062954528037240892) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1044932977064607794) (lf 3277077) (lf 3277077))) (node (node (lf 1253401) (lf 8855401004873196158992) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 9298239987019668127816) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 909801896485879816) (lf 16846250155) (lf 16846250155)) (node (lf 3227987) (lf 8707908145663846449220) (lf 3227987) (lf 3227987))) (node (node (lf 417827) (lf 927825091357147160) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 1099000913752653832) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329300533) (lf 801722101290909716) (lf 68727329300533) (lf 68727329300533)) (lf 89619861569552))) (node (node (node (lf 1105927) (lf 1135007172595253302) (lf 1105927) (lf 1105927)) (node (lf 33538661834789) (lf 138555109113884) (lf 33538661834789) (lf 33538661834789)) (node (lf 189121771929624) (lf 891817740988891178) (lf 189121771929624) (lf 189121771929624)) (node (lf 2056431) (lf 1098987168514752548) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 684626313297985552) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311931) (lf 1117015865104793654) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 1099000917779185732) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 9002920932959310135346) (lf 3162407) (lf 3162407))) (node (node (lf 6107144219) (lf 981868287690506264) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 138555109113932) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554573168874) (lf 7748434226463977652232) (lf 138554573168874) (lf 138554573168874)) (lf 3318163)) (node (node (lf 1908873) (lf 1117015863091527704) (lf 1908873) (lf 1908873)) (node (lf 12322920488879339913230) (lf 1004413777510744084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549861) (lf 7748479269057321205780) (lf 16980549861) (lf 16980549861)) (lf 1080971122617221136))) (node (node (node (lf 13745036271621) (lf 981891934036115520) (lf 13745036271621) (lf 13745036271621)) (node (lf 93091568025198314593337364) (lf 1117010367009701934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794719) (lf 1004411580500721714) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 7231970444888118886438) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013707411) (lf 7084333429808762830864) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 8855337980866691924032) (lf 8389107741) (lf 8389107741)) (node (lf 16577781959) (lf 1044946171204460618) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 1062957271447273528) (lf 3506491) (lf 3506491))) (node (node (lf 1319067) (lf 8855247886883911794712) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 9298240000213807661152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855513644349823500462) (lf 7305793433487435923464) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342697)) (node (node (lf 352293) (lf 927840484519739420) (lf 352293) (lf 352293)) (node (lf 16175079569) (lf 105015306240036) (lf 16175079569) (lf 16175079569)) (node (lf 136905775554793) (lf 91263223513124) (lf 136905775554793) (lf 136905775554793)) (lf 963859940656201752)))) (node (node (node (node (lf 1138821) (lf 113262784528412) (lf 1138821) (lf 1138821)) (node (lf 1433745) (lf 1008911876090232860) (lf 1433745) (lf 1433745)) (node (lf 14161584277) (lf 127556167467044) (lf 14161584277) (lf 14161584277)) (node (lf 9298289549712696230074) (lf 945853783786012708) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5033517067) (lf 16643620899) (lf 5033517067) (lf 5033517067)) (node (lf 1107989974220161174) (lf 8265042163909842763828) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 106994141370981130044981282) (lf 129749620613176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 8707746001783609655338) (lf 3211529) (lf 3211529))) (node (node (lf 5838675991) (lf 900799095412162576) (lf 5838675991) (lf 5838675991)) (node (lf 11806208975238779568160) (lf 136352864239688) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 6567707497755597504520) (lf 7315742795) (lf 7315742795)) (node (lf 3342663) (lf 9002920938456868274236) (lf 3342663) (lf 3342663))) (node (node (lf 6509830161) (lf 8043645190834743672856) (lf 6509830161) (lf 6509830161)) (node (lf 13490495625) (lf 1004411577682149384) (lf 13490495625) (lf 13490495625)) (node (lf 7852679219) (lf 1062930883167944724) (lf 7852679219) (lf 7852679219)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 837768497676632116) (lf 2483101701) (lf 2483101701)) (node (lf 133603213615283) (lf 16643620892) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951430) (lf 1004413778718703654) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056879) (lf 1062952873400696868) (lf 1056879) (lf 1056879))) (node (node (lf 5301723147) (lf 136354475565152) (lf 5301723147) (lf 5301723147)) (node (lf 102816351084699) (lf 9298239976024551850036) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 1004411581708681284) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 7305793456577180106802) (lf 3391773) (lf 3391773))) (node (node (lf 2214797321) (lf 8855446040869469945872) (lf 2214797321) (lf 2214797321)) (node (lf 1728707) (lf 1008919572671742028) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 1098953083654012936) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424599) (lf 8707908146763358076998) (lf 3424599) (lf 3424599))) (node (node (lf 10773348927598900822020) (lf 1080947480969445400) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981897982089117834) (lf 1004393986301149204) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936101522781798452) (lf 7748434233061047418900) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 837759150552727568))) (node (node (node (lf 79187223900077411688054791) (lf 107214866579514) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 64324987412517) (lf 1116991675311751214) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765696389844703002650) (lf 1044957720505810986) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2023647) (lf 1062964968028782628) (lf 2023647) (lf 2023647))) (node (node (lf 9731956873) (lf 1116976280135467024) (lf 9731956873) (lf 9731956873)) (node (lf 4094124061) (lf 8265006138411358617658) (lf 4094124061) (lf 4094124061)) (node (lf 16443547845) (lf 945864779774967878) (lf 16443547845) (lf 16443547845)) (node (lf 3408175) (lf 9003056040948131495986) (lf 3408175) (lf 3408175))) (node (node (lf 12550627467) (lf 6715398552731947221016) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 8265123242996786741326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211023) (lf 846751500763332616) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 32438747488267) (lf 1135043455740772376) (lf 32438747488267) (lf 32438747488267)) (node (lf 16040714439) (lf 1044940126843371540) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 7305793440084505690132) (lf 2023543) (lf 2023543)) (lf 107212584484888))) (node (node (node (lf 9740205138888510980100) (lf 1135012670153392192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702859460757) (lf 7379517383576880857140) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843423) (lf 1098983324385181746) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 8707755006783841157158) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 6715425569931664982032) (lf 1220629) (lf 1220629)) (node (lf 139101174472885) (lf 1080969471202000960) (lf 139101174472885) (lf 139101174472885)) (node (lf 1908841) (lf 1044950575089516626) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 1062960569982206008) (lf 3440961) (lf 3440961))) (node (node (lf 1826977) (lf 819738700165857304) (lf 1826977) (lf 1826977)) (node (lf 57729259987013) (lf 860268901815189512) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792662171752) (lf 8560181037701221892104) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408241)) (node (node (lf 499749) (lf 136351521865756) (lf 499749) (lf 499749)) (node (lf 131956429406352) (lf 14965735460) (lf 131956429406352) (lf 131956429406352)) (node (lf 140754200477940) (lf 945847186716147748) (lf 140754200477940) (lf 140754200477940)) (lf 1008913529116033048)))) (node (node (node (node (lf 1138823) (lf 123158389325852) (lf 1138823) (lf 1138823)) (node (lf 1974465) (lf 109956263641116) (lf 1974465) (lf 1974465)) (node (lf 2007189) (lf 129749620613156) (lf 2007189) (lf 2007189)) (node (lf 14020102025499227553852) (lf 103358120001572) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13624369291) (lf 1008919579315667022) (lf 13624369291) (lf 13624369291)) (node (lf 31339772813337) (lf 136351522062388) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 882810542942093372) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 9002956957358282653738) (lf 3326221) (lf 3326221))) (node (node (lf 12282175639) (lf 981863889644388368) (lf 12282175639) (lf 12282175639)) (node (lf 11806492703664705568800) (lf 1117005970707955784) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 8707529810309797806088) (lf 7181262891) (lf 7181262891)) (node (lf 3293515) (lf 9003056046445689634876) (lf 3293515) (lf 3293515))) (node (node (lf 15100813465) (lf 9298023787849274884120) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 945830694914506760) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 8707610881700160389140) (lf 16577896691) (lf 16577896691)) (lf 3539325))) (node (node (node (lf 565253) (lf 981891933230809140) (lf 565253) (lf 565253)) (node (lf 8929043885775664726162) (lf 1008923970718318620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1062972118746890278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 945863679390810148) (lf 909407) (lf 909407))) (node (node (lf 9731956875) (lf 138555109433468) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029098) (lf 8855301946572114755638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 1004418178778546244) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 9002893911361545863218) (lf 3408159) (lf 3408159))) (node (node (lf 720660063086346376) (lf 1135043455203901456) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97926681079912863791333380) (lf 136353803845708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930637) (lf 7305676339897124077576) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277145) (lf 9003074068540780544074) (lf 3277145) (lf 3277145))) (node (node (lf 10847144912192639614982) (lf 8043708241229526974488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710789) (lf 122605479067668) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980549875) (lf 846758097833099284) (lf 16980549875) (lf 16980549875)) (lf 89619861962768))) (node (node (node (lf 13355786375) (lf 1080966176089964602) (lf 13355786375) (lf 13355786375)) (node (lf 64325524332597) (lf 9298023799943902789678) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698504347) (lf 1098971775352168490) (lf 14698504347) (lf 14698504347)) (node (lf 9445859000902036996286) (lf 1099008059235991588) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1204243) (lf 864770297587531792) (lf 1204243) (lf 1204243)) (node (lf 35738221977629) (lf 900822185156345914) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 1044957722384859206) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 909830483788398648) (lf 3424565) (lf 3424565))) (node (node (lf 4093878293) (lf 8264925054926368129048) (lf 4093878293) (lf 4093878293)) (node (lf 113812943986823) (lf 1117012568717344854) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194343) (lf 1062924286098341896) (lf 16175194343) (lf 16175194343)) (lf 3195235)) (node (node (lf 129204361715851) (lf 963865983540641820) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174932169) (lf 1062972117538930708) (lf 16174932169) (lf 16174932169)) (node (lf 16712130775) (lf 9002893894868871446548) (lf 16712130775) (lf 16712130775)) (lf 837753098071392280))) (node (node (node (lf 84122371432583) (lf 963880284506996808) (lf 84122371432583) (lf 84122371432583)) (node (lf 134152566751380) (lf 1116992775226048564) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 107758515421240) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 801734195918815274) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182836929063844724740) (lf 8855247882485865283600) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138551351550138) (lf 8265105220901695832128) (lf 138551351550138) (lf 138551351550138)) (node (lf 1621353597059760200) (lf 1098993765584617535) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3547567) (lf 7305793462074738245692) (lf 3547567) (lf 3547567))) (node (node (lf 1237135) (lf 8855256894083166552088) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 74773166325768) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192107241) (lf 8707809033486695284744) (lf 132507192107241) (lf 132507192107241)) (lf 3539313)) (node (node (lf 1433647) (lf 136351656099868) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 107764957872164) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 846770192460890148) (lf 2056315) (lf 2056315)) (lf 1134996726496591896)))) (node (node (node (node (lf 1335435) (lf 138549404860444) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1080973869248479260) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 134155384815652) (lf 5839151175) (lf 5839151175)) (node (lf 17249050861) (lf 115454224302116) (lf 17249050861) (lf 17249050861))) (node (node (lf 5167620107) (lf 1080981571400237142) (lf 5167620107) (lf 5167620107)) (node (lf 1531963) (lf 1117005969365778484) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 909830485197799484) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 882803388063350834) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 1134986279256686608) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 8265123239698251857992) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 74770549080072) (lf 15906726059) (lf 15906726059)) (node (lf 3490127) (lf 8707755023276515573828) (lf 3490127) (lf 3490127))) (node (node (lf 1008911880453030032) (lf 8265042148516679974936) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291179273090748661770) (lf 1044957718224109576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880243) (lf 7305676346494193844244) (lf 16577880243) (lf 16577880243)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 1135014320561684532) (lf 10000343173) (lf 10000343173)) (node (lf 33538930286643) (lf 136354475016220) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510157849) (lf 122606955462698) (lf 6510157849) (lf 6510157849)) (node (lf 2105583) (lf 909835981346619428) (lf 2105583) (lf 2105583))) (node (node (lf 13892706443) (lf 6641512492847125954576) (lf 13892706443) (lf 13892706443)) (node (lf 1548349) (lf 1117002670965063734) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 1062957277017636932) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 8707755013380910923826) (lf 3195173) (lf 3195173))) (node (node (lf 87971199107208) (lf 864774695634042904) (lf 87971199107208) (lf 87971199107208)) (node (lf 13490495621) (lf 1080987063388209228) (lf 13490495621) (lf 13490495621)) (node (lf 110016824881924623630630988) (lf 6936777487219280986120) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3391835)) (node (node (lf 8486322024707295297670) (lf 1117010365533306904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 891817739512496148) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 1098959680723943444) (lf 139104933028021) (lf 139104933028021)) (lf 963877532305375248))) (node (node (node (lf 13355901063) (lf 105564055633984) (lf 13355901063) (lf 13355901063)) (node (lf 33538661720085) (lf 9298059828740921819182) (lf 33538661720085) (lf 33538661720085)) (node (lf 2072795) (lf 860290894866645042) (lf 2072795) (lf 2072795)) (node (lf 8658067521) (lf 8707664934791293583398) (lf 8658067521) (lf 8658067521))) (node (node (lf 5570453523) (lf 1008885487810871312) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311901) (lf 1135043458022473786) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 1098981670956531768) (lf 3522871) (lf 3522871))) (node (node (lf 778273) (lf 7379508360984463310872) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 1117024663345430614) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 7748479262460251439112) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 1053937981793255562) (lf 819754091852234780) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174932113) (lf 122606686879780) (lf 16174932113) (lf 16174932113)) (node (lf 16577781975) (lf 9003056024455457079316) (lf 16577781975) (lf 16577781975)) (lf 900827138058944536))) (node (node (node (lf 13490004101) (lf 136352864206883) (lf 13490004101) (lf 13490004101)) (node (lf 30239992635415) (lf 864790089602433076) (lf 30239992635415) (lf 30239992635415)) (node (lf 843877) (lf 111063492804664) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 891806189405798442) (lf 3219847) (lf 3219847))) (node (node (lf 10268876947) (lf 7896026197850478526480) (lf 10268876947) (lf 10268876947)) (node (lf 516155) (lf 1117024661869035584) (lf 516155) (lf 516155)) (node (lf 15638257865) (lf 1062977070374420584) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 9002893916859104002108) (lf 3260741) (lf 3260741))) (node (node (lf 2214830105) (lf 7379535382582227583000) (lf 2214830105) (lf 2214830105)) (node (lf 7047028745) (lf 860285394489851912) (lf 7047028745) (lf 7047028745)) (node (lf 16175177961) (lf 765693303332306964) (lf 16175177961) (lf 16175177961)) (lf 3309941)) (node (node (lf 11745452199) (lf 927843783054671900) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 108858027065380) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599027) (lf 1044928579017981988) (lf 16980599027) (lf 16980599027)) (lf 98966985670684))))))
set_option maxRecDepth 524288 in
private def p26617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dae3b987708e3b1dcc38e46d78f0a1b5a397c7850e5d03863c780e08ebb1e3c3c6473f8f1e1cfa372c78f0dc91d563cd87548d0b1e6c342473d8f361cf238cc79b0e311b8e3cd86e28db31e6c36c475b8ed61df239bc76b0e6d1b863b586e08e271e0c38947358f121cd235cc7870d7119ee3c3867a8e471e1c39146398f3e18e23acc7a10c711d5e3ce86388eab1e6431c448f8eb2123a35dc757091d1ae63aa848e8d6b1d7424746a18eb6123a0b2c6b902c91a2e35d81648d0b1ad40b240e18d420382027c68b009d002e342800a8cf719ec00546af830a119c23c874b0f1e1abc0a281590f1a17ec30a87490f361b8c12882a185fe0a82151c2ff0545113e234844e885311ac21443c388da0f0a1e3c46d078d0e76192839c87430c941d043ff864e0ffa7fbc1ab1fed155e18385569fb30c147ec4fbf88e63efa274c1ab09d13f6e1838fdaa00f063c7d54f8d8cca3e327cfc5a31f3d3dde02b8f769f070c8c7c14f8986523e22105c30b04150f4e23a83d283b706ac0ed41df8356077a0eec1ab03b90d0e1948342876b0cb41da43af865a0eba1d6c32d07590a36184828c85230c24148429386120a4a15ec30705790ade18382b6856b0c1c15a41bf835206fa0f0c1ab03c13d0e0488f42846706b41194237835a08da203c32f080d0d9e1958366886f11cc21b443588e610d2219c47308650a2e184828a851f0c24147423b835a08ea11ac1ad046908e60d6823883c706ac0f1436986560da21b2c32b06c90d86195836086c70cac1b143b1865a0ec21d9c32d076510be239842e886311cc218431d860a0c7222cc47108b13fbe1958fee9f9b06ac7e64f6b88e63daa7c3c1ad1f0d3dc61848f70a00b131c2e646b78d6e0592801c03b0671400606d8fe09fff12742e646db8f0a1b6a7fdcffb0b593ff62d683391ff71c043bf4ff981b23f827fbc2010122077a7fac5850efd3fce0cb813e9fe3015403083949fdf018427583688183030405e802686730c8419c4fed8612176408b828e9fd7060c162814502b13fa60c2875302b21ace37b86b29fcf064c09b45578c060ada2aac5570aaa12b27f2c309022e0a2a7f1c1ff03b93f86190803b01ee3edc19c4fdf865e0ca420d4fdd9fba284c1618a0489d30cb429484ac85730c1c15c44e589d2139432b4225834e08927eec2cf05b62b4a7edc60305713f66335831c9faf135402584f700e23f563b286938e8e1a4a7e9c193027d3f46182819505de0c727afc5730d9b3d7c36642bb860e0aea7e7c3070c060aea7e6c529013207827e5c4b509ed158e2b1855f0959111e20f84469f930f542314fc7921e028450b4fc59f8a3f1c21e8a21014e2c3a7e3ca39014224a2591c43b087a2c8a7e2c94b0142233a53bc37d096a0ce24b4cab912d229dc14c8a8692d32ae44b44fc38c8a18ec2f94fc18cb618527dfc11908653ef601b833a9f77059c0b881389f730c1c2cc859d056d0cee25d833a8e031d1c38046a982ce05c409f45858e8e1aa22bdc5850af6195a7dbc7030d571ba4355460f893612743074fb5860a19dc0ce831c9f67154418180ab03f53ec632d85f90a6e185c2b8878d0f1e1dba18ac65d05fa064416e83149f5f154429c85709f5b197c1894fab88ce198423c4fa98daa1a8a7d3c5ff0cce195a7d2c32b08ea11cc1b44db9826204ac6dc4fa3825603da36ac7870da93e8629c853b168505060a084c1097a3ca20a0ce3b097238f209ec13d02d205027cfc0ed080d0a0618082809f3b1a3c37d4f8d85fa3e327cdc031066d3e663758f978f361b32300c119027d17fe30085ff09593e560a384509f2715442b94f91898a14742a24f8f88ce06447c684790de61d3e3a8874e9f1b064418b4f8b822e065409f4f8980860d0a7c3c5a301da08da7c2c4b7035d3e0e26c804d06a53e060378f7f8d7e1a3e3c4868e8beb180c32b45f18bea18f42f84f7d8cfa1be27bdc5831ef318a42a3433386420cca7bbc49709220e241b24f7586420cea3b4c7830ed13dce0ca82f08d031a043be85ae9ee3178c091828e8e231c443c386f89edf04d4099817c9edb036c07c4f6b8bc6048c2194f69864e163406d83fe9ecf03e47b2c6c10d4f1dac3534f6382ca1cfc3c786b69eb7179c2f4865681cb0cb429480990761038e07280e302f91b1e7ad86c69ec30ca41c083c90686124c1d84f4188ea15941e9470d835a09b47a046c98d921d1c3864f5f8f361db2382c7870e2119f633e87049ebb1c147adc7870ebd1b2e3c386ca9eb304640be4f578ebe1de47aa47298d021ca23b0c4d506a119fe33f87609eab13dc24385a88e2f132438b47078cfe1c1a38bc329071a0d0a341c6830e2d3d4e3c386c69ea31d3434dc7730d35152e08e8121004d151e2a584930a8d3d3e08f811b004d3d3608a8113004d3d2e05580ca9e931b8c3cd878a8d130bf418a46878aa21984234818f08f21d243a686890d0e1cf43b88451077615c255ccf4715720a5c4ca4f47852a0a6c4bc4f438352081c0ed4f4181ce167411b4eef93622d0421d8b369dc73d0477783bd1dc53d061dd83b91dcd092e1258f411e8638c41208eac9e8b04c44d8424b8496095c11f82531c293d0e122825b1c0d3d067a0824b9e86092c1308e049e8738941238eaa9e83385c74e824f1dbd3cfe02c805d02f90cd619083349e7b00ac01980351a15) (q (ReplayFast.packedGroup 6 0x78c04f8ba903ce2ec204fc3070616078c04f8b7503ce2df207cc58f0b59027e1918307061208ec02581790c8605b43288413027217ac87d809f01f2303a87dc6430ca217ac63480f986fe04ac4d1409f8342093406c809f0e8606bc2608d00813f1af4361867b0b0a027c07c50f986120c2c87bc4eb00c206fa87ac03904b204a47b250f38a0a17aa878c49b002e06fa81cc23d20723dd2877c6c5035d43b65278158a1bb04c403850b58b0e0fa261ac3c901c930a626a834c9843015c1b34bdd97ba0c1c18290dd216a30a461081e9186a18a417b50eb8b02151a874c0d3011142d65ee90db2169439e18383090b4703b42d1823aa1cb0e44871c041068543765ee81f103ca4372870c30b060a437e2c3821ca1bb30d461090db860e0c2c82150d98b1e036486b82250daa1de42d650d785323fd607b8ff50b5943561bd8338a1a7278c4f082c713e14346183830505e53d9607b8f650e85433e1bb84d5219b012c1a950cb8072432607b8f65035d431e1b784d51f95431601e9098a187137c1b350c18b2a037c1fe50bf825a03da85ec6430ca217ca537ca6f12be0a6453e50bb8c8619442f750b98b5a42de3ad86c0a16b07cc61a50b38c4a0bca858c105027542be16c877085ff0bfc2fd8754a0af168482b50ad8bf6185a82dc0b520b542ae394848ea153046409c4fa38bf219740c2904905ca3e8a853c3791f95429601784c104b6428e03890a19efe06ba84fc6670b7a17ba84ec66f0bdd405e80b8316a13705142fd82a0850717440888282a08f0b9c0e69046a133130c19c4b6188762d8284bcf4f004e08ac14750939aae04ac6de4fa19f422d9c29e8b3e96b7102c22c4b23938e2c8c5ad508fa11e424a84ac43f1295423e21f908e886f048c21b5093963a424621d89a2a11f10e44df508d880210ba189c18905b2197c14d8312a0e30444838502385860734811508b8a160722844c23d20ea092a843c2a30d12421637286eca107416419b50818a3e077a809c191202541a614a89028bfb17f4834507f81fe040c013507d8a4e078283dc5f90c2d1b9e3738158a0f300fc04450778e3a1d3283ac0e7046541ce09184349f473e8c30a4fad8cba3eb2834c1cd1f6641a415150718ba20a02837c74908f13d5e7ab813f027a040c7a64f5780f201f47a68f56a0db0064084506b8d161c82373c6b10dcd41a637286cea0cf19fc35d506388023daa82cc4f71f1f19fc37d4aad860e4162554c4e706cd2a7e37481470bf20594211844e952f045c09d4a878e7e1d2a527c6b10de527be81b833891f323e452783e71552086c543819113dd167e2cf85e493df23e452783e715523e3c4f74a4fa0ce23e45569063150e198c52783dd153e153c54b853b0ae21ddc37a901905b627ba833d063150e060c4f75045828a4112527caa911f2293c0c88215150d41963668570949f2a5c5568aa90cc223e423c874d0ed614ec5278570a017402c2b8504585a64112831c21511f1418639f871aa0a7401c2a887490e9a3e5c3b590531f651a1e0a585fd0d0d417e2ed8656a0bb0e6482dc5530789416630382b920af167c32b50558aa607ea829c1ed0ae1414627b904f8cfe1afa826c6830d41412e30582baa03f0b7c80f48f991f227bc0518a969f1f0b6c7c750498cba11e2817c2df205d411e0a290458bf60a8a821c51f03b93d662398f58a083197c3448617207f1d74376503d839a0a8a527c551041e293a81dc551204f198c8135039835e40de3628702a06b3e5c34c50338bfa0e642285031816a0f1a817c1831f1d40b63068458a057045c1475029815a0f1c1bb8572a04f406c812d00f0ae11e1e29b865b028e17e41cc86170f0e1142359c6b30f2d408e0a585fd0545408608b82909f5b3eb423c501f8cbe1a22806c4eb06cd1e1e37487948edb1aac39d45758bf61e1c2a881cd0eda3e5c371900d03f515be2ba862f0add40760c28478a037060c80cc6630d11405e34e86f2a02b06447c750138cca1a227c7c6651f1d40463b58572a01f1bd43bb500d82c20a8a805c47920131d3c3ba4ffd8e321a627f1c55303f93f5e065869f0ae53ef639486fe9f5f05dc09f4fad8c2e3e8e3ae874a9f37401c7a8cf5101953e3e7c786889f2b0c4c7c7c6f30e9e11e27c2c7010d413d5e01380ff02753d56028805302f91a7e34f877694ef12fc7fe47a186aa10d23cfc5f90ea11e7605680ca8f37185425c86168f3312cc7aa478f86ee3f5a3c6c4b31ead1e260168fa28f0f196c7d7478585fa3e3a3c1c3bd1f791df60188a768ee706a47f1477185fa3eb219dc32106751d861908f9a8ea311a47ca474786461d823a1c1a11f090c5e17e831683f70c0c0fd41d1834a07421d1c32507451bde0c68f4a88f3119c23c434d86460d321a9c32306a50a0e1808282836f068c0db41b5834606d20fec30303f90e7e192839e835f06840d74227834e089a189c2fd06250c4617e8310861f0bf4187433786420cda1fec32707f90d3e191834e86a30c8c1a843f9864e0fe21fdc32707f51136234844c88a311a422843c588da0f12345c6f70d151bd637b86f48dbf1bdc36f46d38dee1b4a34fc6f70d3d05963a88164809f1d4402746b18ea21ac238fc7510e3d1ba63a887428d3b1d4434e400b8dd2002a362c6e90d891a5e37486968d2b1ba434a47398e8e1ce2395c7470e55) (ReplayFast.packedGroup 6 0x32ac65c8bf709aa07045c28377005e1b7a1cbd04f09e506860e790f90342163c3c7853317fa33641cb837d17021d1c66486c3076e1c043b04397a1f233641cb864b16fa144443f8c468a671e3c29989ef182914ce3c7858f13de088e0e08b7509aa069c1908bcf180621fc5f0851116de1a820d0c321039e06846078cfb007a06bc36187010f05068619090f904462ff46328cd9034200f48738ccd0b1a06bc35e86c30d821c043ad877d067616bc67785330d71088e1b78b7f0446305435ac03d0d69088e873836f09aa0c841838309061627bc604858d044606fc24d849d0476007407381e317522f8401d81a50a223e1419c422386de0c8418383090616011c00b801900aa08ec5ba84a30efa078c37c8be1034a088a4f7c03d06de1ad64f781ae839f43e418383090d6a2e8461e8c97047a2dfc56c801900aa08ec2ce8cc519ba2e9460d8d050062073c0d74ad9992e08f45bf8c4d060e0c2418581bf093a08ec07380d7047a32745d48fe117d604a456c4c9d807a27bc3a14b7fa1f231846328be718da00f45bf8742992f0c1c1858c8917ce31b464b849b03d243ea5bfc1cf03822dfa64bc30706120c2c0df801703d243f2644c30706120c2c11a8233093a00640df4c4d860e0c246628bf7197e31840f8859d046a09ac64b4c3da1f230f46558377172130f687c836f06fa41425d0c3070612303c6808cfb18d2167411a826b03e2328a35ac6b519721e3e6078cfb03822e6c87c8cd306e200f43c78ce5076e1d8438186c5035e0904644478f90fe07a462646b58f1e1ad464e4b9183822e1235ac6b503822e8235ac3970d6a2df60e08b908d6b21fc0e081e916f9192e01e832119de069c18386b50d8a1d0c12081e90c963f3461e4397872e192a677d0f906120c2c26984d5037e01545c5464b8c960c1c32a8309061633bc24d852b037e005c0ed505183822e2a677c307061607a40ee81c116f932763c78ad983822dd23c7d0f9060e0c143c78ad919562ff466c803d06fa2e0466483b7066e1c0c3628743047a091c1788c9c970343e443f81e9188d2b6656c8bf7182a2f3c5c08c02979f00c426a8377076e420a5c0c4d50646069c43f8be10a222dbc3508595081630225b7c03106ee1c0419c41cf86ee1b0c38081ce95b313541bb802f15b2414418383050e8608f412382f1192d2b6626a8377064641643be487f860e0c2c3eac5290132078a3c7ccc519ba34141be84d520b2073e1de8760813f027c19e81ce8e8f00bc1278742844713541918222839f2f7404f84af0992133c266830b061212440df8055060e124c00b8495003208ec02381ce844719f435c87470a2e14441df83b119d5073e183830b03c643e40e78ba517422e2c5cd8b7516fa2dfc288832309aa0dcc0d0858f20ce13da0e7d0f90ca205e421a8b6f06ea190c32885eb060e0c2c0f1817902da0c2458e887f14ba2b6455f841f0446303c6778c4d18d200bc20781cf02722f3c09587d484470dd419183070616078c26a84f70ebe1e3c6378d0518aa088c28886b88f1f1e3c2048c088f1f0dd426a84f70ece1b14017878f0e8604c41278c5a96df334c5fe8c6519ba00bc2c7824f01f316b485b8742813f2f7487c81790ca203e421a90bd013e3e241a18041171643fc5b7409f813e021c881409fa17a03e404f838f0c860c2432883050be61a1c5c050bd83862f727a2c00d0685320e25b82590dbd31ee28b839e81f3027c5ee8c7b01f11a1e4d88687158531ee0328c83071a440c20490f90c86194463d85f31e89320e87c830706120c2c7c48343001a004401481bf093a138411d8c8319a62efc5fe8c6502562ec2641c16d00ca05e409c8375083e26640958c8297b31074777478989360ec2343c29915e103e604f8bdd21f205e41848651061610d407c84e1037e00341a18509166d03e604f865117ba43e40bc84350c8619442f98b36813f2f7404f834303820e34881836b082a1a1c3c48b6f173603e42098ba481f3135425984f70ebe1d8c391875b01f22dfc8738b95083e036c2c683fc81f312cc12880f88f13027c1a181c1071a1054881836b009642f42098789179e2f6426a84b309ee1d7c33e8353083e320e2048bc88f13012c1b5802d025601c434886a70e6e320c0958309060a32242238ab919de1e2487380d918d1320e016812b2202320c8738c6f1762306a86cc353090e0ff24c1c3fd12f31ca4385478d896e1b7e82887428d0f0dac5ee90f91716104c5ee90f9177e04ac0168cd30ca205e421a864306120c142f58cdd096626fc4bc89950ba2044434383f321ce10a4632873104a21b7c86c82828d0f2efc095830519ba2654183898306162564259802d199a036c2c691070b521e344e7877f0ef61c8c23086930cfe271c03a84fb0d0e0ffa883c307060a184416382f7193944160178742a20705e40b6813e9907012c038868d0cfa13548808353083e33e263dcc7b083e320a494c929119e10ec498510189661e3a87fd0ff025a2e0287fc16d02f204e43218651082610242f58b95083e26fa3ebc46d016a05923eac0d9034e0c1c18480710d1a1a4433d86a70faa1f5c11080f6a1fb076c61d50fb83ba30ea7b2c12b00e12ec606c824d1ec9027e87c830706120c2c006800f002200a40218041067e06fc24d849d09c2078c04f8c4703ce2ff204fc3070616))) (q (q (ReplayFast.packedGroup 6 0x33a419286490cf6011c0248363010e2e7a877c649015205ec0b784cd0272107c871838519ad34ee1c790e297b311cc2388475075e0eb400e84a3080d0ed62388475013214a41da4aa58b3a08e24ddc47308ea0dac1bd836300ae2e7a324c6490c2226d6237847108c51926054846f08ea26ec67f8649154a32f42048cf3083e335c1c083e921de0faa324c9bb01521924320846f136626d431585bd17b126d64d980a90c4e26d2552d0e7076e33a24e1c62f08f127063ad85a8937711c423a8d2719d227044e189bb073226ca4e0cd2719d2188c320864f08ea2a942f589c1073226e24e0c4710c82193c2f589c0954b02a44dac64108de193c2f58bd88ed317144b546fd8b06150a179c2a505e51a5e23984711a7514fe15282f0815314fc65e847508e602a44da8471137a26a41cc90e719d114fe054864108e6193c20985ed137d02a687c8cbd19161904237864f08e2118c30880a90c4618a468185ed194a095c55240a9989e33a4237847308ea33fc1db8b3516560edc25d850f064200dc3c187030dfa1a5c3b480a90a7d313e23a80e51a4e313c0f68cfea1f305ec0b7841502752a960bd847302de04ec0828aa4815302342a780a8a07f02d482a40a9a0a219840548185207e11e2878c7350df543be8778ce90b060eec67f50ef88e211d41d683af21ce124c0078cbd07ca0d0a873cd27077a33fa868c417067212fc68150b78cc6153c0c69067a01a0c5a828c661200e40fe8048572a023198c188500da0221bc27b6c1910cca17e416c90af1a7f40fc30a4d3b865e3e7a69bc265035d349e23884750a3a0eb2687c05706c5341630681510575332616f82d312f91e0623f83388e570184806468385da3f6a2fac66d0be513d633485f4844f3e3c27a4029844e01040218d0b19921e04014825d1a3d00a602080431a16036c2c6833f001e00340148d2d1a0a1cac34183ff07fa112c20e83b31a4e0e7c20f83bf1a75341602080291a5a12e42c6877f0b5900a6682877f0082010c68580db0b1a00a485b8d2119de1a8c39183fd20a2107c69284df1a56343625985ac9a0b01040218d0b068200a42c28cef18763482113c1f3044e00a46868cc91a1e07bc13287810b1a0cfc1a08041001e003469b84c10efe16bc308854920ce34146b14d378b1a16143958f6d01ee0ff4053843d0876107420f8fc7161611841ee854906c635c2113c0291a1a33242608d0f03de09943c0858d067e0d04020800f001a07cc0f385ad1a7e1de43bf86d50e46161411383fd1eda03dc14f841d083e029c21e843b03c234dc7e38b0b07ba0d8a69fcd3f1a96340469950bd809a06d2687c7810682010402181f319a6345a686c7810082010c00780df01b6343468750b78c520d042a44d0d83de079c6888d051a191e0602080430f02036c85b47818082010c3c090b79a1607cc68b81e70a3e34323c0c781199142ce2c185468f0342dc85984c104ca16343c085aca16f00a485984c104ca43ba859c0410936163401490510e5a1aac68f825d217d414619f8041001a41441fe506783e634e60f38d38a0a3107420f9050a0b3416412782511a15416668782651a3941461b38d2499930104697834120a233246bd50518082413e0f98d2e9f53137c1b24d3b86c63492682c2a503c134063148ce499df098c0ab8f6c99cb147c2a44cdd8a3e151266cc1ff210133260f38cc90a3e34ea669c5830a8933260f785490c523592662c5a90a6e13c265cc529076532ae0ff81de99470a9411c439f811a143c1cf4c9d89aa0ddc0258350992f180c3154c9389aa0ddc27b4c8980ea028c079439f87760e7a639c72d18df1aac07b4c69877a0cda21bc5e3086d3196249849107920d94630c0170761317e332847898b7130c01e81ae989b3ea41124c479f3a01c2621c3870a1530f62c685ac987718a42a449ef898a27ba601c58d21712f9e2c3850a97c301240384bdd802200648744bcf80aa2e960d881c897430c2c182821c9723079c6214b8b89aa13d25c2c0db01ed2e0609890a496ff06bc81b833680ab2f740e1805496fb036406d8b6f97ce439c6044ad984b606ba4f7c57f0a151d9633e86f906711a860828136839f126c2a441a1860e0c24185809f83ba43c40ed4055813e01540d084b7096a2fda0d0ccb90986303a02ac09f17ba06840e786a100aa32e401e90f919a606bc361870103822e6c1b8833880ab2f7404f86a10342073c3b28321007a06bc36187010efa06840e786a1007a06bc35f867f06120c2c67789ef00aa06fc248849b09e615a42a249ef807a06bc361870121f22e2c1b783388ecb2f7404f89ef0eca06ba4f7cbdd21f2027c65584d50d7e19fc27986bf0cfe2f7487c809f19561354184830b0ad213dc1bb8b8500aa06fc3c7c491093615123a3c2790e8e09ca3b2c02f17211d1e18383090dbf039c11d46a197ee303c87c8bfd06de431c3b28701006e0ce2325c0d901ed14ce0258070844700e409490a283cb128c2e641cf847a32240e78be717d608f41838305048a08fc60d90b317e1073e11e864b039e091c1208c9303ca434463941e58c4a31ca0e7cc8918de0c1c18290db187607948598c5e8343073c0d0823d191214cc1118c0f049e31a2111c23d191243e43258bfd182a2f9c2c782228c9708f4644824f04b6316a299cbf7049e31820d0d0f90342) (ReplayFast.packedGroup 6 0x12b2679c183031a062445d4ce9832206244e3469d8a9e02b437986f10d3a1c7c3b59029019532962ae84ac8f0b19943c24c378a72196c2b84c31812e115c1d94c2d8cce17aa5b6c5c50be12c6e0c281588b270a644e3459186de400a06bc41301ad119639183fc880f107c86040d789de035c07c43519866429a06bc3510382102c2038b7b068a13bc1ca80d706e612d401d83390df619fc37c87230cfa11bc239812b1732107c06d8b1b03161a04232812b087613c45cc8b6d069a0ff42a786610b22164c3aa906e880f03bc0b7817b02722dec1a284ef072a0dcc320846f08e6193c4ce899f0be6424206bcb7b06e60d140bd847302de13bc61880ef01ae2e241ca81390256267420f840b196d035e618847308e2329465b859b080e2fec06b84b7007230b461b90c8994b30c45fd8c2d186e12dc06d90ca986f04b463c4c3189de03e2617c59d0b9930ae01c8f67035d2e4e12c81ae876b0a9417c435186a20ed46748c2a876b0ed425a8b7b06e60ce437d867f06a22dec1b9868108de11d4278856907d10ed601e8bde86a32dec1da8c2f06e60d4461584b509de03e40198b930df619fc1a2839508de11d461880d307dd30c63408ca486a30ed46178b7b0c82193c27784130bd610246188350984742ac1fe43b5876a308c69381ed186d33a65bd83730c8211cc32784ef082617ac58e84091863107c6184c2d84b231e45bd8373049a096432084730c9e13bc62e85f30d2e321c20f838f16392dee5bd8bd388e611d45e94b7b89de2dec07c464988e611d43244b7b985a2dec1bf8c27044712dc12c90f5000e088a616ccd718591896312854299af0e2466b4ce3807234da5ebc0db217d1a0627780f909ae13543408bd704b2309a66fc5bd05f5334634786a498cf00e407b468189de1a0407c4c25810e04fa340c4d709aa309c32784ef0c8217cc0bd847302de11c423a80ef025a04ec3fa868101b603646688f9f18ce3fbc612468182f605bc077813b09aa135c613812d0c9e13bc32085f308de271c23989bf087211fc2438fe10d02104c26980331fe93346239847518623fbc6684c2d838230b25bdc47308ea2e3c7f78b7a984f11cc23a8c7d1fde309a5ebc47308ea2f5a66bc47308ea343a661c6950e1d32f602490a2994b15a42784c6b8cfa3e0a629c237057903e607c8d2718d6314c07c83b503da2f92297c52f09e132861bc908298d73064629c0f9076a31ac6294c8b803a0422629c1f303ce314a635cd2701f1313e073810898673e3c19c4b9f882a2fea3bec6ff0e6e111a07cc0f9173e1df42068c4f082e10540028cc318d6306461987030d8a322c64886410c9e34242f689c184b623e23becb9f082a2e7c0f980050962313c206846f08e22fec6068463082e18443be8c1f0dfe16344e04c4f882a313a07ccb9f082a03e4627c035189d2f1e24385ac81f311bc23880f90c52118a07cc0f9178e10346068005082a31ac5fa84171866307c37f858d0eb616b417185a8978f105c0f781e701f2001420a8c6b081a30cc37d867f178e431c85384d709a52f1e37f875b0e061b14002841518d61034320864f0bda322c6528ca1178e31d2652c62905f223e412d824f187e0a9462e4c8b847a1d0a07cc005082a31ac2068cb717f6105c663858d01f2096c63c4c6b896e12d45fd4c4f806e2fea619c0050efb11bc23a90f906721df41b58c1381a60faa5ebc4d709aa2f4e5ef8fef18012f1e2c6825b0b592e4e1dc8379066d1df66718cb317260c9c3be4b9f978e2f4c5eb8bbd000a0ee41b78345177a00dc00284b5066e1bec33f8b9f08de11d4278856907d20fbc069839497af190432784130bd610241a8841f17992f4e5e18bd3177a304c5eb84cd070211cc23a8f4506c5304e0f98bac97a700145e18bd3178e0ee401b84b5173e420a5e9c47308ea0dac1be836300ae2dca5cfc47308ea135c26a8baf1fde2f0a4ddd06b0789121624284f68d0311cc23a84d709aa19266158fef195d134e239847518723fbc66f43f581ce08e21a8c47308e211d45ab8b4d07322cda054c59d01ce09b411c40058152001420b8bd3025a322a192c62308c5073e02684d906a102a60e78cbd0152439c1dc8ce8839f02a41928ce9077633fc26681ce864b11c423a83ad0926073e69d8b9f000a10540958bd281530014093864108de11cc32785eb1ddd00166278ce9011a19240bd816f000a2f4c0e78cf3015204e20e7c681197a00ec4dd87030d5611cc238832f1f3e102c63590ff1a0502a6054847308ea107c66b83891a1d00166278ce9039e143c3408cbd076e26ec37c8705074212ec19280a9081a33cc1fb83f5083e30cc66b800500621ae45cf84d300ae3e924ddc1cf0d0232f425d8c4f19d20edc4dd83328d0310542048cf30c9202a40bd816f0272107c66b847308ea43f20e7c68119fe1924054817b02de304c09c840b099633cc20f862319ae015c0e78fa49827105c340ccff08de11c468190ef197a12fc880840d08c633cc3088629182616344dd8ca5007a434413086810dfd440668190ef197a12fc239847117a64404883832f1f3e31ac06c8fe1137726ec1b68cd6a20f43bc20d510184ca304a877ccff082a10248778cf2a1ff036412880f6a1fb015c1c28362a1f705ec0b7813aa1f30ee47ba4c3388ea11cc054841f19ae3fbc61981a3189e)) (q (ReplayFast.packedGroup 6 0x46b625d84b51ca546ae25b84bd09863c9a8cec03114ed466e2c68a768b5f16342d74e9983ce3a6269ccd391a5946560248f81805e3e040d751939e9a04fa737c04b009239ba8b7c03b14ed45b601c8d12a2cb12f40d7501b897605022a6c54d141d40368c99164810318fc32691a301012b3e331900d203515361678ace81031534040914ea0470bb415d46a19de607cc710454d8a9a1a8417682bf042a408c57880a71425454e50780a715d9408e1078219042a117c32691950dd64054371919d014e2ce456d902314c11a863509152a2cb45b48b24e8983e638b262fce8903ce38ba2a6c3e30a992b2e1678aca94070b6c1618a028a9b086410a8461232e15343269193232a1bcc3a78c5f22dd454e323863f22a545be8cd8b410a762d9258dc14716350c5e3318316a1f310d45915009a01215ba350c0d301aa086410785190a8a131487c86a1039143e610782190a32151484783d907ba43e48b78215232d46a60d481c8a32f26548908afaa2df034c06a91970432083c10a85190a8a43e426281c923521a868b786a0a35314b48c9854d0c9a466c8ca4a0185b60b0c500456d8cc615b28d3c12b1b6d46962df85eca34716fc2f751a18cc615b48cfd00f203146765008a3b204627628cad193232a46743418fdd202640645b2519d95be164c16d9012a3371bcc378874f0ed6317c5b291998cc615c28cac30f062e198c8ca51978432083c28c854507ba423a8cac2db1485464e8b68189030625228c8c0ed08352b7e4fb82991295164e2c98ac6910322043fa4a0595be0b1c16f8a0495bf291c1628adea31f132c617518d846e12a47a6518b82e205dc04d8f4ca31314841e583aca30f01340db42cd8a6e42b2165c2cb059a285276bced31dba0edc76b48d7831205fc46b51859b6e3a741268e16919f23e4485829b119d460e14a8a52a0d3242c83488f8a2df045c8b750478452411c15c51819216233c14c8902a2ff19747a2435f86be018a89fc64d227e3292533c43b14cd45f60938928a2f70d5c03148af82d20a42440c86d053221123f9c881115e10fc3f95179877237528bbcd8f04a2384a8bac59d046d45ce1278db2a2e302e40314ac995922bfa8b7c05d22b545b60c88185031624fa8b5d16b06f20dfc6ad516b9df60dec6b051699f4a2c8a8b3c4c9228545862718360a11f12448b04b23a11e2c8a160c2c105ae0b645035165932205fc50751638cc62c9232ac4c52285194e32a86470ca618fc7cf914322c3124c2b350c9897643228adc6550c8e194c31f915aa2bf148c0ef515d812a05f28adc4e5037d4566043914e8d0708a4341904782e20a3a7a4d0471e9242b28abc52303b9455629c853b1531454e2e4862aa2a31c7c379514f820a04f28a6c49d0946159a8a5c29b11f1426e15b909b057145262e2909ca28f06a40d6828c85ff0bfc2fd82d30f1618528a2d06f05a60514373514389b6142a8a0c5190a8944fe1aa8402994b158465246d78a1217aa117c22f0571099e37786d704cd3c3678683b91df908b60dc822ca27b06e488e513b820a23e2116c22d051944e6219842f02420d9289bc32f065610ba89ac5090be544ce72183711c71100e201842ea263031c0be512f830a235a896c09103bd40ce8199061a0c24172359c5f9028e18543598158a2270a940ee4fe98c7e19342f54d8d9fd211e267fccff1b1a444c72a4d2f998601ba68ccd191a5d44ae174823b04ed444e12882651c21441e8838b6495930a64564429382e20a4a7cac6651f29363667f8d8c9a07340c889512986fa0ddc7195127824206fa850d0a100d5449601e8f74a247038c0925121887e2ba288fc33d0b9613426b9cd79077635ca88ec1230521446e00c8088a23335e479383711e5d42f626c90bc9e6b3cd41dc8f26a21303ac884477183060b7c3b85059a0b235c41b68d6ca0b30dec1ba8f1e9a33416468c824d1a993f2e15282768d5f19743574f8f9f963e3c1994b5f96ca272c21d8b5ea22f240c47c8297119d328e1358ca2a22b09446bf51139c8e36241288e0aa2230104044510f829e0be2726ce3b07723932886c53915e52c4629c853b1621442e0a882bc9a5f41646975109854e08e2883c43f164943f670c90fd1a3d44068808d2306da3492880c37506f638ca855c00f215543fe69783711c8d43f61b88e1aa1f318fc32685c30a0217b287ac02d1a4543be0738236a1cf0ddc1be8f1ea1cb041413c50d583720a42864c031219143461c580571f51432603787619f3a1d82863c74d0ed615aa85fc3bd077638d2855c01701113cde79483b91e6d429e0748236a147015c1b24227844e0cda84dc09503bd082610481dc994312d46505091807643e25d8c039176115d616885748d5f0b343574ddf89b6377a5c9c039172518962658624a10700dc87c4591896a164227ac30709e941de26b90a699df00cc67747d786061f5a82ec0b520b940ce0a590329a6f047c69b507385b6406a837c2d32135407e0c1901ea0d7065c300478386421e0a7e8c66b1fa140e625f90d4a053114c1d95003807a40e27d2c5e320e53e7e26d84dd0cad3d9e26490e49e8b11e483b83c69d9f017c1b14ddf8a3213142564dd980b605f269bc1bb0521340e681824f049a3762681cdad04ca3b0267fccff1d9e09946d84cff849e09346ef47e9a0ae08e23f3c7e70fd2) (ReplayFast.packedGroup 6 0x126c1dd808b013a0d0c006806d1a8a0d941e484131d8d01b609580db064e00cc025837500d9027609580db064e00cc1b583811a8a012c036c41f1912123424383530e1e1aac34a800b01e602740364d4588263b02045cc2301b60cf401983bb0b1a07cc6a2808a9a8f3fd412e8ea0991304ac06d80330096107c1fe92430e59022e7068e0b0a5237cc0d2808b19113516249849b07020d0c7068d33801a0f241b24c89864e012c20f800b0e5a0ff2611c33d09261024209850d077634ec6a38d451a9a0c9c06d80290a5212e42c683431ec234cc1c68d43034a352420f84d518450cf619e83bb20511b560258375083e47f219ec0db067a0eec20986d506d6322469d838d070235346a28d491a8616341d884d5083e0efc6da83fc99131b5420980db07763224923858d01b6107c76483fd12f2433a644c6d50702104c1b580db00660eec75c8ec1076604ac22592170e5a1aac34a8c888dab104c19e8343005248641dd81f31c1a1b54705521981b60eec02581f324323832923c04b1d8e48661d983b1083e0dd422583bf23fb47f41fd433d87760cf4814c1f32052383a19ec33d0992133c07783bb07e607cc70683b30762319422583bf243149160f98e0ca43338447058e0f24320dcc26a841f1b6b36d43925029a0523832921c6ab0d2a03cc051806c9d930dac1c683811d8a3af481483b10766012c76483bf0896036c20f91fd07fd36d6383834c9b53093c13082651b51091e123824d04be3ab2123cdcd048e36d2612c197022e3092920c5d920413d7e2a88f5f1f65434e14c9198859719c490342c1a1a60b0416589faa0bf11cc82f523fa0ae08ea91ec24b11f13fd62c680db1fe948ee1dc8334a4730a9c11d4ac99592272a086c301021a1a2a91bc16d02f204e291ac17105712a1e23c8a8708a108be303822e859b196c1665233a012401a918c1ed1d0945760ed809122b948be2df85f090bf17642f947e390c2217c01347e18fc61f84013522da29626c2915c51d07652ace4c48ab3052e29fa914c4fd0a0212b2891d12302f9152625384990a91489e25084990a15489629c8b3a95bb0b741618adca44714ec29e8b6a8a83129424b8540a443126c249850aa04b06ac8124e8f8a0e17d26fcc22b051532fe043813c97ef37e474781e71c752e465fb81f31722436c65f521f8792434236ac3c9076108960c4818d119506de26b827d09ee1d7c7a986d5036e001c112521d834a022c33d438388e611d41c1920ca43713142c08542a397197c29c91cb01f548666c08e151ed2383a90bc58d07fd485601e803b1b01484e2eb842ea42317642c385f2a41f17042da84aca41b137c1b04613a40a184a905c4cb0a8148260a8860d0571481e0ca831ca40b1e5c37a8688a407137c61043ab8802100c84684310c8a177c0b8854b095a0eac22c520182e61162816c15120591b9e0e686e68c0b181430484aca3ff100459c51fd92f20d3a8f9c4bf23e547b622091ed23e147ee2008b2ca3f31b148824711806e479c3888336811f11b4234808f0a2e0e8a8fbc46b08ce1102882c2652209479e236846923cd47d67de8338a3e70ce47de91f18b1a11a423583f8867711a4235858d06763ef41fc51ef88d6119c095844323c647b63918732a3d71cdc3854c2988da11ac61451e98e6e110a8f3c08d0739479601d83351f7a478e234846b01b60fea8f0c04b069d01de03b8fd2a3bf143c1d051dd805601ba7cac1911f29476e2d985bb194944ce18485d90cad32e604c8cb8a25301848ed4f3f9e7e06fa681cd03225244ca8edc4eb06c9340e6958d2306de349267fccff06e6340a68ccd1906ea340a83ec2ad20f941166a1836d1a811b9e0a286e7208947662668342a3af05fc0c088c6a3ab16642cb8656a3a7180c15e51d1831a473e16e86889fc702d47f151cd898a142a7c9c5d50ba612b234fc6630dee1a7c7c951cb8c66184a065c18d019547260c680ad0cc6153c7eb50178a0a17d2065d0170195471e1d383d2a22b44546f940758bae10d2039c075000201ca8c6c36122c2422e2738656a10f02d42b850258352082a02dc05b06c51b360c686888ae315442b886cd03f91dd60d484a10932422a372c54f01f51b3e0d68113022e4632151c2d90cbe34fc189415d8a4a0eb20adc2c3039a198c2a8815b03f605740b0908682b71b3c7cb86e50dd60a8c0ad901881af035c00240fb8cc6409418840f581f6000c07a43c58732153c32d85370bf215ac3ba86e90e3e11440b083c4a363036c06c8eb2a35b198432e8b008af315e48d85023898646b280dc52d2035235e30190228cab061c46b45778aee1952116c5dd045944f62ec913c8807176c20150318aa640c2104c523041140e60189038a23b178c88e50d7852a435a54fc469153d26ee23689baa38b172413c4df583e637d262fd1b918bd37e60f981ed1bf1470e29083ac9d333a6472951b983e646e28e0c4db0acd46fe1aa8fa49d0f38b40f38e8698d731ac37c4b7f898600f45bf500b8cc2402a8ccd199062d46f61148556a18f19848638478a37712dc1bb804b1f013a0e71181e71d0546e60f681f51bed346e0f681f31a35280627183cf0acd1536500854ca36f40648ccd00f233131ee0478c7a9c57389c1dc8e2aa36b06641778fd8a36707ac68d51b1899a45026f6c049009637b28d7c4b71e75)))) (q (q (q (ReplayFast.packedGroup 6 0x9a419486191c1207cc75a87ab8c52486a30cc6190f5620c61dc88868c3312fc30c858d0b5a29dc3bc800308c91f4e0a4804f089e1e8c082826901de42fc3e98831103920de75183b9101920c685f832b065e10dc41b861910623aac2c6803714ed20de85f832b065e10dc1948e9f1063220417482ef0fea22e442c817f22891f4e082801b065200541b587d306da0dd48748d408fa71eac19583291d5e382c26183b920051eae194832b065a3ac41b68eb88f47009400a8109235620d2227c2bf095200940108015065a0cbc2278269189e200411b82390d9e40b441b87a3087223e441c85d921391e8e07788310f46020c05087aa8f47051c7f98f8b10720b343328ec2889f113c1fb832b0c32107c7058ec1007a466a30cc32f0d6a383a227c3f706560cb4197836d1d72382c75d8ec1098616347fd908287ef0ca4195832f1d66107c7574149809e3f7a058d08520dd013e2548025092e169431384171a9a173466c823704720a9441f832f065a40b441b85f9053e42fc41a87a3057e0c7c1958149083e108c1fb844f1076386c6c48e3f1bf600dc096808d03da145c5eb87d30c321a8c09e92410f2a1b2c33d80650362013c05881d0907742fc41a841f0bb242fc41a832b10761f4c21e8831202e079c0f985471d2120ee54b81930f560284400444f86520cac71981e71d150526197832d205a20dc15f832902923a340f38e36829320fc2fc85d9065a0cbc72e8831202e20ec7e08e0d0f2a387c7248d8b0dd204b401b923b089e1c0c0a48c6e9cbb42fc41a8439087a20e43e9847d152d383624b84a5065e20c480b81e703e6150c74a4d4d84d63366194832f1a9a3d8c20f8cd91c1236ac74f803523622f5c35186a70e461b041fe8483172533666a68f63242a0db466c86b51b0133661b6841f00420cb406d8cd91c0a38345eb8fb7247533661b684c306723f8437c812d0cfa3e0c0f981e71cba3aa466c8e769ec70ca4195832d1d723abc7058dad1d42485426190911f6e2f5a6a6c32906560cbc7598e0f1d7636bc752836d1a9936a6194832f101a2224449841b0306051c80f80ef21d921c62ec828c90d71c1437c908290d3041420d4867863a2202431c229051a0a2c322923490c3189c20d485d8bb23a3a425c5510a9e208e413902911091d863b08070900f191431d85ee8fc7199c8d147db89b2461a3d9c5ed0f3f191431542cd8f3e21a43ed91e9004a006c010801510ba0f643f182cd10e21ecc22f88668f671e7c431886910da208c1cc905d0e361c6439f8749100e18b63a8862d20391e7e166846110e11e4e210844e8ad7154480542cd859a201a213c7590842109c7b1844e859b0b342b5879f0f260f7c435479f90d2061432e886110da208c196832f10c611e43a4874b0e321d7482e905b10ce40b442583bb215915ae2b588608f270b3443481850cba2184308832d065e14dc7d5874b0eba42b4425902d08c50b36430832d065e0b34169884b205a1e4c43180a307ba1eca3c9c86710c221b4411839920c21e7a166c861059a21ac43083e70ad7028c3d942cd81461ecc16683dd10c50b36436882301461ecc29b85510cb60cb4197878710ce40b442582cd0f2a1e4c38f876b206215ac1f1837310b921b6107886c848f36a41234f519ea211e2918c54f201548660c7900aa42f059c18e51fd9162198445a486d841a47a2432c22904e51f6e197843f087221b43ed8c6510c947a643087b30146201a8d5c32b065e437608c8430a17f175c89b50ad85a642b2814c56520513e6e056818f1f3540a6195832d018a0f4a7a0c0c51e81408e10881de9feb14dc8054fcb9f9609e2726d0bf1c993d8608c813a9baf38f477482591bad3b2630f861b0cad170e2e185f09d8b139c2f18c209d8706146c64ceb877a0ee46754ebd830a3eb271ac035006e38d26dac4e70bae308228dc5190a36195a64bc5d9213d079624981e492ef25dc64b8299052e2a126a6c2590d693526326863f0be5351e8d590231c7612c471c45bb8b6616ec2564d458ce2217a64bc967052a264a55bc11d086529d63358c9692ef29d44bb829b156d350e0ef81db1a67149c15c4cc5875214aa35ac4c30d693226311920a98cb0464611c5d708651e2629d900a82c31cf40b0844e836f163c12281b68d7748c477a452f826214ca294c04921b9144620b8daa891f13ac7b881be891b0f2476743eb87d608641f44455813214a40ef4353a3d21c2a19ec093079a0eba0d2c49d092a142a079c45502b901b61de806d03e63822036c41500da03860f98d80813b038435b4009883e1354191858d013a002400383530e1619f4383875b0ebe1aec29785a8811731941e48343001a003c3c4836480db0eec045800f00da03cc0d2834309923af46328ec4834b0e341c08ebc81e70eec045800f00da03cc01984b1034a0e3c1c08d431a8a04ac6a341a58776022c007806d0686491463281f31c1503ce079834308123aec6328ec281e710241c08eba80db07cc036409d8b1a135425c841f07fa1c94391867f0ef23312036c09d09721024191808b0776383c70680db0b1a107c036809907fa34746f987291ece0694288848f09aa384204ec41303e63852045c409067a126c1dd808b1d86027475d83811a663d8204ecc23011604ac2098ecb00960dd470790a51d49022e611833d0926) (ReplayFast.packedGroup 6 0x36220aac41f06520cac0aa81ef1c650556046832b006e0ee419a86f90dfe1c143ad83a1090212240aa81ef1c8d055653b82e50b510276195832f02b2105c04e81ef1c8102760ab81550872061421282e706520cbc04e81ef1c6d0276046846b063e0cbc01b83b9066a1be437f87050eb60e841ce84810912122c1a583c10b5219ec67b809c82b3055c19781ef1b15037621c818506560cbc1e1808d07be00dc1dc83350df21bfc38287230eb60e848ef84810912144c28a80dd1f5a16a478988910b7a224a06ec18508d6107c21083ff1936036c06e81591b861ab420b87551e0e19742d443df86520cac19783de88970ca4195832d065e2294816845f10aa222c45982d307860ee41efcef9083e3bda140c149009e0a0422588b1113a225c36582cb059a0b6c1ef86cf11550f7e1ef84508d9f0f0c814882b20760eec44546cb8fde10f443d83d908a31f0c051888a88970a042258149009e114435bc2db20291146166862d087610e422887f5032a3f642314451804a006c010801505961f943ef83d908a2028c3f0462d859a12a424b84a5093e228444a82cb0fce10fc43b83d90f7e169e051888688a31f2416587a48437227c10d87be886f0b7c16b88b90ff220fc2e290e4884711a40b286b70eb21cfc3c94281828e112c0a4804f08c60434458889d1116108c43682cd10560b2c3f7817f0501108e1cc82db07870cac196832f1e02107c784410d828e0ca41978185021a108c1e188910b7a0b2c20d82cd01de0414332883305ae36321e1c185028e0f0c166843705960a0445043c3873206140a3866508f21d2439e84510e320f0a228c665030a0ca419788a10b7a106c07781051b1a0b5c3d1443790da0b34165882c878711442268633083e0f0a211c4a9004a006c24b8021094a127c00a87e70fc20e6414087d110da199423c8a870e9218cc38c873d0786107c226428187320c0c82e8553016a1c6c4dd873f08461132086c185028e11a4194832f0876228444385bd083603bc140886d1052417405a8c970e4204344214281830a051c33282db1b190526027832b065a0cbc21b9137086242fc8d585cf0c7a1914326810b02e205a40bb845907a6219c2bd82810dba1b6437587f5114e226440e817f028e1f5c416886d0ee222e4230889111620e640a4457b86560cbc85f8437108905263a786e90c59013e194832f009e08f40a490bf2356113c43084a9092e0ca419785cd0835145e2ec85ee8a2338940f38e8487ef0cb41978feb05ea2144816889a85eb060c0a3815885470a7c3c887970db61bd4838877110210a7e2fc865f0c29099e196832f205a0bd20e8c4a9092e129424f87e71136228c2fc82a28293013c11e82bf0952009424b84a5093e0cb4197814904ce08dc11c902d03a222843f38c970bb20a7c54b819505f50a7e44d8811028e03bc20b85ef213a1964761889c83a312a411e802504720aa41528237092e0cac0e88627082e173414f83f703ce39fc12c8d9e87ef0cac6fd81ed1c8a0cac60085d90612125c25282fb0a860c6c2bd885e853f125c252832f083e0fdc14f8dfd03da1bf4727429f865e09640f38da083a312a411e802504720a9414f8237061244240108329002a0cbc20d81090d9e0744288841f1ca2079c74b45118656391c0f38e9283a308f4195851103a2096c0f38e7e83a3006c24b8021094a0ca4195832d1c6638fc6008dfb097e02341dc81ed0a2e420c72286f90c521b2c38281d118f607dc1df82fb0a86065410d91308a23125c252832f083e0fdc12d8dfd03da30ec72743f7865e387c0f38e8084cf013c195832f0b4e144413384170efa096c1fb477d86560cbc765841f1d81169e0a4804f0952125c2528329093e0cb43f387d3082e169c31488871dc6393412d8ec707723ada2d3c04f1142129424f8149092e12a43f387d3082e3fb4421832906560cb419788a3106e0b3414a8eab1d3e3a8c7508ea50b4e420c1b6877c906f1f4c20b823d061a19c443685ef0c8a204401084a505f2077c05082bd0f7e20c606986a88fa7204409e888701a6186605187be8a230cac197861904ce09641fbcea1083e3a92133c32b065e383c20f8e0a8293013c11e84a9092e049c2278fdf0b4a189c2e68149087a10ec11e8127089e099c1fb85110c330cac1978daf083e36b2288c32d025a03c441b4267847a049c2278fdf0952125c31385cd0b4a0094196832f046e08e481682a904ce03c44098821102e17e4237866f054614448994267865e0cb4254823d004a08e48168127089e3f7c24b86270b9a08dc2ec85a5057e099c40b88a5116621ec0bf86b3202e196c4554267847a049c2278fdf0952125c31385cd004a08dc2ec85a50cde17cc13385091105099e33784a9047a009411b8239055211bc89982bf0a220c4c14d82668a2319bc252849f10da48442b383dd07aa1ed40508808889f009400a81088293013c11e82bf09520094196832f029208dc11c83090bb2325c81682a91146226c2fc82a3059a19c442f881101e205fc359865b0cba227c44e846f0af5052602783290292382474f8eb704b214420a4c04f1022049c11e8025002a0cac07881091b4e36b414d829706da0b3442188770ce2142442f404f86520cb40278149089e1e8c13487d30c323b1c4188eb68c33013c0a4844f0f461f4c25288a10be2)) (q (ReplayFast.packedGroup 6 0xf842a0815911260f8c3dc888d1096196c22d88890bf202bc235880d0302051c54f8426815f02b40558822813b002c04e804f015e118410f887308d6116c40688911112224c7f685f910820c0408885d1034e1ee41f383dd111a2214425865b068e1d543ab86390d5a1bac3c5872f0e3a10a481880df0b2a043c41341a782220c042fc81470302069c442902907b6209c44685510156196c21141a78302174408883010bf2051c23580ad068e2a7c34586850de61e5439887210d5a10a481883c701be1654413862f021f21b416f8771053e0bd43cd803321ad02be00580af021e11842a08159834e0ef41dd832906560cb41978158834f0e841dc832906560cbc792841f1e3d043e252832906560cb41ed83e70f6a1ef41a3846108b61f041cc8f1b077a0de41d0921b1e5502be00580af08b6028c40783db08c20e7415f881301920fb4814882110321ff42a88fb0815f116c064800b0146204c1cc83bf06520cac1968809068e3c6c1f683bd06f20e842bf8f2a813b02741f383e1015e069c21e810f0f9d069e04e83e1015e0f9c0e88808813b0274230845b0a8202bc0d3843d10f2220c43e88090a6e0e841cc887507ba074605187b4834f1fc43e787f90fd614dc1d083990fca0f74087c0a30f4902be012801b00420054439843d0fc102761f183d5013a043c230845b0a8202bc449880d111a1ee48eb8889110a196c2fc8147109602b4211810b85fa0c0c4368826815f02bc140880e815f02bc3e087c70f9a0e6429b83a0815f02bc1cc83a10146206429b8820815f028c409409d87c61e9400d8015004a00843f080a30f9d002e04e800b015d02ce2a790c6815f42fc448400b8656027489b864d065a0cbc218817707a605c432284590af60c0408591ab217e013c18f8329015e02cc8fe81d10fea05fc45888a7113240741cc87491c6a1cf400540b3813a0744230809d009e02bc059832b065e10c4085857b217e069c13381e28503028c3de426782fe0c0418f8329065a0e6471a800b0e821c7482d88b9105a22d43c382df10d902ce8d590bf0fe902be195809d226e1934196832f086205dc1e981710c8a11642bd8301021646ac85f804f03a202bc1f382670fd61f943d281810165099e04e832b065e10c405783e7009e07442bd8301021642fc0bf81a70166078e195832f086205c419691370c8a116485f88a681670ca419683991c6a02ca0d3c32b226e1934196832f086205dc1e990bf113102ce0a38469063e002c3a2868b015a1f22057c04f013a074419591370c9a0cb4197843102ee0f4c0b8864508b215ec180810b235642fc18f83290fea05fc45888a711320e6471a800b0e821cf438e874920b611e4416866510d9002e0a381a70ea2113431980df218226ec39680af0166002a0e8d0bf10390276450804f013a078c45182bf03a2227422d8811110e0a0444d41d1809e02740f184a9092e1294194849f065e0a8c0e885c5083604143f385f1087e142443b41d1859a064445182bf043e20d4133889b03a2091412890af0de620443588b1a83a3226c45181d11eda3fb414a88428547078c45182bf0952125c252849f05461f9c0c58313089e20d47ef85a51022062c32e832d065e03c4359889b205a1abc4284313861a21b441482bf06520cbc17485c510a2204420d80ef0dcd0a8e0f18329065e0c4c15188348627087c7f688431146197415f832d065e0884428902d113620440a38fa304a23b0a0f1c2bf00421294194832d065e189c314846108be106c408889d1136221c0778185028e39346c6866510da0b3417782eb106a078c12782410d75027604e88a084370ee4787415583e638aa04ec811009e0cac196809d059a0554451846108be227444d8887021a225405190150f7e0b5c05d883501020f4a0aac21f0952125c252849f05be052441a815510863fb43f380f10626293c1fb41558cbe0b7c196832f04420a544288771205a1bcc376889b0d621d742fc82f504a218520a4c5c504e50276408830d0ce202744518155242e05220aac8110cb6169c10d414990220c3404e88a310da20a4027821f004212940ef82e7056a46e47a48850813b118422f889d11360434316404f82920274408809d101a013c04e839d069605521e0c17102750d2e194832f102e10ec40e87cf05960d2c16688210b7a106c08282d510010e86195832d065e0e821cec32b065a0cbc230845b101a204c410839d0f9e10f440483e107aa20642a0880f0a6e0e641d0cf33083e3cb21cec821101a055440e834b86520cbc16582cd05b22004151c5c510d105561e183b907bd03763a7901c813b0524027809d01ba118422d88871146226c0aa8281850222543c3889f01460f9c3df428187ba18620aac2df02a9037606e809d009e11840aa82df086e224c21e888307c6028c3e640dd813a052402780250036008400a83c307be0ee4230845b1122224c44482810b4a105c2e2883301ba03c43f082cb032e0b3454b8841052a0a8a06ec32b065e0372140c45b08c236a40aacfb5059903766e1841f1b8d02760a4832d065e0a0404e889d11360614816845f10a2228c2fd906f0cba0b4c8a286e301de1e2c7ef85a50c290276140804f0896037404e81ef02a90566790841f1e350556195832d065e38fc20f8e48813b055c21c832b013a107c0aa841703de) (ReplayFast.packedGroup 6 0x96c5f4479b848a090460f479989be0da23cbc41f0eb225e486047958b8a17ba3a2c4c304b21d123c9c29715691e4626182410e8913c634084f08f1311cc23a920c8f070dcc2398475195e0dfc6878b888efb12d47c7477189fe123a3acc41f1f051d5e5ef8c1918022fec6068783083e31aa3a8c47308ea137c3a847418b1a163c3a08c0c8ea30e1c1b04745a24a40dc62d47418d2e2fa239fcc5b098640dc892473d825604b45c1473180721e32397d22d15e11c7e0f68c188e3b128c24a85448e371a4c30247118092012c5bd46d980961b6237ec58d0b1e32dc34b8c628c2f02b482a43e5999224f4163893e851f196c17385390c2d04261f29047051e18ec08446e9a2ee09948b946e783ce3a6a36ec9b908762d3236cc41f0256036c22187330cfa1c8c86c46cf817e030c2a441118222433a27dc4fb023a10c2365c6ff0df61d6c33f87988d7707ec319903c8a0f141c2f84427884e1e9c05387b68d5f09946d346ad8bae17ba1fbc24507ee37ca34ec1ed1cad1a2e33090528d0b1004218463988763e0a213c0a5084d18be29c91a08c5b017c6ec46199c62094470345db8186009a27dc42f1f4a176c11b40018002001c07b44f9830a1e2223fc4fb08fe13e2302c02d1ec917fe271908a8b77070c105400b801616ea2fec00b245117ee005920e8ba3002c30243ab80160eaa2d3c00b1f25165600591da8af7002c8c9456d8016462a2b1c00b227d155e0058ca48aab002c6ef454b8016425a2a4c00b20fd150600585628a2b002c7ab451380161552256c00b1f4d12ae00585fe894b002c7a7449f80163d3224cc00b0a95009e0058026891f002c256444b83da378a211c1e71cb50ffe2eb85f48037154400d430f80c2123a181c3b90e210ad625b8ad884ff03ac91c4225896e2e4a03bc11500ed07e60c8822482cb046c6fc41518cca46b20a5c2ed2379022e1c0808a8183002c0fb833501810526061917a8287052c2fe402382861184011414382860cd40e681ad0356008c2ab8803014e21320a1c1ad0356008c2ab814310a60524424844b202905260d681ab0046155c19a82150f5e46e40a8821710ad050e0a4814303560b3c10c8499094e151462f4149828606b40d580230aae052416184a5236a20120a4c1ab1bee06b473c80231cfa09043ff85c904e5050e0a181490f4e029440541518aa219848328fb2829306b40d481ab059e396473c80a10f62144c3d6827d04420ffc3d44143835a06ac0118557066a07dc186844b0846317a011c0230356152462f40238286008c16e82e71009050e011886f02860b6c40f4143866a008c43781ad035607e40e6885b02a20ad40a488a90286211c40f8469030609fc41e829502ca1bcc187427f835a09cc2e288b683f306b40d481ab1cb239e473e827d108e0a4c45b4165866a0c0c0d681a903560a5474e8e611cfa09fc0fc8164852706b40d48870829306b40d481ab056e0ad432282928047085424f8149042e008c24c84a70356150c62f82e71035127e28a8217095606b424c84a70356092c2e68671063a059c15a8543093e317a28ac7a901421ffa289c1ad03521416146828b095318f4084c1690639008e45b81ad004606a40d580130ce20b2c0a4831d10e21fdc41e881f0212059c42380f1056a0a5c24f8db6884b1c7c8184335866a083c2124149835a0522252c4a505920b8440144a5905e0b3c3ff449f893e20bc168883c893f0b8c164885a80eb046403a44978b7a17c2214cd8f0486384a212c335084a10a410883ee8917474c17844818cbe4742228c0ad0195113e2a79198889b15b48079010865b0634331832c88970b0c16d8802886f06ac1404317831a0c5a214c335085208441078461086e109429d820d014a1eec3d887cb0a9e0b7481387a6886f02943e24429866a083c3db84278142202a212c0c50aca4092211c5830439108628481c887ff06b424c84a7035609cc10b8e171cfa17240f485431db90fde0f68e12866b1fec053882482a3054419a43e78abe082a1f2c6450c7a0ba490b82b887bf10642078f38878f06442a7832e87873b1481043a189ae12dc27b43118cbe34fc188439d85b228c21a5c185030606044844335835a06ac30682bc865f198c833432d8d3a0c5a195c4bf06710ca61bb8ee0863f19b487943139aa60dbc6aa430186e20df477542ff8cda141c2f642cd838e2db20fec55103f90a8e33391a48503346c69c42678a122db20fec1b103f9078e2ec829083a3065433582eb0639069e018876082b33cdc1de83bb1e45051e0c4831682233d74649410f9afe36641278da4821b06fc0e4410b83623f8a06fc2b5056e059c31d831c817719ac90340af882e17c204ec3e907e2013e05d83d2804b11248788334802b14242f8400b802a002c0ac8497094a151400580150b060562010c3472061006e3318572802b0274005846b083a013c10f8025003600841948015065e222c21d843911221f844398fed1082174405785bd08be203420d8889030a03bc0a385f109de1414446884b20a21ee41ec8885021a0afc3308d8c815f222c194832b11261974057888d0a0a0e541eb83e500ca22143dc80ad031e3d42057c88b1126197410f8fed1082212c2318329065a0cbc816884f101a088417f88330b4a21a204ec00b013a0f84230854102b2042c230800b013a))) (q (q (ReplayFast.packedGroup 6 0x11cc0b78471076e0e6458c8aa116ae04e485889bc827311cc238846f16a6035c55086410c9e062c2e285eb063e13bc0598b54810704e404141e988de11cc23a81e9169504e609b846f08ea0e3c60940838272035c320864f010617bc47c408381060dac09c817b0c8211bc239816f0c9e17bc8588b228107190409c864f08e611bc04182230e790c8e06b87b6844704e406b817b0c8205bc32785ef227604ea041c08302721904237864f08ea088c36b8b508447020c09c8cc70dfa04dc06b864108de193c238847507260e2400285eb195e12cc456822316c614341cd83ad1965088e19185ad0ef21dfc35c873906921102041c139026e19043278083072617aa041c1370726020a0f4c47308ea1b72041c139198e1bf406b847308ea001425985ad0ef619fc27880830dba04dc237847303d2034c49441e9826e01947cd40838272331c25986fd01ae16b43bd867f09e215a409b846f08ea020c1f74139827205ec0b78417027504e620980d708de11cc09c8b23082e0dac5de81e9000a1a043988bfa83d30e4c09b41398b8a104c2058cb7026e035c320846f08e6193c23a88f90be64344657841f12c62a8c21f83930f1104de09c864f026e19041fe85ef02f605bc09f81e901ae11bc23981310a662c8c35a8383198e10545ed82230f690e0e09b81e901ae1ad426090a50f56001c388804b219600143248383082a2f0a1fec40b026e07a401780d70a66105c20986b501ae32dc1fe8bbd0d221a9c5eb43fd8a5214bc32441e983d22eb420b81e9175a2de429980d7183e1d0420a919d17f507a65bc853301de07a41fe840b0d2e1eec60f43fd96f204dc09881e907fa00145fd802d01de14cc06b8c0d0f4a036c80087510d46120c38f846483d32de40168533026e04c406b8409181a2f5c352868f0e6a14a40f445af8e8245ba1fec0d717f612d41be9001181a102c34b8c1f0f522fa209ccb7901ae1ef42d2813907fa1ad45c443fd96f2130406b841508122dcc5cc80390b1a036c2d783fd083e2e3c1c1878c8b5f035c23784710e461de42d7861108c504e60bd864108de11cc0b7864f06d61dcc5c4841502721cf6591873d0bd51dce19887728f7b2e9c2098b890f7a1dce1b687728f7b1ec45bc478d800a1a043c647bb97d22eb45fd812b0f511ee6017878c8f6f1e244af479b95c610ec4c3478981ae11bc2398a8d08762a3a39ec46f08ea42d2299c46f08ea0dac1bf90b5000904de0bd864108de11cc0b7864f17061e6c07781370a660dac59183750be61e2463e45338f362e0c5f7873d0a651ec606b86b48a6700bc06b87b118f214cc34886a708122e146434533805e111c2998c268f6b0e3400247b181ae130c8008c8708161a5c64a87a918b91e6e3cd8bb68f5700bc65e479b82f605bc09f8bef01ae105c20a879b18f20dac35a47a9897e1ea23cdc64108de11cc32785ef16451d4606b85290d1a1a4433e86a70eb22f5c3a88bc28ee70dac3b980050f122e3c1bd8cae8f07330c3ac44d3805e134c84c477386d60de43c144d39f3a111e0178be083d3111c5e940d789a6035c64a81e918ea09845f741e989a61e6c62e80d7192a2fbc1328bb701ce1ec411e817b0c9e1ed41488237094607a43d58c9083d3134c5f7877303d230fa3dac1c30f611dce26980d7192a2fbc1328bb70f36317411e817b0c9e0a9483a83f50522128c3b947b189a6035c64a8bef04ca03e23d3c01d03c1035e269879b18ba08f40bd864f0b3a1ec406b81b105221c3411a87a717de189c1528c3f0f6a132c0f48c908f6b190432785f3185d1ec6269879b18ba08f426384170f6230bc31387a68f63193c84f89b48f371e6c12684d317dd1e5e1ba87968f37134c5db84d30f362fba3d6c00d20d91e6e127841709a632523ccc8c1052a231238fcc0d083e2f4a269c7990f5a134c38f8bd3081a30343cd823d02f61904239816f0c9e17bc20f841517f60db458e87a3027e2de409889be8f4700fc0438c4e89a71e643d6871f04b630e42698415198e130c01e836d06721c0c34a852f03822e9a3cdc79b0f4631c23ccc71f01ae131c205823d02f611cc0b78475082e1e9c09d86270f323fbc0e287b5179a2eb45e18b730482107c09883750f622ed23dac71f01ae105c3cc81c50f4e189c0b7817b0276131c205823d08e609641218c0d17a62de45f4873d083e0dd43d8cc2f0a1226723cccbaf04b22f7a38fc23d02f6193c0d882910e3e1eb420587b104b2090407c8bcd176a167411b841300322ef43cc84c3007a2f0c1b687650eb11ec6327817b03620a4438f87ad081608f46068bad025a090c5f4859d046e00642098bfb0f621e643da47b18e3e2eb43d6823d0f4e189c327817b03620a441218be908262fec01d816f0276190400285f30d022ae48c78ca1042e488c60c47ad8f5a307c12e8bac8f5b096412d8bda8e3f193c20b86410bde193c0bd81b10522105c3cd840d0f5a1ec4606871f0f6e2e7a38fc4170f362fa460f825717ea08f483a82a517ca039c11b84a315720bac90d871e8f6f05ec0b78475024e04fc86887b598020db43ac91eb088d1ec611e825b04a631c46549075054a31640f48d090f5f18a487547ad81de03e23d4c2511ff11e9e3d387a9176e094c5dc47a984b2097c63a47a797de2eb412a8bf48f4b30345c28bac8f3311cc23a87988f47) (ReplayFast.packedGroup 6 0x3b941b68eea912f0dcc1bc8ee0912b18cc820478d87121e32437c83910de26b2406c279101a09da365c37d0d9514be1ba852e91230624448400986e60022427c2d5109d1fee0bc87fa8343081c0d045bb8aca16ea1d2c55d07490e2e1c5920291270e3c3d2408580fe01ec0428427004d05f60d8817c91231544869400989660022446c2dd2395152e8a3854a84c3097c1308dbe9117024404a838284ff09dc13f82789113103422c488785160a440d685e0910b102422c4883931e25f44a89033131522061ba8ee08b27164c57d47938f2621f643e8965052a25d243ec299053629ca43dca6f052a0a6c4b647958f2a002c85d487981d604da43bc01d029e314a43ac991087a2bda439c949087a28da437c43d166921b60c5898890d30ef41dc8d74907320e421c843f135120e641c89988fe31fc409c486784ee0bb411d485b812e0eba245c48b05f505f602a817c90b313943fb485783ce34d242ac82113c60b744f8484ba1b6212a429c2cf13c5214616182db13f9213e16182db13c1213670b81e71cf90ade15d814d0d4a0ada425cbf103ce3102424c9870ffe26423a1c3970e851d0613f8740880b0bec17b82292055047608e8404908f026c0a782f6908b0c1c09b4843805e428202fc05f02320da2211c4231be121061358c2e907f317c0f581ef1c0120f60f981f51c5120ee34b82f6907310ec5834827893e009c071813a9047149c0ee42d19046209c4fd82d1142920de68f81f31aad20d60f98ee6906707b46ff482f83b61f44238482d9d0607b46fa482b82321792160c823058120a626e85e4904f0b0c16e8a06904b0f944a6482385b60b9c1678ad48d8f2e2c36387da903f207c4d1482185aa0b841718a148b43168413941258bae049240fcae905322afa40ec01d03b510162028430903713142a24819897e130c80d8e56902f0af430387e69027131c1fe85cc90230a544fb480f8fca424a406c22905ed1f8e2eb87e29013193431f85ee8c17181c30585fc900b040401348039dce355c1b88eec85570aac23848018a3a15b23ffc4391319150e2568542855b149c15647fda20e272a3fdc0e90d491836306910a8fa3005c3e847f9800a0da2156c2ad03b914ce33885328fef00141b3462182fa0e6a30ec61d0c4106860d0816b225a126c1cd42519c4a38141288d828feb011401347d39c461f4c6de44fb9f0e13ea3c9ca830f2626423f8d05f0bbe123a3f7c8f1117e0a6447747eb8fd638cc1b98e388fd70de41b68e428fd3062c46247e78c16123a3f2c131025a345a310c62102711f868bc8dda86cb13941b245e18bc2177424741e183c21f7e251823a8a4b149409c47d7882617c23e9c24d1d511f4600e812485570aac09b479b8f362b923a0c741026d1f3e17389968f7f04c43df464f80be193a3e6cd4f06f63b4a3e5c091018d1f2650882cf15a11f1e529829912b1089e01b82268f8b1f1477d83731ded1f161b683791e051f0e88c90e71ada0dbc6b847c1814e029446c41b7896606da151c7b70c8a0a8a3dfc12d1a211ef68d38d4e8f7706c402a831f050a12b424747b78b7e1ed6333862a8eff1ed43bf8a088f6b0b7416d8a228f63096486547a99dbe09946db47a5899a438a3cac5a702f51e361e983ee8f1313342a246cb8d9640e23bfc2e715d5089e25a82268ef309747184773954a08d408d87308eaf171466f47518136009a3a0c0e902491cf657a829915891cc60f1829109ba142a38fc4c119c5126624c84308e2347ac22046fd8e6e110236bc5d722711ae62fd80f88d4b0c7c11b46a38d4607cc0f38e9085670acc0f046a39c8a07b46fd4697829e053401346818bde174c11b465788722a02327c42d1551186604b83b28c130c2408b8136848f091c30c8d84874b0e94304920107a5042611482e9021119261748fb481830304105464183fe1152316c3c91fdd17fe02e8059026d16be0258377025200b403845ad812a04da299c5d90bd9141e2e285068a372c44586853d164d13d62eb85f289e313c4098812b1b0513c668f812d1a150016002862c89cb00142ff44ad800a146a23ac0051d9111ce002912288e300148ae446f800a48fa232c0050fd10ff600291d4876f00148c6439b800a3cfa1ccc00522650e0e0028f6e869300147cf4323800a13d218fc00520ad088e0028aac83d300147aa417d800a13920bdc005095905be0028f5a81c700140714139800a195a09bc00502f903e62d385ee81af0014316836481071674651400581061904327800506da04e420f80f901ae102c2f7840d026e0e4c0bd846f08e605bc18f40d7826e0e4c0f48bcd0c82193c20b85ef01ae11bc239913b164507a609b839302f611bc239816f01de07a4111831f82762c8a111c5c521f60c8a0f4c083066203bc20d40f981f2020c002836d0272107c0f480d7044616bc60f4223810600141b687b083d3102c1118c0c800b020c0f4800506f20c7c1118c00863f335c09b42238f62020a0f4c475026e0e4c2378c128273020c1b681e90272088c041836d01ae1ad4603422381060cc41a2836d026e035c6938bd90d6a07043ab41e981ae1904239864f08ea2a6c5898795026e021c0f4413981060db423784730272088c777831f02f605bc858431f81ae11cc548422381060db409c80d708e62a44320864f0f2904e604180d702f6)) (q (ReplayFast.packedGroup 6 0x1522103c2070f95213e349800700e11fe627f85b68f8f2a646e047bba11209823d0c0e510e90d662ef83588f1b19bc27a41d78cbe473a05ec0bd03ad1e261758a74834305cc0d045bb818a16ea3b9c59d0ee517462e888888ea3174444245e593ce09822bcc7c714a911ce8d98d2085930b8442782c913f50d5e0078c8a86ab24f409c426385c20b545074223a46e1eea080c22322b2151c23082230ff20404083854704c63f640b5816902ce08341f784150e3a0d5c2bc84730f1a19343d083548af3109c2aa8ad288e7151c33583050e3a1d442f2810920850d5e11182630a8e08341f7871d08aa235c36f91bf06ab24a40528eee84c7151c1318f9106aa11841f74355870e3d0410e42638a8e11843fc822304c6010c3c4857902021474551426387de1fe4111826300f60e2421389bf1009098e13183ef0ff2088c1ca8aa906aa0d5c38e819f043a0c2c23984270dbe053c402426387de1fe41118427158e098c139803f0712039c01389bf843a07047a08565013226fa216c42d026d29ee15881388ff309e411145e58c361792111c8f90a8e1fe405d82228ff31ea438e85470ff2088a4f3d0ef04951fe61068fd90496059c1fa8c4f1f9e003c84042238f521c742a3824b07ea039c87787a304c6131466e82231f9e18f40b890d504391eee7dd839521521fe22f2c39507de0f3c1aa85e484c707240dcc1b90439088e66e91410f1e1c7421382390f76088c0b9826290a7213c4298a7a91ab029c45cc0a511a91ea613088f88ef3186445c922a84c7279c10e426184c2095e56182570ef2361212bc25704aa3642130c7a904c238941318d828f4f18f43d34ad387de2b461c383d295970fd491e4ac780f606ec08f8148958b063c8974ac384b2094c12d8dcc8ea3109c3a88394951b070c7f881be848f091c47c4a198386447202fc05f027d21ce1c78a8c86b30d6421743e590e60f9450c843b128125b6095896c957f0e047d24aa3884e0e0455183ee956f004488d4233860e08ca534cb41087e26c22cfc4e70b3d01ae017806a94cf3bfc78383711ac925664ac8a6714d125b64b6807092eb05c44ba4ab58c66402a10dc21b1dfd2ac6018803b1a152ab63958f6b21ed2aa61e8839495432a841ca495f86f60dd4757494587aa257a439c873087e10e44a24aa38bb60f4a32ec65d0cc22daa2edc0bf0bb52a862568a0102712a7e2ab83ec953703a42374a059862281207dc55101f51d461f7835707a20f243a84a73950629cc526896511222a9a3f8c63d0c8a19343f84a9987723712364c6c90fb51e9e322864d0ca21fc230cc51d0c3108d611a82368567025415942b18a4e0ac43d3846e92eb174422c4761806201243b0485190a22b2c50548a9a02a2bc200cc8a9002e00644ba489f913e2152548c919014228aa189c313123929065208afd05ce283a520c2dd05b62902547c29515851f3e3e78ac2937b26f447c4a6f895618aa4decafb052a2b1a306c2f704d218322d6c0910b591f3e14a8af08447088c4de47c18f823f1a2d0c7cf0b4224fa3e7c2db0f9d1e663cc87ee86530d841b1849b18c10c4e0508a2e86030ca4180831290f729bc43d8987052e2ac2502c3cd026d184e32f86128b430b744a640c38242030a1afc5a10dbd030e061835e938f02844b9cadf14250ca677283291aa122e6049813690fb23e44e3829b15f521d67e78d0510b51ffe43a843f0ffd212643d887d117210fc21c829512e51e6e3cd8849087e21d24c2c5870391219e4d3903112a9171e43382788b6f16dc2e3848e918308ec2d18ab691033a7c70c824f1dd11b7e13986df04f1209646088811aa10f964398a1c858b0f944128997058a2612452ca0511492a3620a813c951310042158844950f188c2a34a819ef63ed24f4d12913d129de230854694a703a411b4a4f8aca0fba511c37f1acd017e02f8394942b010c2bd4675832a19d418e464f8c9e0f4a504c23d05f5281e18d82ad0271280e0b58fae93ef137c3fb453f84d214fa4f8cdfd03da393a0ebc1d7041527a688e83611d9e139c14849e799ba450410549e18aca26fe062820a83e31f940f884f0937b412c24744a9885e12a421848d79fb2059c46b45e5827213942f249bb8bc20a3234ec69d1c0526d629c89ce931f148c293816e8b6316c443781ef1c4526368868aee93170c6c18c82ad013e455c7a1813905120aaa4bcc0e9047525d60a980048dfb1bf437f45b183ea21ba2d5c5b1090616aa4b6ccd101e92016083880492bf3fbc1ca493d8406457a477c53b20123eaa46cc6f10ed622da460c37b06da354a45cc439087e258a45bc5390add1ea63d48e16915703a411c486f9c2e07cc76e483990de20e2452c8ab15a60b4c581486f86d621ba087c10f114a09341328e7a916b3a2478a48a991520d9a41fd1b9107d22ce33e81ce91630e74456ca7f13ca0b7c54c439d873a2bcc1728a0a873b0b5c1ce48ab940a284a454c60f09c91a163428b2290f312447ff40e981d221e23e4ca030f91217e337885e878b27a44f889e713da0f144f248a79c9a09643f048a5a22a380a451cdbb1c42093475347e18fc20eec1de8dd0914312b445048458a420eb211ac0eb01d2211411a48a18b7a482a292d14d07f914862908524913f208444ec2e705b62a2241cc8391615226e0739190913310242184897912e) (ReplayFast.packedGroup 6 0x4c477147f18fe210ba573c16b02ee04ea060c01d001e074c0604ae3861e1caa039c225025201ca088c41f02212b66260802f15b101ce7bf80728113015c1c2808895bf0dec2944a779c2a07cc76881ef14ed2b362c18ad4959704c40394ac38bb230b253bcf7b1d5929be011866709fa1404537479f8c7a1e7a4f7c46b08d22cca342c57f0f1e27ba327c1770c9d01de2c18a770b061a1403b83f094fb308456f4779814228fa342c5830a8e1314265858300ee17c44fd40778b061334262849101a6083c0e481b100aa01dc1ec8395151a151c8478ac31fdd01de859846114fa42cc06980d507d6020426281c90362015410784cb0be2017c2488acb00ee43dc0b8804f0d0a1de2565c081099613142f8805f16462b0e2f18474953720e405383e4951f029c5074a7d8b06151c7bc805f099a132c26284910be2034c10781c914e61eb40df840d08c23dac2458b2294e717c43d44077841e01da538c2871535299e0c78f4a94b715fc40d412587320492529d05905720dd41bd83bb1e3528e620b8014942b070c4c24a0d913e40524ffc9e91f4927ae28e8c888f4f1ad477f84c10f4d26361c38fa8906b20d470c4965a28e0a342ce848e86ab41f41aa40b18162407a00dd19f0035227600d900f202521b64368aed031226b2436c19110d9221657689ad05362a4a43bc299053629c2437d0c315bd21a609e81971429031e2c18ba080a30144063485586f6215242bc43d147121561b68d6e9077160c53b483180864762239c47303de215a3cac98d0a7a1e52285cad30a1634aa40cc1cb107d01be0378fd5192519e633c896503122a0a40bcfdb2412118a400c4c906851fa62a891b68f4f389c73391951ab51e865618b0305ce284a3cac53b1601180610c860114f919e60c5819112b9195e419837f0501181e3d38409085d180602f821914e61e144ae8a49031615aa2f2cb2f207e29822dbd223168e14e45a2450b86ea390a167c5d718590b0e16789ff05862832167c2cf05b62b3224ec2b902561f82036c06d1a95122e10c83d9072a1e3c1b443c5a25a34cc23843b187520f4a1bec4e506cd0b061bd83791a550ae6434889c83c31ba47688e57049a37820d6d12b04f1050640c8140835331cc7b4419383520184013410d9d6a3ca47938e6d036e3b9a066c1f51a41025e04b83b081730a045fb837d106502de1358816812b025407482af03c101de1cd81c880bf06b4011805f02ee02dc05c8549019a3f9a02fc0d303261aa4304805f027a040c0c9813f035a008c03b810d0432083c15c83d90916131440042b9827e04f408182b90046132c40042b9804604f40818105057217c42808800857320c491e4155843229da02fc13d082e083c10a81ad027a04140c9813f02261aa43049103021a086415c83d907c6005402f86790f2a48f202fc015027a041447c87bb002a04f435487a11fb643bc24e805f09de05542d8883b04a639320aac155160d0ae61078215027a04140d681930d52182403b810d04320ae483a850b0be2201c27787b504960b042db83dd08b60f1441f845502aa292c53f87e9152916de10a813d020a0ae410c8193035a01dc30086a90c12083c28588070f6a0b0483a85f1049613bc10782150432181a285c50b15950ae61078215035a04f40828193027e044c3548609220618040868127043217942f88807101213bc0e189f70f6a0ae4119866f0b6e2154303c9eb202a195a2dbc82110de181c26985b7202a2bac29c8ae68c0f440412d8a668bcb04f4082820f03261aa430481ad00ee086441882b90c0e179447c48318a1643ba3caca53229a08ca3bac6a306da2fda0d6c0d3035a11848a7821505f516de52d8b20835b453c0d643e985022fdc1b886a2835b085417d86290359076612e88f8835b04f4081821505e20bec1078831057e04340c9821901a218241f483d9035a06ac072857b03b2122c277850309fe16dc2b3879513822bdc3ba8af1151e23e23bacf9515e1122e02f8885039106b630482f1060e04dc17d848b035a294c2b684a308be0eb21f4c2f1060e04dc08a8f590c120bec15f8ae307d21dd43ab88090cce117c3fd83d31972122a3bac6030eea142c2bd887708aa07641e9915b0ac207242db84ef160e2706771815913823932583c8a915ed115e22b885a95ef28ac59f8aed0fd22982429cd2306fe38e241dcaf105aa23e2105c72b041627848b0415582aa3c321e3c3c71661134e7178efd1ac6134c734406380c620ea164c2c910a504360698873027a3e2403b8fd30922132408b820f02192b96419828106ee1a8a285c49d092a142c0864ae393ee2b7e39581c895870b7416d8a468fbf0a943ef91128b5312cc2d444b1896e12cc2588e5694fb2a143c28aa68caf195c53e49eb949a2a0c55387e913d528760538a1c9003151466e880090673a64561883295ab133466e4ad386fe0dcc6924ac383e63a62554c55109f1296e50e8a5b15ca1fa62a88ace83f307e43f44a9983f22a640c389089547115441f4a9983f21fa44c8489d9ada0eec6b444fb9f4a13ea199c4b50665226e44d823290ab227442a47e9831e1fa2352c2dd208108ce11986a494eb0f842a349fb8c5204024f3ccf3127d26fe3548a030135235e233846b08da2d2a445c17d037d222614b8aba910b13ac1ca487594fe3e5454947cb9116))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c28a44cb8cce16f4356432994d22c3a184c3c90651002e02a84c50bd2179c27e84ad0016150a183d0f71ed63fba05bc0b705ed0c1631190ea84af095c1ba836d1ab5095e77b837b1ab9069e0d38dcb03e636120d3c3051a22224c0d387c7044f01dc55041a7860a34440d38dc9044e1e946e080d30c31089e0d38dc9060a34446c28db706d607046c984d703ce36745668dc116fe089c12b856909963372182cd85060a160c56a81e71b390c162c181a71b923704543854d0a8e184436541a7860a131455081c7038637043e381a6860b104c0e38d110386364c02483051b0a15345c08db6860b071c688858106d6070c6c980491b0a0c142a684c109de14b41ba8dc30e2e36dc09e827904c200340988ad912ce430c42186c3083a1ce49198444860b01541b583751b86137c8e685e70bd222820d3cd111b260dec6c284c31a2201240d381311b6d0b96053899885bf0b7c71881f31e310b7e0f781f51cad08fe129823f04aa36020bcc17905ca29b416f8a7885cb0b9416b8aba82f327cc4ef82d913f105b64a180a1118d053e2be8a00818f09f40e7406b8ab6293a02ac06b00aa06c40e4858b00d619540638179060e190c0b683090ca20c142f98409082610cc09d8b2308c2034c69d88a5156e125411d827705f6053a26cca21212a28fa20fc375083e2672035c655018e13240e38343001a19440bc84090866430c209858b00aa1eec3ea806b1752306c5fe8b7d0b1a13641ba879080d7071c87080c70b161954209840909920d0c006865102f210cc86187bb0faa015402480c900d62efc1ba875919864772035c055038e031c32a90e10826102426483430f76162c006865102f210cc86187d5064e012479e80c9034604ac06d806b0d1a1a44347867b243a1a9c35f808d18ce1c7c12c887f18a91f565e48c09199a33e409583750982099442747bb818e00a45ca473d8e7a26e23d7c4bd0f551e4620f89828cab031c1c6838f179d162e20a80c686171eec32a89e6858f01e403e8026818f0c2c16387af1736031c18582c70f22303a185c58b018e2e44183830b0fb6212c1de8ceb0faa079c628484b806e015426b8ca08fb700dc02a84d7182a0ef465047af858e01945e7479183e633ea063c0d3018d1d1e83b83791865162e1638bce8abf25a402f9068858f1ebc5c8805506120c145f581c716ea0b1c881863b06f61a3440f867d1ea60e1c5fe87db0eb209f45b742c78f5e071c5ba8beb17220c24182850910960b1c1bd887a858f212c28487af038e2dd42af8beb0f222fc45c88037058e1d1c2c583bd0e3a3052163c307060a16fc098837b12fe261c16389a48b1708f460d8747097e162c7fd8f749097071c88147af8f2207cc0f7884b194d1e465c881c721c2157c064879116ea3de402a8049182a0ef41bd90c88f232e44183830906161ebc0f981e7191a31443ea81db19d600743ef879118d925b6016896c9307260c8664ac5869217ca0d4c0db03512a8628e8cd280df0ddc025806e953332e49048fcc951b14ec84346e9a2ae1b22087c10f03ce1a740f686e8819b0334696482388aa11c44119157040e04e250acf8904f1281e10c80b30a8d23d626a837309ed22ae3208832909b0eec42646818d021c7a427c0390e3e432c42786c2909b07cc72546d98afa0fc2340c6c10eb6099461e401f803e2c1a0bac17302e9091e29182468167188c059463b80622b7a158c63b0561193e1ba86d881130e243404041808202222afc1c71429081e326864e817f02fc8e341f9953211dc0fc405980b2081a05ec55f0179212610c87a68f93064423b900d00be2b123b9c4c70ee5183630682fa856f0c1c15b46c9860a281a158c6470561073e36481ce8ee3140c3b847bb82fe06040c188c48f4f01dc66e479784a62dfa36fcdff03d63a1a36ec5190acd180613b8fcb0b451536300854c8d030f2485146019b2201dc300461986f21f02300c60103ce33746d246018b0615366f081f31b21147e1208a7686bb0d74909420b95160a6c4cc405b8e56278402d820a89173fbc146411f823e0a2a216ce9d1a9e398476c87971da90cfe424879a85872a9c10c88f484eb017c501809100a1098e3868680848f080c8e0417582e205d4155421b885a04e20ccc66b0331053e13a8246829b35641278d3c816705340e180b2829b125c30f80b30c360864588820f036201540be80d304322a847f8848b0bc62a32059c0d3043202cc28f881b039102ce58986290046034c1618fcf02e205340a79171004e0cfc1ca8b1301a618a41618fcf02e245c40a7845f0c32086438e80230c3e186c29684ef0aaa0f6428480b3100a09e2059c461042a3f3c0a6814f060e0adc88e821b00be403410c88f904c61b740598b5e8437034c0b891710046009c19f846100be23e47778e2b0436096c42642c394e22c4c10c871d0c52008c2aa8f91009e13bc230852d00be08541078509201a0b0c2a6860106121b7a300c05f12d21eec30046df8a12035406888ab2479153610c871d0c521184069805f01920dac11e82790dbe105488e87a71c563bba161c54d0f9202cc1614b13870e29c606981c88333066418e487f90fe31fa15dc137057629c409c43b5847a0ed41304b11882a3de43d4c2790f512c1e247854101792c0e32686450c7a003400881248a2f19c428b4af78572) (ReplayFast.packedGroup 6 0x3d404641a9a3e20caa046c08f011a0dfc67e84c9005621642348f89182e2f54204812b04ca06a467a408d811a023c236846908d6119c18184af099233f422087330e6e1c143b1848507450c0e04783030657102467a4303811e47bc7c48bd482af03d40478859097e00dc222876d19fa33b40ab8cdb243e0c0c5d18cf506f647ca0abc85908d6119c1b68156860711b4234921f09be0f245d1836106f6100458a40f581ea0dac0478859060633041c0838d19b633f461484b30cfa1d7c47a430381ea0dac42c846d08d60c0c1958489071a0e3c66a8b9d00960d3c3858729071a47c42048cf089130cac1b5846d08d632b465d8393170e00ac025834f0e1e1a545c3852f18ed0dc60f98bf886570e041c38cba86070c0c1c080f506d611b4235846708821ccc382839f196230d40f68c448607216407a836b08d6119c1818cad08821ccc39191f10812333a181c36b08d6119c19941eb8812302a07ac859006e11140f580f5006e0dac047885906561be433e8303077a33f466d839306e22e8a181c46b08ce0b3c1ec83d510fe100459a42cf88da11a423591fb165507ae07a836b10b212fc181808f08da11a41c382cf19fa07ac67342cf90b200dc22241eb877a0f242298b2c81eb0dac42c803723e6023c67a88570df219f407a8ccf070e111467840f586d630a41b88cf107262e5a047c0f5011e07ac28e80770a8907ae236846704320f5c1f08b2f014a2482047c58310b2023c16784bf01ea0dac18181ea811f133407a836b10b20e041c6808f15421432047c38d070213341b5846d08d211ac233870919aa023422087330e6a1c143bd808f074631242448ce50c2216a2384c4cd1a7611b4235870918520d3c0258b9c8e131c2c39b91f68a1b11ac2338ce719960cce3888c28859f03d41b5846d08d601dc1678393070e2e1c656804b069e1c24389857f19ba3e44622808f19610b3e07a846d059e0f542f88a35014e2cc2167c467059e17c43bc8930859f03d4236846704320f642a388d7059e2d42113c46b08ce0de422090f1066503d603b822701ea1cb442c87a7081a20c465a91f10e4e1c4c047850d188920c642c8831044d1e9e4188bba844f1cb41138859196200dc2228ce70afe07ae7bc87a7193e07ac62540f58e5a089c42c80f50066213c658844588d6119c222484f90b2089c39680f509661db47bd8c9903de2fe2286c58319b903d62868ce70afe32047bc825d01ea327a286c831011a32ec236846921d6296c308850d07461c5463b875b04ba16aa418c4bf0ed91cb642c872d106203bc266846b1a764764008884f182215fc52d90eb24421c743338c970d5a04f42788bed0b8e09744b1484f84ca1c7c2c186c10eb6151c30885aa906313347c48bd1175615fc66e81e717651cb6266885908d6119c69d88310e5a2dc42048bcb06fe47b2396c22723b2133469d8409099a2164234886b109e3da44b3872d23f23012427c4b3181609941bf812b109d259e2348f690e5a1c9c35586c50e2633bc882808f17e634045f1486b80522e5a3b6c3b910d6479a37ecf7d185111161bc81578dfa0caa07ac46b08ce055c09684450eda03d24b0c66f0d5923661f580f308f60d9242ccc1d03ce315c42c8d071143160c3d3487f88d2119c59c80a5125521de01b885690b307cc60e4857897631a21b8c46d08d6012c1b8834e9057077437484710936128c08b882a90ab455454a853d155d212e1de8e22908b43fc71e482f9aee07d46af4397872e0ad2413ce6f00e1208e411837910a9208e411837506e635aa411ca231e39088e1ea83870712088a409c6f50d99120646c84808b2b165409c4421810e10823fbc0051f511fc629c900a8fcf32740258d2e883f34b47228d8f1c9e04ac20f46af938e4602128c1ed03e635fa126c2510d5e15341268a768d5f093c35742a1828a0a823edc8571295015602a8ac48fab015441147cb80aa25e215dc0550575086e02a821a8b5b01542d647c780aa1fc23ddc05513150d5602a835486fb01541be43c580aa0f1204ac05501291e9602a882e8f2301543e5474180aa29ea39cc0551409006602a801885630154158471780aa2a22365c05513ed1afe02a898e81d30154074452180aa1482353c0551089149602a852485570154155469180aa1d02347c05510b11a3602a88268c3b015430e467b80aa1fda32ac05510250d9602a83648c43015431045ff80aa17fa06bc05501ad001602a800489cb015427244ad80aa12b223ac05508e911c602a847088df0154237446580aa11921fec05507f90ede02a83b6873701541cd465180aa3d621c1c05507050d2602a8348863f015418f41e980aa07a20bdc05502f505be02a816e81c70154071413980aa04e209bc055026d10161b786a285ff090412c8db11b560dbc6d64231848209646d841c584b615320c1c0a1143d02a69208fed0462060c0548651038a04f2118c23103070bfc165818284633fb411882ff2482017c21385c10ca21384202848f0a46412c0e286a88ca30bfc16592410bb2017c2fa81b8880b015427087e702dd0bfe17f8671248217640e185f285ff176484f840483071764920805f05fe06e20bfc18b02fe28aa0c0c1810306262402f89048c87258414a896e8c3321dc559458b8be6140435c455b80aa16b4413454380aa04f403e88268a2b)) (q (ReplayFast.packedGroup 6 0x2ac34f80cb09de050e14c885f13e901d602f88db0cde050c5058075031a289c1ae83e107b63a3c2c38a17144a19142f883b70826208c108806513aa1e741d1cffd00410d76516805f11b6050c505818d08c228c429c82cb86de0b7431991b68287017c46d82cb042e083415f8a2d13aa0d7451882eb08ba27f40a18a2886e30d742308a3086df14e4352435d9f6a08344ea8551186e1dbc3ae8539057e196c83d845b1451075e51780758bae3a3c516835d14560dc43a986f500be236c03a834506de289440585d70cc60c34366885103ae199c30185950d59075e0c681d714610dc602f88db200e28aa1b7c18d0cc602b42a78f4486bb065c632840d1ec10c5e518805f11b60c5c378876b06ba13bc45b435d80be236c18b86ed0eba28c42f885a511190d4e40c903e869f059c1e04341832a2a5a123c6c1090e1d6c686400b80160f741a0400b869e0864123800b09b6083c36e883e869f085410c855d07960f3c40d834e8017085400583eb07960f3c1a7400b8c7e193410c800b0bde15da1a7c55d09b618fc10c834f22ce200426480130d710d3e06983dd0aba136c31f864d00be0d3c2c591690652294c40f8ee2869f06ac21b882d07d204c43ee4341841e0d021a6c41310110d0610c84db0ace148c36e883f0432194c10a875710110cee81a8616866b15f409c433386660dec1bc8d7886673c9c1bf8d6c85830b0442943318c8a175c1be432b964645a489390f8864b2c3c5a08439166d0b4e4af9044856b0ad41bd83751b9d0b3e017916c80a30f3402841c584b2071215acd1306da3452150c289026d089e0cb860884470e340e4422182be119400e81eb01d1080e2dd8fcd1e8108067788eed1aae193c6de41eb8402076a0d4c3cf06c1058e0fb83350a81057e101915682af2bec4ca843b15f10226044875480a7014c83c40d7898e0ff4247408f898e137c621408d847a1ad2044c08d0112023c0d4803708da11a4235836d01ae0fec1fc800709061d941a740d783520224047836d006e11b423587250e521c1c37f878106990236044808f011a102c11381a91796035c0ab836d172e33c41c982a0811302340b1822108fa102c23d822703520cc423683c908ae03cc00284e506ca022411183e1150e057c5e58b9719ea04ac1de89a682bf02341108163079203cc23d847d08ae00141b283e1150e089c0d481eb17aa0ef422d815e83d702341108163079203cc23d847d08ae00141b283e109ca2a1c1b58089035247948f783bd1745023e046840b044e06a401b8bc1011e333c0f58cd4811f06a41138bc1011e058c110808d05420f541f0839313d62e3466d91ef077a0b3c66742a1856a0882047c22108b606a40b1836b044211f41bc808f06063354046815f077a0c1466d41638442116c0d4815f07720ef46768221011a188c53a830506820ad20afc221035218dc236846902be058c3188b2d07b60f541ee82b51676245c1bc837b1fad088611082d3054108862348467044228ec2368b4f07b20cac59c42d384420c9404642a188d2119c236822106662d3a110c46706a611ac59a833b011a169431a863106ba102c8168f6b15b62b0422f8b4305a618543c586e30542088454985c516810d76233835308da2cbc2358b3508a60f249098b4086a7029c19d434186f2339a19dc08d08da11ac2338a37146620542058a3f0b82484c611835d079225d2199c1a908d2119c59c8b1f07720ef467683c906da336a195c0a3125506a60d4832a80171894253800b24410cae04683711982188c2a383710b063302181c3c900ae236215ac46d08d2116c50d8b1516120f740518910844f105c04641eb86f212d48fa91e28353104c046415786de1bf42c840f581e611ec09c40d788d6119c095837506a611b423591e0811f0dac1bd836d173a2e341e484df08ae035a046c85901ea023425c808f006e0ef419d876d02ae3384233822719e2161c0d4845b16160fc41bd80d3172d06a6236846916122cb41b683c9199d055e0478859011a12e41de876d01ea055c0d4840d178906a62348453059e2c241e4840d06da2f020abc859011a023c0d483bd059e07ac22d815683d711a42338b3907b648920d4c3bd08d2119c0d48453167a118459c41a9806e12e41de8f750eda1bfc3ad85ab04ba3202047c08f081206a2047c08f011a07ac0f98c0483d706a404680f508d6119c04582b508b60fac1d38303166a11ac233845f03d50c0e1f583a5242643743f987c70682126215ac46d08d211ac23382b513de2d4c5a483db0a762d5215ac08b08da11a415a830321ba26da181c46901160c0c1ee90dd135623240518946856b0cac20a82b503e62eaa15ac46d08d207cc06d8bff0daa0ad45bb8f6718210cae20a8bcb025a3212181c46908ce484c5b141eb96ba28dc29b80a316b2086449241a997f207cc046408f90b202341dd846d073e1c54047872923e232d416783bb08d2055c230845b07b6489459e415788d211ac23391ff1669023e236839f0e2a1ca48f881f303d5023604781571982023466d81a917460ad467e84c906050ad6235846706e60cca0d4c08f011a336c236846b08ce0dd40258711069d023604781571982022c6768859011a2e8c18184c919fa305c15a86bd0e4606a215ac035011e216415a8c8e8607023c0ab8d3b1981023604781571982) (ReplayFast.packedGroup 6 0x43e230828302320f8c2d283e108b6043a141c40b0861080e0ea821c83c316e43b841ad835a0f8c0b6831709e207cc40741ad832e42a2087c06923ae05b40878153814223ca087c0f105c2043c050891e821f043c359865b0142246a087c0a1122d012e24d849317cd00a630783488027161c172838d09920d0c008800d21c63e24087820308ee19bc09e80130826118410a834d081217bc28b85d3066206b411980290096078468c851a809721543f288bf014224ea014c24d10aa0802009c10f040619bc1c684c90686004c27e86b90946012c0e1802880970e3426483430026002c54f4029871a132487183430026043c101866f09fa1ae42518f89027a0b94008800f001a104c40385ef0d5a0e64581833105060fb4230845b0336083c0688409075e04dc295815302ea0abc13f8261113e21540d3842d083e3c1402580288507043c101866f071a13241a1800d0bde0cc48718f89027a2c0c403839900261ae42518011001e13bc1ee830b08c211f422d828307a604dc274815304fe278415b8233057e0e9c126839f05520dc21d3c30b10f634641b887ef0553028c1d3428384060f7406290de846f40544ab801b1389012e025823684070e341f8820f071a0fac1f8800b021e13f42648343001a080c1b3804f0826115410a805f05ca004c00890e31f120a0c64b817b0ba6171c140882d0d460dd443d4283a1c63e2414182bf142a227a141c2830f360a0441686a3202a1f941ba899e8407080c08742839f4240543ca4203871a132427e84090996175c1a18013242610cc04581710ea2118a087c38d09920d0c0078be7244206948a184dd09be043c10183f1013a035406882150766423402f8413068600347c48277142a1a4430e880c8407102410183dd071a13245f3821501a2035408784dd034a0a0c1a18013001e14542098a151f1209dc006869108c22032101c38d0992043c5f384df1f120fb415483c121be080c2098fca87830aa41c683ed09922f9c27089e121bd0aa6264838d021e2f9c7da82e90cee0bbc1a4845b0c1d09461288d8f03ce368a087c38d09922f9c26e914324420b941a18011001e3e2420983c1042a08341f881df1f6a19dc154810f11f10f061c684c917ce137c8a1922105ca0d0c00783e708c20e3426482e524420f341e0439f873e23ea1e6c343001e083c0ef83cc87cf0fc404e820f0766115422f83cd85f620fa1e0d0df09920e341a1800f07e20fb45f384df24423d0422d83b287771f6c51043a793c627444f6818d00350e7e47b88f311e2239429b80fa805300a44174371952a29fc00d8a4a85cb0dc41c684c90686004c17285550afe43ac342909f0b4e1474230809c86e30e34264834300260b942aa800d09be430c5f385d702f643aa172c57f0e3908de095837501de096409e82e512d9013602683750f061812074c0e9046e125487142a982720aa42324369a1c61244610435d84d243ba1a2c57912e62b245548592865b15e4564856b0b250c9e12d851e8533281c543801505310c5e2308a74860f08740e183e686073fbc21583068533151c143ca8713f508be117904b0ee10a0e219842f02422632109c1f30845002620481c71126061c1418d3b099e075c1438e1f1c463884109808b0012386a143c8931a7612bc13281f31de2036c0538c2a8507104c14181d70382071c14381f31c3d0a1e2f88d3b071e12e4193858d03e638846f38b0f111e135c1b98e1b01163ddc70e83bf0a1e41341cf4283838e224c0c38ef11de6104c0eb84b30d02388a109ce2307763872003d0cb0d86001c38d41d783ae3bd4450851083af07cc71241cd87120c0a0c3cd8303e636f40f388a11b3505fe143823482c30a9412641459ee20da4273848a823f086421385b90b96144a065c38f044502b60dd811e80eb05140e686ba80d3058450580ad128601d45168069019627d414c81470de61d3c23b817f1f5505865178671015a250c034843b144e175c21f85f30a12285a0a1c60b1f85032e0348477015a250c0bf8075145a28bc21d843f144e285c7d28f6b20c646fc64b834507e628a45128a310bf2153c824917f02c21d22056ca2f015201a451780ad141619c40ca820d0196285c21c8a270d5a31942088f608197021c28484210d523f0c31040ad80d201d402f847707e227d40a18a2f00ea28b40568a170a12125c18b4075842e01d45128a0b019602b6056806881970f5c50b4075941628bc33680690b0e01d406584f5144e10ec42e894313ea050e8ac829513c9032e0348a17015b10e451381d7087e250a03ac21911b601a4505866508a20194517885d13ea282c0348f8d0dde1b6c2c3866d09ea289c5d2828280d328bc515832d0b0e086446d83e1142e0f6c5128075128601a40c3879d0d321c6405684611462032c505821313aa00843c68a26819701d44a1865f0286032a196ca2f14560cb41f1866f06ba289c356878d07ba13f420586d686bb0f8c50b8075087a250a196ca2b145e28b446d832d142e142403a894306e2282c33784f510be289c4fa8299028e1bbc36d9071043e125c518854716da279451c85390fa50cb62308a3100ea250c1b88a0b0cde0d744ea83a713ea0a640a3832d087a1bb45128a270eba15942eb86ad027245242d285f711623f021d3d13d087a289a1aec075128601a41b88a0b0cc6))) (q (q (ReplayFast.packedGroup 6 0x7341e5846f08c20be413b835108261dd21c8c2171f6a19dc0ca813b02262b9c1a78651027a017c2138341010e071c28d807d041a15b415687df0d1e33fc0f982ff88261faa07acfb505f2065409d834f027a017c33b8341197246240e687fb057a191407a83510fd60bfc0a9435180be1f0219bc8970f81036e01e804183e61a7201ece57007a071c2358ef50812105479c854d01b608ea01ec1c71e52010479d8379007a034c2f88225814a245201ecf2906f2395c01e8141066e1bec33f81c120ee39d2020ce57010e01040e38f3a80830104794803d02820dac1a884d7038239d2020cef501a60dac02083911e623cec23588f50ebe1d9c33e86c5044a15340e08e750eb20f7a235c4bd235d11a63df87bc88cf017c10c87fc88cb017c10c83450d0d0fee2eb867122690bf627e83fa85c308640a9c2e111aa054a126c3190439090e126824304b60bf2228c9b513950fde46688d1118615d445e42278d52280c11343f5864e0fdc34e429187ea0a42227c4a310521482067cd370a9501460678050870b12cc64940558baa015201bc1ff0f7500ce01b8032837b12840de4369870a0da20d4c4e3035107ae04881ea859f189c4204175807a0b3a0b3c16702e902560b98094880f0a5c0444125824a04e21e2c3c5026d02560b38094868f06ac3c8430d84520a2a0b0c16104c10bf6122825d1b01090e2a68a7704860932173cc210e56261214fc2ff0fd5061605280a711c1037644a91b6811303744d9844f13120b742278989011240544d641818a72154490c416d85ce061429c87f10c663af2044c16d080e01a422882fd061a0d1c4d783dd134e153c06e89b30cb6060480f8acf0dd613bc4d8866f08b626ac2fc829f011216942e785ea88a3037416e89b281bb11844d68347135e113c4c4866300d241cc06e86f2889f08540b64445814201a2203c21513110e8e2de8014868f085c2c3834713622db442e8406868f0d1c4d689891f1a1bcc3a78989068e26b43328219118e063423c434793620f842c383db13321e344d489890422269c1a3895510ce0e8c39080650da6042e08589848747086446383db0dee0e8c4d344438aa206240a3832f0de610961b98424888304ac0c3443d90660dcc3514439843210cc18944378d6e2bc2094c281105a04a4128443380261f5a066c0cd03e607bc6b1400587920fac22b80f308fa11ec0028364883f097412d8d8e883b12d43a341fd8156063433186cd00361bac2778f9703fa07221facfe50bba0fd2208ca55230623e2203cab30c32190a200c94b0536284a0dec491093606f44dd43fd864e44021fdc5d90a0205ea1fcc037006a00ac69143f387e6071c05740538266014a1f9cf3d038e00dc3eb803287cf0bec1ad4033806a00cc6c340759f2e1b8c03a43e585d2067a1e6c5b50aae05ba1e0c58307da0c5c1f743b3874e22842d843a7905a0e7e2c181010a8d0a8e2df8a6f05450a7e32f9205053d0e660d2900486e33a1c0f786de86db104c1a6435b871e438c2678415038e0d3613c8a7281fb03f4073923c8693300c38f4237846e40e2198c1a7230a09641218e06865b22d40fa81ef1ca50a0e03c868c847704b43d842398982096c85c8ad8846f1c0c34a863a83330db42038fbd2189030603b858308c20fc2059c01d018208e204ec509158501de10c80b30c52187c31180770be204040cc86ad041e034c277805f10921184806879b07ca0b6c11b813108e501de23080770a3a086405992210c3e12b428c849b020218a40cc823b0bc629f404e407780ee08642a2423b841e017c80682190a5a0cb2080c23b02021f040808623050617c411d862900be06642308329232e136435b8a1c8203188c14185f10b0618a4059810085cb2a742278aa685c322e403442838b020a0a143c7c90696283a141c28301660a0c14385090507187c30d8349098a2f9c2c0846107e20a0c02f84750bae2a6a11dc4610b060dac1f8805f04760dac15bc329014e136211dc23b0026118430f836b0c52188c356858107e2017c0cc80d307ca1ffc16d87cc8507002c36c423b8c4617c210dc583053106b625e8ee681eb0f5407a415d86d6430c412414d829a347a001c15d0436000c1c083170712105c3f081ac82bb000c22d83d502b9086e001845b07aa08ec0aec15d10b6470c19e847b043508ee001838907020c5c1ad83d5131a11dc1b5823b01de000c1c481ac847703bc6a3841d1c9a1274221873b0d8a2e4c7714203807a2ac201dc03b007243d2087c40b1ed5000e20583e3084e043c2e587c7085e1934322847b24260a0c0bb81711f4a100c08e83e108c2000c420823b05763ed4101400388160f8c909800306250aa6050891c8007043c205841707aa0c5c15480e500060942157cd8703e63752001c033083a11dc18b8413082e08f41b580031a8e2fdc35a83390df21c8c03690c1077a384a036c3bd1c9d000e001812b07260a02001c36b08861cec39b86ab0d2a1bfc00080031a8e0e4c79e807100d9000e001803301ed000e0018339236101b679e864b00d90aa6205810f047a105c209831708ee10741b582a90726393424e87e10d6a110c8d8873b0d56319a154cd471c9a1f8411e836b0d6a46c4865812d1dc5043e205841324260a0c08c83e31f4a118422d83d503ca0eb408782a9014a445a154c3171dc5) (ReplayFast.packedGroup 6 0x4262c3802907de131c06b80c3004e023c201821d1e8216ec27f84e8818700a415f802701ae161c24784ef0212055c5af811d03f24064378876b018615ba08ec029091e035c2c38b5f004e055c15f84ef041e2564806801a821300a406b848f1ddd037e77780c38a762d7a014c417005101b61f18474805300a403684c701ae161c014808f244e012c05bc40b0f8d01b623e80028053104c013802900c7189c17d402981ae131c16782bf004e123c0e38587011e070c182802905da01b4913804b137602dc10780d501a2011403181370fa2077c15e85f706221dd440f40b781ae131c2c3922703860b3c02589bb060a0afc013848f038e023c18580b72202416441282b505a612f406c823a816f009c24781c70b0e035c2d284ef103e11040bd89a080db0bb406b8027038e161c04781c307c6109c86f804500c602dc0ea81e080c705c40b980628053189c17b8027891e071c2c380d7098e08542138305041a01b408480df004e3ed433b819d082e104c22d82f9005216e45f387710006113c0fe40278b0e08541f7841701ae123c013838d03e1009e10a8427038e035c2c3808f098e070c11581ab018604742b184030ee201142ed83b1004d06ae1828215084e131c16c83cd0b72155c0d5883e879b042406b80df041a0c140f281dd107d0b6606f806d041a0c1410a848f038e161c06b824d0f4a04a4494822f8142252a115c48f01ae07c659180d7098e2f9c26e858702120e640d280df00da023c84688c100520c6c1384149894616640f840df8212083406b8587098e037c18d82e90732173432a859b0a4a0f2c8168fc881bf004c084820d042a109c0e384c701ae161c0e18fb507e20fbc11581ab1f72037c8028489045e05c40a480450d2d08ae323855d0aae07c62ce909a8357083422a81cb042a161c7da83f107de123c06b808f09de2b440b58177063a196431e843512b224a47af8b5e8213189c06b8587011e0854036866b084e3f647da816b07e20fbc3fc8499089e102c25440bf9f3a14ba036c0bf00da189c05f806d042a06ac2c3820d060a109c7ec8fb502d60fbc3fc8aa3093102fe1c681aa80db085421384c701ae161c0e1806d00960fc44dd82cf1f6901b626380d70b0e070c10a842703e2071c047806d1f6a14141f7859d185e08ac2ab8ac7084e02fc3fa406d86d6131c06b85870386085421381f1041a0c1424781c7011e0b3c4dd828d05160794326823d0212011425280bf08ee102c0fe809902522fdc14086a304a2022435a864f00d907f60fe849d062507f604480a507ed02fe1f780bf08c507c624489bb0a0a09bc0f241ab898e035c2c381c3042a109c047848f009626ec1678fb522d102de26384ff016d05ee0bd8451089a26520bdc633139e2654228861282f307c4234415b985e079423640d78b0e035c0e3830502b605be14081311059056e27e85e70bd206ac35f858a8237265c0b6893e81af123c28480d702360854277820f02b616f40bc89970fb225442ba897d0c16002c0b741798b7a06440a1817905aa1da20adc9930b7a27340a1c2dd2029046e06b84770a120fc206bc50901ae046c0a1821507e1050e284848f01ae046c4e287ed057e13f40e385e7098e13bc4c8817b041e002c4ab816f0bee050c0ad898082f727144c886630fda232c0fe86cd12ae1bc4242876b116e27220bcc9cd0036256a08dc11b0a120fb410a875682370f7421384c70c4e17141e6814305f1035e08d85c5095e128c06b80c9094e3ed427e85090bce123c26384ef02f605e44b5848112b905e625784c70bce142427e80d70192128c0bd81c3095a1afc2538fb50942123c27784b5031a0a5416c81790036153c4a785bb12e105ee0118a9f02f512d62478fb501ae24fc0518088895f008c27e85e70bd2162a16cc663052a15cc4bd877705b2204a06bc4a11f6a008c27e81c30a12179c2f4848f098e1714257896501ae002c3cc44af860a1afc41f44ad8d7e131c398887102e2412c3b944a789423ed427e81c30a12123c2e285e7098e25dc398887112ca05c43b986bf2095128618285b082370c142d884fd038614242f384c709421cc4438896502e2046c35f904b0b8a2a92250c48f138a13bc2508215041e26443c9900d12ae16fc2a885a10c5e2722250c48f1292028446544998aba2b42188c48f0b4a11ac41281870256261c18889a488831104235448f838e105c09e448b9ab61ebc77e448984da30ba0ccced91d3a3b4c76a81991c2d12162d9816302f511d648e8b4515e242dc1ea8b30818f34c46b380c71a8111b64dd8968807700ec6c3446b860a20da1efc005104906b626181ac8183180c17680c10f6d0e4628085c2854716fc151809d018102c64c380b112fd0d4602b837c86830b24301889e8567199c53787b28123024404c83d2839b061c685863b1af9001e25e812b000e4592089c3251f7e0ca207ac527056503a610b8fb5150219dc573813d0682065402f8cbf041a0f7c32480f5082603a4121815281eb3ed40ca83410cee2a0410b813d038e08341ef82eb0c9232fc22d8113039a03d444b83508227017c0ca834f02762b9c32881130cee2a0410b8cbf027a071c21383411f6a08341ef864905d601f42b682ad0fbe1a3c0a983910fa60a7c3e043df80be32fc1f6813d069e07a42138ae70a8604ec08987d50136)) (q (ReplayFast.packedGroup 6 0x341a18ee28097011c015847701a60c0420a840900ee142c0f982008043011c01583e307ba034c010866f08660302010c2150056083c1ee8af10096008416d80688097012c02f83dd042a1a1c1f189fe8097017c044802b041e08541ee8219168a298c598844315e1011e10783e3042a0f7402f80c3009604944f4898d002e077c0238687074d011e1f180c300960f740cd81250fee025c4c6804713d2296c009804d00560854069805f019201d472682b9157204c4421412587c6030c0258a5b002600ac1ee80d3024a294c07283e8824b0f8c061804b14b6004c01580d3024a43f40f98802824b0f8c06180030096296c009802b041e08541ee80d300be1cbc3438a1900420fa415f886503b9030e337801300560f8c1ee80d300ee000c4038961076e41640f9910081831e34058c8231f860eda03ac013016100ae10a83e3041e00ac52c83dd160a154c05a80c304322c34570805f0a3601a483982db0dd63e5c03a903f15ae072c1d38b0f0182082a061c219161a2b84331805f011206244488571233246dc55e81b1161e082c15f886305462b72015c155005501de10c80770a8d00ae1f1805f024a268c06180d315ee0f8c092802b01a60f7410a804b01ca0eb422e81290c1a20fa015c0c3024a0f8c1ee80d3039244a4015813102de039415c40c3824a083c1f1821507ba034c10c8013039206c4894812f00562c9429d84150fc900ae064802b08c2030a015cef31aae3bb471184b7005601ba097c05f0432261c4cd89a112a6458c546412588660f740698125057203941404125824a0f8c02f80a702622502026c141009a351a095c85f0bb2000c84e412587ba10cc771812181ca20b2079c0f308ae0ebc8c4833d026e005c00e8124823b213479a41098846084c225402180be022410c8a63166e2bc45a28b310312198c34491510041006e5af815700362562080c1310539035e10c8a4505b62c02063c40f030d031654182c30fd22932061c2190b6d02fe44b81c7104902de06a847d07e100161b58ee3000a200a058c0b106d60f7c77140b1820243aa047c4291c4501b60f987d300cf09641208db2808b12dc5e387b8806309e413b82e90b4500a602f8427018a156c4f0402785320fc2011c40111f1000e2058027098e035c2c38031009a01140148023011e1f1c21784310c7a1914326817102d205dc090800307de0e9424c83a91972201415d8270804f035c2c381c300624474022838d0052009c047848f09f625a4201900508c2102c218819902e2205c1644031809a009c24780d70b0e01b40ab8b5f125202c4117823d006201141c6836b038e035c2c3808f038613bc033812d0262472435a80c704da344a033c031008a0e34182836b038e035c2c3808f038613bc23581ad216e019c0d786b50d7a398c4598ee08163035c247806d0b0e009c0ab8045071a0c1401481c7038623e4058914b076502c65af815706d6252c16b84d30a763bba036c031008a0e34182836b0052009c24781c7098e035c0e1841708c201b4058846b030e06b409580b70b9a079443c859712c902de11e88630f560b1473040b180da118420b804500620e34182836b0052008c013848f038e131c06b81c302b608f443186b505a2399c234848a80db009c247804d01ae1abc022847b08b60f5406b841708c2102c058859d10521a9c1c683050052009c24781c70b0e13bc235818700da04ac2d08ed6816300a4013848f038e035c2c3808f038609c44b4889f0859013601880450052009c24780d70b0e070c277820f07c601345af89590aa2055c806801b065e094c23288f910c61724452404d808a0f8c1078029004e035c0e1911d08ca0eca018c417038e00c42358187005a04ac022838d060a0dac06b8587011e070c70c8e231bda12ec6238338806301141c6830506d600a40e380d70b0e023c0e180310162348c6c38e331bd601342058e36816313c40588d0b1a5a095425d9001081634a2058c20301621c0c19c84bb1b1e37c4722804d0816393a058c2030d561a5429481cd04aa2f5c2058dee8063389c7148e2f1a4200c425d80bf0671011606b85870052009c24781c7011e02dc022881f12d2172405884190f42095a058c0b7060a00a40e38179004e035c24780b7008a25a42e485a1091e009c05b80d7008a207c2c38029038e023c0614045808a035c2c384c717ce13740148027091e071c04781c3223a0a341dd821f08c20e642448863114a11a405880c38826095a058c0b1134902de02280d70b0e0c142638be709ba00a4013848f038e023c0e1846b016e0a342308399091208f44318441030e0b140168ed51dba385c1ba8006816f123c0e380d70b0e023c05b84411346104c41240b7891e071c23580d70b0e00a4013808f09de1c3420c8825134604bc5928ae9065e153c2a88b1714ba3d0454c85ba808b035c263804b0052008c2478587011e02da014c0d70b0e023c263848f00520114913804b016f02dc591404581ae070c061911d0052009c084820f08ca047408483d9004e161c06b84ef008a2bc41e38b44808b123c0e3846b023a04241ec820f01860e3418280d7098e0b3c15f80270b0e023c771841708ae03cc0728187008a405415e812b0fb20eac441411d81ae161c0e180c3223a0c140148027091e071c0478593082e189c2058fa10401) (ReplayFast.packedGroup 6 0x25e5fb8833083a0422040c07d032e0a0a03bc3e107b6085c33980650b0e084403b889700ae0d942c18073055a20b203bc583043201dc771890f160a2b8452c882d0dee072c19d40778b060482039c5830b6101be002891280bf2c3c10c8224809f135426b8e6a809b12dc3a14047861e3fba015c331047e061c12f82491c0900860108e11008e29dc702804d1a3a004c0158e08809b00840e38e10808f00840018e10805708dc0e18de48043160c0028547004213bc0348497055100860028583150e3de4139824b11a9006e2608348801722041bd814c800b002c02387850016011c02f802b011208640108b3f028e1bcc358801b15260b54002806901e20bd422f8b38801701340238005042a01dc00d802100be013c03790150f2602741498ac300160bf2037c2bf06821ed2015c07700563b8c1078455074d013600285bd009a0084023804f0f0a2d02026c04f008e01343c2821900422d92026c04f00de0f64023802100e6013429d86e501f6083c532404d80e6013c03783d9008e085400d802100be086429d82d50cf20132039c04f0f0a011a027c047042a006c010805f10fa013c80a406f8042011c00280770036017c194846711f214ec16a806f1e8e189c76e406f821e2c8a027c2db0045011e10a802122a6017c023808900be08540238219132624fc03984f8808f011c0c58215043244841ec8aff15e22bd429d9230808f001410a802100be199c2de80150d5a1e6a002c2150036017c0108047000a2214027801b042a2832027c047000a085400d802100be08644428795009e2bba023c005042a008402f8219008e21b403787850f2a2bcc5778ab51f5901be5768b430f0a2cfc7d080dc808f011c00282150739011e002821500360084023404d85ca2a0a023c8ad10e9001600d8219000a215410a802100be19e40238aab155e083c2b58a50808f001400d821910aa083c00d82150042017c33c82190192011c5418a85149215443f8404785ba40540624005842a01dc00d8047000a14f4171804c800b011c10a80770056034c10c806f0f2a3b8c1d3800501ca0f64575406f808e008410c806f0f0a2d9a037c2d5008e085403b801b0a76013617d8edc808f008402f8047009a0a6c16a90151391013602f8215004208643ca8afd1602265c0c5900b04322c042a8804c808f01bc14d821500422a3c037829b008d01be10a802100be01bc023899080e71544107895080df0b8c29e82150042017c10c9015138a01bc80691b680df017c2a8820f12ad01760e98354808f086410a8795014e013c508401b8036008402f82b7008e017c00d87e300422a6a025d11d1645006e02f8021042a403410c8a07009613bc284838700ba083c1d3806f1f4a20fc15f801a80bb0f64072804b070e14242778a0706d6085411e802100be086402e806f00e63e945af853b0056034c06481c300060ae47268e6f02823e02037c05f0042403410c8593159223bc343405d842a083c02581cb0a1213bc1ec805d07b20394503802b1dc50176010821900d22d1403783c715e1012e1ec8a07008e00ac010805f042a034406a820f14e2017402580e501023b8c1d982ed0556027c0918eee81030f6407280d300560fe45038d4706d608f401080c900e60ae472681af0d861a4c565407380d210dc5a0404b94e2017410780d501a208540238021074e11940dd814b0096008402e846507b2281c1b58047010200ac06980c9107e0a0441980731c9a115c150861c80e720fc11e8073237609443518269028901be57685e51f3241ca02ed22f008d012e42888a91681011e10a80210096011c10c8a3d004208640538b3e808f00840258a41008e017c8069153004246dc3f48633041e0dbc535404b808e012c02786b700be008480680470096013c165894d148e171410789dd0fd210fc00a877e809f08640a8805f0042403423c900b0e9618cc2a8875d009a0a3c10789d2809b083c52b404b8432013c50880a715dd011e023804b009a013e0a180d72029013610c87948097011c02f804b009a012c023805f087e168480a404d887e046a025c2190a72012c13385b68097011c107877f14be2bac44e8b2909de2db2023c02104323e82005c00b1fd100b613b8fcb103a1f7a015c0d30192004c0158a070702104c02580471de6355c7768ef5096604440378ef1005a031a023c02b140e004c209804b01a617c41ec802100be086410a820f008e2afc39e8ac90b2615e405a86610ae206c411140478042017c10c8eef16be055c4ac8ce90fd20afc16a82dd11f2011c3cf83450d063f72025c0d30056012c55f838101aa083c204843106b205c41cd8222809710cc010805f0432037a023c9cf16c22da2015c0130056125c06980d5041e0724010805f16461024556842f1ed610c42ef8171073500ae00980d3041e072401083eb077e017c10c80c90a8e104c20a84090be23cf4556802b0c82013c3268561065500ae57286a305021f9c419402181a6083c0238021005601340e48fa52352012c0df84910936181a025c05d113100ae023802b07c60f74069804a8043011c01583e307ba034c010804b904644a40e44021808e1f5c0258021042a017c209841500ea029c4b9407588c2203417d87a8809b0f8c02383dd225229c2025c02107c60f7410c804b06120d841b184910f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f120abc09b0955055604d84a482a3026c24f414d800a08720a5c005033d051e00288d2828b00144734143800a23aa09cc005124504d60028906825f00144984125800a23fa090c005124d047e002892e8237001447e4119800a2462089c005123904460028900821f001447440fd800a23b207dc005126d03de00288ba81e3001447040ef800a237a076c0051205037e002893481bb001446240db800a242206cc0051215035e00288dc81ab001447140d3800a0fb2068c00507dd031600289048187001449940b7800a2432058c005123d02ae002892c81370014213408f80ee0f841ed80750cde161c2f884130162030203bc07712c1019e3e98067011d026606688a108e501be060806e81170c847c2887681073bd41278ea880831a7402086e680ef000c3c64073800a0fc2037c18300dd015e00181c880a70f1411484708097104c20a8013069900d676d803500a63bec1de8f1511420dc201ac0531df600d402581a680a700d41b6404b8e8a38b201ac4171e2e38b42068f110b1a00d46b082391db500d676d835b1df600d41ad8efb065a0ee42c18f0b053202dc00283c10a3a014c39c40359c5a1cfc12d84171e2d006e2c38077003500b670881f31d99006e0258079005a161c2c18833068e160c2c3802d1066084422a82190036394c4268312803700b42c380570b06006c064825911f100b604580c3006a01cc0258079042202641a3802d0b12020c12188f88117030c02b804b0b0e0704055805f096600d42c18569021210f426b809d09e61d9c3b1808b0d8a1d6c20a84b30432109c2c18ae7069e094404d81d904ba1c7c61e82c704ee03b44f840ab806a160c06d4035806a01cc10b8756806b084406281cb042e026402b80750432019401a89bd20d210440c780ab14ce1a6434d8f970e9a270c0fd40c5818a030c02f40c58b06161c04e809f899e438a01ac07304220ab4137809f003701cc00d826f0069006e00d80990b060344062825081a3041402540c983e6377200dc0990b0e160c077801b106600d4062c2110059006e0e0858303e6079c01c80ef013208f402b8569096e031401e83970036135c73886011cb50316077803580e609ac11e81c10b0e015c02581270192160c2b481f3006a365c0628ddc8193160c01c81f301922ec406c8e73047603dc13e8483189903262c185691cbe3b34062c4d70099027e08f858716da017c2c481390b96012c2c1807905fe0d941be842b0792027c8718e4c813307040258075022e40841e1864d018a0c3404c81eb1f9a0f4c1f540c7832a20aa04cc1c100963f9403980c504d60f0c13d85870b0615a441981090d46026425886c6818b160c0e0804b204218f47f283c304f601cc03a808302121a8c04c81cf077e0faa04cc5870b06070402583c30879020e1528f7300fb0a9411040738382161c025858300e6045c0f183c300be0d6c03e407380e6105c025867500ae0d6c061805f0b0620fc10884550b1215f42c38075069e01f404c88f9114e020a04cc2710e820ac42cf842b08b24714231407d865a0de41b9883d1e3d01ce2c3834d0b0e160c41f804b0432109c02981350be216b407e82c680af012c2c182190186015c09a807300120e9c61a8ee3062501ce0258057026a086400481c7066d015e03a83eb0ab2012c10c842700ae031403e80730122127c09d4057818a012c2c18099001e16c4416907d1ec2015c2c4837c8133030c02580750432109c2c1807301920da4173849b01a205c40bb849f018e026477140d18b5a408a064cf610095031e3288324818b012c03c834700e7160c416404b80ea0864061804b00a641e402b8b23081a10c2025c0c3043208440e0821700ea019403980c500960afc2bc91810b26299c34d86f12026465a062c0c5043201cc0618211215601d42c188f9105a076c22a816707ca07a48888ee30651031610c8073018608440e08217215601d42c1823d018a20b481181db02c2189c0f240c5847a012c4b44073818608640e08ab700ea0314039823d04c2012c8ba40738186086410881c1042e01d403288f900e6017c5919197223a47142bc91810b26299c21f869b139e1bc418a40c5818609c401588f8813f01d404f811901860c9204fc09f0187161c03b409f827610e420d8195069e01d41f5832502263dac86e86450792116423188610b92160c17080838f9e16c203bc0771a76133c2f8407780ee01d410c86d907d617d46da80af15ce0f4c04184531f8619b402a85f10432109c04183a50bf5020e24b846280ef07041f980770b06025a03bc58300ea084410b885d07fe20e422a8ee316da0cfa03ac077082a01dc69d821907c2020c8888013099e125410b85f108fa11840f4807504fe0f9a041c21900ee084469d84cf09260f6c10b842708b6118428a8415075a0f9c1a78ae7101a00b404d4077818a030c2c38211013e08641f0807707b6109c2c180c7024e01f40cb827500f202042ad801d0266046408b8ecf0fd603240f781f30f8a020c06880d300da1cfa069cf271d6a2ec46ea40d184320612064c1c502a600b60168278818f03142c3809f04320f841ed90ab2046126c85180770432085c3578fa507c23f12062c0c30b0e0f8410b86730be617c46da87eb03de1d5c3e240c387c2030610c87c0813f0f8410c87c10b0602765fb83791065) (ReplayFast.packedGroup 6 0x4ac7bd820d00ee118420d835d08b6009c00b87ad05d200640ed8775037d009e437802705d207343d28cc4804f04cc0a94011838e17c42e2819d0cee071c2f881fd02563ed47bd80770826116c20b80e900220f5400480f302a6229c03484070142046a008c46114fa00448ba815300ce031400ec29f017d0046008801d17ba0544013813a81bb0d7c315400981ba07cc032800904360dac1c483931c36388426a884b0ef903761b5821b1c46019400490c50df619fc0e081c71cca0e8477940db8126028405540d9905a096412840d7a1ee072203cc5bb016d0036006801700f2062206ac1f7016d006e00d81e481a7006c2db40d1803606e2064c01b0cb9031600d851a8183006c4bb40b78036053205ac01b024102be00d811e8157006c06f40938036290a040c01b01a501ce00d807280eb006c068406f82aa0a2a01cc039190501460e2841f1cad0136013813c8037006c01ac0a50889006e00d804d07c201d401a9129130900d62c1804d00ea0f84060803515a60dfc1b981f31ae10136026811901dd0136026801b042201443a487531f2e1bd480982bf05b6160c06b8353028d01460268665032211e2026c2170036013409a80a50189013610b80c500a2029410b80db07c2030403a8211042e051405a8553006a161c2c18657039601340fd4051842e031400d847707d60294040821700a2021c0378749209202dc1d180d880df084410b81451f2e042a028c21701ba084410b814506d600d42b4847f0ebe19f406c80510e923e5c38c8fe30c7240c2028c217209202dc28380510125013621286d0803701bc2c3801b009a125c078404d809a035200dc0a5003501be053801b809a1114058821707ae161c060801b0afa160c4c2843901ce1cac05584eb0bc6066c0ab832309a22144313916a809b013410b80c507b601a481781ba80370f5c00d404d8a7a0f5c00d83d7018200d42c385830ad20dfc1998d2d082610540fc8d1704ca00e438f824700990146028821705f6161c24b405187c2085c0a582fb0c4e15f417883230c060f5c2c4821100de23e405781f108ae0af40f3831f130a01440bf8136815f10540658243054e079a037c2fb0c4e0f5c07282fb03e20e3c439866904220ab40cd816707c20f5c0a5898500b301642ff82a11115018682781f8806b15a4057806f00c226142c38583006a35e419983751e5e08442048aac806b00d42c3884d00c226142c188aa815f00d42c38583014a02bc03080c91de635e409880a701ed032601a858707ae213407280c8815f02bc2c38cbf0832038e2f8818c815f00d42c18587023a018405740c98b0e160c41940af930a161c1ca80af0155018601a85870b06019400d83d702ea03944194035820600d403080c10b0e160c00a82170eae0cb2030c36b003500d601a836b130a10e42c3858300c20f6c89480e280c300d41b583eb0b0e085c01a84390192208c1ed836b130a10e42c180ab00c213ac1b383d10bc6048c0cd814b026e03d405c40c9806a0324073c5870872160c071c7c303e6340a064c985015602a40c64035930a10e42c3858304221a84071857d0b12161c2c18f271ca61e5c5bf8035047a090412c883301920ab476680e703360a1411940e38422261421c85830b0e03041eb856903e607b46ff832d055a066c1818395104601ba04bc033012d02be1e4862d1ed61c5c23d858901a10026004808f873e20d202fc265030d002601f8415001100fe01f839f1aad00fe2968836805340e48788448804f009c0478028804f00a4013906b032e04fc1ed84151d9e017c2c3882280530414013906b032e04fc11381150052118401f8013218602bc33781e101c604ce0df815d05a6000c19382451089038e861819301c502be8618193034a429c05780e3952a2a2c8aa9058815f0e6458790c307fa057201fc029004e089c082906b015e105423d841711f22c3c41182c1001606a444d4029832e009c014813f022a034c20b8161213a17c42e9820707520662014c41508c2065c013813f022a280c0718105044e41ac0df847b0326034c20b81f1091a0f2c0ae910120b208cc1938854804f009c1c18075033e034a013c079004e01d40698133007e065c014402782e63ed4013810508c2443a014c1c1005205320fec4fd0baa17ca062c4450189024e2de81930565014604980508043008470941f9807a35ea0f8c193138105760ae882283d30ed412141e181ce098a0efc58703bd066e2c4833480330ba418d8319003102060cd87c9010207820f3c2850c41002e193800a832720ec002c583000906360c2810380d2028408940ff997e021c08180ff137e07240c983948233029c08c404b8096389a0bacd73071e047209cc433072902ae10890f681370f8422d83d502720afc06f811301e21e1c0554081831a03ba01dc20302ea00ea013c09b01010016002802683cb00141264185800a06120f0c005050d03e604d80f882a700140a941df800a0c1a0eec00521bd076600286ae80d7001403541b9800a06e20e9c09b10d1073e04d89ba80b3001402c41cd813620120dfc0050f8106ee0028a908363026c2e841ad81361a320d5c09b0bc1067e04d86ce833700141a54199813617f20c7c09b0b4d062604d857a830700148be417b800a233a0bcc09b0aad05a6002911682c3026c2a4415b800a)) (q (ReplayFast.packedGroup 6 0x19400c821b00f60dac0e081c7004e08f40e6911f0d6a02f401c80590099013e027838f00e5013e0138073009e01ec1b58005047a073435a838900ea2fdc0f78091009a0ba40af404f816e01cc03d81c1004e07341c4807500d602444f0403984d2073c0ec402780160e3c0058087001602240e3806500320dac11e81c107121ad4030804f0072009a030c12d1ba50106106804080bb083401b4041816e005e044805d017601b40e880c71fa201040028153010e3e2c65f805320ea005a02ec08900da036c020805d0ef204ba02ec03700ba06040b680f080bb198482980fa80b745640a9404180b6004400680a5010e3ed406580570082031c22a864903e1016e230806900b602840584041832600341d3804102120a0411b8bf680b73ed400880a1013500de02d80b7002200da02dc0b7006e016c02e806080db1424054808701ae04e202ec03700ba002c1fd843b13ae0284087405b801a016a030c067014224e202ec14313b2028c530405b8842002a02acb6d02a50146033843b016900fe0c98d2303e635b2018c19301c236ca016c2ef02a5002e0c68051001602dc03984610cde0bec17b8031072200b2018c00b006206340398077016e06fc0c9805b087900c6039818d001614043378461016e014417b802d00f20202016c05d03aa063a013c193055d00760618539015d002e013818d0ce206fc0c9800b17ee007401686ad0eea0dec1c58280805b06fc013800b003a064c5fb818d0ce217b405c88331b6a101200ec19300060272005c027003a014418c818d0ce206fc006800b000609bc0a9807d007e17cc0e4802d0bae0d42016c193112e1fac12081f3005a0dcc75f400b831a17c40e3801d00a2063428b86710bde174c1ae803f00aa1ab40138319002206fc10681670cf60fac88087d500160ba40a94027882a00760c68433032600340138003012e01840a98031004e000c0288319031a19c40df807d0be636d400e4061831a1714013403180a6009e0c6806100a20ba418c80e3037e064c0068027006244742ec81c70d960fa410686e880630184018841a804f0144013818d00c20ba418c80e30ce200340b8817301d6078c3e5846f012a128c0e3820d029e06fc0c983e880c3063407186710a02018425180f880c3014418c818d02a6090c00680610a2e08d2030c17703c63e1c20d4051832601440e3832d031a06fc1bc804d0be2027c02cc19300c101460df819300a20164066837b00c307bc0fa8e3a80b310cc0c64051831a10cc04c8051037d014e006805680a30dec023404d86b6011e0c9804b03e63bf2021c0f10aa213e4089403781fa02844ed4033801a0722014c82d04b60102012c3270105006e12c81a6802f0fd4416400f80a2388c02f8ef4801b003c41d801b0b4a003c0e0800d03fe00dc05b80270cee06747da8047055a059c3108f710022089c0ad400d8382006c007846108ee03a441f828100660dac00680b7040a211c0b7802917ee074c044400d801e067401981c101d205bc0e18017011200940068a03137e010c0d640338382006c2d2800f038617c40b78657009a268a015c1cd02a5006e00d80590066006c20b800f03fe02dc7da802b02a607040e180370036014c571805908c2018403681f3018a39541bb8e4680db395c1938ef480b320ec0074053801e011c18b8032808f003c0ff80b70cee06747da82ad02ce00ac3108c2506ae0d541ea80588067105c0204025801e25140b7906b0111005e0e08cbf002d006e00d8037004a064c02040258826000c00d8037001e11dc0748033008e064c135882d10662fdc128815306f204b44538024808f006c01b800f08c242cc41f4037801e07fc01b8fb5016d00de007846100560a9401b82f28037003c230801b21660704036813d09e20222015c1ff016e0ba401b401b82a6003c23090b30056070409e801b016e07fc00b401b827a0ba401b801782520222007c00f002e014c0ff80b7006e0a9402390f700360f441e782ab05121b22029c00f00e60e040748387071200140b780ff0111005e002883f001e00140ff80b721ee07042d880cd1f1603ca007c00501d201d403983bf1e8202dc0e181c101ce03d4007801b06360ab40b382e905d605f43108153002e07a47c583571956124c0d88462802f001403a83bf01d23d040e181c101ce03d4039800f016e059c15682eb01d22d6c231400f81d23d0405b800f002e0f4c048817302d605dc7fb81a11a863f6418e849300a619c4617401781d23d0407a800f029207040e18179099e0e52007c0e91e82070c07a80b7014e03941e9863f0c8e148c49e831d2136003c00b8195189e21948ad40e581ca0682073c2810d460e9c41980ef193a039c02040f581d208240f583d2805709c4015815281e704c4044402784ee009a074c0e9082e07040c98641025204f404440ef8006064c32b82811066135464e870f0cfa1a543af85af04a210646a384f681d3064c32081c30382195c0df80150319039e7ae838481cb14cc0c640df8a7202aa05fc38909d9029e130827902a5022604480a5814a019e07b80a7011100fe7e18003100d0066004803e802308340958011003217c406b841310460e540df40198256000c00c840d00623e1c013c24302a500660ce8677000642742e9850901020044026850101f220244038fb50026) (ReplayFast.packedGroup 5 0x1ac03d801f035602fa01dc1c700a90096012829b111100964cb829512f500061b58019011e00f40008760804302640128021046e00ea048c26702a5005e0fb801680030004425408d81ba054a03ec23d00f9020e11e82908103033c0a94037847a02cc01b407b82c600da00fc01f006d01e605e803680ef00042784075847a0302039c16502a501c611e855e80df08f40bd406d806e08b40a9406ba23e054a034c23d02d101960ea803680c709a40a940618002386a02fc10702a501660008d8e809f0004729404d800238ea025c0011c2d011e0008e22808b0004702403f800237c201ec0011bcd00ee0008de880730004696402f8002395a014c26f02a500960008e308047000471740218002012a007c00f007600cc0438009001e05ec0508022801f099c01981c1010e02dc03f800901c609ac00781d880370004729803d004206dc6f8400f845a06f403785cb003d000600d80450026000401f800b06d60132000c193001e01640178025047a00a40a081af0d861c04027804700020e1c04083c920720562000c02903e601640178025047a05040d786c10dc200040e1803880b3011c2f88184809f0114001804503e6006c0149059005e009411e8141035e1b0c3498701009e070c0988826809f3b9c81c8ef4809b02340124047805201140e1800303e60004012823d005e05040d786c10dc21cfc01ccee71d6a39b413e8100804b054c023803903260092023c01b09de00ca01cc0010486000c01c4025882e009201dc49705f5009600081f300490006000802980260112000c03b02a6064c0228003000200a201dc00100160dac11e86b500630164023402985be096c2d840279fb21e7c457400f8036014a000c04500060004134800f06320c6c03e800104d2054c0c98028801f0004022853f001e00042dd826905f6118403a400f83ba0112003c5090015000600d80530016086c000800b06d61ad40f9800e8003064c026800b06d6006c01d8141035e1b0c2c28693006236e422380710002070c003400180023652003c01b1b72050401d804d035e1b0c349836b00e21b043ad8585000e0004013404d838a017c6eb4045803600ca003c01b00763c9c0038dd28063006c01f4027808a153200dc00b00ca006401381530062006c12d8417043601940f981f88063009c01881530016019400c87a3082e0c9a018c00b00ca00640138153009a0c6c18c82590482086c06c807d0061013600580650032009c0a980630389006e129801a807308c44514027804e04140138415009e11840e081c7004e08f4005836b04360b3401c8fb504d209bc35a80d3021900e600580b7059a))) (q (q (ReplayFast.packedGroup 4 0x14e47fa800b06d6003400281c9001204b401f804f0036135c3be80cb0061008602a80fa803f0154055401b80b200a4031801a80330154097400f8002017405080550ef21a2c04940018032000423088211412007c00181c7038600840254001800a0064007812701aa007c0098003038e070c0a0813d1406002c28185090002008c08b8887010601940ef402380e202844088a12803f002c007808700650066007805b0015003e06a8019001e004c00181c70386064c0058509003e00ac41b400f8032003c005800d0392002400fc06f01421002007c019032617c424b8d490016003c00f803700ea009429c82e3004500de410804a803f0354068887103c6015c2ce803700fe055200cc0d50016003400f801900e6004c001802a803f0034005801f04361184035803b00e6004c00180388057023c0eb803d20721be47a990bd0055007e005801f00320dac01d80d5001a072402b803d0026075c024808f20721be47a981b5090e4672015c38700c1007e002806b001600ec06a800d00e6140c00184ff009a01dc0ec806d0056007c3cf805f010100ae031806d015a007c015407780ee0222026c0130073034c017c03f0072013411b802e80e7003401d81c880d70244005403b8076002c00481d90016086c0e381c101aa01b4039808500f2) (ReplayFast.packedGroup 3 0xd40338297001610ec006806907f60492006c001006a003488e80190305006e0008035025e044400cc0071a89005e093801380820002007c00100120dac0c9800d0006011c01e800f039214c429a81a30366004c2d8882d106a0c6418d807d0116163c022400f8012015c0eb40038002000c002c0110319000e000800500ba003c27780130006071c0e18019000e007c00e80c90016005c00d80df01f50076002801f00321de400e401f805e011a00dc0a1000a05bc0e58f5f01250066000802d0cd6009c3c4808c801f000402e800f0032006c24b80430155006e000805d001e000400c800b002e062c00f85510042)) (q (ReplayFast.packedGroup 1 0x44338800709ea005c02880ae800700040028001001600d4001800900ba004c0068053002a003c07640038016005c01a800300ce0a5c00d80010006) (ReplayFast.packedGroup 0 0x1a800301560004001800b006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26617 : (runProg 6 (evenMask 217) (s26617,get4 s26617 0) p26617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h44 h60 h78 h82 h84 h86 h88 h92 h102 h104 h106 h110
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4136 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1158 88),(R Z5134 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),(R Z6200 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3152 127),(R Z7200 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4582 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1364,Z5536,Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R Z6463 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7428 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u106 Z495 106),Z4834,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5751,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2688 84),Z6706,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3639,Z7697,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z760 15),Z4998,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1845 104),(R Z5982 u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u88 Z2898 88),(R Z7040 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4188 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1236,(R (R Z5155 u60 60) u78 78),Z1236,Z1236⟩,⟨(R u44 Z2192 44),Z6234,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u110 Z3219 110),(R (R Z7235 u82 82) u92 92),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u22 (R u6 Z261 6) 22),(R Z4688 u60 60),(R u22 (R u6 Z261 6) 22),(R u22 (R u6 Z261 6) 22)⟩,⟨Z1470,Z5572,Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z6512,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3403,(R Z7569 u92 92),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z556 79),Z4879,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5783,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6753 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3688,Z7742,Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5018,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1896,Z6022,Z1896,Z1896⟩,⟨(R u113 Z2956 113),Z7076,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4436 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1290,(R Z5189 u78 78),Z1290,Z1290⟩,⟨(R (R u44 (R Z2263 u42 42) 44) u60 60),Z6306,(R (R u44 (R Z2263 u42 42) 44) u60 60),(R (R u44 (R Z2263 u42 42) 44) u60 60)⟩,⟨(R u127 Z3251 127),(R Z7259 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4738,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1501,(R Z5621 u102 102),Z1501,Z1501⟩,⟨(R u49 Z2550 49),Z6563,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,Z7604,Z3493,Z3493⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4911 u78 78),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u106 Z1758 106),(R (R Z5812 u60 60) u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2800 u102 102),Z6808,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3738⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z5049 u60 60),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1990,Z6135,Z1990,Z1990⟩,⟨(R u106 Z3005 106),Z7118,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4520 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1306,(R Z5477 u102 102),Z1306,Z1306⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6410,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u63 Z3272 63),(R Z7332 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z429,(R (R Z4766 u60 60) u78 78),Z429,Z429⟩,⟨(R u22 Z1517 22),(R Z5708 u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2624 113),Z6607,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3585,(R Z7643 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z732 15),(R Z4970 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,(R Z5862 u60 60),Z1812,Z1812⟩,⟨(R u127 Z2849 127),Z6836,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨(R Z1074 u86 86),(R Z5103 u78 78),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2073 104),(R Z6174 u82 82),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3062 127),Z7172,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4086 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4152 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1168,(R Z5138 u78 78),Z1168,Z1168⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z6210 u82 82),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u127 Z3164 127),(R Z7217 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z189,(R Z4604 u102 102),Z189,Z189⟩,⟨Z1387,Z5541,Z1387,Z1387⟩,⟨(R u49 Z2518 49),(R Z6482 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3341,Z7442,Z3341,Z3341⟩⟩,⟨⟨(R Z506 u78 78),Z4855,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5756 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2693 84),Z6712,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3645,Z7706,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z764 15),(R Z5003 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1851 104),Z5992,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7044 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3868⟩⟩,⟨⟨⟨Z35,Z4348,Z35,Z35⟩,⟨Z1262,(R (R Z5160 u78 78) u102 102),Z1262,Z1262⟩,⟨Z2215,Z6250,Z2215,Z2215⟩,⟨(R u110 Z3223 110),(R Z7239 u82 82),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u6 Z269 6),Z4706,(R u6 Z269 6),(R u6 Z269 6)⟩,⟨Z1480,(R Z5582 u60 60),Z1480,Z1480⟩,⟨(R u113 Z2537 113),Z6532,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7576 u92 92),Z3418,Z3418⟩⟩,⟨⟨Z579,(R Z4892 u60 60),Z579,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5788 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6758 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,Z7768,Z3703,Z3703⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5023 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,(R Z6102 u82 82),Z1913,Z1913⟩,⟨(R (R Z2986 u42 42) u60 60),Z7096,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩,Z3994⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4470,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1294,Z5420,Z1294,Z1294⟩,⟨(R (R u44 (R Z2268 u42 42) 44) u60 60),Z6315,(R (R u44 (R Z2268 u42 42) 44) u60 60),(R (R u44 (R Z2268 u42 42) 44) u60 60)⟩,⟨(R u127 Z3255 127),(R Z7266 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z353,Z4746,Z353,Z353⟩,⟨(R u22 Z1505 22),(R Z5650 u60 60),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2570 113),Z6570,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,Z7620,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z631 15),(R Z4917 u78 78),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1782,Z5823,Z1782,Z1782⟩,⟨(R (R Z2804 u86 86) u102 102),Z6815,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3758⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5053,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 Z2004 104),Z6146,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u106 Z3010 106),Z7125,(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z4044 u60 60)⟩⟩,⟨⟨⟨Z159,Z4540,Z159,Z159⟩,⟨Z1320,(R Z5504 u60 60),Z1320,Z1320⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6438,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z7351,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4807,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1527,(R Z5715 u60 60),Z1527,Z1527⟩,⟨(R u113 Z2635 113),Z6620,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R Z7651 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),(R Z4977 u60 60),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R Z5871 u60 60),Z1817,Z1817⟩,⟨Z2859,Z6840,Z2859,Z2859⟩,Z3813⟩,⟨⟨(R u22 Z1083 22),(R Z5110 u78 78),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z6184 u82 82),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3108,(R Z7177 u82 82),Z3108,Z3108⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4168 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5145 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2172 106),(R Z6223 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3177,(R Z7224 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4616 u60 60) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1392 u92 92),(R Z5553 u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2525 113),(R Z6488 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3355,Z7459,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z531 15),Z4863,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1628 u24 24),(R Z5760 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),Z6737,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,Z7720,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z768 15),Z5008,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1860,Z5998,Z1860,Z1860⟩,⟨(R u49 Z2926 49),(R Z7052 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1274,(R (R Z5164 u78 78) u102 102),Z1274,Z1274⟩,⟨(R Z2237 u108 108),Z6272,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3235 63),(R Z7247 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4716 u60 60),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1491,Z5598,Z1491,Z1491⟩,⟨(R u49 Z2542 49),Z6539,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,Z7589,Z3456,Z3456⟩⟩,⟨⟨(R u44 Z585 44),(R Z4899 u60 60),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1712,(R (R Z5794 u60 60) u102 102),Z1712,Z1712⟩,⟨(R u22 Z2757 22),Z6769,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3724,Z7796,Z3724,Z3724⟩⟩,⟨⟨Z917,(R (R Z5027 u60 60) u102 102),Z917,Z917⟩,⟨(R Z1920 u102 102),Z6110,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2991 u42 42) u60 60),Z7104,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4492,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1298,Z5430,Z1298,Z1298⟩,⟨(R Z2319 u46 46),Z6342,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3259 127),(R Z7282 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4750,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u22 Z1509 22),Z5660,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2593 u82 82),Z6580,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3542,Z7632,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z660 79),Z4955,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R Z5833 u60 60),Z1788,Z1788⟩,⟨(R u63 Z2815 63),(R Z6819 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨Z1049,(R Z5088 u78 78),Z1049,Z1049⟩,⟨(R u104 Z2010 104),Z6159,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),Z7129,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4064⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4552,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5512 u102 102),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6448,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z7386,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z471,Z4815,Z471,Z471⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5723 u60 60) u102 102),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R Z2668 u60 60),Z6663,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3617,(R Z7676 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z747 79),Z4983,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,Z5959,Z1822,Z1822⟩,⟨(R (R Z2883 u24 24) u40 40),Z6854,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R u22 Z1094 22),(R Z5114 u78 78),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6190 u82 82),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7186 u82 82),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4180 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5151 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2182 106),(R Z6228 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3202 u46 46),(R (R Z7228 u82 82) u92 92),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4644 u60 60),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1400,(R Z5558 u102 102),Z1400,Z1400⟩,⟨(R u113 Z2529 113),Z6495,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,Z7486,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z545 79),(R Z4872 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u88 Z1646 88),Z5774,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2727 113),Z6747,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3680,Z7732,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z792 79),(R Z5012 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1873,Z6008,Z1873,Z1873⟩,⟨(R u113 Z2943 113),Z7069,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4408,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1286,(R (R Z5181 u60 60) u78 78),Z1286,Z1286⟩,⟨(R u44 Z2247 44),Z6292,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3247 63),(R Z7254 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4732 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1496,(R Z5606 u60 60),Z1496,Z1496⟩,⟨(R u49 Z2546 49),Z6558,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,Z7597,Z3465,Z3465⟩⟩,⟨⟨(R Z613 u108 108),(R Z4906 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1736 u42 42),(R Z5807 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u22 Z2768 22),Z6791,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3730,Z7842,Z3730,Z3730⟩⟩,⟨⟨(R u84 Z948 84),(R Z5034 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u6 Z1931 6),Z6128,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u106 Z3001 106),(R Z7108 u92 92),(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4508 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1302,(R Z5464 u102 102),Z1302,Z1302⟩,⟨Z2347,Z6348,Z2347,Z2347⟩,⟨Z3264,Z7296,Z3264,Z3264⟩⟩,⟨⟨(R u1 Z414 1),(R Z4758 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,(R Z5670 u60 60),Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z6594,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7637 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z694 u46 46),(R Z4964 u60 60),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1799,Z5857,Z1799,Z1799⟩,⟨(R u127 Z2840 127),(R Z6828 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3771⟩,⟨⟨Z1069,(R Z5098 u78 78),Z1069,Z1069⟩,⟨(R u104 Z2063 104),Z6166,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3051 127),Z7144,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4078⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4572,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1340 u82 82) u92 92),Z5520,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6456 u92 92),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3316,Z7412,Z3316,Z3316⟩⟩,⟨⟨(R Z484 u42 42),(R Z4824 u60 60),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5741 u60 60),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2672 u20 20) u60 60),Z6670,(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3632,Z7691,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z752 79),(R Z4989 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z1832 44),(R Z5964 u82 82),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u104 Z2888 104),Z6881,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3842⟩,⟨⟨Z1141,(R Z5126 u78 78),Z1141,Z1141⟩,⟨(R Z2104 u42 42),(R Z6195 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3127 63),(R Z7192 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4142 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),(R Z5135 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2112 106),(R Z6202 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3154 127),(R Z7201 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z185,Z4588,Z185,Z185⟩,⟨Z1366,Z5538,Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R Z6470 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R Z7432 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z500 106),(R Z4836 u60 60),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5752 u60 60),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2689 84),Z6708,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3641,Z7702,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z761 15),(R Z5000 u60 60),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1847,(R Z5984 u92 92),Z1847,Z1847⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7041 u82 82) u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1248,(R Z5156 u78 78),Z1248,Z1248⟩,⟨(R u44 Z2193 44),Z6236,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u110 Z3220 110),(R (R Z7236 u82 82) u92 92),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u6 Z262 6),Z4692,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1471,Z5573,Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z6522,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7570 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z557 79),(R Z4881 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5784 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6754 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3697,Z7747,Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5019 u60 60),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,Z6023,Z1897,Z1897⟩,⟨(R u113 Z2958 113),Z7080,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4448,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1291,(R (R Z5190 u60 60) u78 78),Z1291,Z1291⟩,⟨(R u44 (R Z2264 u42 42) 44),Z6310,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,⟨(R u127 Z3252 127),(R Z7262 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4739,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1502 22),(R (R Z5623 u60 60) u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2551 49),Z6564,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,Z7606,Z3495,Z3495⟩⟩,⟨⟨Z618,(R (R Z4912 u78 78) u102 102),Z618,Z618⟩,⟨(R Z1761 u102 102),(R Z5813 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2801 u86 86),Z6809,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3739⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z5050,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1998 u40 40),Z6136,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3006,Z7119,Z3006,Z3006⟩,Z4036⟩⟩,⟨⟨⟨Z139,Z4524,Z139,Z139⟩,⟨Z1307,(R (R Z5479 u60 60) u102 102),Z1307,Z1307⟩,⟨(R u110 (R (R Z2398 u78 78) u102 102) 110),Z6412,(R u110 (R (R Z2398 u78 78) u102 102) 110),(R u110 (R (R Z2398 u78 78) u102 102) 110)⟩,⟨(R u63 Z3273 63),(R Z7333 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4767 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1518 22),Z5711,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2632 113),Z6608,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7644 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z739 15),Z4973,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1813,(R Z5864 u60 60),Z1813,Z1813⟩,⟨(R u127 Z2850 127),Z6837,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3797⟩,⟨⟨Z1075,(R Z5104 u78 78),Z1075,Z1075⟩,⟨(R u104 Z2074 104),(R Z6175 u82 82),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3063 127),(R Z7173 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4088 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4154 u78 78) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,(R (R Z5139 u78 78) u102 102),Z1181,Z1181⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z6211 u82 82),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u127 Z3165 127),(R Z7218 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u6 (R u1 Z200 1) 6),(R Z4608 u102 102),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R Z1388 u92 92),(R Z5542 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2520 49),(R Z6484 u92 92),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3347,Z7444,Z3347,Z3347⟩⟩,⟨⟨Z512,(R Z4857 u60 60),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5757 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2694,(R Z6731 u82 82),Z2694,Z2694⟩,⟨Z3647,Z7709,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z765 15),Z5004,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨Z2912,(R Z7047 u82 82),Z2912,Z2912⟩,Z3873⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4356,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1264,(R (R Z5161 u78 78) u102 102),Z1264,Z1264⟩,⟨Z2229,Z6256,Z2229,Z2229⟩,⟨Z3225,(R Z7240 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z308 15),Z4712,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1481,Z5583,Z1481,Z1481⟩,⟨(R u113 Z2538 113),Z6534,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R Z7577 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u44 Z580 44),Z4894,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5790 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,(R Z6761 u82 82),Z2750,Z2750⟩,⟨Z3704,Z7773,Z3704,Z3704⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5024 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,(R Z6103 u82 82),Z1917,Z1917⟩,⟨(R (R Z2988 u42 42) u60 60),Z7097,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4472,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1295,(R Z5422 u102 102),Z1295,Z1295⟩,⟨Z2295,Z6319,Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R Z7269 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4747,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1506,(R Z5654 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2572 113),Z6571,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,Z7622,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4919 u60 60) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,Z5824,Z1783,Z1783⟩,⟨(R (R Z2805 u86 86) u102 102),Z6816,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3759⟩,⟨⟨Z1023,(R Z5054 u60 60),Z1023,Z1023⟩,⟨(R u104 Z2006 104),Z6147,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u106 Z3011 106),Z7126,(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z4046⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4544,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1321,Z5505,Z1321,Z1321⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6440,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z7353,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4809,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1530,Z5716,Z1530,Z1530⟩,⟨(R u113 Z2636 113),Z6622,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R Z7657 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z744 79),Z4978,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,(R Z5872 u60 60),Z1818,Z1818⟩,⟨(R Z2880 u40 40),Z6845,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3823⟩,⟨⟨(R u22 (R u6 Z1084 6) 22),(R Z5111 u78 78),(R u22 (R u6 Z1084 6) 22),(R u22 (R u6 Z1084 6) 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6186 u82 82) u92 92),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z3118 u108 108),(R Z7178 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4172 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1217 88),(R (R Z5146 u60 60) u78 78),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6224 u82 82),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3199,(R Z7225 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z233 65),(R Z4620 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1393,(R Z5555 u102 102),Z1393,Z1393⟩,⟨(R u113 Z2526 113),(R Z6490 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,Z7460,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z539 79),Z4865,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1629,Z5762,Z1629,Z1629⟩,⟨(R u49 Z2712 49),Z6738,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3665,Z7722,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z789 79),Z5009,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1863 104),Z6000,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2929 49),Z7057,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4388 u102 102),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1282,(R Z5168 u78 78),Z1282,Z1282⟩,⟨(R Z2238 u108 108),Z6284,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),(R Z7248 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4720,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1493,(R Z5599 u102 102),Z1493,Z1493⟩,⟨(R u49 Z2543 49),Z6540,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,Z7591,Z3458,Z3458⟩⟩,⟨⟨Z593,Z4900,Z593,Z593⟩,⟨(R Z1733 u42 42),(R Z5802 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2761,Z6780,Z2761,Z2761⟩,⟨Z3725,Z7806,Z3725,Z3725⟩⟩,⟨⟨Z935,(R Z5028 u102 102),Z935,Z935⟩,⟨(R Z1922 u102 102),Z6111,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2992,Z7105,Z2992,Z2992⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1299,(R Z5441 u60 60),Z1299,Z1299⟩,⟨(R u110 Z2326 110),Z6344,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3260 127),(R Z7290 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4753 u78 78),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1510,(R Z5661 u60 60),Z1510,Z1510⟩,⟨Z2594,Z6590,Z2594,Z2594⟩,⟨Z3543,(R Z7633 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R Z669 u78 78),Z4956,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1789,Z5853,Z1789,Z1789⟩,⟨(R u63 Z2826 63),(R Z6820 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩,⟨⟨Z1063,(R Z5091 u78 78),Z1063,Z1063⟩,⟨Z2029,Z6160,Z2029,Z2029⟩,⟨(R u127 Z3045 127),Z7134,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4068⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4556 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5517,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6450 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),Z7395,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4817 u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1548 u86 86),(R Z5724 u102 102),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2669 u20 20) u60 60),Z6664,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3618,(R Z7685 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z748 79),Z4985,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z1826 44),Z5960,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6860,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3830⟩,⟨⟨(R u22 (R u6 Z1095 6) 22),(R Z5116 u78 78),(R u22 (R u6 Z1095 6) 22),(R u22 (R u6 Z1095 6) 22)⟩,⟨Z2083,(R Z6191 u82 82),Z2083,Z2083⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7189 u82 82),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩,(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4182 u60 60) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1228 88),(R Z5152 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6230 u82 82),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u110 Z3211 110),(R (R Z7229 u82 82) u92 92),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z244 u70 70),Z4676,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1406,Z5560,Z1406,Z1406⟩,⟨(R u113 Z2530 113),Z6497,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7488,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z550 79),(R Z4873 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u88 Z1647 88),Z5775,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2731 113),(R Z6749 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3682,Z7733,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z793 79),Z5013,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z6018,Z1885,Z1885⟩,⟨(R u113 Z2946 113),(R Z7070 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1287,(R Z5183 u78 78),Z1287,Z1287⟩,⟨(R u44 Z2249 44),Z6298,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3248 127),(R Z7255 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4733 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1497,Z5607,Z1497,Z1497⟩,⟨(R u49 Z2547 49),Z6559,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,Z7599,Z3467,Z3467⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4907 u78 78),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1737 u42 42),(R Z5808 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u22 Z2769 22),Z6792,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3732,Z7852,Z3732,Z3732⟩⟩,⟨⟨(R u84 Z951 84),Z5035,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u6 Z1934 6),Z6131,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z3002,(R Z7115 u92 92),Z3002,Z3002⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1303,Z5469,Z1303,Z1303⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6402 u92 92),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3266 63),Z7305,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4759 u78 78) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u22 Z1514 22),(R Z5676 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2621 113),Z6595,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,(R Z7640 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),Z4965,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,(R Z5858 u60 60),Z1800,Z1800⟩,⟨(R u127 Z2841 127),Z6829,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩,⟨⟨(R Z1070 u86 86),(R (R Z5100 u60 60) u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2064 104),Z6168,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3056 127),Z7150,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4080⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4576,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z6458 u92 92),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3317,Z7422,Z3317,Z3317⟩⟩,⟨⟨(R Z485 u42 42),Z4825,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5748 u60 60),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R (R Z2673 u20 20) u60 60),Z6702,(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3633,Z7694,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z753 79),Z4990,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u44 Z1833 44),Z5968,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u88 Z2892 88),Z6883,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3843⟩,⟨⟨(R Z1153 u24 24),(R Z5127 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R Z6196 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),(R Z7193 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4130 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4146 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1161 88),(R (R Z5136 u60 60) u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2113 106),(R Z6203 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3162 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4592 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1382,Z5539,Z1382,Z1382⟩,⟨(R u49 Z2514 49),(R Z6471 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z7433 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z501 106),(R Z4850 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5753 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2690,Z6710,Z2690,Z2690⟩,⟨Z3642,Z7703,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z762 15),Z5001,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,Z5990,Z1848,Z1848⟩,⟨(R u88 Z2903 88),(R Z7042 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4334 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1259,(R (R Z5157 u78 78) u102 102),Z1259,Z1259⟩,⟨(R u44 Z2198 44),Z6244,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3221,(R (R Z7237 u82 82) u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u22 (R u6 Z263 6) 22),Z4696,(R u22 (R u6 Z263 6) 22),(R u22 (R u6 Z263 6) 22)⟩,⟨Z1478,(R Z5575 u60 60),Z1478,Z1478⟩,⟨(R u113 Z2535 113),Z6524,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3413,(R Z7572 u92 92),Z3413,Z3413⟩⟩,⟨⟨Z562,Z4890,Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5786 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6755 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3699,Z7757,Z3699,Z3699⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5020,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,Z6026,Z1911,Z1911⟩,⟨Z2965,Z7081,Z2965,Z2965⟩,Z3976⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4464 u60 60),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1292,(R Z5191 u78 78),Z1292,Z1292⟩,⟨(R (R u44 (R Z2265 u42 42) 44) u60 60),Z6311,(R (R u44 (R Z2265 u42 42) 44) u60 60),(R (R u44 (R Z2265 u42 42) 44) u60 60)⟩,⟨(R u127 Z3253 127),(R Z7263 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4740,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1503,(R Z5630 u60 60),Z1503,Z1503⟩,⟨(R u113 Z2568 113),Z6566,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3496,Z7609,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z621 15),(R Z4915 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R (R Z5814 u60 60) u102 102),Z1765,Z1765⟩,⟨(R (R Z2802 u86 86) u102 102),Z6810,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3741⟩,⟨⟨(R u84 Z1006 84),Z5051,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2001 u40 40),Z6139,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3007 106),Z7120,(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z4038⟩⟩,⟨⟨⟨Z141,Z4532,Z141,Z141⟩,⟨Z1308,Z5484,Z1308,Z1308⟩,⟨Z2401,Z6414,Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R Z7341 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4799,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,Z5713,Z1519,Z1519⟩,⟨(R u113 Z2633 113),Z6618,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R Z7649 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z741 15),Z4975,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,(R Z5869 u60 60),Z1814,Z1814⟩,⟨(R u127 Z2852 127),Z6838,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3799⟩,⟨⟨(R u22 Z1081 22),(R (R Z5106 u78 78) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2075 104),(R Z6176 u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3068,(R Z7175 u82 82),Z3068,Z3068⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4156 u78 78) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5140 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6212 u82 82),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3166 127),(R Z7219 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u6 (R u1 Z201 1) 6),(R Z4612 u102 102),(R u6 (R u1 Z201 1) 6),(R u6 (R u1 Z201 1) 6)⟩,⟨(R Z1389 u92 92),Z5545,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2522 49),(R Z6486 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3351,Z7447,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z518 15),Z4858,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R Z5758 u102 102),Z1606,Z1606⟩,⟨Z2700,Z6733,Z2700,Z2700⟩,⟨Z3649,Z7710,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z766 15),Z5006,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1856 104),Z5995,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2920 49),(R Z7050 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4364 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1265,(R (R Z5162 u78 78) u102 102),Z1265,Z1265⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨(R u63 Z3232 63),(R Z7245 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4713 u60 60),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1482,(R Z5584 u60 60),Z1482,Z1482⟩,⟨(R u113 Z2540 113),Z6535,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z7587,Z3451,Z3451⟩⟩,⟨⟨(R u44 Z581 44),(R Z4896 u60 60),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5791 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R Z6762 u82 82),Z2753,Z2753⟩,⟨Z3706,Z7774,Z3706,Z3706⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5025 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),(R Z6104 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2989 u42 42) u60 60),Z7098,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4478 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1296,Z5427,Z1296,Z1296⟩,⟨(R Z2317 u46 46),Z6338,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3257 127),(R Z7270 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4748,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1507,Z5655,Z1507,Z1507⟩,⟨(R u113 Z2573 113),Z6578,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3536,Z7630,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z656 79),(R Z4920 u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1786,(R Z5826 u60 60),Z1786,Z1786⟩,⟨Z2806,Z6817,Z2806,Z2806⟩,Z3761⟩,⟨⟨(R u22 Z1025 22),Z5055,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2007 104),Z6148,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3013,Z7127,Z3013,Z3013⟩,Z4048⟩⟩,⟨⟨⟨Z163,(R Z4548 u60 60),Z163,Z163⟩,⟨Z1324,Z5510,Z1324,Z1324⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6442,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z7360,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4811 u60 60),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1533,(R Z5721 u102 102),Z1533,Z1533⟩,⟨Z2645,Z6623,Z2645,Z2645⟩,⟨Z3615,(R Z7658 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z745 79),Z4981,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u44 Z1820 44),Z5874,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2881 u24 24),Z6846,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3826⟩,⟨⟨(R u22 (R u6 Z1086 6) 22),(R Z5112 u78 78),(R u22 (R u6 Z1086 6) 22),(R u22 (R u6 Z1086 6) 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6187 u82 82) u92 92),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z3119 u92 92),(R Z7179 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4174 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5147 u78 78),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6226 u82 82),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R Z3200 u46 46),(R Z7226 u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u65 Z237 65),Z4628,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1395,(R Z5556 u102 102),Z1395,Z1395⟩,⟨(R u113 Z2527 113),(R Z6492 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,Z7477,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z543 79),(R Z4866 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1630 u24 24),Z5763,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2717 49),Z6739,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3666,Z7730,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z790 79),(R Z5010 u60 60),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1868 u108 108),Z6006,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2932 49),Z7058,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4400,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1283,(R (R Z5170 u60 60) u78 78),Z1283,Z1283⟩,⟨(R Z2240 u108 108),Z6286,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3239 63),(R Z7249 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4724 u60 60),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1494,Z5604,Z1494,Z1494⟩,⟨(R u49 Z2544 49),Z6547,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,Z7595,Z3460,Z3460⟩⟩,⟨⟨Z602,(R Z4901 u60 60),Z602,Z602⟩,⟨(R Z1734 u42 42),(R Z5803 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u22 Z2766 22),Z6782,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3726,Z7815,Z3726,Z3726⟩⟩,⟨⟨(R Z940 u20 20),Z5030,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,Z6120,Z1923,Z1923⟩,⟨(R u106 Z2994 106),Z7106,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1300,(R Z5462 u60 60),Z1300,Z1300⟩,⟨(R u110 Z2329 110),Z6346,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3261 127),(R Z7291 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4754 u78 78),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u22 Z1511 22),Z5662,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2597 49),Z6591,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,(R Z7634 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u6 Z679 6),(R Z4957 u102 102),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1796,Z5854,Z1796,Z1796⟩,⟨(R u127 Z2834 127),(R Z6826 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩,⟨⟨Z1064,(R (R Z5093 u78 78) u102 102),Z1064,Z1064⟩,⟨(R u104 Z2061 104),Z6163,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3049 127),Z7135,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4071⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4560,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1337 u92 92),Z5518,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6452 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),Z7397,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4822,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1549 u78 78),(R Z5730 u60 60),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2670 u20 20),Z6667,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3619,(R Z7687 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z749 79),Z4987,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 Z1827 44),(R Z5962 u82 82),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6861,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3831⟩,⟨⟨(R u22 (R u6 Z1096 6) 22),(R (R Z5118 u78 78) u102 102),(R u22 (R u6 Z1096 6) 22),(R u22 (R u6 Z1096 6) 22)⟩,⟨Z2095,(R Z6192 u82 82),Z2095,Z2095⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7190 u82 82) u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4184 u60 60) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5153 u78 78),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2189,(R Z6231 u82 82),Z2189,Z2189⟩,⟨(R u110 Z3213 110),(R (R Z7230 u82 82) u92 92),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u6 Z249 6),Z4680,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨(R (R Z1418 u20 20) u60 60),Z5562,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u113 Z2531 113),Z6498,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7567 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4874 u60 60) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u92 92),(R Z5777 u60 60),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2732 113),(R Z6751 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3684,Z7738,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z794 79),Z5015,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1893,Z6019,Z1893,Z1893⟩,⟨(R u113 Z2947 113),Z7071,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4418,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1288,(R Z5187 u78 78),Z1288,Z1288⟩,⟨(R u44 Z2251 44),(R Z6302 u92 92),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3249 127),(R Z7256 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4736,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1499,(R Z5608 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6560,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,Z7602,Z3488,Z3488⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4909 u78 78),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u106 Z1752 106),(R Z5810 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u22 Z2773 22),(R Z6806 u92 92),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3733⟩,⟨⟨Z961,Z5042,Z961,Z961⟩,⟨(R u6 Z1943 6),Z6132,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u106 Z3003 106),(R Z7116 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4516,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R Z5471 u60 60),Z1304,Z1304⟩,⟨(R u110 Z2377 110),(R Z6404 u92 92),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3267 63),(R Z7320 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4760 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u22 Z1515 22),(R Z5679 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2622 113),Z6598,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,(R Z7641 u92 92),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z728 15),Z4968,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,Z5859,Z1808,Z1808⟩,⟨(R u127 Z2846 127),Z6830,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩,⟨⟨(R Z1071 u86 86),(R Z5101 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2065 104),(R Z6170 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3057 127),Z7170,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4082⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4580,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1343,Z5532,Z1343,Z1343⟩,⟨(R u110 (R u104 Z2495 104) 110),(R Z6460 u92 92),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3318,(R Z7423 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z488,(R Z4829 u102 102),Z488,Z488⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5749,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2682 84),Z6703,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3635,Z7695,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z757 79),Z4991,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,Z5970,Z1834,Z1834⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7037 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3847⟩,⟨⟨(R Z1154 u24 24),(R (R Z5129 u78 78) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),(R Z6198 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3140 63),(R Z7196 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4132 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4148 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1167,(R Z5137 u78 78),Z1167,Z1167⟩,⟨Z2135,(R Z6204 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3163 127),(R Z7216 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4600 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1383,(R Z5540 u60 60),Z1383,Z1383⟩,⟨(R u49 Z2515 49),(R Z6472 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3335,Z7441,Z3335,Z3335⟩⟩,⟨⟨(R u106 Z505 106),Z4851,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5755 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2691 84),Z6711,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3644,Z7704,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z763 15),Z5002,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1850 104),Z5991,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7043 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4336 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1260,(R (R Z5159 u78 78) u102 102),Z1260,Z1260⟩,⟨(R u44 Z2199 44),(R Z6248 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u110 Z3222 110),(R Z7238 u82 82),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u22 (R u6 Z267 6) 22),(R Z4704 u60 60),(R u22 (R u6 Z267 6) 22),(R u22 (R u6 Z267 6) 22)⟩,⟨Z1479,Z5581,Z1479,Z1479⟩,⟨(R u113 Z2536 113),Z6526,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7575 u92 92),Z3417,Z3417⟩⟩,⟨⟨Z565,Z4891,Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5787,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6756 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3701,Z7766,Z3701,Z3701⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5021 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,Z6028,Z1912,Z1912⟩,⟨Z2983,(R Z7095 u92 92),Z2983,Z2983⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z88,Z4466,Z88,Z88⟩,⟨Z1293,(R (R Z5192 u60 60) u78 78),Z1293,Z1293⟩,⟨(R (R u44 (R Z2266 u42 42) 44) u60 60),Z6314,(R (R u44 (R Z2266 u42 42) 44) u60 60),(R (R u44 (R Z2266 u42 42) 44) u60 60)⟩,⟨(R u127 Z3254 127),(R Z7264 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z349,(R Z4742 u102 102),Z349,Z349⟩,⟨Z1504,(R Z5648 u60 60),Z1504,Z1504⟩,⟨(R u113 Z2569 113),Z6568,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,Z7611,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z622 15),(R Z4916 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,(R (R Z5816 u60 60) u102 102),Z1770,Z1770⟩,⟨(R (R Z2803 u86 86) u102 102),Z6812,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3756⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z5052 u60 60),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2002 u40 40),Z6140,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3008 106),Z7122,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4040⟩⟩,⟨⟨⟨Z152,Z4536,Z152,Z152⟩,⟨Z1311,(R Z5497 u60 60),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6416,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z7343,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4802,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1520 22),Z5714,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2634 113),Z6619,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,(R Z7650 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z742 79),Z4976,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,Z5870,Z1815,Z1815⟩,⟨Z2855,Z6839,Z2855,Z2855⟩,Z3800⟩,⟨⟨(R u22 (R u6 Z1082 6) 22),(R Z5107 u78 78),(R u22 (R u6 Z1082 6) 22),(R u22 (R u6 Z1082 6) 22)⟩,⟨(R u104 Z2076 104),(R Z6182 u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3099,(R (R Z7176 u82 82) u92 92),Z3099,Z3099⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4160 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5144 u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2171 106),(R Z6222 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3175,(R Z7221 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4613 u60 60) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1390 u92 92),Z5547,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2524 49),(R Z6487 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7451,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z519 15),(R Z4859 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1627 u24 24),(R (R Z5759 u60 60) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),Z6735,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3651,Z7711,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z767 15),Z5007,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1857 104),Z5996,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2921 49),(R Z7051 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4374,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1268,(R (R (R Z5163 u60 60) u78 78) u102 102),Z1268,Z1268⟩,⟨(R Z2236 u108 108),Z6264,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3234 63),(R Z7246 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4714 u60 60),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1490,Z5585,Z1490,Z1490⟩,⟨Z2541,Z6536,Z2541,Z2541⟩,⟨Z3452,Z7588,Z3452,Z3452⟩⟩,⟨⟨(R u44 Z583 44),Z4898,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5792 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,(R Z6763 u82 82),Z2755,Z2755⟩,⟨Z3719,Z7794,Z3719,Z3719⟩⟩,⟨⟨(R Z888 u20 20),(R Z5026 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1919 u102 102),Z6108,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2990 u42 42),Z7101,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4002⟩⟩,⟨⟨⟨Z113,(R Z4480 u102 102),Z113,Z113⟩,⟨Z1297,(R Z5429 u60 60),Z1297,Z1297⟩,⟨(R Z2318 u46 46),Z6340,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3258 127),(R Z7281 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4749 u60 60),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u22 Z1508 22),Z5659,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2575 113),Z6579,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3538,Z7631,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z658 79),Z4953,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,Z5828,Z1787,Z1787⟩,⟨(R u63 Z2814 63),(R Z6818 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨Z1037,(R Z5056 u60 60),Z1037,Z1037⟩,⟨(R u104 Z2009 104),Z6158,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3018,Z7128,Z3018,Z3018⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4550,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1333,Z5511,Z1333,Z1333⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6446,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7368,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z459,Z4813,Z459,Z459⟩,⟨Z1539,(R Z5722 u102 102),Z1539,Z1539⟩,⟨Z2647,Z6662,Z2647,Z2647⟩,⟨Z3616,(R Z7665 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z746 79),(R Z4982 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨(R (R Z2882 u24 24) u40 40),Z6853,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3827⟩,⟨⟨(R u22 (R u6 Z1093 6) 22),(R (R Z5113 u60 60) u78 78),(R u22 (R u6 Z1093 6) 22),(R u22 (R u6 Z1093 6) 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z6188 u82 82) u92 92),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7182 u82 82),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4176 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5148 u78 78) u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6227 u82 82),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R Z3201 u46 46),(R (R Z7227 u82 82) u92 92),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u65 Z238 65),Z4636,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1397,(R (R Z5557 u60 60) u102 102),Z1397,Z1397⟩,⟨(R u113 Z2528 113),Z6494,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,Z7478,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z544 79),(R Z4871 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1631 u24 24),(R Z5766 u60 60),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),Z6746,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3668,Z7731,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z791 79),Z5011,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,Z6007,Z1871,Z1871⟩,⟨(R u113 Z2940 113),Z7066,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4404,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1285,(R Z5179 u78 78),Z1285,Z1285⟩,⟨Z2241,Z6288,Z2241,Z2241⟩,⟨(R u63 Z3244 63),(R Z7251 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4730 u60 60),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1495,Z5605,Z1495,Z1495⟩,⟨(R u49 Z2545 49),Z6548,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,Z7596,Z3462,Z3462⟩⟩,⟨⟨(R Z612 u92 92),(R Z4903 u60 60),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1735,(R (R Z5805 u60 60) u102 102),Z1735,Z1735⟩,⟨Z2767,Z6784,Z2767,Z2767⟩,⟨Z3729,Z7817,Z3729,Z3729⟩⟩,⟨⟨(R Z941 u20 20),Z5031,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1930,(R Z6124 u92 92),Z1930,Z1930⟩,⟨(R u106 Z2997 106),(R Z7107 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4502,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1301,Z5463,Z1301,Z1301⟩,⟨(R u110 Z2330 110),Z6347,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3263 127),(R Z7292 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z406,(R Z4757 u78 78),Z406,Z406⟩,⟨Z1512,(R Z5663 u102 102),Z1512,Z1512⟩,⟨(R u49 Z2598 49),Z6592,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z7635 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u6 Z688 6),Z4962,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1798,(R Z5855 u60 60),Z1798,Z1798⟩,⟨(R u127 Z2837 127),(R Z6827 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3767⟩,⟨⟨Z1065,(R Z5096 u78 78),Z1065,Z1065⟩,⟨(R u104 Z2062 104),Z6164,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3050 127),Z7136,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4075⟩⟩,⟨⟨⟨Z172,Z4568,Z172,Z172⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5519 u60 60),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2454,(R Z6455 u92 92),Z2454,Z2454⟩,⟨(R u127 Z3300 127),(R Z7411 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4823,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1550 u78 78) u86 86),Z5739,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R (R Z2671 u20 20) u60 60),Z6669,(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3620,Z7688,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z751 79),Z4988,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1828,(R Z5963 u82 82),Z1828,Z1828⟩,⟨Z2886,Z6872,Z2886,Z2886⟩,Z3832⟩,⟨⟨Z1129,(R (R Z5125 u60 60) u78 78),Z1129,Z1129⟩,⟨Z2096,(R Z6194 u82 82),Z2096,Z2096⟩,⟨Z3124,(R Z7191 u82 82),Z3124,Z3124⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4186 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,(R Z5154 u78 78),Z1235,Z1235⟩,⟨(R u44 Z2191 44),(R Z6232 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u110 Z3217 110),(R (R Z7232 u82 82) u92 92),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u6 Z256 6),Z4684,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1447,(R Z5564 u60 60),Z1447,Z1447⟩,⟨(R u113 Z2532 113),Z6503,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7568 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z555 79),(R Z4875 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,Z5779,Z1659,Z1659⟩,⟨(R u113 Z2733 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3686,Z7739,Z3686,Z3686⟩⟩,⟨⟨(R Z810 u78 78),Z5017,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨(R u113 Z2953 113),Z7073,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4420,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1289,(R (R Z5188 u60 60) u78 78),Z1289,Z1289⟩,⟨(R u44 Z2260 44),(R Z6304 u92 92),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3250 127),(R Z7257 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4737,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1500,(R Z5615 u60 60),Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6562,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,Z7603,Z3489,Z3489⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4910 u78 78),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u106 Z1753 106),(R Z5811 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2774,Z6807,Z2774,Z2774⟩,Z3735⟩,⟨⟨Z969,(R Z5045 u60 60),Z969,Z969⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨Z3004,(R Z7117 u92 92),Z3004,Z3004⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4518 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1305,Z5472,Z1305,Z1305⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6406,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3268 63),Z7330,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4764 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1516,(R Z5707 u60 60),Z1516,Z1516⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3579,(R Z7642 u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z730 15),Z4969,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z5860 u60 60),Z1809,Z1809⟩,⟨(R u127 Z2847 127),Z6833,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨(R Z1072 u86 86),(R Z5102 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2066 104),(R Z6172 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3061 127),Z7171,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4084⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4581 u60 60),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1355,(R Z5533 u102 102),Z1355,Z1355⟩,⟨(R u49 Z2509 49),(R Z6462 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z7425 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u106 Z489 106),Z4832,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5750 u60 60),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2683 84),Z6704,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3637,Z7696,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z759 15),Z4992,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u44 Z1838 44),Z5978,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u104 Z2897 104),(R Z7038 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3848⟩,⟨⟨(R u88 Z1156 88),(R Z5130 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),(R Z6199 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3151 127),(R Z7199 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4134 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26617 ok26617)
