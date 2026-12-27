import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s38219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 15570108476) (lf 57349)) (node (lf 10847144912192639614982) (lf 8855391997673941401616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893197967) (lf 8855419045659984740416) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 9002893888271801679880) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731907719) (lf 3342691) (lf 9731907719) (lf 9731907719)) (node (lf 1369155863667154990) (lf 9150666008041444212760) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1098999269653250196) (lf 1044909887320743944) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513108) (lf 882786895388868628) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 720655664502898824) (lf 11677491246) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711688377) (lf 119861129461846) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450695200) (lf 111063492804656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329235005) (lf 945866977925742628) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101715094446217) (lf 1135026963804553306) (lf 101715094446217) (lf 101715094446217)) (node (lf 1026937276495052932) (lf 9297978763947629002798) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 1044950575089516626) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 13153894448) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3195205) (lf 134153572876356) (lf 1335435)) (node (lf 101716168335497) (lf 10201169944) (lf 101716168335497) (lf 101716168335497)) (node (lf 63227757764691) (lf 1135023662652096588) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132188991536) (lf 801717702841630732) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 2885902347) (lf 3277173) (lf 2885902347) (lf 2885902347)) (node (lf 12416606357) (lf 102266258800686) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961242) (lf 105013292957716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 111060607123476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 927837192024866862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 12348809272) (lf 1990885) (lf 1990885)) (node (lf 1153060609606910172) (lf 91263492030502) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 981886983751221386) (lf 100065222246416) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8486466157489704943750) (lf 9150539919346505515054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241449) (lf 16376127604) (lf 15638241449) (lf 15638241449)) (node (lf 3326221) (lf 15838576688) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 8117513259410799607882) (lf 9463472261)) (node (lf 15772016811) (lf 1080956279747117080) (lf 15772016811) (lf 15772016811)) (node (lf 133605361344659) (lf 9150593986731289870426) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 7453313345080875483148) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855638) (lf 105565599039546) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 105015306240036) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283577) (lf 11408850980) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1677910035) (lf 878307492130979886) (lf 1677910035) (lf 1677910035)) (node (lf 1564859) (lf 1080966176425508922) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 14966882372) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 828755793683021866) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 1080956279210246160) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 981884780365316150) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 7453151213295266594824) (lf 16040943819) (lf 16040943819)) (node (lf 3440927) (lf 12348522552) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 134155988795496) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 7600923333064909127704) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 122604673695752) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 120955675049996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 1116999919636250640) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 14227767372) (lf 1515577) (lf 1515577)) (node (lf 138553499295962) (lf 129755190755364) (lf 138553499295962) (lf 138553499295962)) (node (lf 8255135803) (lf 12348489764) (lf 8255135803) (lf 8255135803))) (node (node (lf 7896026202252887867526) (lf 954870336271843392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 581699) (lf 1008919577503727694) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1098987173548294214) (lf 1892455) (lf 1892455)) (node (lf 8658034785) (lf 12348489776) (lf 8658034785) (lf 8658034785))) (node (node (lf 15101075617) (lf 9150422809263519252496) (lf 15101075617) (lf 15101075617)) (node (lf 59929625469003) (lf 1116994970222952506) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177963) (lf 990866690986606600) (lf 16175177963) (lf 16175177963)) (node (lf 3244331) (lf 891820483057057852) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 1062970465587003452) (lf 155659)) (node (lf 100616656707719) (lf 8265123208911926280208) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 9150666030031676768320) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 115457848393736) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731907717) (lf 3260777) (lf 9731907717) (lf 9731907717)) (node (lf 11289920815357227327522) (lf 12483625018) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135804116164807) (lf 1099000913752653832) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 990873288056373268) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422740499) (lf 12886237248) (lf 3422740499) (lf 3422740499)) (node (lf 106115288604825) (lf 131956025983066) (lf 106115288604825) (lf 106115288604825)) (node (lf 17248821409) (lf 1826864) (lf 17248821409) (lf 17248821409)) (node (lf 114852675792889672121417788) (lf 1062960569982205988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 828750302635278484) (lf 83572547584016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 56630687883271) (lf 7822284274044454305838) (lf 56630687883271) (lf 56630687883271)) (node (lf 1621357445551800420) (lf 1098993770618060882) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260675) (lf 1098986069003108400) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 8707908145663846449220) (lf 7158066364012550996100)) (node (lf 101166412513416) (lf 123155503644696) (lf 101166412513416) (lf 101166412513416)) (node (lf 102157552558725185994768402) (lf 1080987063388209228) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347177) (lf 945832893064970252) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 12349489300) (lf 116559910174766) (lf 12349489300) (lf 12349489300)) (node (lf 121510733439131) (lf 891817739512496148) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621122665) (lf 8117513229723985657876) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981044251920580612) (lf 16644595832) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 1080959579355742254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 108864469516348) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 8117396146029278461990) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 116557896908816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1908935) (lf 9298167915131978907694) (lf 1908935) (lf 1908935)) (node (lf 16712016041) (lf 1062970465587028060) (lf 16712016041) (lf 16712016041)) (node (lf 3522833) (lf 1098999263142838320) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 134153975529546) (lf 13221601413)) (node (lf 102816082649227) (lf 7600842268271616311320) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206032956583854226) (lf 9298276037806919712880) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 9395732492) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174300680324) (lf 3506559) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802102669491) (lf 131953878499386) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605901) (lf 122608700391460) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812360888) (lf 4026925092) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691175955) (lf 1080971124630487086) (lf 3691175955) (lf 3691175955)) (node (lf 35738222010417) (lf 954868685393788992) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693637) (lf 1062972120760156228) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 8117396148228301717546) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 7084333429808762830864) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 9150512902146787754038) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 9002677715489687502856) (lf 15772246187) (lf 15772246187)) (node (lf 3178789) (lf 107764488110136) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 9150449835259330035736) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 891817738707189768) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549875) (lf 8560280119092047478796) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187857) (lf 107213659242520) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 16107044940) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 14966636582) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 107756703416356) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 1116998271643877440) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 1135023665605214292) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 14966931530) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 1098979471933243440) (lf 8657838145) (lf 8657838145))) (node (node (lf 352291) (lf 8265006115321614434320) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 963875879145537600) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 7231952413996934955016) (lf 16980484325) (lf 16980484325)) (node (lf 3359023) (lf 990899676335603772) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 8560199085085080240196) (lf 1204357)) (node (lf 127005875364007) (lf 9298167898639304491024) (lf 127005875364007) (lf 127005875364007)) (node (lf 16175079631) (lf 963883575726948428) (lf 16175079631) (lf 16175079631)) (node (lf 62129856946225) (lf 129751499767816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268844169) (lf 3244397) (lf 10268844169) (lf 10268844169)) (node (lf 12282388627) (lf 14228455508) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 882810539720867852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 7453367392674450538516) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 622659) (lf 12013707411) (lf 12013707411)) (node (lf 9150449853405433495704) (lf 136354475212896) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 876647) (lf 945860937054306354) (lf 876647) (lf 876647)) (node (lf 139105067180253) (lf 15838576676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 7084234350616960499728) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 9150449847353957941294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 14967079004) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 13556596784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 8117477228414757322822) (lf 2483101701)) (node (lf 127555698237576) (lf 783718704340123672) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410953392339) (lf 8043735292514105196622) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 7231871351402665394188) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 16376021140) (lf 138550143057966) (lf 16376021140) (lf 16376021140)) (node (lf 138003407855819) (lf 9932890132) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515448) (lf 129752305074196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108257235091) (lf 100066832965686) (lf 117108257235091) (lf 117108257235091)) (node (lf 173731159187514) (lf 100066833039414) (lf 173731159187514) (lf 173731159187514)) (node (lf 1925315) (lf 120959097602108) (lf 1925315) (lf 1925315)) (node (lf 974959) (lf 107763280150566) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 138548129792016) (lf 1564833) (lf 1564833)) (node (lf 1613961) (lf 837769591349788726) (lf 1613961) (lf 1613961)) (node (lf 7315742763) (lf 1099008064269221996) (lf 7315742763) (lf 7315742763)) (node (lf 3293461) (lf 107764085456946) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3293523) (lf 129756465823826) (lf 1543577607)) (node (lf 1392780) (lf 9297942723055982067736) (lf 1392780) (lf 1392780)) (node (lf 64327672045651) (lf 860264503768612872) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 8117450174931155845132) (lf 2007157) (lf 2007157))) (node (node (lf 5301723143) (lf 878297594512916496) (lf 5301723143) (lf 5301723143)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556749) (lf 115461539381284) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153058410180968632) (lf 120952453464100) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10268893319) (lf 878307492667850806) (lf 10268893319) (lf 10268893319)) (node (lf 96718788228421268019740704) (lf 1116998271979421760) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6778560549) (lf 945864786217418822) (lf 6778560549) (lf 6778560549)) (node (lf 1827007) (lf 127554758180906) (lf 1827007) (lf 1827007))) (node (node (lf 4362346513) (lf 9150368766067990708240) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 8855401025763917086774) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129722712141) (lf 9127100424) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309861) (lf 8117477220718175928376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13745036271621) (lf 3473761) (lf 13745036271621) (lf 13745036271621)) (node (lf 1071961176664260750) (lf 1008889885857775640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 945830694914506760) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980582645) (lf 882786895388770324) (lf 16980582645) (lf 16980582645))) (node (node (lf 10035244966473436872712) (lf 1116999920173121560) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 16711622839) (lf 117661569302606) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 891817740988891178) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 127550328635428) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428896601853558792) (lf 119859854393420) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 55531042086981) (lf 1080987067146436704) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 1062960569982378058) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 115454224334896) (lf 17249050817) (lf 17249050817))) (node (node (lf 1466531) (lf 954842291477512208) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153036) (lf 1135012667535753280) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211047) (lf 8707691939896383438856) (lf 7584211047) (lf 7584211047)) (node (lf 3244337) (lf 13288128572) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 9002956971651933814852) (lf 1204359)) (node (lf 8486322024707362447522) (lf 95667712540696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1974417) (lf 981901273039798348) (lf 1974417) (lf 1974417)) (node (lf 111225898279995991999184944) (lf 666609713080860684) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 16107503728) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 9396019212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 8560172037099036901396) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 14631067738) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 138555109113976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942115) (lf 1044940128856637490) (lf 942115) (lf 942115)) (node (lf 139104664527069) (lf 1062977062656868388) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 9150269686876188377104) (lf 14698111123) (lf 14698111123)) (node (lf 15503909063) (lf 1080959575597350958) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803301) (lf 15571083368) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 14093533232) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 129755660517446) (lf 4630618117)) (node (lf 10994736874783047434250) (lf 927833892416241688) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410819158163) (lf 8855419056655101018196) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332435) (lf 9395634188) (lf 8255332435) (lf 8255332435))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508531) (lf 116560447045686) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675162) (lf 1062930883168428052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 91263491948580) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295441557) (lf 131954482937968) (lf 14295441557) (lf 14295441557)) (node (lf 516155) (lf 1080963977402253366) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 1004418178778546244) (lf 1597603) (lf 1597603)) (node (lf 2105583) (lf 9002956955159259398182) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 864783497096069136) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 8265006136212335362102) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 7231754255613330292744) (lf 16040960235) (lf 16040960235)) (node (lf 3424537) (lf 129754318340146) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 127558113624156) (lf 9597689991)) (node (lf 15839084684) (lf 8855256894083166552088) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158293) (lf 74773166325768) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 111060070252556) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745239183) (lf 927848735286345744) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 131954281152576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766869) (lf 1826852) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 11945787428) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 1116994973108994106) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 123156577386572) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443613413) (lf 990900782491205702) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 101159096746032) (lf 8658067569) (lf 8658067569))) (node (node (lf 12953329817) (lf 8855256889685120040976) (lf 12953329817) (lf 12953329817)) (node (lf 8634058124478159274122) (lf 7822284280641524072506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 828737101985349640) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227943) (lf 129754720993336) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188963496369373188) (lf 3162467) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62126769446959) (lf 8265096191712208519192) (lf 62126769446959) (lf 62126769446959)) (node (lf 990909030104334484) (lf 14966390792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 7748380189865518874644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520417976457) (lf 1376323) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614297257) (lf 123159530176596) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 105015306240048) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 1044942872669356068) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715094462613) (lf 138551552344140) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953940565910645915652) (lf 1135043456814514296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 14966997074) (lf 16577781927) (lf 16577781927)) (node (lf 17248952545) (lf 129749620326448) (lf 17248952545) (lf 17248952545))) (node (node (lf 1315106069256880132) (lf 1080943082922934288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 8855392024062220468288) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 7453367386077380771848) (lf 16175194347) (lf 16175194347)) (node (lf 3277107) (lf 1062960569982206012) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 15838576700) (lf 90117)) (node (lf 100617059377319) (lf 9150539902853831098384) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714439) (lf 8855446067257749012544) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 108860778528776) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268778631) (lf 3178857) (lf 10268778631) (lf 10268778631)) (node (lf 1369155862660497424) (lf 9298239960631389061144) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1761367) (lf 1062954524547579912) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 891794094777827348) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (node (lf 12416524441) (lf 123159664394326) (lf 12416524441) (lf 12416524441)) (node (lf 1585337444088922144) (lf 115461539381296) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68726792364093) (lf 13556596772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101715631349897) (lf 1135026965952036954) (lf 101715631349897) (lf 101715631349897)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1044950569250971730) (lf 66528037642341) (lf 66528037642341)) (node (lf 3187075) (lf 990899676335603760) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3227973) (lf 8560280149878373056580) (lf 1597579)) (node (lf 128105521160359) (lf 113259898847256) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618214931) (lf 1008923970718318668) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192107241) (lf 76969840771084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033385995) (lf 3309941) (lf 5033385995) (lf 5033385995)) (node (lf 16443187379) (lf 105564793733166) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357895706) (lf 860285395295158292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 8117477200926966628372) (lf 2039929) (lf 2039929))) (node (node (lf 46730922074131) (lf 16107462768) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998078634) (lf 954858789789138990) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 14966784056) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703836) (lf 891803990382477350) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 270359) (lf 102264245534736) (lf 270359) (lf 270359)) (node (lf 1630405) (lf 8265105211006091182126) (lf 1630405) (lf 1630405)) (node (lf 16712081641) (lf 16375513183) (lf 16712081641) (lf 16712081641)) (node (lf 3375377) (lf 16375513136) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 120959835799626) (lf 10000343173)) (node (lf 12550758539) (lf 1116985076766146584) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056162730178) (lf 9298276025712291807322) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 101164465455116) (lf 16443662515) (lf 16443662515))) (node (node (lf 1207006482449645572) (lf 3408255) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730989123407757334) (lf 12482871354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555817037) (lf 122607492284452) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641238713) (lf 1098971775351734308) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677910023) (lf 107214061273134) (lf 1677910023) (lf 1677910023)) (node (lf 1564855) (lf 1116994973444538426) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1044942878508122180) (lf 7047258181) (lf 7047258181)) (node (lf 2056415) (lf 882798990016774186) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 1116985076229275664) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385855918146) (lf 1008906378532192310) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 7748299118475156291592) (lf 16040943787) (lf 16040943787)) (node (lf 3473695) (lf 990893079265771576) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 134156257230956) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 8043645190834743672856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330785989) (lf 860285394489851912) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 127552744914956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892706439) (lf 1135014318145765392) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 14362001484) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944788) (lf 134153237332004) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980599027) (lf 990893079265738788) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253401) (lf 963877535526600768) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 1117005968560816206) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1004418179181199434) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 990893079265738800) (lf 8658034753) (lf 8658034753))) (node (node (lf 1008911880453030032) (lf 864770298393133072) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 51132458688525) (lf 9150539925943575281722) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484331) (lf 7231925392399170682888) (lf 16980484331) (lf 16980484331)) (node (lf 3260715) (lf 909834881834975292) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309885) (lf 108864805060676) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 9298140877041540218896) (lf 127005875314855) (lf 127005875314855)) (node (lf 1843407) (lf 9298239982621621616704) (lf 1843407) (lf 1843407)) (node (lf 8855513644349823500462) (lf 9002956938666584981512) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268778629) (lf 3309929) (lf 10268778629) (lf 10268778629)) (node (lf 11289920813158002606098) (lf 12886278208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 105012755988492) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 101165002326036) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570453523) (lf 13087801408) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184553) (lf 136354072559706) (lf 136902151184553) (lf 136902151184553)) (node (lf 1153045214564941984) (lf 120959097602096) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792886373586534460) (lf 14093533220) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 828746454143238280) (lf 756688309945827344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736550504854511682) (lf 7896071250339426730030) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361843598311524) (lf 1099000918718709842) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3285391) (lf 945864778902454320) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3162439) (lf 9003056050843736145988) (lf 1089541)) (node (lf 127555698237606) (lf 131951596797976) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 1117015860944044108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177961) (lf 9395535884) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 16376070322) (lf 123156980039726) (lf 16376070322) (lf 16376070322)) (node (lf 138003542139083) (lf 909832138022010900) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077753) (lf 9002956945263654748180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243039678052057092) (lf 16912769148) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 68723839311931) (lf 1116988376374771758) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 115461539381308) (lf 1892547) (lf 1892547)) (node (lf 1056863) (lf 882796790993616934) (lf 1056863) (lf 1056863))) (node (node (lf 1319067) (lf 123154966773776) (lf 1319067) (lf 1319067)) (node (lf 1630345) (lf 9150666020136072118318) (lf 1630345) (lf 1630345)) (node (lf 9150666052579048063144) (lf 1099000919389798492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178773) (lf 1099008059235991600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 8560280153176907939914) (lf 13221666949)) (node (lf 129205167055019) (lf 8264925054926368129048) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206034056095482002) (lf 12818571300) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 990868890009960460) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 136351925076026) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767885) (lf 108864469516324) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153058410315284664) (lf 107756703318052) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838659603) (lf 1116988376039227438) (lf 5838659603) (lf 5838659603)) (node (lf 70922862567473) (lf 963875884648546368) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315693605) (lf 1098986074036666436) (lf 7315693605) (lf 7315693605)) (node (lf 2023615) (lf 882798990016872490) (lf 2023615) (lf 2023615))) (node (node (lf 2214797329) (lf 7822203192758487072784) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 8855392018564662329398) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 74770012209160) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195173) (lf 8117450199120411656248) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 9298023787849274884120) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 891787499385962504) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 8707854071681992327180) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175837705) (lf 878301993096364056) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953526455) (lf 16643981388) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 105014769352746) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 108856349261860) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 1116999922857476160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 1080981569588297814) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 990902981514461258) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 107756703416368) (lf 17249050873) (lf 17249050873))) (node (node (lf 417827) (lf 8855301925681393827856) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 1008911876090331200) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 7453313342881852227592) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506479) (lf 1044942872669356092) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 115461874925636) (lf 1335429)) (node (lf 127005338427527) (lf 9150666003643397701648) (lf 127005338427527) (lf 127005338427527)) (node (lf 16174932113) (lf 981897974504865868) (lf 16174932113) (lf 16174932113)) (node (lf 62129856913457) (lf 134149546344456) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11342585993) (lf 3285391) (lf 11342585993) (lf 11342585993)) (node (lf 16308953267) (lf 14362673238) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 1004410478438940684) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 7748515297854340235284) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 1597516) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 138553498501216) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 12819251250) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 16375513124) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959644179) (lf 684626313297985552) (lf 3959644179) (lf 3959644179)) (node (lf 14430101703) (lf 9298023799943902789678) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 15570108479) (lf 16712016103) (lf 16712016103)) (node (lf 3178761) (lf 990902974870536240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 115462009143366) (lf 4630585349)) (node (lf 1400875) (lf 819747501359153176) (lf 1400875) (lf 1400875)) (node (lf 133605092925651) (lf 9150539936938691559502) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 828739301008605196) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 16376070292) (lf 102266795671606) (lf 16376070292) (lf 16376070292)) (node (lf 120410684874907) (lf 14966489108) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872496543863466164280) (lf 134150351650836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14295408787) (lf 107214598897718) (lf 14295408787) (lf 14295408787)) (node (lf 173731159212093) (lf 954863187835650102) (lf 173731159212093) (lf 173731159212093)) (node (lf 1925283) (lf 891820491177246788) (lf 1925283) (lf 1925283)) (node (lf 115457138689183988937637950) (lf 9002893904764476096550) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 783718703803252752) (lf 1826977) (lf 1826977)) (node (lf 1908873) (lf 864791189114060854) (lf 1908873) (lf 1908873)) (node (lf 8255266891) (lf 5460866824533992112136) (lf 8255266891) (lf 8255266891)) (node (lf 3326229) (lf 111062620389426) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 134154512400466) (lf 2617319431)) (node (lf 1933482) (lf 819738700165857304) (lf 1933482) (lf 1933482)) (node (lf 51132995624981) (lf 860268901815189512) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 8560172032700990390284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 878301992559493136) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 117660629778496) (lf 135801968418983) (lf 135801968418983)) (node (lf 105181121531399715726983244) (lf 122609640030244) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 127550328537124) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 927848737836482614) (lf 12282175639) (lf 12282175639)) (node (lf 141300197695649) (lf 1135012670488936512) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906709733) (lf 13289119814) (lf 15906709733) (lf 15906709733)) (node (lf 9445859000902036996286) (lf 129753781469226) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830161) (lf 7084369458605781860368) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 9150593966940080570422) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68726792478797) (lf 990866690986508296) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326245) (lf 115461069619256) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071961176664227982) (lf 1116976278525280280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 1004418174752014344) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 9932406804) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79724190736521) (lf 1134996726496591896) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719529) (lf 123159127523406) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 12819185706) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 909834881834975268) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 123156241842252) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953940565911115702338) (lf 1117015864165466208) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911047) (lf 1062972121162809418) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 491568) (lf 17249018097) (lf 17249018097))) (node (node (lf 160531180961796) (lf 963849490866470928) (lf 160531180961796) (lf 160531180961796)) (node (lf 12249124504285601103884) (lf 7822347334334842257472) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211023) (lf 882780298319200264) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 990900775847247932) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 120959433146436) (lf 1335431)) (node (lf 8486285992611741450374) (lf 100065759117336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131956429406352) (lf 1008922871206674508) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577312605488510992432) (lf 666609713886167052) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 16644374648) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 14966423564) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 8707745989688981749780) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 14631329882) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 819750800967778350) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1062954527366152242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 1099005860212703268) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 9297843639466133225488) (lf 12550627467) (lf 12550627467)) (node (lf 14430036103) (lf 8265069182209072152622) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 15839256684) (lf 16175145189) (lf 16175145189)) (node (lf 3178765) (lf 990907372917112880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 134153707094086) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 954855490180513816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133604958691475) (lf 9150666041026793046100) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 990868890009862156) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 131953610063926) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 105014769303588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 11140382756) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14295408773) (lf 136350717116451) (lf 14295408773) (lf 14295408773)) (node (lf 516151) (lf 1116992774421282870) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 13153894463) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105567) (lf 120957419880486) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 92368641032208) (lf 1826971) (lf 1826971)) (node (lf 58829174317131) (lf 8855301946572114755638) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846266603) (lf 76974940848136) (lf 16846266603) (lf 16846266603)) (node (lf 3473689) (lf 882806686598266936) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 129757136912476) (lf 10134560903)) (node (lf 1933452) (lf 7084387477402337886232) (lf 1933452) (lf 1933452)) (node (lf 64327672045637) (lf 122604673597448) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 8117477196528920117260) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892722831) (lf 963877532305375248) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 136352327729216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218709) (lf 120959097602084) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255332443) (lf 101159096746020) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159239) (lf 1135009369000796218) (lf 12282159239) (lf 12282159239)) (node (lf 140750441922720) (lf 131952670539852) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906676933) (lf 1044943972181205062) (lf 15906676933) (lf 15906676933)) (node (lf 8658067553) (lf 882806686598234160) (lf 8658067553) (lf 8658067553))) (node (node (lf 15100813465) (lf 9150404794865009737744) (lf 15100813465) (lf 15100813465)) (node (lf 51132458688581) (lf 9298023806540972556346) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408036) (lf 74770817613832) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309863) (lf 134152767569976) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496839159812) (lf 3195235) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 62125695688721) (lf 9150539907251877609496) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269653364884) (lf 990896930509520904) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 91269397528596) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 1597608) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297241) (lf 131955623329876) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585337444088922204) (lf 105015708942384) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727732019261) (lf 1062957271447273508) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 101715094462601) (lf 954876383787122766) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115943859833552900) (lf 7084369475098456277038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 990907379560972370) (lf 15503777959) (lf 15503777959)) (node (lf 17248952513) (lf 134148203708464) (lf 17248952513) (lf 17248952513))) (node (node (lf 1315106069256880132) (lf 1116971880478769168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 9150539929242110165056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 7748515291257270468616) (lf 16175194343) (lf 16175194343)) (node (lf 3326259) (lf 14093533244) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 16375513148) (lf 155653)) (node (lf 96218610196615) (lf 9298113855443775946768) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893165199) (lf 9150593972437638709312) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 8117459179931387346952) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342520455) (lf 3211625) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 11678318638) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1062924286098661384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 909808493555744788) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 13087719478) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 136353804124246) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 1564720) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672658419804) (lf 990902974870536228) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6789122479188201341064) (lf 1135030264486920288) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 56630687948871) (lf 864786791067549742) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044900) (lf 1062964973599031378) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3219847) (lf 1044942872669356080) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8707854102468317904964) (lf 1335443)) (node (lf 128104447402121) (lf 116558433779736) (lf 128104447402121) (lf 128104447402121)) (node (lf 63227757748243) (lf 1008926169741606988) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194349) (lf 882782497342259212) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 16443138197) (lf 11677564974) (lf 16443138197) (lf 16443138197)) (node (lf 121510733439179) (lf 105013293056020) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440393833) (lf 8707773011286746021908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1243006692703223812) (lf 16107724912) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126004372998078618) (lf 963865989043896366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 1062954527768805432) (lf 1876131) (lf 1876131)) (node (lf 1153060609204256988) (lf 11140464678) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 778273) (lf 105562780467216) (lf 778273) (lf 778273)) (node (lf 15637995717) (lf 8855401021365870575662) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803241) (lf 16376389748) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457297) (lf 1044956066809086000) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 127556905664586) (lf 13221568645)) (node (lf 15772115115) (lf 1134999475275661336) (lf 15772115115) (lf 15772115115)) (node (lf 8043744303020015894674) (lf 9298240000213807661152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 8117396131735627300876) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 3441023) (lf 9731940491) (lf 9731940491)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 12818284580) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 97859890708516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3691192343) (lf 927848737299611694) (lf 3691192343) (lf 3691192343)) (node (lf 1564847) (lf 105564391178304) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1062957277017636932) (lf 7047258149) (lf 7047258149)) (node (lf 2056383) (lf 11408900138) (lf 2056383) (lf 2056383))) (node (node (lf 1826959) (lf 1134999474738790416) (lf 1826959) (lf 1826959)) (node (lf 99739700883462732043010058) (lf 1116992771199696950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 81372987424776) (lf 16846250187) (lf 16846250187)) (node (lf 3490079) (lf 1098979471933276216) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 8707908158857985982556) (lf 11208417415)) (node (lf 96218744414351) (lf 8265006119719660945432) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 882810539452432392) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 129751768203276) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892968591) (lf 10939990040) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 14630469708) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553499295956) (lf 134155384815652) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980599019) (lf 1062950674377408548) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 981891934036115520) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 1080980470076670036) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 13557555274) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 1044936275599491120) (lf 8657969249) (lf 8657969249))) (node (node (lf 303139) (lf 7822284257551779889168) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 9298167921729048674362) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177957) (lf 8117369107938839773192) (lf 16175177957) (lf 16175177957)) (node (lf 3309867) (lf 945863679390810172) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3326269) (lf 8117459212916736180292) (lf 1106053)) (node (lf 127004935774343) (lf 8855446040869469945872) (lf 127004935774343) (lf 127004935774343)) (node (lf 1974479) (lf 9298276011418640646208) (lf 1974479) (lf 1974479)) (node (lf 1974385) (lf 120955406614536) (lf 1974385) (lf 1974385))) (node (node (lf 11342520453) (lf 3342697) (lf 11342520453) (lf 11342520453)) (node (lf 11289920815357025861650) (lf 1376332) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164759) (lf 122604942032908) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 9932603412) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 622627) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184537) (lf 138553095848026) (lf 136902151184537) (lf 136902151184537)) (node (lf 876645) (lf 882810542271004722) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 14764703780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 828750302635278472) (lf 6420151563962208682000) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12027664488512300269574) (lf 8265006131814288850990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098148) (lf 14765514844) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293443) (lf 13288128560) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3211591) (lf 9003074065242245660740) (lf 872488965)) (node (lf 127554691580040) (lf 136349643374616) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 1135039055815114828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 990868890009763852) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 134152768077972) (lf 131953073193006) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510733373595) (lf 945860935041040404) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515496) (lf 120956211920916) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1243039678253408260) (lf 107214062026798) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 173727132655674) (lf 837769597523804214) (lf 173727132655674) (lf 173727132655674)) (node (lf 1892515) (lf 1564732) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 990883183661121574) (lf 1007735) (lf 1007735))) (node (node (lf 1319063) (lf 131951059927056) (lf 1319063) (lf 1319063)) (node (lf 15637995657) (lf 9298239972726016966702) (lf 15637995657) (lf 15637995657)) (node (lf 1925227) (lf 1062977062656868447) (lf 1925227) (lf 1925227)) (node (lf 3195157) (lf 101167015591986) (lf 3195157) (lf 3195157)))) (node (node (node (lf 882786900221427845) (lf 3195219) (lf 120960372670546) (lf 882786900221427845)) (node (lf 8633913991695749628042) (lf 8855220865286147522584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 108864469721158) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 7453367388276404027404) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 878285499884830736) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 12885524544) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057749) (lf 111063492804644) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 111055640854564) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 1116999921649516590) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 1008911880922333248) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 1099000917779185732) (lf 7852564549) (lf 7852564549)) (node (lf 1958111) (lf 107763548586026) (lf 1958111) (lf 1958111))) (node (node (lf 4362346521) (lf 7895990169053459496976) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 9150539923744552026166) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 74770817515528) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 108863999754296) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 954846689524023320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 909832137216704520) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 9003001976861882023948) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035172900632860393480) (lf 837759151089598488) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416639145) (lf 16912449612) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 882810541734133802) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 491556) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 113262784528460) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1728707) (lf 1008926174573494362) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1004423676739420234) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 108856349261872) (lf 17249050865) (lf 17249050865))) (node (node (lf 1368227) (lf 9150449830861283524624) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 1080969471202000960) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999)) (node (lf 3522863) (lf 1062957271447273532) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 8117513256112264724548) (lf 1597573)) (node (lf 127005875298439) (lf 9298275985030361579536) (lf 127005875298439) (lf 127005875298439)) (node (lf 1974497) (lf 1008919572671742028) (lf 1974497) (lf 1974497)) (node (lf 62129722695729) (lf 8560280116893024223240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342651529) (lf 3375473) (lf 11342651529) (lf 11342651529)) (node (lf 12550824083) (lf 14631108698) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 891817738975625228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 107762072190996) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 13825761358) (lf 12013723795) (lf 12013723795)) (node (lf 33539064487979) (lf 136355548954736) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 11946156082) (lf 942187) (lf 942187)) (node (lf 141304224719069) (lf 1044956066809085988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107389979) (lf 8264825971336519286800) (lf 6107389979) (lf 6107389979)) (node (lf 15503843527) (lf 954858784151928878) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 15570821224) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211529) (lf 1044946171204288560) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 120959567364166) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 864783497632940056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 118211795902611) (lf 9298113889528636407886) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 882782497342357516) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1044940126843371540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259417144) (lf 8707854076080038838292) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876933) (lf 107215269986368) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 963870387090407478) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 909834889686761540) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 8117459196424061763622) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 819747500822282256) (lf 1269911) (lf 1269911)) (node (lf 127556637982856) (lf 7600923349557583544374) (lf 127556637982856) (lf 127556637982856)) (node (lf 8255266859) (lf 630578717038575624) (lf 8255266859) (lf 8255266859)) (node (lf 3375385) (lf 120958225186866) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 8707854110164899299410) (lf 4764803079)) (node (lf 15839084684) (lf 7600878297068635340824) (lf 15839084684) (lf 15839084684)) (node (lf 64327135158341) (lf 666607518017028104) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 8707745985290935238668) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418967) (lf 119859653066816) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709890978005) (lf 1564708) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615731) (lf 134148203610148) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429659287) (lf 1116999922186387510) (lf 14429659287) (lf 14429659287)) (node (lf 106115624272032) (lf 116559507521612) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443580645) (lf 13288333382) (lf 16443580645) (lf 16443580645)) (node (lf 2105473) (lf 882803388063301680) (lf 2105473) (lf 2105473))) (node (node (lf 6510092321) (lf 819734302119346192) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 9150666024534118629430) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930661) (lf 1098953083654012936) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162407) (lf 120958627840056) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781505959233624260750) (lf 9150512885654113337368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 12818907144) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 990873288056274964) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 1376291) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719513) (lf 136353267253326) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 11409285162) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 13153894436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345582600) (lf 123158389325900) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11953868503918561476612) (lf 1135030262674980960) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 14094426194) (lf 16040911015) (lf 16040911015)) (node (lf 17249018081) (lf 120952453562416) (lf 17249018081) (lf 17249018081))) (node (node (lf 160535408844834) (lf 981863889644388368) (lf 160535408844834) (lf 160535408844834)) (node (lf 1695823) (lf 9150512907644345892928) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 9127297032) (lf 7584210991) (lf 7584210991)) (node (lf 3195187) (lf 13556596796) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 127556503011396) (lf 1597575)) (node (lf 8486322021408760414342) (lf 102264782405656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 1080980466318344268) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242032) (lf 81373255860236) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5033271307) (lf 3506545) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 16912810108) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 105013292859412) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 9002893894868871446548) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 15033172003) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 864786797241565230) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 882810542673657912) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975724) (lf 1099008059235991588) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 11275468816) (lf 14698111115) (lf 14698111115)) (node (lf 15503777927) (lf 9150512897748741242926) (lf 15503777927) (lf 15503777927)) (node (lf 16712016101) (lf 15838576735) (lf 16712016101) (lf 16712016101)) (node (lf 3195149) (lf 14764703792) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 8707854103567829532742) (lf 4630683653)) (node (lf 12550791339) (lf 981877087944785944) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 9298239993616737894484) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 1044912086343614476) (lf 16577896691) (lf 16577896691))) (node (node (lf 42332338626571) (lf 3506557) (lf 42332338626571) (lf 42332338626571)) (node (lf 93694038668630720082395158) (lf 136351656640566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956382669815962) (lf 12818186276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 93461709930532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 954846693886673028) (lf 136350717116483) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516143) (lf 864793394311331898) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 13154902084) (lf 1876069) (lf 1876069)) (node (lf 2105535) (lf 127554489745446) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 954855489643642896) (lf 1237135) (lf 1237135)) (node (lf 43435877294091) (lf 9298023804341949300790) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906726091) (lf 666607514057605128) (lf 15906726091) (lf 15906726091)) (node (lf 3490073) (lf 909828284765143096) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 134155183489116) (lf 11208302727)) (node (lf 1433647) (lf 9297996766251510611992) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 860280996443275272) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 8707773006888699510796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222795) (lf 1008913528579162128) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 138551351017536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 122610311200804) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8255332411) (lf 882806686598234148) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 107215269232704) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231119008) (lf 136350717116492) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 1062958376529264710) (lf 16443547845) (lf 16443547845)) (node (lf 8658067521) (lf 891813885987192880) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329809) (lf 7084387473004291375120) (lf 12953329809) (lf 12953329809)) (node (lf 59928551710789) (lf 954865381221695546) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 882780298319101960) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326247) (lf 8560280143281303289912) (lf 3326247) (lf 3326247)))) (node (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (node (lf 62126769446929) (lf 8265123213309972791320) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098995421161226388) (lf 990866691188293640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549845) (lf 9002758786880050085908) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805715085) (lf 11677319203) (lf 10805715085) (lf 10805715085)) (node (lf 12953526441) (lf 136353669906516) (lf 12953526441) (lf 12953526441)) (node (lf 1585320401457348640) (lf 12818284592) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727329366109) (lf 1098986069003108388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88520954912905) (lf 1135020366734786638) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369674949) (lf 8264961095818015064110) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 990907373118521426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248821441) (lf 909834881834975280) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368103) (lf 1134986279256686608) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 9298113881832055013440) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 107761266884616) (lf 16175194319) (lf 16175194319)) (node (lf 3359031) (lf 990907372917112892) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3178813) (lf 1044956066809086012) (lf 155655)) (node (lf 127005338443943) (lf 8855401004873196158992) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714383) (lf 9298167925027583557696) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 111059801817096) (lf 16040911023) (lf 16040911023))) (node (node (lf 92918464454789) (lf 3228009) (lf 92918464454789) (lf 92918464454789)) (node (lf 11289668611578869858322) (lf 12215189558) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12618104422856248573974) (lf 1098983321566609416) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 9932505108) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 12483584058) (lf 5570207763) (lf 5570207763)) (node (lf 16711622809) (lf 123159932829786) (lf 16711622809) (lf 16711622809)) (node (lf 15101304993) (lf 778288) (lf 15101304993) (lf 15101304993)) (node (lf 114852675792889672658419772) (lf 1044946171204288548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720660063086346376) (lf 1135043456478969976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 47834057990151) (lf 7600923345159537033262) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 1062964968028889170) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3252619) (lf 1062957271447273520) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3293509) (lf 9003002007648207601732) (lf 1597587)) (node (lf 128105521160329) (lf 119856968712216) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020456222141603906) (lf 1080983764853276748) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194345) (lf 909804095509135372) (lf 16175194345) (lf 16175194345))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 16443187349) (lf 113261375242286) (lf 16443187349) (lf 16443187349)) (node (lf 138003542139091) (lf 882810540257738772) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440295481) (lf 115458653700116) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1243039678253408274) (lf 16644333688) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 1126004372998013082) (lf 1008901985317683246) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 107764957872188) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 101166210285606) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 9664299024) (lf 188431) (lf 188431)) (node (lf 13356277897) (lf 8855446057362144362542) (lf 13356277897) (lf 13356277897)) (node (lf 16175145129) (lf 1062970471157170268) (lf 16175145129) (lf 16175145129)) (node (lf 3490065) (lf 1062970465587003440) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 129755928952906) (lf 10000375941)) (node (lf 15771984011) (lf 7084333434206809341976) (lf 15771984011) (lf 15771984011)) (node (lf 8929188018558074372242) (lf 9298276029010826690656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 882782497342455820) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940485) (lf 3473791) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957911) (lf 123157785346106) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294605) (lf 107764957872164) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058410315284712) (lf 101158828245028) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838675991) (lf 1008913530592428078) (lf 5838675991) (lf 5838675991)) (node (lf 1581121) (lf 927847087629516864) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1062957271447494724) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 101166478721066) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 6715398548333900709904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 1135007169977614390) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 8117233999950018412552) (lf 16846250155) (lf 16846250155)) (node (lf 3522847) (lf 7453367412465659838520) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 8855301930079440338968) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330785941) (lf 1004410478170505224) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664576213) (lf 134149814779916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7600842263877932630150) (lf 13087473688) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 15033172044) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 12819152934) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 1098979471933243428) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143619751945) (lf 1080971125838446656) (lf 18143619751945) (lf 18143619751945)) (node (lf 1614019) (lf 1117009267095699540) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 13556768842) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 1062950674377408560) (lf 8657969217) (lf 8657969217))) (node (node (lf 319523) (lf 7896071233846752313360) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 954868679756578880) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980517101) (lf 8707664918298619166728) (lf 16980517101) (lf 16980517101)) (node (lf 3326251) (lf 13153894460) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 111063828348996) (lf 1138821)) (node (lf 100617059360903) (lf 9150593946049359642640) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695889) (lf 954876376337989708) (lf 1695889) (lf 1695889)) (node (lf 62129856946281) (lf 127552476479496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550856883) (lf 13825802318) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 105012756086796) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 990873288056471572) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 1335372) (lf 10403094675) (lf 10403094675)) (node (lf 136901614182553) (lf 131956428636256) (lf 136901614182553) (lf 136901614182553)) (node (lf 942181) (lf 891817741525762098) (lf 942181) (lf 942181)) (node (lf 139105067245789) (lf 15570108452) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 828750302635262088) (lf 6715299469142098378768) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12027736546106338197510) (lf 8855301942174068244526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803303) (lf 14764728412) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 990900775847247920) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 111063962566726) (lf 1409359877)) (node (lf 1044936279962468488) (lf 138548666662936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222074355730) (lf 1135043453861691468) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248952553) (lf 1044912086343516172) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 134152768077972) (lf 136351119769646) (lf 134152768077972) (lf 134152768077972)) (node (lf 138003542139035) (lf 12819005460) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943288) (lf 127553281785876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268876947) (lf 100066832859171) (lf 10268876947) (lf 10268876947)) (node (lf 1423205656265465914) (lf 864791195288076342) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990891) (lf 778300) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 7748515307749944885286) (lf 1007727) (lf 1007727))) (node (node (lf 1319055) (lf 136349106503696) (lf 1319055) (lf 1319055)) (node (lf 1908933) (lf 9298276001523035996206) (lf 1908933) (lf 1908933)) (node (lf 7315742795) (lf 1099005865245966440) (lf 7315742795) (lf 7315742795)) (node (lf 3277077) (lf 7748515314347014651954) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3277139) (lf 127557442535506) (lf 1105927)) (node (lf 15906201741) (lf 9150368770466037219352) (lf 15906201741) (lf 15906201741)) (node (lf 51132995625029) (lf 1826879) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 107761535320076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 107213659176976) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669463) (lf 113262583201856) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057741) (lf 122609103093796) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315186360) (lf 393252) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893331) (lf 837769597188259894) (lf 10268893331) (lf 10268893331)) (node (lf 96718788228421268288176160) (lf 1080969474960392256) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564517) (lf 909835989198389318) (lf 7852564517) (lf 7852564517)) (node (lf 1958079) (lf 120957688315946) (lf 1958079) (lf 1958079))) (node (node (lf 6509830169) (lf 8264925050528321617936) (lf 6509830169) (lf 6509830169)) (node (lf 129207314768011) (lf 8265105215404137693238) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930667) (lf 882780298319003656) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260709) (lf 111063023042616) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664260774) (lf 981868287690899480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206597) (lf 945860934235734024) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 81367081975828) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035244966473436872716) (lf 878307490654584856) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 12416639129) (lf 116562057658446) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 1004410480452206634) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 120952453562404) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 117660831105100) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1613893) (lf 1117012565630582874) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1062960575552520266) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 111055640952880) (lf 17249050849) (lf 17249050849))) (node (node (lf 1400995) (lf 9298023783451228373008) (lf 1400995) (lf 1400995)) (node (lf 12249124496039062568972) (lf 1116998268757835840) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211051) (lf 8117396129536604045320) (lf 7584211051) (lf 7584211051)) (node (lf 3211569) (lf 1098986069003108412) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 8560235113882099269700) (lf 1138823)) (node (lf 6715398561535624495238) (lf 11275534360) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1843345) (lf 963886874261880908) (lf 1843345) (lf 1843345)) (node (lf 13577380161132323242088) (lf 9003001974662858768392) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6198790635083801870468) (lf 3441009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16308986035) (lf 15033761888) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553853078) (lf 12818939916) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 8117450179329202356244) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (node (lf 67624059232307) (lf 138554572243056) (lf 67624059232307) (lf 67624059232307)) (node (lf 942147) (lf 14966734898) (lf 942147) (lf 942147)) (node (lf 141304224653533) (lf 1062970465587003428) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627475) (lf 8855121781696298680336) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 1008901980485681198) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 15570108511) (lf 15638257833) (lf 15638257833)) (node (lf 3293449) (lf 1062960569982206000) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 127556637229126) (lf 2483134469)) (node (lf 10994736881380318601250) (lf 92369177903128) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361361107) (lf 8265105228598277226574) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 909804095509233676) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 12214435894) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 1062954525352886292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710125199416) (lf 9003001981259928535060) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 117108257235077) (lf 123158389915744) (lf 117108257235077) (lf 117108257235077)) (node (lf 532543) (lf 1008906383364194358) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819)) (node (lf 2105591) (lf 115459861659686) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 837761899331797008) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 6789032397843495747592) (lf 7181262891) (lf 7181262891)) (node (lf 3408153) (lf 127555295051826) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 9003002015344788996178) (lf 4765048839)) (node (lf 15839084684) (lf 8264961083723387158552) (lf 15839084684) (lf 15839084684)) (node (lf 46734814781461) (lf 105012487553032) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 108861046964236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 107212048007184) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218715) (lf 778276) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615723) (lf 909824986230177828) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 1135007172595253302) (lf 12282159251) (lf 12282159251)) (node (lf 140750441922744) (lf 117659019165772) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 14966898758) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 11945787440) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805780625) (lf 7822239221555506102288) (lf 10805780625) (lf 10805780625)) (node (lf 1053962173196812426) (lf 864793388137316410) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722662989) (lf 7231889363602151653384) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211559) (lf 127555697705016) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188959098322862084) (lf 3539297) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416622097) (lf 9298086838244058185752) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098999269653364932) (lf 9127583752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 7231871355800711905300) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731956873) (lf 1376419) (lf 9731956873) (lf 9731956873)) (node (lf 101717107875993) (lf 119860995244116) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827023) (lf 14966669354) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 990899676335603748) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 136352529055820) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940561512599404548) (lf 1117024660258488432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 14093639762) (lf 16577781959) (lf 16577781959)) (node (lf 17249018049) (lf 127550328635440) (lf 17249018049) (lf 17249018049))) (node (node (lf 1315106069256880132) (lf 1008885487811264528) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 43435743043599) (lf 8043735284817523802176) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 990866690986704904) (lf 7449731119) (lf 7449731119)) (node (lf 3227955) (lf 990902974870536252) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 129755526299716) (lf 1204363)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 1117009263874179148) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209264) (lf 76969035464716) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5033287691) (lf 3539313) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 100067235512366) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 860280997248581652) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 95668786528302) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 12819300408) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975708) (lf 828753594659766310) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698373275) (lf 95667175669776) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 8855392014166615818286) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 15839518828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293453) (lf 15570108464) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 115462277578826) (lf 4630814725)) (node (lf 11745452171) (lf 1008898685709058072) (lf 11745452171) (lf 11745452171)) (node (lf 133605092909203) (lf 8265123247394833252438) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 7231952416195958210572) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855654) (lf 138550679928886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 14965669924) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 93462515236900) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 136352529449080) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 1008908582387449914) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 13154115652) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 134151559610406) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 1008898685172187152) (lf 1564823) (lf 1564823)) (node (lf 50032947060747) (lf 954863182198439990) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906726059) (lf 7231790284410349322248) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 945857082320977976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 129757942218856) (lf 13355786375)) (node (lf 26941189349415) (lf 864774696439644184) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 105012487651336) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250566740) (lf 115458116829196) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892706443) (lf 1080971122617221136) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 13825065036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155924) (lf 127556167467044) (lf 123160135155924) (lf 123160135155924)) (node (lf 8255266875) (lf 909828284765110308) (lf 8255266875) (lf 8255266875))) (node (node (lf 14429905047) (lf 927848738507571264) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 954876381975183438) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 1062958370959122502) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658034801) (lf 945857082320945200) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813457) (lf 837748700628860944) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 963872580610654266) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 9127198728) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162411) (lf 9003074058645175894072) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454791) (lf 3309923) (lf 92918464454791) (lf 92918464454791)) (node (lf 1369129474381430800) (lf 9150593950447406153752) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9003002017000365523092) (lf 1044940126038065160) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 828743699055116308) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805715081) (lf 11678277678) (lf 10805715081) (lf 10805715081)) (node (lf 12953526425) (lf 138552693194836) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695200) (lf 107764957872176) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 13288128548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715631349909) (lf 1135023667417153620) (lf 101715631349909) (lf 101715631349909)) (node (lf 14295801989) (lf 8855256906177794457646) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 1004423677276291154) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 945863679390810160) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10847144907794593103878) (lf 8043735258429244735504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 8855401031261475225664) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 8117450172732132589576) (lf 16175194287) (lf 16175194287)) (node (lf 3424567) (lf 14764703804) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p38219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x437c22350b98a2e37b477081e50f0a43627d6c1e50f9207e2415c5170da315fc1da46cd8da21cdc366478580623b823c1c7850a46147c3c183611f9a0ff41ea47838f0a145c6f6853d0a46147c77083d503ee1f243c1882b219920de86e87cc8fab118422d84551d163f547e9811321891e1628b8ded21963f6c29e801f015a390c01687851f920d7c3ea90b906f2433c8628fd48fab145c6f680ad1c8600b429e88270f1e1f4487447858a2e37b40568e43005a02dc7a381e9003e432c7ed853d0ab63b847ec85b103ee1f243e687830f0e21e444887851faa1f547e983650c6a146c2b283a31f991f56291852108c6430a3c2c6fd07da177a28bd0d70a2e3f543c290cf06de438c8734517a1963f6c86d86351fa61e1400f85230a421f547e780ad218a1294721844b0072120c8658fdb0c6a3f4c25285170a2614f4291851f07a20fd41fe8fcd06f20e2c3efd083103d1f568658fdb21b618dc7d686351fa6146428b85150f0a026400f853d0a4a14848728e4301563d1c41b83dd1fb21f5477081f70f921f443c1878f0fbe209c11d8313053e0de400f85230a42348c226844702be1a7c1d58496906f1e148658fdb21b618d47e985170a2a026400f853d0a46148485c881f104e1e0c3c788370fa20f1c24d844908ce3a2c01e90e983ee3b82873d0cb0afe157a872c36f219615fc1ef90e30abd436e3c290db1fb2156c7e490e5219e3f548738f47015602dc87050cf87d20f6c86750e78a7a436c7ec87d51dc207dc3e8878f104e156c7e4835f0f0a007c8658fdb21ce3f3c8628378a1cf14f486d8fd90faa3b840fb87c90f0621e42ad8fc906be07942db851b0aca0eac7e650c58a46148422684552189439686d8fd921c714f48658fdb0f0a156c7e490b9104e1e3c3e88ee103ca1f540fc50b986be0ddc1b98039089a390c05490b8911f223c45a8878a1b715fc2e690cb0762157a3c2c78521af0ec47e441f583ca07d285ec1e5217942ae2d785dc8f0b436c8658fdb0a46147c86b87c90f06212c3c280410086390c74583df07d211847e78fd521560f5a3c2d0d70fa21e3c4138ee1007e0d7c3c290cb1fb614f429285230052437c745846106f1438672183df1f9d437e3e8878f104e0d7c8658fdb0a7a044c7e9845506f1435e86b8ee0a1b73b8401f835f03ca432c7ed853d21b6010c74590df2169436e770803f03ca1e148658fdb0a7a1494291802921b6437e413878f0fa207e286dc35f216a0dec745845502263f4a3d7c8250f161ebc09547d58ab63b8401f8fc88f0b1f5402e8f2703ce14f4770803f1f92156c7ec878503e91f563ea90db1dc1208e41190dd914e224286dc05d1e4e079c86cc53d03f11f56027805f1f9a1f243c187d500ba3c9c0f3856503fe43647a3825f1ec1436602f8fcd0aca1f243c1804f0fa21e3c413882b06c214f43c28fd90ab6093c7e48e43071e0ddc1fa83df21ab425c7e747858a7a1e12442c6ff0cb91e163e58785110a017c7e6856521761622865c5591fb243548658ee10aba3f2486bc03f0a7a07da86acee10aba3f2401f835f0ab23f6429e90d106ee3b842ae8fc9007e14f4869c8270f1e1f440fb50d187ba0fac867cfcf015a390a865c7d10f1e209c3e4878310563b842ae8fc9007e0d7c2aa8fd70a7a148c28f90cb1d160ddc1ee83eb1f9e390c02380c901f637b41ea90cd87ea0ff47e6856500aa0e3a865c7d10f1e209c770855d1f9200fc1af853d21963f3c1ee8376a19715747e485230a3e433486583d6a19b3b842ae8fc9007e0d7c29e8378a197115c22e8fd5094a3f4a864c78b11421972863c69f02be0b6a862cfd32187129422450c1906e22d440f50bf9bda03ac7b050bd806e07ea85dc6151ec142e61af90b51d16007c0078d1f1a460ddc01c80331c8637b4053813d216f05f40bb81c6a16b153401e846106f542ce29a8521070142c622c8107025542be2a781faa15b1a7c0af8494a157126c2528fd306ca18d4083842ca15304ac853c7cf214b224c3d746bf8d721afc3a950a38f7a21d445850a1835e06b4139874705b9427e2ff8272a13b1b9c25c509786d6425a84dc57104460b2c032821ca13316bc1f085dea12f172405b83d4a12b1bc419150938a76182c31f8752a12314442c4508f821e04340e35081a1021f52846c34504e11c9627b860908111c8e39187350e491f7603380288f231e443ee508b8fb620ce4348832a1131ccc30f88bf210f230444a5085916a20da841c7831055420645a8882a0e70d9c839507f916a1f7a83ec3e11f0541ee0aa81c6909f1e2c42750798aca0e3a83bc78511091fe63c587f8905b1e1441650758eb2187a3ebc8b70fad41ce2ae8475070109b61a2826c90771e3c41d5071916a1f523fbc7f7114e1f82837c87120db226c3d2506b82b205740144fd182b6055c0144fc782a2053c014435b867e0d6a1a7c0690439021e19b834e80ff01fc043802892cf1cf439c823f04e125264a48fcb07be3f424a4c3e307d23f1a4a0c1ed003a14ac10f41f783ca07da46fc73d0e6a090c19348d591be259c46a827b1281237e835894904ee237a835c27904fa234270cc06100ca071a4e8c27904fa27426dac049070136ce6da8db3005a00c470c4db39b6a36f401b8db29b6b00bc01a803b1b6941a68348e6507d2416a834c3eb07ce3982833c1d50699) (ReplayFast.packedGroup 6 0xb7216fc34305bd110e1b6844286530d04194432386820c8a190c341064108760f6821c843307b410c421f83da087a225c36d089511161b68444842f07b410b449989ea126224bc4f5092d125627a849485af0d0c16b42db86860b6a4b3c0dd12cd0a7e0f8829e849b07bc12643a186d20e821eac36b07a90f5e1b583d688930db4224449189ea1242249c4f509250d5e19f835686ab0cfc1aa450b89e2142a25ec4f3097912e627984b8896f13cc25b44bb89e612ea8aac36922f544f61b6913c8a7314e48aa50ad89ea42b2863c343218d426e0f6909aa0e7012c839519782de465643787b9915a1ee2138c217043a15d41385193869e08742b883b4a32312a40e3518f807a0de242ec87510b91ffe45687fea31b17fc318518b847a0c8273ec65b11470de441388a29cef39dc73e518983b20d6a8c3c7b1114546162bc85710d91460e2ad8380a303076c0c6517f833a42728bec05d00d20ed2135c75304d6071a8bdc0690af60e828bcc1f10dd21b8c14f517781c20374014437986be0de28bac52b003a086a8b9c4e90ed213fa797c4db0a15237e0cd88de9cf339e422c84551d2939e675384612025111e1b684469cef39dc73c84611e5d39de22c84551ced45c60aa8f38a02b116480a516f81aa071a8acc1d522b112860ca86e1083e12828b6c1d7030945ae37483228a0713a428151698bf617e429d51678686054c16b516589d21d8427f86ad165f21bc455c8ad115528ce5978a3505ca28ca597c2e905ce2cba8b1c8e905d224d2600cbf917fe107c60051618ae216aa82bc05d0086025a813ceb7204e115c82b47b386be00f409487b306f1111e326844696772cec521515f8eda179c38e4f3989ea1a6c1cc84969cfb39f479c84571e65111e08e8446a2bb2c442658aeaa2b70ed41fe83a0a2b313a43b484ff219a021a8abc36b0b9214ea8aac52b003a08728a9c4f103b61dbc285432586820c928a8c1db0a151f9e40787e696772d441718b3aa29f044c224514d802a007404b514ba27644fa8a4c043027a451e00c8096a28b3c2c2278ef4a2870a7c01482492283066c193513f80ba087289ec4f309ea110a89dc5790aea1d4a89cc23d06450a2e0f5828aa26f115c6fe5135869227b46048b9184f62e42899c36d0226111a7fec4571ff944c63748324a25f38342298e08a1771db485d43598ee20d62896c36d088d44ae445879790d21e5a894c1ed0ae20862843c33f03b20d623f4d0870fd1449e0658262864f0d04193512586821ba41934273868a09ca891c5430b1544860f4809b046939ae1378e5b8c0e180c29d437586be0dd272ac3b508060e82726ce4d1caa39441ee8e6a9cab393472d83db1ca939762a183789cb70f84726ce5d1cb60f9c7264c298e7e1cd43674c27984e30b42628c28a23f055424a511d87c60f7c812511b835606d40c3511983d2029411d51178a920dea413c869104d44560d581b5031921f6083803b08b242bc85381288f6321a43d847b39052203c3d947e58a4e14a437a434f8af60d3a3f0c5530ae2438a3ecd05b07ba0f9480d8db51cc11e9619f877d03c20d62344c7710e4105260e9876509d217d419e80cb062621ac43888c111361efc3f488bf0f4a2264887826301de03c430e861f0466159c029809b005a16c429f823b0fca1f8443488a70f1a21f43ec800b0a3608040a4868903521ccc0c886d3064d444e3be911183c20d6a887c5f5067a09ec0658260a21b1dc41ad510b8eba0d32280c4e90eca1402884c1dd06b5441e1bb85d90b1144162a39103806207da880c1e90c6e0c5414487f7046d43fe83f87c8a1fb438c3b58752a05b1af436287528473029411c47f3916a1fca0c7c18f0a9e152c816418f9df6151c77e418b831606b40c750fb8272120287cc11d08950b0619d82c0a1ef07ec41050cb866e432a87ac03306ed43ce1b4806301ca0e82878c2c5069d0a6e0148fd105360b6a877c0ad07a543b640890eb91821fa2874c1550319439e3b284e90be60fec30f90e5a10e2102871c6e50dc614ea10dc1ed0435437e05683d4869f07b41a750db8b8a0f541e880210dd614ea1aec33f06b943662aa86c30b55434605683d6a19f1bac21b84b8a19b2064439c87510e5432e0ea8350a18b011c8478028a1870d0437890bb8bf21d4a85cc5930d8d224606c888f83ba0402415c51b111e177a3eac461020a04aa3cac56900ae0e423c7c1d703191e2e059852d0a56149c126819700511e1e0fb878580ee1e0e3e581fb916e1e520fcc53d03f23f5c2ab8ee11f92079401f81fb1f821f443c788270f9e1e2c45087cd0f0e22440fc8fd70aae3f241af8ee1007e15547ed85531fb214f437f878306f6177c3ea85af1f9d1e0e0fc8fd70aaa3f6c2ab8fc90aa63f6429e85230a3e0f7486883e71f9e3f543ea83d7110a129431a8fd28a2f03ec06441f98a2e37b477087850f063f3c29e81f90ab63f642d781f70f9a1e1c448882b2176176a415c1f90ab63f648658fdb0dfe3f020fcc5171bda3b840f287850a7a07e485c85171bda3f242bf90cb0abe1e143c18fcf06c63f6c29e87d10f1e209c1bb837907be0f6c226846108aa20ac7218fd51d163f4c02390df091604f40c681db0bd2139285cc5171bda3f2486587850f063f3c1b18fdb0a7a148c29090b90fa21e3c4138379089a118422a8e8b1fa6)) (q (ReplayFast.packedGroup 6 0x394139526f8d1a0b02936c199038d49ae179835d24cb1cdc39c9264a4d308fc846511782aa445a933d0770a354986101826f04da1d1c93052658406498e1399261837a0b7292fc43121591e76416879ca35303948d4525d8f4220a292dd0771041496603681fd0afe08ba92bc049230549563789253848a0c9a915c34124554946021914b0051493e8028e8d08c23f9a926c1810086452c04b518ba316466a925c7b9102a0d42924c19f0649491e42c886ea35b46b41fc42f585ea1e92922c0cd01dd490e8ff83788f5303343d452138bb2484a920d20d047a0d6c91fc1ab035e482291ec74123b148ee42a886b0a0548e63bd9108a46f055424b523583ba44323e1d06d0f85210e4308842a467140c8ca8174a4631cdc39f87209c771dbc37487209c6f38ec71a83db1c6d48be34b8752a45b0ee42fb83f8a4571bb419292298c8e1d4a913c77b06b548962c59223a0ee1f2a910c73904e5487e40c88730a05487690e83e907c63df290ecf8307be3e4a90dc5c7049948663788326a42f1b9c26b8720a42b1e047d65213819617d43d45211847a47640db9124a35b46b4077520f819609dc077520d847a1cd439c8327241706dc8ec414984f60522904d1d90e820c9a83dc4f520f5481e38492059142204a8d9d1b30c39480e281919502e5480603681fd045947fe3e98828a3fb06f40c251fb89ae142a251c6e10772128a8fcc2410b9547de1a691b102e547d67e882dca3e7034c1fd51f18de612f28f7c1d906120d728f6c5e50a7547ae06380c5005147a625e84bb086213928f3c68d029a121a8f2c08f23c7075c08051e182a60b6a8dec5f32379477e12a91dd808e03228edc087238a03ba8ecc23d2119475e7e38186a3ab08cc12a51d3835e06f40c351d182a60b728e7c05d043547362b8821aa397051c0b948bd8be60fe2407c80f117947260cf86f3097518863a384968c371884394861aa38f1d9c04351c58f4e20628e1c0d9211947063b480868fd721cc3f551bf82a606228dec0cd07f146ee44c861ea3731b9c25d51b79036227a8dac1df0a1546ce8d78502a3631ef440c51af90e622728d6c8410f4546ae2ff908ca353182484651a78bee098a8d2c84f1049468e42c8484a34306f40c6519fa336464e384918b914221b28b1d06f01e1456e41387c48fcf1f9c3e3514b80b2016c0e3514380161f1289cc5530b551ea6077861d0f52227a893c017012d39f62a68e7ca23b154c8b051178726125a885cecb0a9a3b52883c0dd04d943d62ff826e82930d040a450db8a7e441a85dc1f1228542e62a68fac84d70d1413550af86d6456a14dc343053509c60f68270a14307b48c94e6b868a39aa83cc1ed2295419e018878689ff1d8427f48858a9e2212797c341231539762788f2e894313ac2504b3b87ca4472519c0331cb9232e37290ba9193458c49f48c7867a449a462c345227123065198b3a8fc307b43f048bb866e442a43ec1e510f922e61af9116916f0d7c87a42398b6e08e245ac1b1214122b61b09078914f00ec857489b8a9e07da43ac36b21b51f5601e87d490d31a4485c48638a8a07da143c1eb050d07ce0f281f286a30cdc1a84261867a098211bc1e9046d08ee0f4823a87930d8c1e4438b86c20e2a1c8c36107210b0e19d82c28403079c10041ff83ce07fa131c33d04c50afe19d82be857b0cec15e431986720c6211ac1e904690a360f5828c851307ac144481d866e419a1a6c33706990dde1af837686e70d7c1b9437b86be0dea215c36508550e361b0838c871f0d841c7442786ca109a217c365085d10a61b28428894713ac25143f989de0fe23e0c81d0f81206e40e881a9007207440147ed903a1fb23d4c81d0f5106a643a81a8907f21d441f484790ea211a407c87510c51e9e43a87a68f7b21d43de480d901e20323e9c80f0fa51e8640787a08f33203c3cc47fb901e1fea005c8690015219e43488668f3f21a43cf485190d2214244cc89b1131211644d884490b322b442c48a1917622e2430c8bb10c120f645d883c90f7230443d478d91821e3242fc8c110bd21564608854908323044204805918220123fec8c10ff9224e44988a090cb224c43248099126202241cc8a710711fc645387f08fdf22dc3f74879916a21e23c0c8b50f01212e45a884a8e67231c39948c391961cca45fc8c30e652206464873290ff2314399487b917e1cca28dc87b0a3521e643c851a8f8f220428d47c590fe146a0d4c7c503511f0e3e181a88f831f1c0d447bf8f8206a23c6c7bf0351002e3c6800a8f131e2400547818f02002a8cec04b08e20e02242c4ed0909121e276848687f713bc1fd43c586c60f121e3c363078d0f0e1b183c2885b0d94216519b89d213fa27dc4e909f513f627484fca3070d9c8c1517f89e645fa8b9c1d522e545ae1a0916aa13b13cc84e4359867e0d628a8c4f122a144fe0f6913e9b6b0d9c6da511f89ea447a8abc1ef22ad44c61a09130a29f0db48a750f18af643c28ccc1d30a01432e3b490caa23316dc88c50ef86d643ba87cc64d21f143461b590d0a16b0d7c85a517b8a9642f286fc36b21bd1e561b08794a167012485950cf89e6433a84fc345213d42561a0909484df0d141374275868a09d2204c4f7081112d627984b487030d9c1c043d986d60f621e9c36b07a50f461b583d085b30d0c16c42dd8686) (q (ReplayFast.packedGroup 6 0x18ec9aa8cd0a69f4ce49a78cd4a6ab0d0c1a283e707d6336c645846526a71294056844907ae00649a8c527043d46b601987d1104e22dc1f583dd23594d3e69e8c63269e22da631c03118c54d3e0188d9b07d60f7443191ad8aca01543e487d10f96420c3cb9077115a01e403b85890396033430a860f23594d3601887c910c54d2e1a083451aa7172405b824c9a0307dc3e58d0120ee31fe30a858898c74cec4144c5d8aca0d8463f4c5399ce4cbc629853d0aae15742ad83450686147410f805d0682147c00b824d0a42006414f8c5d009e36546a98341068a09346798cd5006236840f4856506c2318c43187c918ff420c43c88ad0b6e16c41fa83d51add318e31b8d1298bb321c6418c6918fe315c62e8c630b620d842b281e50c6e21e49a4c7c903e9499e933858aa68f488c2c453458b1622349a1c7d3266d4cf6006838094e729cc864d0c917894cee3e98862a66300441c050c985c60b9c5f74d118a520a7a629cce70e7a0d0c3a5833f18a60ec41d78d11219232b436788c11a3d432667383b1267631d462983b1075e43249988caf005e01541a2833f1b2a36842b2933d0a8222342c48cd51a0a218c3e8879700ee4d0613d933f84fa2a8a998c3af00aa1134234846f266232bc6ca8d8d1aea041c99e883510a622b41fa93271aca1274216863b1a260a8c118533d805e1f4c4318cd4a44b15149128862a677339c99cd32f1aa5432662983b1089a41cc8ce846b18ea36546d08d8d1aea150431a8cd51a5a00c4431870121921f3a99bc03110c534460df81b10272061a656c73d06861d2c19f8cac835313bc06981a8931f263c1728990995b0c4433b86c699471f2484188ac98a74cbc1a08343068a0e04006800f002200ac02580450092085c10f85270a5215842cb824d192e1d2c0df8497225a0d041a1829f1aa60d846888cb518a6327464f8ca3195a151402a81e50136042c90a4d1199e60d8404d8d1118e94cd642887d09a23335402a834106860a7c0f2933521061e041c88107020a120c8968d10a66b1f24974533380161f42998c745037211a423784b8a65f0d0c1a2932d8af601a410f532b9a3e36843558d94a653168c363532786860d141e883d30a4e4c9600b821ea64716f486848378a9607dc41b9098a643005c064531f8aae467298ec3fd212d4c6e92181f6a63315941c55317894a4342987c55d261d4c5640087bd02dd19663e788930cb14c4e1a18345067e2dec1738a46a6231904340530f88de36d2986c34106864c2e08e864d053d4c262de85eaa60f155c6da51d5817647522edd0dd0bb54c16001800504761fdc146530398120b9c5dd53018c2a177297fc09b01854bf62b2805507214bee04a818ca14f00ec09490a703ed4be62b29122a5ef1cf43a586caa5eb07dc32d92f391261f3a978c641229d4bbe39e874b0d8d4bb61a1834524ff017410b50418bea49fa4b2c3390db221ea4b1c7fd1021258640d88c292bf07bc0f6826e92bb10fc24c43b986da25744af896312ca258420f83b9098e4102975c7730b4a18c2914c64b24511c2636c8708a4d300a48bb9268a5d300ec0f952e78cce19e472d52e5a11a09cc12082070a754b8e0aa8186a5c31cdc3a38630a5bf1a140a38486a5bb07641aa52db8062153c96cc0790f071e0c0fb47dd838e4a843ee52d7828e1d8496ac1cf02de1ee44378502a5a7067c37984b8a5a31dd436552cf81aa035c01451c5a38a0d42966c69d05bd4b2e0e99244a56f1a340a682c29123077406c8891256e4232964c1470d0a1212448d2af1122444c54b52c78fa61f1a962c2850ca20ac2399c61711321cca448d2b905fe077455f8891255e285a95cc1dd06a92afe180877706b9224696392c5157e1d6c0e781dd01b2224405592b903fa4abc0f780c724f20d6c1aa873705d614e41a78abd028a466c43787ff05861a349588b04a58f07741708354a58b07741aa8abf0eb6077406c92b903fa4abc1758a87257f073c95f52c190de21c4455889925821ad2961c4cf0bb21b648cf52c18e62185a95ed2a100512afe95e8abea57f140c956880310ed4af60ee875506b52afe0ee80d9257207f455f82eb06a94aee7e8802905220b6a95cc273256f1ce41ad52b5832e4ace14a8324957f07741ad8777246a2afc58c52b1a0d6125a55fc1cf0a0621bc3ff92ad157d4abe0ee92aea18b02ac0f790c49123077444892af85fa0d52948c2e725214ab6173814520d31a1c1614e4d88ca12f259dce4d167641a480752ab86721b642f9887aa553057c24c52a7898a28ba952c1cf02e54a8e34286b0a52305149494891912244243bd80d90e7209cc0ee9291246a09041aa82eb227e14742f5825aa543046c08b81c6a53f10e4270529da08e39941ef901e961b133c2618b0ca53710c42485299945e133c5105297a0d2406a94ac4cf09962bfa949c7612407073c9015291a11a09b439c860706ba0bf4175913e874b0e9c1d2822ca4df053493751c183aa4702947c1d1221e1d9c875881106a14a3611e8326a517053434681a910020b02944c0e1041e09ca098c131026e00a23e1c7c301dd4a1e2188494a50b014c10052718c1249c2941c1bd05bd4a063be850aa4ff09ec30e527d82e61ef4400527b962249e62678aeaa4ef2114438527582be125a5cec0cd01962e728cfc75b233d49ce8bb8272a4e3) (ReplayFast.packedGroup 6 0x3ac401c37921ee01da3f4c54d1a651f9e12d82510b7e0932354c44d037e06c42e9c18d027916d61a183452252088c68f458790661f12161c5b70fce44620a5c797192904266298109029615142a18cc68297350c2a88cde821336546738c5319aa174c39e874b02121a8c16186c90ab219c43f48343068a00fc0fb8cd10f9641dc2c3806d0296158411882188b0f4cbc1a1834526ae31a42c3805d0c1a087c1ddc5270bd50b0e6738c5305861a8c1a18345060a08642b0814b068a339c1a18305043214746298d4b0ce21fa2161c6a30e7a0d0c3a583450ca21b244438305043215840a5934518c9052e01f81f70f9641dc891410999ce314c66a81e50ba6052c456835f007e07dc3e487d10f96420c3f98797104e41dc6a288b71466113423084551a9e356489185890d4a1aa432a88790bde042402a8c95071e0e4403b83bb019a4b241fc884510b504261708ce7265e0cd46268c63195233c415085b51a1e34a4461831510060a341448109058535669978343068a15842b28219043e32a41818d51801a006409e4d4f8ca24cbc6a785651aa24c341554d4f8ca24cac8914d458ca20d0c1a28c7500ba221c10f85291a1b0acc6b782aa8297339c6298cd50ba6052c2268d0d1a6700fc98d4d0d98a6352c2ac867d0fd3339c9978c531a6615940f285cd06860d140fa87c90fa21f2c83f879720ee162c2c4860d0ebe17ac29385bd0b7e087c69a8ced009e017411c8c650bea00c43f48076829733540a58d03911a33ae3e981f48297052c4564c878ab21a0429785ea915b314c69e414b99ce314c66a85d3265e00fc0fb87d10f9e209c404837906ee052c6b08c6319e222b465482a51a1a343c6948d59062a134419848ad8ab2115c22e8d511ab21904675414b99ce314c66a803f0ba607dc3e8882706ee0de43e4908306be07941a183450aca33442c4860d115a048422b845d1a060b84443814b009e015410f8c8718f6147429387190bd5052e3af838f072217cc34292a3116221744238485034e052c1fc83bd0015340e3068ce718a6174c1a183451a06147429385eb05660aa438c930d1af522b66738c530ba633546688565007e07dc3e8882706ee0de43cb87c9210617346a28caf115a221c1538c86915b22b41a1834500ba087c2948d6f055634349978d4f1b1935be1a083431abb044414f4d4f889e06fc3a58497226635d2456cc871a1a31ec1ed8231115935163af8055192a01dc1c7839102c6072c2f987e91a8a0ba49894d45828e4a8c692d0a302dd1fa613d90410fd2231a5c4c27d04f62e2268dc60d0b113466380865c9a2316f486f4d0d8ab20d0c1a282a70e321a042948d038432087c02e823099f31564675c7190d01334601f8cd103ed325602a8078990700ec0b492d898c7093c9a58c9507be353a62ec641022611b4896488784424bb22e9c887265e174c6998d43198e35142b28c5d18ca00c468181f698bb4cbc699856525da088467f8d1d0c2a1aac0fa92230b0d174e44385d32672365462e8ce1007e318c64192ed044234940fb86ab19a31f2c83b92f898c700fc2b2863703d60d7c02a934d18c6420c43c837906ee0e3c22d845507ea0eec6d38d851ade12949934c5d9b2a33ac66a45d3910e174c66f8d19007e4c346688d808ba70d7c9978c5d1996343c6ae81e5007e4c346a8863508aa07dc3e487d10f9e209c4498a33117219749ab85d310f1317667c930d18ba33846c28d0b807e334622a931a98bb4c342b2835f06820d0c1a28ceb19a218d422a8c5d043e149c294829f003e04441268c9d197600f40f485b122b60de262ec35f06820d0c1a2804f002e006402e829f18ae14bc519824d103e32ec0f48c5c9a030d041a18345042e086400c8d1099d700fc0f2856506be07dc85c87d10f96209c83b837906ee4be42c4865518a3174443c4887a65e0d041a1888719d633e4628801900ba0a7c3218d4b1ac2321c6718db100663402628ccf906860d1410f856118a2331c6a281f51a071f2c83b85890c2a33fa637c05502d201e2628c34106860d1410f8529053e0444986932f1a0631446658d5118de32a2681cce11b0a32dc637c03f10c6115c9214c5186820d0c1a2821f0a520a7c088801f0ac2149c9868c5119a2327422b803d06f2208483b85890c2a32f2628c35f03ca00fc43187c90fa21f2c8d69083104e41dc9aa837906ee162463785d107aa314443c83f508420e2a67cd32f1a1a343c6608d1b007e218c2b287cb20ee162430a8cf89a0346b40fb4ceb9a86337c6d78d19007e4c341528d81196a115c98d4887910e3652647c0ab049931b604d80c0910f4d3c4438d3d1b3600fc9ab935518de4d2c63685b119d618549a381f698db4d546378c6d0c6618ec6284c6f807e4d5c6804c51807e0d0c1a28c8f18de07dc3e8882706ee0de41f383eb089a31ec9a98c50991f00fc9ab8343068a017410f852703ee1f443e5882720ee162430a8d0306ee0f9c1f58d0b262e323a636c03f06be4d5c0f5933b0f8d22b69978343068a085c10c92ed009e005c2938c6918da0f541fa88aca6af4cbc1a183450ac2159410f805d18d14d561ee90ab807e07dc3e8882706ed221e9a7932f06860d146638c571996338c670805d0aca32f410f86150a521624441888721ba4d5466683dd21554d561af81eb269632ec2d888790bba)))) (q (q (ReplayFast.packedGroup 6 0x38da902c1d50ed20d448669172a3ff35046b48da51af211541bd4c1988de4c12211ccb31b2230646b483e3240a35e424e84f315c90e1e21183870f0130666a08c191b2236642a1803923fe456c41487d310c6336299dc4f509ee33a48aa8d56a3ff116c6d2518389ea13cc7424d6d8096460a60cd1ff196641cc6c88d6d0e864cec60c93459c3635e260cc44f18314cee1f18e1b09e634e424e8ae4a67346bc30e4d6d9c36358c6b68d3707d2113c57051ffa3fe32ca85ec54521794cae24e82368b0b41dc2c25327862a44628ffc46d08ea11346cc91ff199233746698ccf0a8600e48ad8cc3893a207c4258237054a330a8ffcd99089a11d46a080370a8a47fc8ad8d90a3ff15148ff531ba34a08da3d7c7af06e94c4e27984f721dd21fe455887ea60b13c427984dea603015c2b4838ea5f318d489a90b08f13213c3c452a9965e1ad2953c7430e7613c4279871d09b94a162d783e1093a0f0a92dc4691c35490e38c84f109e611cc26e521d8ab646721bdc3df06f548162358e36a3ff47fc39951bb89e613dc05b85c907b1034627984f707a60f44007851f0701033e06780d10f0146b645586b4a17309f485c5187a40a1c1a440c03f1101456e1f4837aa26b461c32e512385b60b7414990f9841614ea85cc7670be6074485c8350a1a746bc30f50b9a376205a03dc02d01d61e0c03d50a984be07fa742c1130895222644988889c6f13d42798db89c37190489e4db9822611126d8c36d21f132462c48c9100ed36be27984f71b4f16f41e8470b8eb61c2a6c4c6f3033e0c9a4e4c5af0a9227226c2d21d1c6d360670d8e8507be3a02186c1d9061a0d726bdc1ed0455358627484cd0cae13fc59786b09ab3289c9538a289a9f1dcc3674d4b85ee0b726a2d25b0b11350e02b81fe9a6b04ac216884b0f55306620e84bf183134a637384b4983312d424e83e31831349e24e8c189a3b42a40fb4d0f8b7a0f5267fc1e5114d33c6293821a99db17241eb4ce7a44607da671c7d322f5338604e83e50181337e2b28055071d3336162821c99971ba438e4cc78ace4a12662c5650b1533060f288530fa6229a65ec3eb06ed32ee39f8737196f19ec38e4cb58d3e4aa2655c037006236e264ec24303360c823fcc10b051a32740fb42878ff2143c0fa87c920fe1fcc14347f985124c143fc8ca98f9e07ca3f1c03b062a041411d87e320fe1fe43e4828d0a1e07da143c289050e1454004823a846b335469e8ca10469329e45986b09943154401f844d2635327e2a7863703ee0a2c64ec7f30f91322e00f824c9103434c1bd48458aa234ca11bc10b046d1fa62a88733807e07da11bc63b085908d611a8d2c835306a44404235992e335413f8d3d05520ac4689803f0aa207dc3e690dd0f921fcc83f87e9046a327c9a58733108a32ac65b85ad0a3e14bc65083dd0bbe4c0437b8cb50d861a0211ac315191608dc11a851500120a32645cc8b02111fa601f855103ee1f243f9907f021204143f48315051a145411b825f1a091fa601f855103ee1f3486e8cf326961ccc42285ad0a3e14bc3f48d9a992309ec0ff47e999221bdc34086c31a0a35943f48d949923177c1ee8d649917097c6504c698ec61ac41a888b3903622ca3fdc28d0ff61f1a632c81b06a1318e3b1835098af17341294c538a3e14bc3404c4d86862ada625c49d08591e463c8882884ff335413f85511a792776008801f019127261bd88230bb909fe13f8caf1a7a4c3469984571ae9216e081885a906f07dc3e887b1216109fe6b7852f054220dc6488d1d008e07d43e487cd20fe1fc44228ced1a4e04244e480e919fe097c1a4827e939333fc4228ced0212079c12f82391a6a250605680c8906f0a9498688371a6521161a08345191d20de6d084551ae91fa61ee93008e670d041a285bf191d1aa62b285888ba709ec13e8a46866b1c0c41b42b986820d143f3410999ce0d0c1a28c53021244a411285b50d52211469e82b9007e00cc62b42b986860d142b8821f002e00348948225189a32f467182a5198233141a482b9066a03a4064433586860d1489482250ae2087c66282a51982315c0278341067e01dc3cc8829066a2f5c45b83150a9232ec1278ce0866b06c41a18345225208942aa8571043e00640068223037e0cd423985d2866b0d0c1a2894103da1d140dc8cdb07ce0f6c6708ccd264616f425c86410a750ae665e834918ae312c2bf834103860cd40d88343068a0cfc08087e91916274c4e489dd13c60ae42d385a9062e0fac89a89eb0ebe17d43994c4d8aa207dc3e888270f2e0d0c1a28571043e013c626807906860d14894822518e931361a18163068a15c410f8019001a0de4226813c910f14bc12648458b6a211469e485b820e216a422c343068a44a41128571043e013c66a8caf108a05a463a485b86820d0c986829f0c863622422c03f0aa2216a354c5b506860d142b8821f002e013c0069129044a4cbc35488450a9a221c6658c57193a00cc0b48461192a22b687b8378910f221c63a8169195d221e2a6803f10b707dc3e8879700f231d2422ccc718ca33fc653854f006205a40fb87d10f2e01cc07480eb01923242354c6a91a791fa665e80eb19151aa62a68343068a15c410f8019002e013c00691290446089435487e9019203a463a88038066200a3f4c54d0fd232f462b8c8b0066) (ReplayFast.packedGroup 6 0x159c0ff90810b11258e3b181cd12c54e0e3c98076a35b0d348d68814a703017402d82dea6ff103c305537d8ec2073c281537ba2fa0872419c3dd116d1e563ed88330f294de6165821ca6ef0f941fc4963a55a258c1a65375828a30629b9c02f1b9d47de0e691f6a6e33c3c30a8f10a6d707349b5536f822a071a9b6c0ab04d94a9e1ff9097254d1b6e0ea936a878f1b6c1e352f9a0fe08e2457d2f9115d45ce0de8100903b45cc866881ca6d71da490f881ca6d344ac03b536783ba0d729b2c60908354d8e950844aa6c31ce43a386c6a6bf080c16e4d4b8406352a9aec3ff212d4d6e34386b4a6b34d6477b83e11de54d661ee83e71e0943de01990f6a6ab067c25e50f780ee43dc45b5353965e140a9a2c75f0d0e4cc630b86b51156225a995c0d904d94c4e43892f99132185a978c2670c154b960d581b702014a9e305910707a932461ff90de904335141bb479980a6207c414882120e21e6483b8c90a51f09ec2c4528b8a4214741628ccd00320a7a039c03100e54a161b29354a503116497c47f98c761fe2161c363058549a64af9268a4ef396c9725233839e48ca8edc1d123b50a6e29a829a9b171a5c6c54d1d806e34726b0c7571ac127261ee89c898ff14fc63f4cd18a86334283cd2ed20f1313e2b58c4e910315444405275807607da1bdc03906f549b62a1918ea2b700e48ad525b84fa4a3a916c0d32459128e0ca84a2a41f074490744ff89d213fa495c5511255490e3bd835c9897056c6254d4b82a6352a655c03f1955257634b895ca477076c87451bb8ede3972519c35f146508e60f48238903b1da440e513d88da4bc27fbc771231124ae01f8376920f2424495832b120d3eb6009801522d138de2a188b69c37154422e8880838b11640e24da5894a0f5a6c5c5370a6a41ac014839b092d1cce2a187329aff1a7c93a4d798ad615b43a942c18d0e0b0268bc23d1b11342605580a7211932368cd927707f5322600f801101fa0322637c7470e82193c8b44c4f8b72154c29d406380c6071a625c20905b91e0e1788305043101ce3c18072983307340b74bc183da0da42bd90e294ff07440e6898894df07540e68a7e9117222c1f383dd1fed222e7f483e11fc521fe300853a90a303342f983fa83c30784940483b8c861a023e2c76b0d8d18e6279926c861b1ddc18644e78cee1b32211c30703110fde17282e314fd0e1e3b092a2838b00ec97c41b38ec2073c91d92c8817f4cec1b084f309ee15fc05f925b0366326c6bc8423006a30646c881c507b235a48dd83d31b5e33dc04c8d9f03d20fb40618ae515be0e1c3cd43d9893a0f8c57241c589e213d42798ae31602130c58141b3817e01242ae83810366151466c41b3817e4cec9898d6924b635e40d98361269e071431c85b30f8a079466c41c5817e11d4659933b261e36449898d6924b635e424e83b118f200bc02a81b311161f44083844d189e19449a784e7038a10b46848853109a1e64416858b0b1231bc1c886850ebe1ac4309887e838b143c23a8cb3076231e401781f719b106ce05f925b1af211d46598107089a4c3c6c893131ad21274674933b10a220ec0e2932b0852145428c81b31b3e4c4c6b48361076231e402a802f001602941278cf68367345c9898d69093a313c0e081b309ce13cc1f09285078e0fdc05183b1030e31e4537816702d24a2c69182c5178107160838c4a817f4cec1b0934f09e613dc2bf8d410a8602fc2118cb3191a38dc0e28c9b19b2367c6bc8d1703ca00fc31d83d910f2207c1bb83dd0da343bc6b443d98b5a16bc1ec8d68838b02fc1528cb281a3190422540bf8da2350406881c526a6150c01e8379104241dc41487a11b2235fc30680bf191203ec64d809b013a33dc8dd8d68817f183401e8c8901d203ec64d83e9017d07166a080d10a8600f41bc882120ee07146bfd34f0b1107166bc8d410242071423c8d9109e6342430a8d9f1a4e36bc6b441c58da233a4684860d00ba1d340e284f109ee18546cf85590e3217ac20d85270b7e024c846821a991313c427b841a8da34cec1c186d098e700ec68e48a783ca229c87f823881a303446398d4108c23692639cc73089a4d12639c0d108ae3502068c0d1089a148489e855d1afe156c95340d18762113499d84f509e6386c6da80d126621112068c0d118e6116460c8c8881a304846d9844d01a2336402a83610a8a362c3c18c949b571f2c0fb4d8b8a8a079409181f70f921e046b4809d193535fe6c58dab08b235fa6c5c45f08a6362a70dc44d1f5a386c6c8845f1b493eb66c884531af1358e0178c6e99bb15746da4cd3808202ac28b4ccfa5e607da094c03b02511fee0f287fb10f200147d64cc3844244fa646ccb3084636642798e371ac6334c646932320e6490c6678cc919ba150c1ed844f19860dca693c44f07b6349a9abc05325b1358e6b18cb320e635026b1cd990a8a32cc71b842309e600fc64d81f726461f44413837706f2490c6b1844f1b21358e6bf83db1ac538de2368e3687b313cc27b80ad07b1310e2618c42a6ab042c31d87faa6a7119470d534f8ace159499d530580a6419a211c4231b5e108c8dd91ff81760952211cd9909e213cc2118cb319b2151401b90bd09be1f44413930508e211cc8ff534d8fa642f292ed25d01850a263f982888b0b161441041ff8ace014c0ff530588ce)) (q (ReplayFast.packedGroup 6 0x6aca4a54d181560322a67c11308ed00860098021019153361cb806aa9974c0ca3d9321801a4c82a64ca1f05ca286a475c8ef05ca23aaa63ce73006e3872603c757180d25564b582e312a94c0e0499302a98b0a3c64e54c3827e480aa60c1f90bd552fe2ac85eaa97b52e415854bb8cd20a4c15554b98e9e1d3408a8df88173090c05c516f8e9e1d34a3f8c4322dd52de3b3834c988702cca3f4c2f985e310aa5ac03f00763a52a59c52d0a66182aa53c76306994dbe3a787410e9a094c9b7947ea6074c0c31294a6a9632bb4623c32b1585310e93d8c46985f49ec617927b188552be38c84df08ce0ac2a56c113027952ae3a0873909b252a633e871ea94f4c0ca52c5b9081e51b430554a39c923fd4a50c3df1fcd527e0a282bc984f2c24613549d8ae60e82a4dd071198d52662ec919ea92f1d843b18c02a927154498251ad8ec646b2a48c0d700d54c0e9819491292601a4a3d54958e820c94a3f5493845a52461d49302a91f3f6430a8fd6a913159463f5479805e39ca981c7390e9e1d343a09489045a44ec20c840f28d60ed41b3943703da51e429d4a5994b20b945334bd597aa4c0aa46c54b1905522e0f782528f0b00c43c281f2a9131ce43a7874d0e8235e420c9487881e51e4305548580ca516a584c4c316112f46342868717a1520e0ea9482974345745d05483839e287aa40cc4b257551fe2e1824ca8d351a456b5173835a45caa3ec0d702b601aaa35c51d28d5006e00d8017001a08247e8806aa8f708b411882ed28b551e62e1825297432fec13c8ba0a8ef19a48af547598960a6a958d4072561514e3219452a8e707bc12a5459a50a51643c7860b0a663f1aa38c5c304a9395672a8573076951be192824ca8db15ac2ba822ca8d351a4587546b8a3e182aa34c2791555519e3438bcea1ef152487b52bd8e9e1d343a3806b09320db495e54658e821d1c29a864f087600a2942c52b2509516e3a787410e9a1ce4a2d54638b820f52a30c74f0e9a517e05480a7038d5176006800f01cd516e89d821ea87f3f1ca1f8028a0f71d1c83d94071cb551662b58575045d515e147913128ab06d416d5453a4d611f2a28c01f0279496617e925890bb217440c405b80b60582a27c4db03c15136170822892a319a432748ef91de0b9c4a852a9a7c21a14954544b8e8e057ca238cb506d2396c0f6944983e20b7aa23c6030c0e1d1c1b6926b1cb607b416f5445812a50b2a21c08f02a60bdc3c7544185fe1e92a1fc12f030950f60f68228a87710f4327543983a6140aa1bc5290a5e182aa1ac4ef09461b8445f4d25828a1a1c69250cf89b2433a924c297249150ce16d82d902b6086a92cc1cf27c22cbc3b09258a86306ac1ad542f8606062aa16c303281150ae3428964915f22bc35754298ce21b2aa13c49108d20ed2942c5310c1507ae0f59284a32b46548cd5425872612426b0c1cf1ac1508e26a850aa8430a3c192541f83da07c416c541d8e821ce438e48bf90c222faa0dc56b0b5521fe302887ea8330a5c1925417a32a05b2a0ac3050cca4b42a09c615203d428e8518c18a8233f647e483eb1c85503e3a08747086619ac327540d886e12d2a05c0470279500e1879402a81304e40c5540786da0da4248540582be0b7c856926b83e20db4326853a916b0bcc93582031169500e39c8747280316a43675259a57e4a4492c935aa7ff0bf41ab53fd85de47829fdc29305b51ade8568310829b1a340a687410e8e21643ff86b6a0f71d3c3a3911f20f64b8c21f80a9008e362a9fcc7390e8e199417886caa5f34be440f53f78a9607da393c1ef03da4caa35bc48524de1074142864e8d671adc39386b2a7eb1a1435a53f3886612429f8c53b27df10cc85653eb8eb64faa9f6c30304614fae26784faa7d30fb472753bd892e4ef424853e7a25a12f2421c4a3108648b29f2c1cf028a465a18cc6d906314dae174936a9a4b349435853e385c208c29f0c7610a054f7e00f801901cd465e8cb84fca7bb0a3c86353db82be0b7a8c5c567268e1fa2385d18b0e154f660a68484a7af480494853d5840608aa9e9c1cf039626fa9e8c76116ed4f3e3ca8cb6a79b1d6c266919aa7970a3c15853c9a0da03b29e3c1ab09714dbe0cb936f06492f5617482e317a94f1617682b2a787136c24053c1839e4e729dfc2e526b54cc63af9330a77b056422453bb84064ee6176822aa76f0a3c89853b5851e44c40da82dea767051416053b1897612d40cc912ca75f1d8495f53ad8eca140a9d5c76509f54ea626b84baa74f048414282b0a74b0bf49b353a380aa01da9b4d3690d514e868478160a68b30149a28bb8a73f1a1c17386b4a73b1d94989850286fb0df49cdc67f0abd4e6670786151c214e5e3b492029bf304640e34deba14605ca6dbc3dd1b6e437c6f54dd79bf2375c70088a71b7d22e61ee88b8a72b402c65b8f30a727067c0cb8448a72300c499b80550f09339e67386a8a71f05cc85186b0a71b057c16e538b85fa1e929a4d0712691393633d855e8bb7176c3e64daba0fe4d226a1d06f01d932de2b48d428fdf1fbc6d541a39c9a13820bac7410e7232da0b8c175034605c2879d15521e609b2000c00106ed4e265a782e5167147de3b191f6a6b3019410e4f17918207e2784d3591e123bec1ed8f16a70f01a410d537980ca4de29c2c05321ed4db606e936ca103) (q (ReplayFast.packedGroup 6 0x23ae47582e911dd536634382bea94b1d9c30e521f8bce487a693cf9d1f023e446938f98a35f46bc30d521f81265292865d21f2195535e7b08f9f0d563e8aa6ac1110279532e3b291b2a95f4ce427e547b83aa1da428190cd238118663b38618a2470bb4a0f9122a1f30bb4a0f815f271a4fec87c5477a00a1aac8004b05957a49bc582546b86d20d9c1da5465a9060734514546196260cac563545b823a11f2251c4c90945515611e829722d54cfe4b58417135d28b655e82e314594c0e14f82b0a57f08f4129496b92d62b6a93cc60714d219a46a15201840630261768a15812608a24b5c9af142a25aa5e9c26704512856588816d01b21c9c3038a1504a609b41288205018e03144948a6f8e821d1c0148d430cd20a6415881130c9d28560498a1494d31d0439c871d02ea19a472d4a1582da099c3938a6f045a15fc2d087690bfe1d0439c85ed1252396c334871d0e3e173425f919b10e2226430b8b1492d725ac0b6820305da08a404989ae941f4a1c270496b935e25ac56d816d0e4e17fc3a080931296148c2a9822d0462099c10282e104a247ac50791ad257d283e0cb832693c30fdc5e9496b82da29a44f68a0f142a25ac36d832b04a608f44f04a6982da024c981816d0bfe17b42bf933f14d230146068c0917de073c3ad92792402466a99fc09304a605b4133823d045246b417092bea60708b41338252a57f29bc58c875d24f622ec40c887323362c42900c5d92625255606280c706ce0e0472d91eb05325192478c95511e146b658c832b159537aea35894a870f1d849a9838693df268c4f74c438e72142c26b8b8b8b820ffc1e84a018e9e1d342e1824d188602bc0e3480f940209f45c544a38eba0cac251880f0e1122ce45986b2940f07bc128420180ae08020b6ca0702da301e312825a973f051c6f592a2973b14844a54a078e724ffc5034b8f824205ba4d1c9a313492e260d6850a93cf136c38f49d18d0e0b9c8d6857f028a0b9c4e849db8ae6182a4c7c669056125a64b4898e93b31d0439c86690e3e1d1c9248297295e193a46ac763180d069e02080c882db1ce49ff88d5034e05b420a8ad704ee2aaa46ac8d5082a069a4d1c32b134523560b693031355069e4ec81a726061ce48f788d502da265c0ed874706064fb46bd8b9d0082054ca30948093a3258c90091f6834f05b44ec93030e72069c4e8873927fe23544cb85d300424c844ee947b00da010406489db0156094c2dc85e9173e279c4b449e5971227945fc49e785ce072c4f38763171d276e39c93ff0ba629244f588d500424c844ee947b00da010406480ab04a616e42f48b9f13b6279c4c74bad8e821ce426d94a8973f0bb49dc820b0a760a4c9eb49e7828a279c0b94a49839a26924f3c6870e821ce43da87bd0ffa22c49d986b1050a194438f89e7056128065c582771759279613b8b9e93a3274439c93fe9397272c4f249d1a60627640b689d1132d272e500827913952746990947b00820324055840b28d6094c4a5c5b90bd5069e9ff898c82db1ce49ff89d113b205b42fe933f257e074c4a587610176140c438906d034e01b411841a783a603b40d380cd01962e1c1748a48a57f0c0c95f53e1a8c2032295fc0bb129605b42fe933f05c2074c3b0850310e241b40d3806d257d069e0e980ed034e03340658a48a7af0aa4155866b02794cfe4e8933ea7930754281533f93b2252c981932109f2078ca3d806d00820324a30813f134a4cfc1748988a67f4a4c4c452bf93b2532a0b6c16d13a327644a6416d8e724ffc0b641a78ec2140c9498871034e4f220b6c94b13b24c0c4e88d7b0ba6073c46a84f90e9e1d343a3823104562e740368041290202a405381e327c2071c437813f05a21ee40b681210551350e2dc8baf8bd214ea5cec23104560174a2d4a6791421c124e8c2ed173a4c0c4ec894b0ba627444b4c96904fa299a5cec2ed260627644a585d3131e27463b093d7257d2666a5c8028929727644a5894d812a4fb24a5d3030e724ffc4a589d11331252e99f873927fe4c0c4c6894d12964aa45d7875b0bfa2e740e784f913b202ec990927b28f601b46a1919a975f2ebc13b8c0ca67f4c0c4d752a98e8251dc2f3817522d1424e7e3818c97771d849544bab84f2267a5d3c3931afd2e9608e844892d325a45dd49d98e724ffc4ec4b99a642087a5c8d4d104a51be6455887b0df21ab2506c28f28aa0c924ecd3030b4e28344ec4b8f971e09ec56c4b8fa67e2e3a5c5cc0b04f62e4a5bdc2771559279e26d813c93b3169c4f349c784be4f3a4c7c9d3138e27624b5c96b131e276e17482e713a525ae4f6899905c6276a4b4c27b16f525364b582771299252e4b48277129527ae3b1875f13d52dfe3a787410e9a1ce43a382530e3a07bc334887f0b86424a533c27716fd271e13c89c6949f1d5c6054a4d973209dc5f64a138816182a503ca07141b283413d8a12941b4cfc5564a07a606279e4cf89ad04f226924e6ca0d13ce27324cbc997140d284e13b8ad8941b283413d827717fd265e4cb827d149928365c5827d1749281ea6b8a0c93cf279c13c8a0693a329a413b8a4e932f300c13b8ba6931b26344cb8c0904ee2eaa4cbc9d117212636a6a8a128ba7265c2e9899104f22632526c27b1719265e533899704ee2932a6bc9cf04f227a2a6ac9d113d9534e129835b0156) (ReplayFast.packedGroup 6 0xaac0889285011e48d40ba8dcf0e8e45cc2dc840f04a24bc416e88c1212e281c97285e901d2181c11f823d24d60a7c25e853509be04ec537804f1dc23aa63c28dec9b9f075c8b98a07020245b406a80d701b204d4692943e98cb373c5ff4b6b9fae3b846f693911f99227e5b58b4d16e228fca528767039a319444f4b6ba40a28d47548b4e92730a3c8b5456b85c2023c3a0873922de15ac86c871d22720bc43a087390e3e12fc38e85b90b9a15ac2bf8175011e17b43a392e522e6281c128840f075e0ea424b92f10c16425ca4880d9047e04040e48b6b271229bc49c9313126d4e2609d804c96d71d0439c871f097e1c742e68b6b27cd4c4e3b2931323352dae54b85ed09fa4e74437814d967205345b5516f82ea096c3a393450b7205d4128840f25e2281c2f49235011e45bca329389011e52cea418a8aa8cb05d412885b9081e4bc40749464a713036408081d706220a4ca358e5aa2df05d48b992e5011e1d1c89882df0622075c08080d922dd4bc62ba92f0a3af0a8c16f51c7946e2d141718b30a36f2d745a282e51661465e8b9878ea28715cc201860aa203073c8cb4619a36e186283dcdcf238d2cde5a68b3705ca2dca6fdc1d51515375e5bb8b4f27120ba48e88a409b9f46dca524c09a2fe343a5bfc74f0e9a4a8489649558b6e44021acc1dd06b114e602b914282eb106429c8175011e2554334867d0ce2506c5bf907a92ab507429cc08f0b7217a412785390cfa19c492b941b29c114e629c85e9011e1d0439c874705661c7c90e86cb283630248eb4539849e16e4207853926563494a1b94b3189e255433e94de93b32c8c5a4827916c925562dc840f049e14e4995860b0bd21ce443491d68a7317a4a6a874f01ea1d3407e808f0aea4de40e385b9081e182c12e81ed1922105c12785e9018a031c91a80e90e821ce438f89550d460bc41838539043a14ec02780190c6627640d084d90952495c09e8dfb1b7e373c4228dd69bf71e14a728ef51bf63c4aa72ce791e2525562dc840f0aea182c9bc81ed01fa506c6048955243a061ca71c20f0621442e8858310a6df0a8ca4a8252a6ab28dc5ae82e916894af64608f60a0f751ac83d5175820e115c3d9507b84a6170c0f787390e821c8406380c51cb641ec29d824d28c615cc07a80fd082e4dbc95e84df225a4d525bfc57504a6099c8ba8b7ea9c3535499589daa9ab023c338941b0cd207b42ba946b1a85512e15994d50555475e3a087390e3a093c9958d250b721c7c06280c7246a023ca0d89db243a0acc15881f128960c440eb91d6a89707c4a2554dfa4ae276e1da840f13b5512e14982911a8647ac2b9947ca7df0acc885c2c505613eae2a78faa981315d420b946b22fa395407a80fd043a3754604944b27de137a814c5490a863c6273ec5450a9615448144dd58aea086a6e7cdcf1b7a375401e8e7c9c1700fc700c567244937ee0198e7c9b93442c2a785511f11370e2f481749b7f37ec6df8dc308aa37226fdcdfb08c2115c7054dfb9c0211646fd54dd8c6e1972a6dcf811f4611847435403808e119ca5653e7a8064f9c26f54c98c6a1972a43c2a7030d520e54c8279150951b65b88279164d24d649c892d04f224d2a33c54520cd51966ef8ecf1f3e3c942a29304a8b304f415854038e32137c25e8113023a0ac2039c05300e54e963a087390e3a05d43349168a7134e245bb53458ce21f1295ed06b257929561728a54a67f152c29f8f0ea50b1ce43a39428a3cb39cc0b48ee09e473a540b48fc8974b407c831845520a126660f8899894d301540298f2291df19345d245fd807636fa1dcc549031d023e1dc87410e72023c2fc85fd0bfe105412d80c504a61c7439090df03de093433e92a909be0db49aa408f877223bc0eb808f0606103c0c6818b22e604d406282530452099ca2c48ef8e724e941dc80e90e82479430186090e4e096c53482530e3a1c8486f82670ca219c425f8093082e08b45e98d4b05c223bc99f857f0d6622c443984fd124123be1b388eea3cb47941dc921f81f6096a8f2c3b928da521a8d9c0a50fc523be7d08f9111de0f747c04d4ba8ca352a83dc7410e721c740ba907aa3231d0439c8720a0f719a443f4d25881e4a125dac2e7176928b61738d2493c327845164ea98eca073c8d94d4ba9062b5a604c74f0e9a42b40af919091671d8c459835098071d3c3a68bd1a54211124f0c2e929910fde1fb89e105d2295a4b5cea908aa3a5a4a8c67d08ed23be7678f251f02377c2a8938491d71d043a3895087731ce49d285b90e821d1c90f825d0c0e182439380d911d6075c0478d4b060647949f6822921be154c1d78267040a031c0628a6f06da500c20b942d20f6445425e84df077223bc49482e5120923ae475921f04a2099c604921f0c1223ac128909704ce036439c93a50b9a03a43a38093082e04048b9822d045207242bf85a9075e0ea4170849717a225ac8554bff8ece0d425e8c5ff0bda2f446018bbb273a2ffa601d34518052f462ff85ed17a24e74998868528cd2f463b18bd10d6a22c44398503161d42ae71c8f811f223b3c6d5c3df14a7154485548f185ca0ba452948eba43e1c9c304860704ba1ce49d285b901d2437c0498417018e0314127932b04060814537946b0b52088c475896b11e23d82475c36711d623be7e78ee11f923d1c11c85511b55))))) (q (q (q (ReplayFast.packedGroup 6 0x218442b46638ce6198c29d552f868a181c3a9552d89de13a4579551d833a5472a82c0412a0954aea8b950b097554a63b9876d0d01549e86388ef2159549617587a4aa47067c37983249a8f361c22b8d46aa431554340550b86d61564a85551f80960e02a8ec19900514a6e183818a879f10c472a929b09261cfc34d81b520d614ec1e784bca40f481c1a6551b836e12f2a8cc6e7097947c60cf91f0aa2f1bac377853aaa2b153c22887012991109e2a68426aa2702d41eb5451801e5142a88c56d0d2e14ea4a0c0491281000e27784eb0005543e98c8c6aaa1b16ec2de84b4aa1716f429d55038072540c8608376879313bc27580a50b6e0f221e2d3191aa9000e41790831072207c1e2800306ed540e27784eb2a05542622d8d8eaa0f119c8a751a589d613a4269442788aa0de48d284eb09da18d42135505815a00a2269c6fd09a50f0e27784eb0b5e0f0a98cc4ef09da4c62a81c09d0789540601e845706ea53fe8d2842989d613b40838428a9fb044c01454fb8d26447a0c9c0550719028683f80a10476064c3c0428b8c760a2aa7cc77106ad448618a825f224153de2548449088a1a5c91b52f5889e220203ec07d0f1d491e2a881f68f0f00c406480e90f0d121e9d69247090d0a263ba9150850f0adc0f982870f92145414451ed8bc247b2676c0b719d9386670c821e9d6b1a6c24b443586da10d48bb4ea58a9e4bd274dceb51d360f6c75254f581c208723f7d0970fde0f52a79c6490c8a1d4aa78c6970ea6192424c54ef9a1e425c3f7c0dd21190a063f78280a34f15c410e4d238c7e18f43a940d381a6469a68fcd231a3e071a865c769219553b6348868f0a752ebe2f18baea9d716a418282308c3b17cc30e40f183a203c2a74cfd31fb611547e442fb85f647428e2c5a31a9d03c68e280f0a9cf09f45ff54e1828e1a143b18351102a1ee442c88ab18324b2422c86b0a36346c45ff54c38b26530aa6fc66f0f8953563b29438879b0f3420454c38b3a438a38dc76b0e3552be3af943910de21c445588990d5a1cc430f51358cc21f12594c693092d110622084bc8fab15343ea8637226927964d98b29138209dc5a749cb93ca272aa4bc5770ea526cea4b827d04f226caa4bcb1d04f626e2a41c95f005245dc02e8272a8db2d444e1827d16ed51ae0e8907a81a312040688478a8cb07440435461a38a03ba7cdc2b30552190c14f4e899f063e6c22b8e88a8ab17141e854178e821cd431853fb8b22166c87153f3991e094a9f3c7350e7e1b1a9d9c6710e45432e0ea90ca825b16642c790e2817f02fc6cc41278aa2115c08390a6800b04b40028126a753154c29385bb205a16aa999c1e500a64ccc0f9536980aa185429f9368a73b0cac544538d8ab617aa9c3c0b71aa64acc0144b1786562c5a978d46115ad3e561338c0698171d943ad8c0a9c7b3e1471e83df1f2907162a781c4a283090c8a052858b864bc2814c55120510ee62e683b891ab1d8446a4a4983962922924c75f292d487e37393a8a3e71dc49ff516f8d324fea86dc2e72765397637992489cab1a5c9f94dd783b639726e7c5f723e5324634f938c974315ec9c34b7f8b8232424aec15912b91f761b487dc94df0d7c86d48c9a8d639520bac279163d023e0ba808f243d227e4118372811f05d42f3808f113e4a142f4808914de19f41c080fb081e373c20b87190cd202441ac874704a2425c6d588c111922dfc6eb935522de37545d0936f85d22a2a6ead01b1cc20f7c8214a6f8e821ce438f808f02ea227c942809106b20acc90e80fb081e094484b8a6f118236ae7e78ee11c8636ac7e44a6f881e05d407d8251212e1ce420b8dcf0e821c7c44f82b3243a048425f85e7011e4a142f4809106b201b43a382dd027e29bc46490ab1bae4e248b793ab039e505a537c89f0bce023c94285e928360d645378f609b9f023c0ba80811baa099c9ce48c98e8e2304464941f05b20a4c72d489f811e05d444f85ff180e48e43a087470122179c8af825304b619c46e780ab036a4dba44fc175113e487a9cec0fb04a14d16059831b02320682949d4551cb5475e7f38a531dd9350e0bd81c6913f48d40ba83b3113d349611f8250913f023c0ba80910e8e4d1418882e1113e29be3a3934502ea02240408417012216e4036808f01f603fc2078a0704a24bc49da88fb142e3494303823f14dd34965009389290604fc9498b50913f023c0ba8d25097e17341708417012217b444f4d258e821ce438f808f0cd2475c30486051a4a23dc6a151d7a3ae1d0439c871f011e17a43388175012219a420b85b905c201b43a380fb140e09449788dcf027e23ec50b8e5b2712530c949876916a1475e3a087390e3e023c338817501220c4433e8669081e2dfe04485e9070216e43a083ab1afe03dc07f8b7f23ae0f446934c0780ba375232fc1b5097115ae2a6803d08c2228c32f417582ea301c2b5533985ca2cca8ebd3b11a1e007c896917e8ad7105c2b5516d8eca4ce49d54dcfa3ae0c425e7c5750431186630c8bfe96d705140a38bce93b71d94a57456b82ea096c2f485b90ad648d40ba808f01d21d1c2079285283645cc50382511b9e4bc416e88c113b651ac93c914316d5276e2b59285011e16e42f4941b0e821ce4159871f243a45b44ed5389a8da2d328b7ca41146a09e4518516d8e821ce438f856b0566) (ReplayFast.packedGroup 6 0x341617f92dc99e74a7c27247fb8a5e1fea678c36907324fc2675c1af04e532be14890c681b720ec15440d581b603541ea4ca79e4e097c7a34c9786d20e640ac8495087e14ea63acd090191315e5298ee097cb156441d4bdb84b602ac1294b838082096a565c25d17412b1e38c930895671c64a5f4a5d8d261b3a4adc76b0e3a1cfc3e248a581b209ca44dc76d2319216e0a99358906f1a7c9ed47fb848239aa212c05506ca420c3c0842525f91f8eaa9915486131194184479f87ae14346784599805a5502255c5c509560f5a28ac59929d9143667691a907a50dee058840107a5052e99b814b0fa10c2632082fb894a112209bc1bd035e022c09b8186850f076c0a982f725f5096634a82fa84770c2496e41e785c609e4632412ba0b2185482d40c183ce344c9868d7501823634696812b195e0a9466a8da12a2a153c67588a4825733540f38d13261a35d40608d8d08a6041c01d812b214a1f3c97440c19a5a09646d081e71a264c346ba80c11a7a08ec6cd86ff050e32bc0e28cd4847709640608d3d03ce344c9868d751b42487411d42bb8f6204aa143cd6f0a42467212cc1e71a26030469e83410686190c14f801129f908ee66a8caf0a9e00ec41b41e799aa34b414280c11a7a079c679828704b232bc158803b261e325c04d823b0a1a1f8a12ccd2d19e60c540608d3d06ce04243a283410e7a48742388d9b04b236d4859854b0b624c3c28e85250aae550c6d08d950c6e1bfc2b3895b0ff50a1e14381b10e7a142c69681e719e60c54142810906820d0c1a2833f05620aa432882e115822acc5638aa12a8e0aec0ea876904be0c141a88ca715950a1e0608d3d20e60a1c0188c75024236340d8873d0a1634b40f38cf3062a0a14084874506820d1419f8da105561c7c38082e103022e0c5ed8be514ba097c3b4956a850f36340d88d2d03ce33cc18a8109037e070c0dc82871a3e0a9c6d0889b0e021f3c404833083cf34b40608d3d06820d146a98d6503ce00ec01b8caf192e093c6478d9b0a3e152c0fa87cd21ba46746c687032131079e1a283411aa635941bd8d9b0b5e079a1bdc3450682354c6b28285018234f412785bf192e093400781f30fa21e7c1bd8d8d243a53f4158437b813a0f8c06141e786c634b414280c11a7a04240f3854b066a07dc6c687d306f6368415886370f8e159c98f8d9486f7030469e930f192e0f94ac740c18182335442d8d13007e15441a083451a5a315c1bd81f70fa2209c11d8cf31aa635941ef8376847707dc3e487f320fe026c18a823b0ff2446428a8d751aca0a343208465094a040c2244c5799aa216c6898d2d18ae366c060803f06de04240df81c3036206e464b8235049e33cc18a8287054e347a1bdcd8d19aa030401f85510e8a06e41f481f725ea386c3e88d75195e1e7c89e92ff09764d2c67940c199aa216c689803f0aa2315c6cd8341068a0cfc6d086371a3234b415582b111361f3c449880901821bdc32e844d06f633cc6a985bf049a179c6b28d0507be05d4181945086f70c5419840c1807e226c3e888270f9241fc42d8d130aa20424060837b1aca4d2c68e8cf2818300fc44d87d10f3e315c6cd8341068a1134ab48cf31aa616fc1268d65013234141ef80c101d651440c08c74aad311342a8803f11361f4441391211b1a1f2483f885b1a260c5488c8d652b16138a8adc5530c5617aa890c45b22b5346666a8c971a5a315c6cd824f19e6216c6898637007e154444d83150f921f3c3fc907f112635d488c8d650b7a4c8c98b958b1a32363268ed1211a09216e9868d7510b655a46d0485ba61a35d41b7827f0aa219441528caf10b6115c68e4c57ab1a315aac8c4a52279563e04e917b0fa21e7c061558d868a0d046a98d6507ba294c66a558b88aa116c6ba84a51b1948be05f8d2289eb13d491755898eda179c2d3918cab0f48a414f52938a4217aa83dc27d20f5370e6e19292ab0b066421c84b6a9fb11bc69ac55d0701123e24783a095032f54540450f820e34742878d348f83010ca7e433b867605143e055839e1a117c7895581836206fc0c3557f836a0c92abec69905260b7a83ec3dd20f90c2e3bb830b06ad55ee3bb830106ad55e63bd8356a8331bb4a0c557783ba2afaabac0532ae7150c40151afa35e4662916d0e5245955c63a0874d0e7235e486c556f8ce21b32ab6c6950d9d434e13d85f50eca434ca6a556b82e2492e0e6924a8517042c1454c078e8e301c16e556988aa2112ab3c5bd07ad53860e694e0aacb16542cf853aaac71cfc19253a1a742071a0bacb4502ea2d6aab0c8ef227a0aaaa39d55528e5557e2a995590bd555762a1854d20c1556e7e48fd308ae3a2aaacc5270a3e16aaa9ed53d2015555e29685250b55555629985250bd5148e29885230bd5554e856834eaaa335fc5d08c909bf30d0c0ab8df92a9f1a5416d554d85220b5a851c763028e428c9fa554b812a062aaa4d1690c61551e1a08a88a0a33ac480f845720a126560e681d11329551617791d0aa872ebc38e453983ce14e2aa0c0eb26d154fe9a39336999f153c66794c88e171d6c385553da0761154819553b83f23f6c7e9845508b23f248ce8e8aaa73041c22c8635085954de2ad9308aa6b066408f55338a8a4cdc9118cc4aa631dec31850cda9aa4334a7347c381961f0a430c1ad06b9215e34984908ce7)) (q (ReplayFast.packedGroup 6 0xb5c39f957e85ef0f7c71c41fb8a9220ca072cdfd1c0e0f74708402786d20d9c1da88fb11a60bdc072849f004e241448581fb04f6444c4a341fb804e242c1b48367076a23ec46982f70b5215fc0fd89210816105c3d288e1119a236417085f3266107ee1b48367076a23ec46982f703f60392013c36906ce0ed447d85a711a60bdc072849f04fa009c29186f90bb2261420b88e2804f234c1b48367076a23ec17b80e5093e09f401386f903f7175c0fd900b1bfa01548338ef483f70da41b583dd1c0e40bc02a803300ee07ec3e581f71e051be6469836906ce0ed447d82f701ca127c13e8e112072407c02a803300ee07ec3e592471e21009e469836906ce0ed447d82f701ca127c13c827d06d6009c805900f1bfa015477a803100ee1e4c83f9071047232dc7a68f31049e088c48d83491f91009e1b48367076a23ec46982f701ca127c13e86f9004d225673383df2091009e1b48367076a23ec46982f701ca0dac7818dd11dfe0f6c02a8f0d0e32009c3c7cf130a9a200a37cc8d306d20d9c1da88fb05ee039424f827d007e15440fb8d330fa21e5c01386111c1a4e8c81a461186d60db41ed844f207d009e226836906ce0ed447d88d305ee03941b5836d01821c64ae08027038334641ef88dd2091009e1b48367076a16a429a8027004614ac00a940b01925694a2183030f1e023c35081c12b29127e298836706d60db47c08f991f22236c1ed8fa11f3a456c38c8ecf1f46372468540e58b4e16a42bf897512ee039420584170ebe18444b688d709de127c291897912260cdc13e861f1f42225c37c889492270d9c482894304f6239e7c08a531d9d127e4b684ef11ae03943b795b512e2127c888890a893f0dac1b6833704fa3e647c8849f21110bde17b891281cb17d42f9894301ca25b2308c6830d0a501c4b742f786d20d9c1da88fb0b5224a4469876511f60bdc458887327d64f249d5937d121612fc261861123de239a308c36b06da1cd43b884b513050bde17b8683280e1a1448b42f791a61d941b48367076a15fc1b686b50d5a0b8432882f727d64f249d693ab1216072425f84cb06ba11dc3b8897e85ef0da41b383b50afe234c3b286ad0ca21ad427c836d05ee113426595a91cf2237430884de923752847244611889a0b841b48367076a009c298801506da18445d2915b2a32445409e48dd86ce0dac1b6900f08aa40fa46dc36706d623467c083dd1f210bde438889911a61d941b48367076a15fc35688db05ee1844469836906ce0ed447d85a70afe185c2f985f111a2148c7089039203e0154019854d071e1f7c1bc48d1aa3256b426c81b712f51846469836906ce008c00a85d707ba0f948058dfd1c9e01543c38ef485ef0da41b383b50afe234c3b286ad11b621c444c886b09d20db417b83dd1a76404c7c0861110f6127c48d42f786d20d9c1da857f11a61d9435a82e111f616a430d86170bda17d42f988dd05ee103c4a28905114a4efc101895285ef1d9427c82f711a1237646984f906d20d9c1da88fb0b4e0dac074827d0836242c20481af06a9236e1b48367004600541b58e07201e40bc7c880550a9a200c07480eb2b55234e1b48367076a23ec2d38924919b1a0c342940711b50bde1b4836d120a09f447088dd03aa4eb443788ab277e234c65a82f711b656ec46655c38e7e1cd436554298ed650a2100c569040157061b3836d2b7f39e48108eb308ae414aadec73f0e3956ee1748bba85ef0bdc1018228ab73130c421551986d60db4a8c55b78cfa1c8aadac4d72b59241648589052b6a23ec17e87a5124249641858928920b242c48288b511f556d668288e6ab670b3410e55b183560d7292cc2e724b156be39a835aab5b0dac1b68d28a86317cca654fa98ef64ffa736c771286244c270bce6d1c2e03ac7d455ab8192396282ac45720a924b614782aa81cb18241b4836b01ca1022467c8cf04ee24b2ad4c36706da569e826901b08aa4172ad2c36906da568e0aa8492ab43413480d84571d59567e13e94a492f70da41b585ed0be610244bd472581ca1c92acec6490885566e2ec89daab330bacabc442382aa108a97dd2fb16b5565e13e8b4cab2b1c5c3888752941f283c27255938ab24292ac7c6750d9956361fe8d0eaa2b54544dd558baa8e2dc2ac1c28f05bd55ae14787e68173066c05c470986561c22ab4c4c309962bda6e7c4a70de935ae1f483df1ad52da626784cb16d12d1e58e8dcf168d554e28e85eaaa8f26fc13d8b26aa8316e42dd8752a54b051417392a4aa2b2d1413b8b1ea3131dec8c45405815203229f8ca3104f6262a9edc64105614d2e675835a877714741dd531fa6da032297dcb4504fa26ea97ac39925d31a7ca02529f8cd2321a86ec23d04a1429672d853b0b7e423284cc7130e2e1202831c76b0d9d40a6ac18e729cfb16e42df91c2962f19d42af4ac995b22c5c5644d45a4e2518c73e4b7b9a8a0de24d6cb7b13593bee0d78739211939f684b826e9cbf09041294e1b9dea3c2c22b8e729b43032412d4d9b815e02c42e5466d9cfa40a477d853f1df11986330866d0a75365678786ab1e25363609781889aeb3b844228fc89adf06bc0c44d65a4e2425a696c27d1691347e595827b138534760ac849499971dc46654a4d9d62118483149f9949a27e268cce5f08aa399a689c5770d260e82451c8a30cb9) (q (ReplayFast.packedGroup 6 0x550a8bbc0152a2d0f3e00a83cea2d70054a885169802a55228b1c0152a39456e00a9482a29b0054a61412d802a04b28a2c01529d944d600a91f4a24700549fd5121802a47b2849c0152125266600a8998a1fb00549d250f9802a448a879c01521f143b600a92a88037005400d50e3802a5202866c015287d21fe00a887e98df00546374c4f802a313a862c01525cd42ee00a9268a1130054967507b802a49da835c015257504c600a8130a01300548624e5b802a396a7fcc01524a13f4600a91ea9f8f00548b44fa7802a42ea735c0151cd51f6600a87d88fc300543f04f93802a43f2797c01521c5396600a8fd09c9300547e34e45802a41aa03fc01500fd00a600a80288a77005429d4dd7828e4e5a6eac649094e112a28bc1f103da0bc428b4dc383e207b417791669b4320dc1884ce9821233a40e34d7b8b461a4c6a741bb837206ea4a3c521128d25163ac894491db074447648ff8eba23fa384c75d0e1114d62fa85349a1704249174c0b8e9e55c25d2c3df2a05281e0ea90cc93c302aca4a49238a6e248a14dc537053526563b493c8891f15dc24749878a9a448203ec15100f926060ea899492fb0744a73496382ae5532220c19908812566347913492af1da4605494f802a09743939176928f14a4a29494584f6484a493c34713c1248e34c9474923f17cc9e0491985d247da161c1e905850a6e34c829a922b038ca6649098d1e5052483c2e312c5240e3b193be91e746a4879472983a21e8c83690eb102e231c39488ed84ee0d42472c305055522ee9be82e712f621ba010c945082e0082383c76f242d06a615481a90555104e0d682de84c7470487682628043008420992351289104e47b891f128a00840f78a0704a6179c48485cd0e4e07b40ea89230bea09e463280fb289906a633e813c832300c499940219b4223dc0108d7b0b4e342a010c2e103de094c5038ba50e4e0cf40f882ed06060c1438384130eba375448388e5124e240c4a383230642051434389190da6064427581a900422452209c95711e6261c0e681450ec61a1c5d28727067a07c40f78907128e0c8c19089810da6064427581a912fa008601084132aa91c1e383895711e6261c0e68763294e25ec40a470783de094c2e6875d1baa22ec40a881311da22846e1870691db07c40f786d30db20c8c476894f12f625626e1cdc31bab07344724dc3920622ec40a87b903e21944158812126ea23926d0cba51211358620a84e09a77055459440f1819a03c2699c1bd04e918460e8861091ff0caca3246738ce61282393c8ff0e4e2512696c6850671342eaaa948a999b1b9c38f4ba583de2e940108250974b07bc91a92392aaa094a55fc321035656bc1914947833e251a533c1f103de45aa4c2c73f0e6e56c41924983802a370a4bfc76126b525ee34381450f721ffc455816f21b61ac409092c492f31824a314977802a19bc39f94c30f8925d605691dc92e318943168d2292df15442a18ed292db1a442be49538192477402092e28a7315a429c494783e207bc3798328928b00845034943897a12dc37384e4927f00540de80df01c606343e08188926f2d9449acd2d137924ce0b48dde9253154c2f549258b520c14490c0930461246e0e691b11831245e2a68378922747640db8f2e92171dcc994441f8d1a107a482c5f5245a529247dc7410e3d23a63ba940091c71a5416e46df8d0e1b7a470c6e922bd237634382e50d61236e4a48e4491b33e9c83e8f9291af1cfc38f48d3a046394c1f190108dbf0b9c6b0433986721d7c36f488b91163fe47f683db201122fe34288bf094120ae17481cd29cd1b7e2f994348dbb21ec36e86df1055107e20f93d8919f023c45247f98ede375a3fbc1d322c50c66119828506311fd614782a881a707f40694793805e150494041a98bee06a237cca6710d918462f9907a885f18ec217458d861e552a29ac76704f2187a298c5450ff114ae2f993128a471a5436541bb83761d4a28bc69505b10a2e15b828b0fea1f5c100442f82160c5414687f722310dd627684eb085d0db60f28037013a48521b5c1e50a9616bc96381f686cf0f6c7c841c1a026114c74a4027a53a1be480783e51c9d008e6ea8793201e0f8c727401da08644647a74015804e008c00e80151c5500761b580231e06027400e83df0072070492e837483830dac0118f03013a00741ef803906da3c2c2988367228a11547868f13038249741bb41c18a92150c7888f0f0e32456a011c01d06ce0dac1b688450fd211343e887cb104e41dc4958611004637540e0836706d61be494e85510a6a14c438c8cf922b6148c351852b0c1a1632011c027002b008c00a8516919b115c75046f987ba1be2295d04506d30f7c731401d86ce3e041b38ef5004e01b4469801d1a0a444c8a681dd25722afc175893f126623a49488936803b0d9c48588cd06ce3f241b6836720260da48058027003a14ac467825d076640742a281f50f9241c43f98cb71e62330c66682b505163ec2467c90b119e106449a48d386ce3bd41b4900b004e234c7e48221044e0bf4798901d121615a42a281f50f921f2c8389077196e09e42c448d3804e024c1708023002a234c48593ff29f21dec2918da091a70d9c466c3491fcd20ce78183df1c551e4e1ed83e91cb11dde04791c28df30fac72c45d78eee0d5a24fc28f05b2) (ReplayFast.packedGroup 6 0x39646bc54cd8ce2530e3b5871ca95300648ad54a5805e4da2a50c22322c1525e8d4841aa92b348c6a682b0a91705840e354878cd60acaa41c459199d0a7614e853aa903451464d54758e26348aa2fc4090835514e01f855119cd513611091ce9043150c4105443830605ec6cc54018aa600842c8877b0c465002a1fc2c5265950d6176932ca84350dc627541599de087aa03cd4f0d9a15648a254019a3614ea9fdc29500514f660888028a7930d0414a8d9900514f068a293bf811e326a5fad17709692f560d081c6950304540b04a5997aa29645404bc997ea0b8c5e453a99c8a124a7c5c36106ca3e2a9d2c6630da14e8e2a7863505854e868bb84baa72f0c7c1265387867e1dec6ab436d86c2015c1b653639a8200a20cdc19b26af065c014522b82ee05f4915534f8aa64c225e2c2e305d22f128fec1af23f94cee1a18153038d4c4e3b985a523194b1e6c488eea54304bc09a894ea49b075c06c81c6a41345ac95846ef87961bbca8d840890c30a3c43042498492066c904522b9b3247728fdc76f23f5463ea43818c9d6f076c0aa81889d57019403081c69d3b119c6dc4157a59a055c2254e938a9a463a4b5c96b1d3a3aac22d8e929d3b113c2288e9c92d725ac75b52298dd21c7a8c1c66b23ed452e05981c6a2770c1436650e385da438a861c3d507a6171425c50b781fa35223f0c7e11251423e133947ea0f3067c1938325212e49ac8f8502d8756125a804d1e51ba102fe05f931280c702fc0314673817e19ca6a1c0bf1a8525c605f89709ff302fcaa04f93817e5652752c0bf2741386605f95869bf302fca974daf817e37e25e8c0bf17a1367e05f94f09b3302fca2f4d91817e53ca691c0bf1a4535e605f8e189ae702fc9d44d69817e42da6abc0bf1af1353605f92288fbb02fc3ee4d49817e40226a0c0bf254134e605f8ff89a6f02fc9264d1b817e48aa67bc0bf229509ae05f826a919702fc4654cef817e44ea672c0bf20f1336605f902c993702fc7c946bf817e1afa63cc0bf21852c3605f908e8ea702fc3a941c7817e071a444c0bf29e64d8a368d1450d95196e2a0865b1112162a27bcb0d0da113ce898868089e30ba486540bf99b213dc05f8d9109e213cc65084de9147017411291cc89ef35041d884f68a6718d445144f798f2336427884f719ca33bc67b8d99083618ac6cf8c6714a6326c1ee853299ef154427884f7269e4cdc3e590771a36106a677c4f109ee350469b83af1b32106c99b85450c1a1aa63e590770d51339663c8cd901d233946a08d37075e4e446cc4ce581d231e466c8551260a4cec664c05520cd32fe29085aa996700c49ab4c93a2c20b7a3a8c1050ea1319e1f58a5298c300c4029807898b700e41bc47998f3228ca3d7c56f074113162628a948ea300f43d74743806e3a920c8c10b03211cee2a794dc898300ec91240bf898212fc05f87430e7652a23a6c9fd098a27d23a4c14725a902fe05f84f109e62b9c368caed098a2b92299c4f309ee1b42260c0bf09e64e1c1e8cae509822b8205fc0bf07a235a205fc3db1a820ebc1e88d6907b6350405f83a31aad02fe05f83b118f102fe6cc80bf09ee13c420d80e9272233621e8cdaf272d02fe05f84f709e614cc1e88d68817f02fc1ed83e10e9a1cec6a483af0c6102fe1ed83e306c618343a8874d0e861cec3a4862b1b324d3c67b852918b60ec41d58c930afa02fc664824f19ca35340f28cef0b1216dc441888d10f21f4c31a8cff1a72460c6594c5b993636649a78c5b18c232fc2a2953e98b736643a6874918b64cec0fe857d0746093c6338cc919de151412f908098b736649a787510e9a1d0c39d8749070615f405f8ce50b1222343e98d7303ea316a6b9cd99269e33942c4888d0fa6366499b8cd899ef0f8c64d862b1b324d3c1ed860d19ee0ec466485451a06162267bc3db19ee34de6ab83a31a8133de31580210a660e0c1da855b0a76093c3198d99269e0d8c67b81e90b6e336463c8545258e4cda672c5410a8a3392299cd370a4e14bc29991209a6f1cec9cb93a31a6e35cc1ed8d489a6f0f9c1f08d36a747147c299852f075e45a29cbc4f309ee43bc6cf83ed19354e1e27884f325d72be457384c7160d1a46348868f0e8e44849755375868213c43b786e90ce527460e689d0a6671d1c39c86050c024ca633a86ca930b28741958a1e8d1b1a349ec486185d6261450682db0e6a21826a1c00f002e02cc04b81831a8519d633a86650a754c4e19f877b29e54bfe13b8b26a5cf2e846bf48a38aa200fc22a88a2a5a711ac6b652cf9b120a7a95dc5a52add4aa63ac85d920811e6e3cd92fea53b074c077461f8eca187a940c5d918c949e6724818680c7019c031459d8b3a164c29d5277833e1bcca105273833e1bcc9698447064949a6333843708ed494626785008a471dac29140bf83fa44ec2b880bea48f038c01451bf85de46fa91ccbaf048a32ec29d522fa72644c22c3c587071d10b6083842ca45b14b42b8856f00d600a290bc6e70e3948562339132a427135428581ad250d1e56267959a84031e5410046738ae6525a20fc673083d005600a9386a14b005485251f7802a564a330c0150cc12ebe00a8baea3eb005493951ef802a49e228ac0150a291fee00a87fa8f8300543e051ed802a5592331c0150cc547ae00a952aa3830054a8251b1802a)))) (q (q (ReplayFast.packedGroup 6 0xba451f519fab061f9a8c9d193233d56e627284e1095211f289ad47d1fa1298ea0f913494b73e7471c83e31f21291e5318a5b14ca291cadc8a60ad53169c11856a79b2212524f6cee3108a3f2a1fbc3f713d94ce65b3933916915a96a40866125ed0a76010829d064d5a8ea8981c6ad3704640e34b33966628ea994c2512d361f9a2c7d51d04a914562c786290bc2145499456a1832e575ab4fc4f7152d5a763b986c8ad370c7415456998bc2501ab4bc00f0fcd5a566f483eb1be15a4e0aa9693246d52c6a588accad271d2c6cf4b2d967a2cb41728b42a40f481c5a6539d953a4e745455691832e3f42b47c29506415a3614b8322ad17503c7e356898db2481e3ae9206ad0f3fd480183dd1fcd3fc68008eed1bea4e447f852178e46485c26f568589c2119c8bb864e853b091414e832488ff11fc1584ff39fe637dab3ec52f0b8e58743a95619ac32354ab05d0591e1a40d49c88e0caa9b3f1cb05412d825a586a813c4bf09ee561494a4c9781660932012c025192d4056813954d202a25aa94ad2952cf95a0e6a08fd0ad0311e46a080d0acff19ac890561fac3e1202a99c4e5094e11f27f9d0071dde54cc7f945f98ee617e2b3ecae1099a2bb2b3dd30b05614fae12890970045467e8cf81cf1441464e3ad919327d517e62fc86309ad734f46b582348df31d6c37c919a8fb31f64821540d897e503427b56798d26418a62bcc571f9159de07f80f7038d13d627a8752aceb0304b3854dfa28a537ab39c76d0e4159c68a295ef0e1a1d4a05ac0b507a559be63c829eacdb166c29d566b9dda22047f35669a9b6599e7679665908a3e02b31c0c10d7d5986374961aacbf1b9c3a95187873a5922043d187010d59766e68a531be5572e09a812f005117e62fc85fb2b954d1e0da8a811d4a0ac244fc549113e177285ecfd71dc2390c7938545217a159c9a3565b80223862b2cc1fd043233be0848cee86d70d8c1b552e7a5ce20dab2bc54f20cd59568b184b6aca7130c54a5651899e2a5ab27c2b12c9b111cadf548b8d76522ab25c5590d0159261a18e590052071c08c82deac8f00a46878440ac8b55c40e35513a2c6544ab21c01f1a1d522e7fc867496672d241718b3299ef33dca4553fd851e4ff2ab4cae707a355a41e85641951a132c54854e185d25382b1fcd230d012d5e51b8b5d16b24b5c5ab4d9f9b3e3ad429d563d8d3615f2b1dc53b13c71a6c4f14919828e2462b1ccb5d146e2cc49488b58ac6f419c765563595362a1c1728a8aac67019c0aa83a09c9339647248310ac6314742948680ac5f02444605603ac06424ab16c12f030d17de7228e592c39098e2fb8262ac570d0c29d95ad1a9a50ca29cc3610a7158a60f78179161a012c0e3806b016600a2b13c1c7063e1d4a82fce1120be3c449c89038ac4b28dc5ac8b5d09e22d12b11cecf1bbe3e7c9c88f8cac43057c34f9582ac3f375423e561d8ada1a824c2c985145d586e3b6871cac3350648ab56178c960aaa864cd4d05553eae60d920517cd29ce2a58faa91e329cc5d988f114bd2ece5d990c8ab6703e4ad95615ab5a0b6a98ad5ad23c14ab60a29315255935be0de8d6eac2706f484d8272ac2301040c55283a506427ab07d5ad05bd58362448752ac17172c29d5609abf608a2b03cd8b192e2572b02c6f10dda167286ccd5721b1580e023818aac0303043a955ff8ebe1ad2622c7610eae3112ad9c0f3161a01fa1dcc54d0aa20ee478e432986521bb4ad955fd815a1022afdc5711af1433609a90ccabf3348c6c8847c824f05a409355f787b6411a365c7470e721b2aafac6ed0de247b2733c56f1d6931e61a0875318f2399aaf9c74b037e125aaf8c133005157b639f95ecabdf451436355ed8b9656b223fd30b08fd57ae3b68630abd345144854b8781825752076c0ed019a2e1aab8c0172ae1579e03183a0abcb45f410f55e39b2244b20e1c1b103860402af0c4f71555577eaeb8d99034157761648752abb733bc6bc55d9845a08c417694f0abaf03f407a81c6abab56b43a955d385e219d436455d1868a09bc84680612b89301600b8c04ab9f03840988186ab9b49c420d55cb8cea4d82ae4c34f0769571e12e8727068a1d4c13995ad0af20872ae2ccef043957060f183110596071aaddc45d12d555364b58461204d52a62dd8e678dda14ea602c00d295113d627a869b0a7527ee2308e6693c70e642be499393f6264c4f1890713a927b65dc954d1809274e1da840d22a926464f489d313da4ebc4c855b5839e26425ded3af177956ce378853aab630e4c1da543ba2ee50ea5e2cd4122592ece5e282e7176556be230845f203556b634e86990a7556ae8bb95a9a2c612ea331c25d0e4e181c301866326c156963b5825d0e4e1aec6fc8660ab3705846cc45c58b8a1d4aacaca4d203d564e0e384f502c1561e35d86c10ea555fe2df853aaae3007c0b0556581d638aa689c7751a261b1aaa6c2e714c906160d781bd25420612aa4c0af01cd550e06081c6aa834514364522186aa0d5c0d79220a8ef51dc7e0553f8afa3cbaa97d4cd0e7e418aa95c0b51a1d547684b8026aa3700843b691230e3954662bc95b2aa2f00843b690fd0c615446a738df4aa0b07f40848d4d05a6540e7fc853aa9e745541da4fbd9f763ef41ed8fc2a9e34cb41da54ed9286137aa73c1691d1953760fe8109038e) (q (ReplayFast.packedGroup 6 0x4e0265fc529197d2d6e0db908c968b113c8294b31a712255c9198b31146209e45204437886e2fd2598cb4d146a255c9194b1f963e2d145ad8a3703ce2cc2a2ec47d0902112c26c8928a8430a8424053298b7e52fa98dc0212a1649a6392841aa33f3e8c7c0845b1f39451e8938c1722b6279285eca5308b63c4a80bc08f129540463b596709f2b4bb493f8b0d21753dfe0f7811d261634de1218028977f19c46ea40598086025c02c91270836078c2048d37033e559a5cac25115ff16fc4944ac5958a2bfc1958ad094db2e5460e8be7177e079c53646c18d82522a783d01b14a63c32156d30b05592f965f282a88b0b161414f4ef784f62c6a68fcd1f16ed3b5e3b88ed72695203672d8272865b20341964e1f8072387a779c6e90fcd3b5e3b88c17067e415c93f8f9519ca490470c870d05613a6673e91c3011e17aa729c2e916ed38d694490ba9c5f0a3c192873f2b0514c671a8ecb006e14c2714cec914a63daa3f2c7e519dd161610885849c4b084429d4e218d3214a48e787e72da20b7a6ead4bf1b0316fc1284ce78a5e4a4a60bc011228d227e240847d09aa112a2fcd0051d1a117c7ff458584ca47da287cba10af623ca24dc5af113d0da6226964c863f00842fc403584b6094420c83ab224e0ae41d985bf0bca008431680352bde25c48a296d300da10541d8840d20ae017404b8011005644842b0940705c21a8c84b83010cee126c896850f063e386c912904506d2407218fc06d083210541d983b1081a094401a86a30b7e0084a0382e10756449c15c85e50c5a57bc4b891452da6415c890856100ba025c01583010cee126c008912d0a1e425c306831f1e0a489477a450f8a1e386c52992252039143e5f38c1b182e375c536449b88320ecc12885bf0bca008431680352bde501c89382b912e21894ac385e707564514b6983b1081a126c93f823d0dea425c24884a700462a3224dc0210b7e0bc4a03431f908a16146c040358832449c15c85e50bce189431683b1006a55e418f963f089a126c4608d748937094420c9127057218942f2862d0bce0c7cb1f8971006a16fc1d983ab004256b43a982372da65b3c994431f84a200d4abc841907660c7c460860d0566415c85e431f8bca16fc20c80212b5a0acc11bd05724d100d61288419224e0ae42f285e70b7e189431683b3082a0eac010806d006a25c4151963f054e113418f8311068e489c0d581ad1b3e58e411b934b2da6558c126423784a2106489382b90bce16fc316840d212e0ec41d9860d00ba571493f809704ba08f4008802b0dea126c67382371c42389474c8ef91ca6375428790169c433bdc77a4237908a0f8c6ea82371b033bcc1ef8e2e846f150c76b837907be207c7108e29109608da673cd811b0a37546738e351d96143c7bf431f84a2106489382b90c4a17943168035004225c489085bf081a0ecc20a83ab05d656b48cf87532da60844126945d063e5702780c8451065389e71e853119cf21147138ecc8a633b2c7aa85311efd00d612885bf0c4a18b420c83b30756449c7808311244e06ac01a905705424d2c1268d1b064a1cfcb6940358c4a094420c9127057200841d5862d0bce103484b83b107661054306806d292a44842b09639004613942268f0519ce52d4a6380351c553c1678788452039339e78290211dea402c2a78ce69e0b55745bd4f0184a2106489382b90bca16fc312862d07660eac01082eb2b5a467c02193ef292a5b4a779d011108a3c1a2c2c5430b093b5e7798f011dae150c98d83789def151414045858b0a0de2713c84507be387a712c3e3108a234a1f1ce271e0a3bdc1f18e249e0b0f6c1ef8e2c9c4f389c77983e91e090bde7c882f71f0143862268d748b6f43847e44587851e0c8a02bc0570b6e161a934d1270086025c53182a12701309e27c8c26a16f03d485b493f835e24fa852c021214947de01091f683cf07340f3524d8c4650823f0c5bb0fc123763b188dca453190c96751f589b249a24c1ca6713051ca613b872892bf257c8fa51ef804247ba3fdc51f0ff5428e17490a28fab11843ea50f38d3e43ca4a3c52f128d41ee010907a9cd700847354c458dda5a32377c75f1889180630086ee8493037412446eb868a4932247c7712451019e033848e88831bac220546b894a118c28f83d7003e148422452c1811a0214010802899df07f4677490584f2241228cc75f2581109628c842483cf17d40f340a183d20282a0fc27d28d54bd697a8d7e8a1f00ec287411b823653da6b9c5b91ae541aea0f906aa1fb008487e44c18ace1302b69c5e5004244847e3857ca33f0c4420c91270042025c724805900ba427c8cf56d1836a50625f7cbef17e2195c5f356cfa7de09941089182ad9b134458956cba52a2be2b64c4cf1539449e0079126ad8f039c0e3429d832e0a72a89c5c92a260052b62d01b2042117c74a56c3a616091493556c1817608d4b5fcd9901915536010954ca10f1dec8434d43815e350a6b7d2a11add5af60209321012d5aee129825b00825342b5ccb49137a09dc591554f85e2553ab59d6b315195ade16d941f1cb15aceb598a9cac2b58540f682d6ab7712f425d846309c9406622995bb20315ad66a98252ad67594454b881d15155ac623d8380ad5f005c10d4b6796ce2d241748a3a9fe34e747f856ad8422427ab55cb4d16e6) (ReplayFast.packedGroup 6 0x4e2609d95f0a7030dfc0145379835a3ce29acceab23992ca61a7935916514d1e856834f0922124c2bc93589d6b554410b8ba10432057475a529f8bea532a5cece19173a0a7a753d29f268d256e338895a889f3a54753844f1d5907067838e1b14a6070278ad02311023c529a3c5591cb61a042f1913ea5273fe449452919e1639cc22c8f129f2b3e54a2c52778bea17cc5534573a63615cc80852518bc64a4a8d6cfb12026403c2178f4ca32b528c8eb515ba35a2b6a8a3c293131d44fe389870d170d4066304949ca02b52fc3bf8ff8982f120460b847c9f2b2c346d24ed7a2c612f2720c13d1c7f03045864d818e8e57b201ac03501f63602713c0211fa138865868fd09c3f04540144da58562045608a969a9b3f278c7974cfb8686230467d494583a225126c0d6bd0069326e33e82b292d7198c452445fa02a25ac22f901892931dd4ab648db8fce0c6c12846c79292236c36383db1c810bee6d2852f05f5305e254844a980b138406843d78b820f5a5dfc48109b6339c44f4b5393e230745f38c0f0ece03c25a5cec9108a3daa598d3f11481290e3b8965e8b8b50dc69145c18b82171243ad46310e925b602294fc82e305c40e7919492b337e49bc826a927b256472d90109277008cab48f069263008464d492f8222516a310c6211b3d00d61d880348da336042f546c7929238fa2dbd651153914c63b5954089f7442418840f78eea1b1a040cff90bd501663b5871e806b096c02c80810f4a53e401a806d0bae0d5c95c87370e72449c60b80f709f616f498494bf0a420aac159804329ee456c14f892f1a3d13ee1d5808100b200d41aa81af06ae1ce495c87a528bd03de0408059006a53e495c83570e72175caaf87a50a61025e1d5945e811357cc27a408184b6016401a83b3126203dc207858501ee105c04b803500420eac040808900b22a3412885bf0b6e58bc5a796ab068635fc713876509d20aac148828f005208fc05996770046528c16a84bf069238f427d8b51163a2cf45a98b4b10d617d4a1545b781ee00d40448059151a1b442db90e128951b4612885bf2981025e04b80f68b0b425c12840f780b200d48938c170da2279407b8d0f07fe351420091a920ae476415982a91baa19a42c240f7806a0ecc02c80f712632efc36645b78e32008a07bc6d100b22a3407b85b68da30ecc02c8a8d006a0bdc368958f0d9a19c498446d1951a01641d982f7224e343c205840107fe559c2de85310bd21b9c36887e724ee4af2368d271180a415cae38713056514c660b9127151a00d46ea82b329ae010c8ad87e7127a24ec5958b7716f2270c5218b730292072c92842378ed61b4207bc2510b7e00d44f283450042230407b8e1f056503de02182370e8e451a02fcd452915016612d83ab00b20bac19f8a8d006a017c04480811122077491a947304a244246ea85bf0e6e1cd407b85eb2a261484298801f228202cc14f8cf705621244011846728a114c601487e7256235045868295032e4d1c08f405f80be01641758301006a01b4893896d1a1e0944889935d080214c4498496da24e017c1d5805905d60c0401a806d2226106c39289319a3e1f9c497d3892a8e4fc4948937d136a24c449781491635017e54696cf151a017c02c803505d62a3489382512226106c17b956707fe100429887e72a460a8c15096688a6316fc1398ed72aa644fa07fd5231cda138202cc25b0a62010c090803500b22efc710802107560bc4170806d07664d848a38081082e03fc07b8f9512da2294598931b92b22eba298c035151a01645df8e2100420eac17882b1076614c40448081082e103c1288f7f08fa215c54080c127d659dc8b184de8a6300d460b853113c921d643a87529c43025c710405f80be0942949c5e92021388654696cf0766305c8938059151a00d4710929305421f9ca91956705ed4a4e01a8059177e59a28a4cab915a2289457d81e7155138865df936105e2456c0218531868a4d8415882510b7e08f470c829f0ed64a4a167c5e32b5a38f202cc059151a14c40448081081e105c2c780f701fe00d4188802106860b84546806d04a216fc84b8e271c4204845868029047e02ccb3b8023059e2cc471ec08f1f25389e1a185591baa1c4c38695ad011e1d4a710c0f701fe0d0c15893ef058e0b24b3b80b32c9114c601a805907560c4460b8e210a62096a710c04305424e02298c9e51afe14c420d927104224fbc98d86691ba914c64f280210686094412085311c3f15646ea87130e1a47bcaea453185620a4c1b4889f126d016602c809784a22a3402fc40f212e0bda02cca8d2d9e449c1888a8d006a016402f8043054208dc8a480971c421a7434f844d0fce59c489c831324ee4854ab38e3d1c4e387c298405f8816343c6c296690e32375202ccc17224e00841888343006a55ac02182a1046e00a404b874700be01643f3556b84a216fc8938021068600d420d956b0ab2375433487130e1a21fcaea556ba7de0ac4938956aad9f3e0471c83eb1f4159c66c2840b1a1d59361a0939cac730c6c443c887053d38961208e24ab831a548354e1f807e387a729c69d239d2d3e5208e53169d560e20b92faa9ef449c021905714c5531e80e8eaf08c24182a45cced2a46354a9c4cb3916e24a445205381812e2792829c497092205641844097982e449c04b915b0e8e))) (q (ReplayFast.packedGroup 6 0x116c7f3568b82aa1254825c7372c5539a66c488ef06460c843249392983b17d46324c1ba04639a41ef904a93e3306c60e8be7140e27c2afed5fd076958ae39f874709e9117e1508fbd08bd585e8be8216abfb0e5420d47c3867a1f0a76ccf0b1d823c0c2178ed8aa9b3c0477a4c5baaba316aaa0cd8909c55236a1b9494a7bb15642f190c5227d4f6e18380349ae735cc494539b9e023c147988e011de94d4e7898a5320414b1e39f87470e9613d28a5ce2b1dea0f7c781508785de00d2840c345083635ec392445188a2404a824c8451c560fa47864fbda58e4c2a4fdc9fb07be3a8423090489af716f420096a292df23bc9ed84488bbb0a3c9fe873f0645161e378858686ef0ddc2ee425f9af6097c01096992101196e8bb84bc8c6318d432d42d983a6269212fcd7b045e0b64843802104be42042f085e50c61097e6bd822f04be10646a7899c84bf42042f38d7b21020b640109087045e17842f2825f0c63462cb1a425fa102093c87a8d7b045e0b648438631083218344b7951504be452c4ba91dd1f7a4e748e488df22a25a7a318c2d91af6452c11786310bce105409c84e4a5071d849a98d1b8ec21ab25b3cd1b16ce3f7292fcbdb23b9490e6f980eb1c8d4746797871ca31756b48e8514b83160b6285fc055291909d6057914a830b061413a4fdd9a3655026a7d0bf1c852f365e682e317f5145617382e9176d0b6628a82d900425a6428a8fdc810f1d7404349b9938a26e419589b68b831704868451585b2008428a82d90b4a18c2325d61710e90b668c580211a9e192c1179579118217842f295ad05b20a4c8908561051e179c30682b5273a40047f385432d4e16228c5c64b1fb9431e9ce888a8c97353c01095790452230431885910b36188c31485e1224258acad68b870c964a0a70ec0a72bf927ee4fd8e1ca13f37f40758e4e9e930084b454cfb867e33ea794c9b5138a270c4c589bf0eae36ae0e788ba9a9f18346bd8f491a9e3ca420690971b553d26306896e9e5335ec3068f2912de353e6f68f271f923f5c6538d4e92df3d6c78f8f651d8e25bc8c54f29849e42026bdc62b2101017e05b805e84bf35ec794825f1e91420611486309fbb08bc3184ab5924e2ad450f82e715b53f2e26786f886ef208c1bb4d7b9f963f746f78f291a9f150c8404cafa24a362405a4b69ac9a58fa5a3c1d313111f668a093fb06451e7e8a08323052a0c9c01481b5036e01aa34cd321043518c63188699082a0ed420689d322fa431c5d0834f0af61f8c6bd82d30c9a46342ff8caf0ef61db485d800f0fb25b5cb55935527ba1e7c5b4834f02be283c590d39d1ffd1e7ea0b802124be4e6c3cf8e252a991f6609a818a8c6318c434c92e123a2421c6a796352dad18c620a869925c2353c20c83b5081a0e0cb6b96db19220b740d681bd02b6490c84f88c92a8e4d54b55863103a61d54281886b10e221048368b470fb23e047d083eb16415b6eabc88c0adaf103420c96e08cf3199c33c853aa9ef45049ce52cb88fa122ca7b4d1d853e4c2c68e4b21a53a4b2c0658b20ada3136cadb56a79106223483887d303ea3aec6638dd09feb078cb5f47d98fb20ba47fa4699882a1a62733ce670a7645acb5356c99b22110ab5acd232a4157b64d189fc9abb17fc71a4b67848a14ea34cc699031604d420c8b9104b521d61558d5d05651a662d186988fb328d413b8a308d3355e4b7188c1081a0ebc1d486270c5e35fc9aa88750d32163c0609579118216442cd841900421f6439f95ad2da25b948ee47d980421d4cb6d962b0b8e094a34cd57926aa163cabc93552d5623044e48047001a473400880c10b22166c01086990fb21d4a34cc6991c4a57b2468c8d11f4121d6b71957926aa18bc31383af081a21d42c79579118216442cd802112c65b5cb158b6717b6298a5b3c4190e7e5b9a4e4d09704a521d6b71957926aa0ebc206858f001e55e4b7188c112c64d541d48d7f0c5e189c1d7840d2d5603042c8859b0afe008402396e913921d4c43a87d9a24645dcb6484e1180a1f624e4c0472af223044b196ab0832551c0e980210d061a64ad687fb13922d9c89696411cf245947facb5104ee2caa4e4d5791182011c3fa844d2d6a27247888845203d272622680470fea00ac30682b30cfa4e747fa89c91fcd5ba67d08ddf1f023b3c7438a690a92320ab73c0c92dcb02b412385caadc7106420683af2dc33f247ec8ee118ae575442283dd07ce3f3c7ea90ef12ea1294aad56db8bfe4a24b6d56df80d2298ab6ec04718e95b6e835801f21755b662358490adaf17fc4af56d589be578c4a156d185a60aa22edc5db03ed0ab6156847cad7b039c58653df9266285a7cbc55707012f161ed8f96911311f444f93df111112362468bc4ad3721147dd5677ab5a08448e85671ac660ed2b2fc1ef28e619d2b17c1b1037e0632a2fc3a928bd46860d791a0abe70e6c03555f19b9637764228ddc92673d844998e86abab504462b55c79aae14eaac7c55722c155b6460956bab5a0b72ab4c1691bf9431e86389d2aaa70f7482155479316270c17489b8aa83486429d54f788fa12042448a0ea99706ac1aa54c18ea619cc350549dab5a0b6203ac03300e951ce2e185c70d7d2ca66bf8b28a8c7533439f9428a8b7045414f50c7876a431c1a75459a61611ea872c61d21ca2142a15c1cd17fd) (q (ReplayFast.packedGroup 6 0x93c358918708be08fc1da86b103d657342d9c1ef21e245f42bd82652712460c15841eb88be0ed435881eb2b9a0d142df824f069e0bc43bf82e1297e106c2d994348d630bb4182845f045a07f408481eb0b7e093c0f782e1076a45f42bd8f6d047e0994358918313234e2402682b11efe11f2358c77f297e106c1c986b12c9e5bb2358c41b0b670e4c64984e508a25a7a1a5c2671ed90c5e0f781b7015e1f9c89882950542013492341eb88362c7437b845f049e07bc17083b52bfa0e0c98e839308062ebc98d91f503fa4cbca3a8f6d04ba4f0c18182ed281e12fc38b8f931b2252546a68683024252146a589f329460bdc8a58bfd03ea1f343f88a5f13220a0c19b89af069626ac27484fd10de21ac45595ff0d621604309887b1a32403c7d890130b660c5c0f54d199a320f7c299903e94bf427c68c83df01d6381a4f9cd4b11ce2bac5748ae7249213fc52f886f156e09f442c91e713e552164f8873baa9a3c0439d9020a81f5a7c011919f1e0e42f484f89a6a7874cbc20d8403072e0b84a8c8f932d46008c97d919ea3eb08b4938918793ca42aa8b6c1ef10fe521414b8a009c3f07f408481ef04ca081411f8e1e963b117c0f785bf2786106c2e682e1076a57f41cb8403175e3ebc158813b026642ec7b6822d13ca2c72769cce707761564a85894b0811388699184088d830eec3608c869b97477405396dd281e41ea22fd1f51c424cac128822d018e03148c3802101760ed407a80fd1b9608d476982b10fba5b94272845f13b13b4e17082a3297e42546eed39d2d651f76240847d2b721f726e5c021054e372cb7284e513b25a642288e692739372e15380e9089a04cc7e8804f296637246ee8dcb1d9655cc7694e2184a247d47108021076a45f48b680f501fa3db47e88559297a470a710c25123ea00847104ddda0ce3772710c1fd021245f407a80fd1c4147d612880bb2c1e08d48fa822d230e00841dd8ddb13ca59a43608c872de71134b33563d908a3b3ab07c2a704a247d41169187076a376c20d89e507260e5cb728047089a04cc09c8cad16963fd48ee939d298a0582a1ac1fd02120b3480a93eea3eb0ed420d91a91ed9461e12891f5018e0314a1a822d0bc617a401080bb076a03d407e960f046a49e42b98311228e56b48c38baeac1f03f407a932b018e031411680212c1e58f4b74ce3f281558f615380c7018a04bc7e8804f29663b3c6ef8dc90f0d583e15094df02723924b078310a3eb0944a1a822d00421734afe8ddb2c7a106c5d784052dd227744f282e1008e47740548b1d027a05fc0bc9542963b47d45468a99152e2fac8658b1ca86b17a48b652eb8e1a1c4c3348dcea2db0ed47b691a91d32106a7b6d4351741376e8d4932b0835328e4018dcc87a30f44975414b9d92376c018814a97d33b247bb8ddb1eda4cdc02a8ca282973b247bb8ddb02963db258ed16d0bea2c7252fca5f0e922fa2806d00d272237fab78c8451f055bbe4cb85d3131a4ebc4b456c79d560b2cb634c39975e3cbc3274c31993a40aa541c203045929de0fe8108933729dc4cd8a6b0c222a0a4ffcc3113fe2fdc3088c38880b10141da56ed89ca5b2c8248ae0add70bc4ae456e993ca59a2b73cd8515195b96272919f1521198e33196e3929e4232ae7ced114a63e0a799d08923c538c613681af037a0374ae747d59d0e3d5c7d187d51f013806b7183b48e8732ac4228e01244a38c479985130e853bc66e88cdf1dfd391e1a787e308ce4fba62dc2b50f23391cb728ef11d723ba46e68cc70f22316ab72ccab17fa3faaa79c40b29e52f3e5d08217179e01842044cf1869e33c48aa4c49a48e10221cfc39f1afd1bbe377875b0eca3122923c0df248d5b8e7fc91430ea5526e7d784330c9d3fae0fb88450f923fac795949b1be54f0eafe867891f71ce447d52f389b61dbc8dd93c308ee279ca9f81ad02661b9c3718f3908953ebe15089468e7732ac6678faf1956153c0fb92f30e752e165c290cb15cd4126824901aadc3045470c4bebaca62a5a5c2cbed170a4a7c5f5508b998e422c66f4e479c46211472356db8e7215f246bc73711ad5b5e3438c68ac8729fc6324c099812369ab1ec6692bfa2ebab06c70d0cd22ebc6ab95fcaa0f0e7cb1e52e9888644b4b2193b09b9f33bc5d74b5fa58e12524fac7111f2619cc30549df96922d7c4de90b916c9192638886491b9d2756a8384a72c1a324a20fc9d513be27d420f89f29f7b26a457d8ad103a2319244ac0210622451c97496d6859f0d0c2f482ce90670eec984865a86e30dc479893cf20150dc644a883306e219640fb426b85623ef4adf421b8776138c10d84a9094e09aab6bc3111aa223245c356a79aae44e260ec1d118395a8e20d83fd2d3f008c4f8566bacd641247f35699ad323ffaad3d5fd2a7f00842f48f2f0e3d30f601085e918792bbe2058afb15a226a43088aeea057396416f4c3d8e3e1d04a9f44b58dce45fc84e84b51cb2458c48a8d0e986b102c57b4bfdaaba153c2a2902a940b2ff461e8c350c22281278acac52d9630826cfc7411b3d2bde5548ad115f62b84577890515ed306e60d8f1499273644899485d90ba4b7a610ceef108a3fa2268ca9d09a22a32228c4512b4d117e22f828f17cf2c849ce9698968b56b46494451968a116c2284b45968a40825eecc2117ce0cac5ee5699a00a) (ReplayFast.packedGroup 6 0x1b042268955a73a2d2a469c0d5082e05643c8822d11a6279401280d5077608b49908f73273a0ed420583a12c42344c18848d382b21e44116824f004a55549b6826d04de06dc0de80e10e820c9c9b083112afa39ac29e8747045a4d8418882b505be0a84148802900564e749278feb1dd91e4606a84170f22234c128823305c226745458a8524b62a62469c0250f2205641289271212e08f4453d39d23291e460ac822c8d330eec34c4751889a3c141618ef51bfa2ff483342c3908a55cc6e8421b87762e620acd1f50586086c2ac815903fa0424012955501aa0ed4a79834f0d3e1b0404088d30cbb113421a42c38436009499440818a0a020210dc1592dd6056406a821b004a0b0c4698be7086b4e7418aceed108a3f9a161c0d5082e102c0ac8311058a086c0129555049e08f411f865d1c462a4210dc1592dd6056406a802506220b34165820f076a53cc20585050a0e4d1c723821a82b3081c12e81fd02120094aaa80d529e6339c0ac82c30d8252fc15182a72306542c22685ad048211e421a802b062a16ce2b98fe71dea3d3480791b31f61117e1ed8750862b3c142a185b28587056406a94f30816105c1828203040a097401295550f221134240845f05424e241278d111b96327429e88a71e0a3f9c8108f4d201e3ec48ad8ac90c6e0c542c082c2914f21142d980331ba11e460ac802501aa339c205841704061e4415888a704a2234c49ec9dd053d234e906923f0a15229e127823d0cba2b14b35479182b2035420b80250f22225625e82508f23102c2e6824f047a19745628aee8cbb467cb4c93eb2bda3c1c85e909e82b30094673820703fa0424aaa81590d8252fc15184652a16113412086b082b3035428294f3004a339c20583b5082e0c141038203040a55540ac84d51b4e117c12789dd0cba1d044a5853d0e86113412e82b11f4e00ac3244743889a0a84375c4670d631ac442291ad1fcd1ac676c8eec8cbb117c226825d2dba423485d847d056206dc015930b1fba14f4324c5730b663bd48108f4d114e403a2d9c84506f23c0c97c8ec08ae739cc4228e9488bf2c74128415999ce07f42718d170ae653bc0ac82bd29b651448ee90aa857b2b145a54159a9de138c68b8ce708be1cfc2dd86491a3a1254158815928160af22b9c74704ce347412882b1097b2774a05445f9a2e04243a994ef091212f40db908d049e0af615e843f958a528c57042bd857a528c3588992857b2b240f58a5f04fa2fbc9a941eb934626c20d0d097220d04c64c19210804b035401083b5004a178c2f481310342450c0f58671047344fc18841eb876a178c0d091430ede105c4f2840b004217a497995ef06220d0c97a95ad170e27d4373959d28aa349a0d0c0210bc617a41a2893d0622068433e8ea6834317a42f1876f00424bcc0d0850b11f633aa0d0c345127a0c44ad683b50e223e4c33988951cb504c606a840b0ede105c01083b5004a178c2f486f7174233c487887e3069e53cc098857b17824bac12e88c509161224a23843f056a50ec13388fb1716141c4ac81a1015251443ea9583126e493c4fd90211e9a403c4aa8fb082af14a46d88156804b035401280210bc617a41da9143045a04c61da876f29e64cbc098402581aa1dbc2f185e90b9a0b84010822d040e4bac5d7953f097e135c319822d040607f4010834504ba1dbc37b8417076a53cc5e0962b004a279c27a81eb0bda099c05d940b12de09ac4c78495050a04fc1f882bd100220fc11c8ae087e3275c5db9643179508e61f98239108a0f8e019803d1b7908e61f883f32aba21141bc881f104a41fc44982390cba3b0a0f5c3b500420d143b78251045a53cc1338131978213d206ac45f03de093c2df81eb13220f8c8f180af0ae6478c06b91d30262478c8e992e522e61bac3f394bf19ce035427291c9229e5b9c22889d88ae7117c12781eb07c6478c97291730dd602bc3f391310542474a1f1c96b0b66117c12781eb0ae611344c8917325ca16fc20783b5297e425c5d085cd0f221a8c9f382f1163e316c1f188450e86234a62dcce709c247a425e92151b664e6a3c8c3111c5e0ad43c8496b8b66117c0f7824f03d615cc4c891730b7e25aa5c2c175170925ae2f494df076a0c448a18ba12b5a44fc167942105bd16ce22f81eb132215cc714823f047a093c2d94791a73a1e422d9c5bf297e11342d9896b273a316c18845b38b660ed2714c5e90b7e07bc20783b519e2233a2b9c5731322117c12781eb038616fc0f7840f076a425c8a18e29297e1394b72802302e938a69288311059e4fac546457388be08f44c885bf0ae652fc49dc4e517ce3c522b9c1eb08be093c2079097076a03644c892e5038616fc0f785e90ae60c440478273251215ec49d8e249323490c22f824f1c5216fca5f931b045a08fc102820313214c6e22f824f03d638a42df94bf2486103c11e84e51e2a5a649f594b09c53117c0f58e29248708b48facf6d0769461e71e8717258d38a6127840f212e17a411681ef01b208fc102907b13e6070c2f480d920f608b4103820525ca103c49dc3b507421a5c71e93a11275388e158813929c64e2268cd38929292c7611f899183de26424f9cfaf2712263a0f5c1eb0e8e1ce43a0874f1c024d940f5c45f03d64c741da49d7976e275c13e8bca8d6338a4b2e924301d6294c71141eb88be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x233c3f3924d001e007ca3a8f332a7e1d546a5802315d62b9c57485190a0527568248f0691d70094111825115de165c0108baf0aa603541d4840f25ca45cc0e185a90bc61bdc2bf85cd05c212fc38c87170c42233c3f3924d003e35346c896d5089a1cec5758ae714022ba22dad27104a21f9c57789f2887b265c4c685d31b5625a218bc16d2155035606a8025062e00842f1859d087a1ba4127968c887b03543748341004a0c5c66c841b0c120ea401085e3087a167218bc5b501aa00942a9941b242227941a086e92272355c46f87130ada3e4c2b7911d08360c5c8ee9668862f094490893b5062e0c44204917121f649cc67645b5804a088c06a802108360ea42cb8baf0b6a093c62245b5975e49c421ed4191cba0a5c334843d036a263c475874711f6125c74e443d84a20c5c72e8a5e81ab035401085e3004a154c21e82ef05e2447489c941b197e44fc4ea824f04de27941cfc9dd0ade008420d839f13ea517409d85b493ab009489c856f1636106a21ec0d5004a10f499091a713ba093c01085e30aa6376c4ea86c3060e45342c9859d03c601644fe89e513eb502cb3449d58752106c4ee80210aa6506c65f8311053e2754ac082b10e2658324eac021026a16d64ba8c48887b035401282510042178c20d83a916361b0c183914d0b3a078c02c85b524e227d43f395711caa137c21e89d48b6b0b8489485b504ce336258dc2510aa64474a0d8aef24e20c5c2044aef9aca354a52fcced0811035617680d49407206c4be4a018a324eaa4fac25108360ea49388d530fce28044f9c0af0811035601080250b2e2ebc2a98f2f060619a40f180d5049e277499089f5140654fc46b873d13e6526cacd4a03804a00842cb8baf01aa093c4fa830303c6154c4fec9fd1f5e263a4fec717264227740108baf0cd23cbc15091dd08ce02a40538c3911d61d2cac949f58cd20c0c11189dd281609ac6ed847f939659a206ac30303c600840128597175e19a42a98f2f0446178c12880d513fa54fc47d88d708fe1cf4a4d8133027627d24fec0d5004a0c0c0f180210b2e2ebc1118faf04a22ebc33485e30aa6263c099813b08ce30e4475874b22d627d64af87e7192e005c0578ea481ab00840128597175e19a44fa88fb04a2088c17080d5009a263c14c930b12be56fc6a9969e81ab035401249f5804a00842cb8baf0bc6137c128822301aa263c98595cd13ab354c64b894281ab0c0c11194512b9a1f9a012c025222603524e1c8e7213e294cab28dd08e5f1cbc4ed49939cd625744c8c94f04d9260e13390ba911f081401447dd942e2a5c0d98a928ea32a1c50b93af152d0b0e14b87e681ab009417f802501aa48d467383bb03ba55dc010833f0ea252fc6ea950b190e0a8c15385ad0b7e113407a80e900421ac42d98f051a820b0c0278fd08ea3009417e82eb01aa48d41dd88910432442439a8ce703ba0cfc3a882b1111e093c06380c5004203d408a8fd1053e1e7c3ee839b06a5223e448802104a2013444785bf015e422414a824c8ea3009406a889103ba0cfc150898300421d424c1d1090e6a094444792e50b7e02bca37475181d2031c07a8b0d1fa204f40278750917759ec23e40d5804a0bfc06a44038166094206ac0d50ab20084012833f0806339ca5f9309129616b42dd85bf2af60a8c15382fd05d61b04226833f08363ca48d483b5072653043aa85b30f3258f2201c02501aa008419f841b076a57f42019475175d035601282eb01a9229e7a188451d791e6668f86ef16624f4c45d958a8ddf3bdc59c440581d61012254cdff108a374a202ce2d108a39421a9c4e524e60f442218ead1e763e7480d90591c1a56fc2b3955d007a1e6206ac0d50776106c1da839319ce0094abd86a1114e0d3c9388397080a0cfc2e686ef1306120423e84e119e612a4a998161038e0d4c70049839e52593cb348a9904f62c8a377c2e102423ca454b8a990dde5354438889920822cac51892d71649229e17e80248dd7367c27a40d581aa00943b8833f13aa1baa0a6c4fd10e2226443785ed05c20bac453814d13b6347c3b089db27e2410445d8b1a914f264c4e146eb804a03544c8877106b606ac127912513ba0cfc17589831c32113445382b126461bacad349d58e8e1d0470049bd9f2630f24c8c41b01aa00943b8835b035600849ff898313220ed24c9c761131622ec4da48a7867e229a4c8c44d004a55ec3b885e30dee0cfc170914307260ff41ca8baf1b223534afc81210e762d5a4c1c771067e0ed420d85e30042450c1c983fd072a569c5d796d50882137a453ca4309b2235a06ac02505d61dc49ff841b2b9249c2012c8a7004a03540ed83b5081625ac1dd9633231d25ae38c9152914f035420b802501aa229c4b58983045a27940ed85cd05c226440c392e329b6053c5df8b23137a2d2460e8b64932308b44f28dc903b605e40b191dd0152029c6cc8ce919aa32cc62f4983914e009418189e504a20ed498e90aa92b336444ea48a7804a25ac453824f04da234e95091d2914f25ac93888d30042035401281db04a208f411f909712b20d1495088a703b605e458691fb17a925ae469802505de57224acc04d24f1234e9f680248f23203c4fe415994062fec13e8c3a804b035420b88d302b20094aaa87910176093c116855919ce39ac4f294bf045a0a8c1539095046a) (ReplayFast.packedGroup 6 0x26c21f8c1b11ffd0d9e01280b700b2557c044824f1252154c984822300421fec1b391130afe0b8418182ed05620a14b34898d0ba625a486d86870ffa22a41b8d35b2bfe240c527436793ba1d0c0ae43399592456c4c292770ebe590c52481eb0f522b3a11ccebf1d72271c77541b195924d040f5415d808e0c0c09e4089804a2e5402cc0b7082e009405b85e32226022402c80210aa61b0c605896b0471016619c932113ba093c05d8025016e022401091130ede178c2a9815d0d7a164c8a6805913ce135c0d88367046a284c3a94367860e502a0d8c57f05c246a44ef81b1068a26441368047037a56fc22283a90c4106c617890a082bb0ce41278089016e444c01285530b9a44e488e941b0ada06c413789e5081605749798af682bb05748cf41b18ede47ec37381b11aad0ce601280b700420ce48a685930d7a1dbc2f180c10ea6284c05b802501120ce406082e10d7a1dbc010914d0ea61824889857f12622a2a19cc0b7004a022489c840b0ada154ca0d911d0042444c2f18251212e0ce48a9831109f644fc4f2919f25e636145aa43398ada05760608f92811302dc20b80250b2e02240108baf049e02dc88989dd0aa6165c0108f2f0ede173417083030cd20bb46228a010e3e279c25f84d7281652542f685a904d6102c1f88ae1067259a2044c0b72226105c18180b7004a165c0108baf0cd2154c797876f0e3e135c25f89e705da088c2f186f702ba1d3c1a083a901120d9a141c33913ad05760128251016e165c0108baf0cd2154c797876f0e3e135c67689e705da18cc2d482230bc61bdc2bf85cd05c2102c1d485b3090645ac4ae84f50c4212442f6860b027e05744b7825d047e00a4090802b05050ce64d48afd0d0e0dc45ec8bf917ee0ce45f9437184fa2bea141d0ab0506270c4d34283a946452c0f987cf0f9a20243f8828306e22bf2141c283066609f45158c190f7a22c44818aba85070a0c9988687134116ce01283a9016e102c128859700422ebc33485531e5e1dbc38f84d719da12fc4f382ed0b52088c37b857f05c20d9c0989419249a52340dd81210d0642ac2e9898d12d227345248145214605bc3da87bd10aa22c424295ff18010d9e1288ced21560d9cb278ae11e02427c4d4436784a233b415094511b721f9c12e85b3229632ac1b345b395c2270c20f4367a2961cec0f9953d0f9241c4180ccb713ea3cc205bc025016e16cc05b80250d8a02dc01285a90efe088c180836705da008407e80f507521b0406380c51c8a4ac4249806b0e965a0a360c0c112ad0d9e1b380b7004a0c0c183955e86cf02dc01283670b670cfc4f94367860202dc01285531252252c4ee85bb06ce280466c4367860202dc012955f1252008411187fb05da16ec2d6855312964c24673824f16361b0422689dd0752106c0df8409169606dc053832723ba0a7ca588f9d06ce16ca360c9dd14020084a0586c104d6272cb658b1dade23b4258dd55f05da1dfc4ee8a0112ae154c9848ce709ca13842268431259e1ac2500c0bb1a7a08d466a8ca1281527ce17e8d7292af339cb0e92929263267454c90b9151d234e01286c5818235ca327c8d304e513eeb0982df05420a44026895e888303047fc4301804a02dc5ca427f91ce4d4c32b89ca837f265c4ab843c81ab2b1418a40b7816e1dc41ad80d5246a06bc01282fd06020cfc2a99139283615bc2b68a431c42106a06ac0b70ee20cfc01280d5037e1c3486c41bf804a02dc06a81bf0ee254fc2b788fb04fe123c91a85b5083509fe2a991610fc21b0c02c41bf81aa02dc3b8833f004a1c446ab83012271035617e80b784fe02dc01081bf01aa009422086c3229a0162220c021018e031488e91391c9215bc2b694911fa203f407a96492c5a0c4213fc0b701aa06fc01286c5011e1c5c38880210bc6154c5c3912900421c4438b85530bc62e1c38c80c7018a02ec20783a91a22482427d86bd19b2167411a827f0882119c32744fb81ea03f401080c7018a44e472484fb2c5a48b2362c24f0aa63a6205bc1bf01aa178c012855305c2070c8b992e5016e299c3749125226208f449887370d8a1c5c38991390ade103c84b8497237236c423b845107a21462498cd5726fe2d9a05bc0d5038606fc0128553016e1af42c9808f126102de0e185530b9a0b8488e91392836555c2b688a51f2602da28cc9d91b0a3eaa05bc7e704a2003c00f80b71e66352c0118b84837f03540128223037e1464533824f224a06d40cb8fd10f1f0ea4a484519837e009406a92e514ce165ca0c8bae8877533c24041bf93e600942cb851900422ebc2a98f2f04460354127932b018e031407485e3081e03f407a83a90c1648240df844d0cf211dc21d8fd1009e1e3c8108ef52cae37f23c7c8450f1e37420dfcd11140252440da81bf097651d45e883d108a2406c52fc8451e19280601080c7018a03a47e8964707a228040848d3d19b6524c63d4a01a8ea350408a88d70c9d27ce28c80d513e6103c68849f59e7e115479b49f38e2e00942cb851900422ebc2a98f2f04460354127932b018e03142f189f32412103c3058b87088211344fa89fd9a7a211466a49f5889a03d407e87172dc23644358444189be1104b239491036a06fcb6a49f387520092475c44d0d61146601280d5081e070c2cb85a9044615fc2e682e1004209445d78aef11d6)) (q (ReplayFast.packedGroup 6 0x11f4adf80ed049e09bc23f40ed84a21bac06a40b9854e04840128035011a0214110844b01260084044806d0b9a0b8417682fd054206c420e87c10226327485d80b90176093ca2880a7015a11342048239131a174c22289690eae29240a2816b0f6a1eec42a906d11324b242d984451592268c820827d01d902e60128035010a02340d8811321760a8404980210f82327417e82ed0442112c04485cd04a216d402f90ab0542094402f81bf04fe113405c41bf837e272c23393ea837f1134a5641b18542009401a82fd05da048404282210896024c044806d0b9a0b840df80bb049e1c04137801f28a2029c05480ad193a280423b84090836141c6cc8ea5027e06c411cc3391ee506c62e98a4902d61edc41e81e7090612fc22683f30362211411c41bf8542009401a822104a2017c855808904a216fc2f5853d0542009401a822100be0bf4176808d010a112c04985cd037e0c041b680b9a32a094401086c50faa4e24aa4844513f202e4552827b13451b16536823d17b90db6150914b1e02402c7d88e4f20263cc4807810b06d90c06128844d060209fc11e91d726a62b24af6827d17dd0c0612885bf0bd614f4228844d0d8a09741809349229506fe2059271037d1ff68b1865a8fe30234960823f13211f566929388834306844bc47cda8a21c023d4d4bf0b7e5b0412847919d963df474091b31ea91c0604680c88dd7090c14a92c084ff263413f87908d8b5144a5684e323e21f9a33cc2510572589c3f346598ba626344b48a490d0e05149c789eb0eae203a28cd5130dd2354a27dc0c10ce5110e3b59674883f19640fa42f79de61c7a044c089060e0224012830500690226012809301121d3c221817b0306022cb5f841f22260094049844312d602240c18c430ff202540c0840b00da0b8427d89e529b60bdc5a944fb883e110c8a98025012602240c191fb08961d1c91b808301161fe404a82510c0e00843a78d4304d219e2221c41f0896102c012809301121d1c01a8221011a14645bf80c9263e02a40b69437243e2eb49de844328a213ec69345198112107c22580250a3200d40b6825126ba42aa28cc035044200842f48e5b0a32021404680210e821ce41288269047e1b1486289e68d8b102c2f48e5b0e82591c30387390cf247bc38f46798e8e17a438c85071806266461c4519811a264c4ae823f2581107e0128093004202243a78747089617a420d84070c120ffc302887f083e06040bd809503063fdc0458083246e071c4f2916327c202243a785e30dee0b842428679128e1f52242c4df17a20f447448518883f009404980890896106c3048605289a00d40b680210bd2106c43f863307fe0fd4855824f00af3b3c7c68f811f3e3c947c88f4503ca0d842a1856700ad0226012809300421b14889876f0896178c2f4806d05c2102c044818102f602540c1896b0ff2022cb4991fb1b4e107ca6d8b532d820bda20fc0c1126e5b24adf40898d8a112c2058025012600843b785e30bd200d4110808d010a02243a1841f090a03244ee86c11402029c05486eb243e33dcaf185071a4d121612890972155107e22586c5004a024c01091130ede00d411080890e8602342f185e900da0b8406086eb083e093c06489dd04de55c46cc94512bc626342e989cb139a072473c8b9f0ec61d7c56c441f804a00d41108093004217a42f186c50ede1bac225840b04a2425c88980890e8601b4170841f131a174c4b489cd1492051c34391cb0f6a1ff442a82c1090a0a1420e87008e8719f49794701804a00d41288093010a102caa4808d2226272c380850727d6070415384508e031dbc28587191f29107e04980210bd2178c3b786eb0816444c12e921104e606dc0d7921f2376142cb6484bf0e321c045748ae1083e1cee13e8acc8e03452c5fe81f50f9241c41418301860254f2362c02501260084225841b0d8a00d40bd81830116020c38080c11af51c0601280930042112c20d86c5006a020c0c1808b02f6420420481b701be491c012809313ba1f9c37492b28d8b47cc06080930d8a021404a808d0e0206f47fa47018d821022362c22104a216d43748243256a4b02360c02113ba4702049c0930c43024401a461b8cd22eba27dc7192cd1112e1d5802487e3352c2e684bf2326481a1b8c3412d41079e55b8acd14422ba40f38aa486cf2c3415842bd81824a4a0b7c4770876112a0aec98d0ba625a43438a49028a0dc445888a90f7a1ff40b793a721b502de7b6822c8113178c2f483432b5a44fc4de4025804a105c05b405988ca4c42012c15d016e009402c80890d86557c15186510b9a0b844948c870b7e4254226942d04a20bb405d91130afe102c15e8b4b09f62b2215ec98d12d21a1c18a826b95921d7c93b88ae82bb009402c80890d86557c11180210ff624a2044c025011216a402c88d2811302dc0449113049e009402c955f044600842a985cd1252339c98487fb06ce0574240826b13960af46c48c3484d70bb4135415da642277488980bb0b2e00842bf82e123ba011c0ae80a92b5611dc90c844b07e23dcc564830309f72614524840b0c3649dc44e86190f4e27bc9228ace87e34774054921913ba0574226822305c22634241857f08160ea46bf89690d0e0fc427d85b3847221147a58fe1138e3caa27dcac924ee1d7c30b889711561abc3808445901e) (q (ReplayFast.packedGroup 6 0xdfc29e847b11f604744a0836c8a7b07f408487110e2e4c84a0a43ef86fe156c20d83ef04a1146610f801906d90fbe01085bf056217ac0f1916d07de11ec7bf847f841a49aa1f7c1fd02121c4438b8f9319de525427a86a0843b009410e82c3876208b210ec205040e00942ad8173004208741618049076e252c63a43b78ede3cbc4f342c382e60084012855b068a09442df823f04ce17ac29d876f1a310876012817306fe08741279496843b05740f182b11c3e09420b9c3ef05de00942ad92570da205cc1f78163004a156c1c08011001e495c0ae802105c20ac410e89e505862ebc8b8912d076e3b3a10ec55b0702003c92b82b90bc617340988381001a0044158829f0a520874022930b005609740b180210c9e5a2c2f690190a3211fc7de4519926e11fe94881f30f921f44838879708fe32dc6308e0288ff39ec79f887d1e6d0fbe0b9802524ae156c0ae86d106224f2c2ad8381001e495c01085e3228e56b49f787e7175e396c1d1857c82e70c0c0b943b79d0e3e8c43e8f9882e700942ad925702e61b420e2c9af15b62c543088af482e70bb4012855b07020114116802b0022003492b815d0042173417082b104a245e423f87550e6e1c5c3b782b10dee08b40fe836f0746106c1fa817326160c4c09896ef17d245241989029101232a20b9c6f709220714b778725076e05ca0e2ce871d9e3e8c0e28f9882e7352c158828507de27c451289d7293e05cc40043ef9a960ac414285f9205207cc3e78809090a45741f78ae70a0621bc55b897b14411216756905d08b241321f7c33302e6200440c8b0529b2286c55d882b134105ce43987bd107e140c1f78a29135603ac5b5817288ff07f4084941519de46c4133949486db00841d18c4908350576225813902b90c06a8685ea82bb00941d78025089611ac180802126c20574656925100960a8409986a3089a156c2f583bb0b7e425433189e50f064e747bb8f211ee23dec2b3863086030574012844b08d60a841b6824f12824c84180843f93ca10fa1b6c0250896057418882a104a20ebc2ad8021243a11ac2df85eb06ce14a447d804b07460db4712821513ca4e2428c917f07b1117e5468b5116ee2dbc5b189051655112e6b68024888b08144c14407840a42ea1d3cddf1f3e3c948458f8c867342ec10f415d804a0a8419c815d0b2e4874010855b25a60d9ca9b84451251057619c8223004a0a8418182ed060a0b842cb857f243a00842ad92d306ce24a43fd815c86cf235c61c433986ce0a840128339074e088490e80210ab64b4c20395370bd611162df843e880f23ec1b64339845a0d9c150802525a60ce4203824f128210fe7a28f731f223d5c2178f98880f012c2ad92d3045a487401082510b7e4e3446b8c39041a1e2c28c84b707b33e4471c8f9d07b23e621f9c2050fa90d9e1b383b100490db646b857d18710d9e18182ed060a0484170822d03fa0c5c19cc20506010c5e2e98969131a29249564301804a012c90e80210ab60e043ea96dd11f6252a160c0c11aad009601283b300ad09fe5fe955d1dfa150477c401584a216d4204831d002909be5118a1d143e128c5134269818235020d0cfe911023bba02bc057004a0684682803483430bf402b40b98042350caa49362811300840148d431321015e05c85b90e9e1d0439c8747004a024c225808905c20eec67394bf00ae06846f5944d04d206040bd8183012a022c91b91510902279495384072762071ca02848484d3022401281a10172015c01a85b9297e4d840b6919f2ccd068602b80b90e7200940498021089606840bd81830106022c8a89080834302e402b8089004a024c2258035044202343f8801f0c1206842dc94bf19ce1d0439c8747004210ec958841b25d2142c22881af13ba09b411e843e80af022405c85b9297e4d8404480b90b7252fc1dd802500ae06040bd8183012a09fc305826904de4a9a13fc74f0816101cadc81c684d3112c012805701721d1c91b808b012a020c0c1817b030202244a5853d0b7252fc673874f0126008412e908104de0b0423e889f13ba3504134966904fe4bea160c025012602e402b8095011609bc98f8025011202e402b817b0306020c045802104a21d3c11f8269005218e4271426f8e821ce48438ce480af02e42dc80890776009401a822108964a9c137824f297e0b046f5816d07ea3e8c7cf8ecf1f1a3e0402b96670caa3342160c09313ba1fc213fd14b296a07d432487c913f641c49ca426f804a00d404480b90b7252fc1dd809304a24d74137803504421d3c20585070c161fc413494b906cd09be20d8609062d05c62e98171132d08e6976821704ca350485d40b9804a02e40dfc30527b506c62df86eb19160a7a05cc0250172022c0c1817b0302024c04487a9004a02e404a808301120eec177821d1a0a060404980212cd2279497d927104de1fec11e87ef049e4e74a51416b80421b044ee8c4881db120420585050a0e135444440b98172009401a82210112339c1dd8093004201b417082ed05fa03b432894bf190e542c15185ad0b7e1fec22688eb08ca19645a588a70f2221147378ec51d9a117c76840ed804a00d417e82ed0172088404482e1011a0214049802100da0ac414280ed261604747bf87d91b1242ec4b7873f2c3e40b409f9669131a174c4b482c1149249f2076c2b10126) (ReplayFast.packedGroup 6 0x339c1dd85cd004216844949293189e0ebc9848b6720f616ec25d8b9d0d3e36c423b845115ed086e002821b04610a0e2338958843706140108ce7189e00142d082ab07760ea410d846702760a0ca828228850724a42dd8ce71a1a21d44ab91412751086e0c28005125216fc155811101620716a0582508163061467383bb03b602c419f87a503c20bd4012836d0ab60ec497186a1010102c600282b3004206141dd8ce7038a557c00282830e7a086c04580830e6a173409c812f1ada00a446f848f22c635a405885050975123e8a784e308a2102c562947713fe28146198c1f17f6128c5f1421b8316086ca048d6c8437076c205821a850745442058185038a557c0ed800519ce0eec01082b31a1a487409a8139025e138c10d80832456458c6b4894f2a92094210dd671031907160ed81c50efa0d6a0e2c18519ce008400281db012a06340a8818b050e511443a90cd11be090caa09150830b1dbc88885e90bc61dbc2e680050436454c3fc84bf0e22135c24781c5050600141598f612ac206144f242838b9a1dbc002821b0ff2454c25f871109ae178c2f4848f038a102c002802105660aac09a812f2ac206144f2828301060ecc0bb802929ae45042d98c07170d16ce8db8b63165a2cac4218b6e8507076c0c6962f2476424c0a981512d4e45044648e18830b04bc09a81db00420d14950968b2d4e100c84994f3050608fc0c244038042020c9158d69080600a2141c18d02a223220e2c1db0816058c04a82872a9608c4114962f24764454aed8135025e55841d48eab251a42ec2f681c529d22b841418f6088bf3f147dd8edb0a663efa0e2c45f0b662b6c1a481c48b67182c2d98acc8c170d241728abb283e26822d9cac115aa2b3c5698d2d15b114663af861688bf37246ef8ecf006207d43e88797192a3e3210dc0050bd2178c3b780210a3216cc4f384db0e86102c1d783a30dd21b9c39f80050b9a192c10d845f13ca535a2d9c5b30042178c2f480050a3200143b7802105660aac29e81111ada45e47b0871f126e135cab094e88b6700842f185e9000a14643b788c12b5a16cc26d8743075e0e8c10d89e50bf3535c54d45b38042230429ec5e90bc656b4a2b82b32976512ca288baf008e1f9c303821124c514663b782b30556044428c82b985560acc088944b28a2502c02182b904a208a411885970a760a5c8478d4c8a3346ec4f381ad0e7e43e48bc448f876246740c5432fa4c2080c11f822905ba023472c421baa7e084461e4213a5ea35fca1f92e6829b0014889836d029a001417580250ee254fc294848f0ab6084c158414d800a1dc42f1836d067e0084012855b0e22053423182b1088e49ac27a8605083505361b682b10e22001417582fd0ee20cfc012855b06b606bc0a68021003e006414c89dd052a571440687e6829b178c012855b000a1dc4010835b035a2d7c0d781ab05fe0bf401a821b06da0ac438884bf029a4494121829700522ebc1ce8cef00d50536002835b03920db415882eb067e173470c829f26ca0bfc17e814d152d086e1b68711000a0bac17e87710dee0cfc012855b001a003c015804500920dfcae284df068e0cfc1ad82510356250c84b8aef1a8a58641fa83950626355c10d832f100e202484187cf03e63bc47874399873212421b6c0250ab6001490e81e1009614644ee89410a7a252c1b6453da43a078402588fb06d91466012855b2a3e001490e81e100960cfc09982510b7e17ac46b88fb148633b41b643b78022012c98143318a322b72137c26f1335086e7468ffb200a520c7764213853e4c2c00896b082e70d0c1648ff882bb01244ee836c800b0b0c010800525de4d8492883bb004a156c18282f1002a1e0c2f585bf19ce06fc0ae825105624f9c024802107461e7c49e40158bd60eec67387fb29ea4292002c025076200941d78173000a0574158821b05de0edc01080250ab60dfc1d1958123a6446c00a824f1c6227941099537129617ac67384090b76494c14f841b03b60452109c5cd0ff24494985847b0e2e2a5c4ee82131c31005601085cd04a216fc2f587f9083649c44f28a97042600540a88914842737ec2f694ab151a2fac4ed8a98800b086c1778025076e563c0b981fd02120574158800500ba330c93f95190aea0eec9088f9328b1001617781fd0212001412791d3264209c2002c0250ab609442df85eb0ff21bdc177834f089a058c010837f2236106c1fa850919da433c26c909d175e3dfc9858561009e084c18989e517d20cc4403880b21061ec41c780051d0514261a78725179d0fbe1d883af04590ede181821b84360b0e1d780248437086c18882c302e60574012837f0ab617ac2df894b2a6e0d0c158825105220b1c164836d043a3fe2161c15d02e6086c01a8311004a0edc2ad80210bc656b415a93ef05850ede012821b062200840b9815d13ca156c1bf93ef228e0ac41d3ce5b0522257a161c02107460b0c1db84db11f615f2161c3a308360fd41d3421b804a086c16142f781922774054829f22f20c9a10dc2ed0435087628496be843705cc1f7821d02ba0084012855b05ee086c15883b70ede33bc4ee917885ef0fbc0b9821d004a05742ad82f70da114662648ad485ef136c3b782b104a211ec17b824326150fbe1768173004a08740ae83ef05620dfc2ad853d2a6e252c1dd85188a7b)))) (q (q (ReplayFast.packedGroup 6 0x1b160c096288d330b9c4bd469781fa577a331c5212c0d1966a0692948b87170cb3e46558d2a574a324c1f1279118e60f694dc8c6707c4a8246318042460a30bc6f320f1184653392388c1715648f545f1804246c22f7c033104116d62f785f110f110ce219963a8aeb154c29ec5970a7514ce81682310752125a27fc3a900d512d614995ad05ba396c699404d856201349fd448f85d22ed221ec3571df60d5220fc2e716610d0e1a184fe88130d0c281436dab020db21d2c02316ad0e7e0108c4f28bd0db688d83b525c6579a1a1c1cf168d0ce63b784d719990cc61018c908573253c72d908c841f4a24107874714c505c639b92c6829b3d8c7a08e331ed23d6c4c3809b07d200e492e40b1815e094201bc14d19ce00dc01080b1004a0db4175855b056217ac2dd85bf04a2277499080490fb20a7a058c2b902e200dc682814d2abe339c1dd80b106aa0d5c15581ad0eaa1cdc39a833104a216fc2f5855b06720a3c8a08f290f3200d41da958d21550ce643a87e72d5e0b72198c2b319ce0084990824f0d32011c3ec82dd10e9053601b814d29f10ae60b880371a0a00d40588021057200940a682eb0ab6005215cd24106aa0d5ca7c82b3055606bc39c8ce70222423443a824f1c6a2a6c09d899d05720bd626896ca8573139470b8a910cae2a720b8c03705fa00dc1ab8021056653e4155817106aa0b541478739035e02c415c82f504a2354c04b42b992ea0ae4197c09704610ae64ba945e84930ea42044037800a00dc15941eba73a2a3454e96511f8500de0f58037000a0cbc19c41eb816200140f5803700420ae4b558b4f26aa551c19789e5006a09242ad919d1ada012c23585f92abe17342bf9161235e12d4b294249806e0cbc4f282b9000a0aac0f5828f05260924058841b006a00842f185e9175e21fcafe839522c20e7c2da432f800a0aac0f5829302220084197855b00960cc2197c0370572001415581eb05260444010832f02760d0c124d55f04910d0e2f483319cb638d2197c0b1000a0aac1478037004214f449d42b98162001415581eb051e0a4c1a18037004204e46b6893b0bc617a45d782b92b5a462c2ba89e51f2645848cf94d715f90ae62f185e92cee2eba0f5c037000a0cc419c832f0662001401b802103d6156c8ce801500960aac08888fb129e00d484690bb049e013c7708d4f1d5107ae1978331000a0aac01b82b919ce07aa15cc0050dee0aac098930b05710cbe1988037000a0cbc19cc9e51ec10cbe09c8331016200141978ce709ca21d468b83d11fa90cbe09c83310162001401b832f126e3d82198c0b1000a0aac08880370042230409a81391ada4ce419889e5233e139426f87170e221bdc19c83411cba4504b538baf0052020cafe43399b9221d43198cbf1d9e535c20f8fa2866300dc4608139267235b40588005065e339c272887508a208f4734432f8bd2178c9508345027235b409a82ab02220084098840310ea4c2c65f86472d1611441da8f9308360e5c80c4317ad363b6a17bc4c316150b56197926127aa499439f87470b7e16845c3407ba03639847ce8e0d20ba3c342a6807a82b30ba41984037816200dc3bf800519ce343415982ab022200840ac81e3091e04ec0b882d51fea0bd4128827525810b5616a82d1252608aa0b8cce702220a7c0b882f50dd609420b8cce702220a7c1dd932123ba093c054821b243224a4115415999ce0eec04a93ed02b208a42d08c4f2a0a2e720acc09527da44542d08c4f16cd00de0ac85e9000a0acc8ce88d70bc60aac0108037297605c201bc0b1000a0acc6b6813903c611342f4919d11f611ac02586f7055604448bc871f0eaa1cf417b8251156a0c5c21e8ec71ed238cc7af8037199d0c5e70f895e85ef35b409c81e3009647741278ff52dba0bdc05495710a5239546bc83a485733b847ed8fc90a663f4a0acc5e90bc60014155802102b252ecad681718c1643e20acc2b904a202c400282b302b204ec19c82ab0222048455a8f61062e01b404292c11efe08fc23b898d097e49240b84317804208a40fe85b3062d0ae605880050566056409d83390556044401091dd14023fd415c94bb0c170b445d7859704550ae6054824f224a28040588ff5000a0aacab882f726161a5c24883930835056605883391a9617a42f1800505660aac090802128960ae429e80430e2e08c4114859703fa49ac2288ab51ec228940ac92ad13ad0ce60588005012a445419c45ed82a656b487c4339856604d4a2280950bd2178c155811100424fb41148597175e49ac1498297067209442d99325049916ce11f888e86734c844ba83391286137c47d40b1a22602c2247c2b32896011c02182f5972a08c2058c0b1000a0aca0e2c737171106161da840b074102c60c281c50162557c0028ce704930aac0f5828f273a51dca368f7283d70444460829f1ec22794124823d23ba09420e2c0050162061467383bb038a0234042944b076600849c4800505560444115821b27aa0a3c0f59477131a3dca0f5c1eb22b62b249a094d684370a7c124821e838b0014118848f04361cdc00280b1030a339c1dd85a112524c242df82f5075e312c15585a1022200841d48d7f038a04ec23b95ab1b61123e282821a85eb0aac43a88df241a48648ee88da843700141558111030a339c686821b0a1606ac0d7840b0462) (q (ReplayFast.packedGroup 6 0x1ec09c8d6d2af224ea03dc2b305560444abc85e500f616443148623224221f41498d6d08e223040f5407baaf24e74030d477153501360a6802101520d040308303009a093c6228d89224245c403d80b782fe011c0bc96be80f702dc158404d80c20c0c0b180a9029a008402682a10272548c2728d6d07a201ea026c25104860ac488d8297063a44842c89171016e02fc1ce8395111e013205fc3b5081a223a05bc4e11b6211ec1e884851521018605482e1029a178401080610b4e08b417e81fd016e093c6228d8922424344103820d0af60ed492b80bf054232749c440bf9b1202ec18984e101da02fc27b95e115ae1ca490740bf9e9e3ab482c8f0d1c1a410c88c802f21fe218a05bc14d00c2169c11681fd05da0bf405482e1000a008412890dd016e0ed43168625081a425c05f8121054235b423584712a46352c1ec80ed100230bc6ac84f7255a20845dc40ed873e582a05fc3410562525418e8cef224101860548061017e0a840238c9d019102fe0a68021015201841278c45224216446c48341000a0ac49e58311244e06ac0d681af264213841938f3904e21cfc6d896d308f60e8c1a94061815202fc1509523029a17842f280050042138407695ad2b32078c03085910c52188c63c40618bca437415092e70bc256b4128948b0242090c17080611862012c1d2406185424b9c2f285e12b5a0b2c4e98d6d08d64e24637862d00c219e2076c2a12a46138412880210bca4374a45812105c217841889227035606b4a0c8325280244847e3873f1e721d442be83a3074902fe0548251048600840a690dd0682001415893cb052e0a5418e831b062244849c392270ef606b40d786732cb210341da806b212e00a479495bb06fe25bc27083d110020f62054c0a905de0c0c0a69189017e04e46b6893a817f05348c4816305624c2c9ce880c815305342f28021017e169c11682fd05da07f40848237049e03b402380c91fea277499081e328a202a40538161235602dc6bc83cf0fc908de05f814d0b4e17842f28251046e0bf401081e306ca13946b68889076a3c1c98e802286cb08b40fe810905da0fcc05b80af076a05c4b6c4237817e0bb4076c2b1029a169c11b822c817f229c0768047049e0b840a68005004227748ee932112ea04f404c80a9014e377406082a10bc217941758271151a0d9445485910c4602fc89048a9883a189421987d486cb113445486b081db00140a688a706ca0c440a685e10bca0014076436585420bac91381ab0ef609444ce8a8d0c4a103484b875126961f9c04c9451089a3c041b2846b115311c4454819086cb427c7c04191a09a3cec7da8f0d1c1a0d940c848a9896e2faa453c2e1029a0ac44538ddd067e0bac3bd89dd0c4a3862453c14d0bc2179400288a701da0c42453c2eb029a0ac4002877b067e189470c801f0fce4d2c3a8c1fd0ea10fc675a89e281db0fc4076489f90023e723a8c751153503b63a680ec87e312fc2e68021273a2a743168625170e1b4c1f891932d551d362db8a8c81db26749ce80ec815f093464b80af2c890e7e1cf8a09113e27da1cfc39f0e99227e2648a10846f07f408480210c5a1894a4a8e192242007c4ee8236912f07f408485e10c5a1894a4a91210dea33ba447d0972b752226b6592952d9a2b9a251cb6f16a22de45b18b5d09462d0a43ec2ab04be34043198e188fcb18b43f24855a2de389241fcd852b9d20864c0827714964ab45be480fa4f62c62400ce0d01d63982076c0ed1ee91f763a9857d22ed1f563ee8a9a873f133c2618a0a81db03b46fb42ad841618ca0a6c005006d03b60758e4a800b00840a6880101da178c2f4876b000a1b3a076c80f125216ec2a9859319ce1b444a585a9029a0ebc01285d725ee0ab496887750d261a54ae880ed13ca09447b991dd273a02a490c42ada5ee0ebc2a9859319ce1b4498489290b5200841cf841b0faa06dc0d781bd01c6037c9ac921911c64e24156480f800a1b320a6c021029a20062f285e12bd105360a68005aaf6001211bc2070fcd0536010814d0bc617a411b414d85661b342c9855325ee1b2c0108821101e1ed42eb83af10024b44144877519ce5144349869519261b448ee801508a22794599814c907b1a54a1996b7003e5b8a400c6cd0d96008441082ab0222339c2c9855300421b44400841b28be09440239246901f008440788218bca17842d191452d39203e2eb802109ca4b443da86cd0d2a154c00a89e5101e0ebc1d994db031624cc51d480f89ca570c3da86cd25a21a542eb80210aa600544f28ce707761b441288f7329ee4772406d0051ff63bb443e8e8c90173a9c18841c1a3ae0704562460b8ab635b41c0808b0315036e06d82b286bb0eec3d29551180a182c0d581b5036e0d74769873717420b72403c5e3290120062de96a526111fee4a58fdd17391b3e8a286cf0b264e923eac3a924d11ef65848b0e80f311bc67c40078f2e001c03c47bb9faa390c1f48fc88f6f15cc7809013020e1eda2c5c5451a06162a3dbc573229631cc2a28f048f6b16a43664667a8a25af409e46558cce1c343898dce8a2f145c32a448f891e2f22360d3210d811ea60f692ea8f33425c6574791816658e23a7c419202d1d0e17895c08d37008440643998d360e62302c6052a0d1cf601087fa8e030bb484346f383e24f62368c1ef2afd) (ReplayFast.packedGroup 6 0x39c09780b10051039e002805b006e00842f0940717c902666b682a880b7001401080e7006e001402d8021082a0dfc23490732af219ac890839901325114118822b055202140fe8207041604240d88a811fea094204cc005006e016c83980990762062a04cc00500b611a401080370bc2501c237841520e61134abc809911821fd405cc74d164102667708fd31d163f5c2a2810718e5016e05c85a70042001401b80af012a0214abc85e10cd644841158207041610540fe8109013211b4152813327120e640f18c9d00b5026605c85a7006e008400280af012a08ac33591210c5a33bc36981fd082a082c10385e1280e1134abc86510b9a0aa40d882511a962774076922907ee23c4270807b1f96308404c83492ccd03b64ee922909c201ec4f640e78b2259fa05cc021000a00dc05780350cd644848b881390bc210542269579081a0aa400e80b908f236c48e484348173178400e844d2af2119427091f1086902be12f81fd021202a44b8912081531644044c57b076900de00282a7006d01362d389d3045900de01b8305011200dc002802105fa1564340863f0c7a4c44b1885a70bc218b43128415081a25c40dd8d0b18f2007402681fd09ba0fbc6b581c0811300dc2d38021000a15643358fc7082a448422685e1081a0074044822d07de278c1d58085011a5b4c39f80a92b52034403d89dd13a902a601084651dae138204ccc0d177a29aa044c021000a19ac8908579006e08842d3857b284e08342f0840d003a105415189d308d211bc1bf9655112e01ec64e80c9015d00de00282a7000a156401080370d86164431486232242348c320863f0cd610540dc833f09ca12e403d8b691a6100de01b80350106022c20a8005037e15643168625081a0ec41d58089018258fa044c5e1006a00842ac86250c5a5a4c00e817b03061c04151866b013202241a09523193a244c0739680811300d423c844d0bc200740bd81832312058c380802101525b4c3a596bf04a202e40448103087201ec60d80ed273a3fa2076c8450a861ecc73a40a98c4a49fc44b82392b0a5b8a04cc4e108ca54d476b90bb0e7e1d1493f87dc806f105401b404dac624c4432d4037800a0a8c026952300f613841a08559004218944b88913224200dcb1886bb05e2561c04c96d313c60e8cace95a1152102661a78217267a0ed201bc04d068200144b882a32a4601ec64e956709c2113404c80a905de446c1908325049e1cfc07696d3074612a401b899c81db138403d834f015f227c07640a9800a19dc010834112e2448415186251226103464e95230bc215640f183112b5a084c0548c3102ae0dfc23c40a986820084b6389d3042a065c9c04099800a19dc02682a32a4601ec27082eb05fe2afc127889f1e5101ee27b8ae716261324583404d80f600142ac862d0c4a0264183804d09ca58fc988964d194a34c46958453152101360b185e1081a0074312800500421134335911b224245c4026864f273a02a418a83a308d2052c25b8fff17d65452054c44d00f20c5204cc6250c5a01ec002855901321394054939d152213447478eef200e34c479684c10d4658fa054c09909ca1894316807b000a156401081fd0212342cb1f91210d4615ec9ce8a9109a23fca04cc07b000a17842ac8021089a19dc33583112b5a0264b69939d07460c5204cc5e1000a19ac01086250ab218b45c386f5224219dc206801d19e208546bf804d076a0dfc8b1407b800a0a8c19f92272af60bfc3bd81ab035a06bc2f080050ab200843128971081a58fc890801d1e720134546807b083a1f5203dc44d023e01ec1d1807906fe01ac25b802917d602640c8407b8d62093c3db404d912e274c03c8469096d00de202883e803b437c2c24005800a00742f38036803b0014010814d0c1a013405485a7010a0254046807b2af20acc15586f3015e0c4c3758297051e09446c4912112ea51442b084150762113413f84e11e0a35d42c483f7110613dc83f801c815f02a40a685a700f608ac15982ab0222179405740bfa616082c93540af83fa04243168625055a386203dc04d0152023404a8085029a008417e80bf05421054057834100f6327411e938903c6103433340af817e0a8409080a905fa0134110870105c2023404a8085029a169c2f085e5000a00840f1816102261f04a5687f10182016c7a4843280b7016c0578d9904a105861d8816108ee114478a416189ca1134036831522b6261497888d5246502fe054804d04420234042814d0b4e008415880bf0dd60a5c3ec873f07565b4a05fc14d082a013438080a905624c2c17e83b108fa56fc2728f148153013401a808b010602a415582b302221bcc058c0c1011648ac05884028153013401a8083011600840c1818102f60ac40548649052a34dc12840a9809a1c0401a818105624c2c045814d082a02a401a834502f606040c196bf076256fc23e96ec81531c0401a818105624c2c01a9189076256fc23e96b92d962b142728f7480f70c8464e9356809b053420a814d009a5aa402682b3055604440a695790bc21794002802100f60c4c1a0828f052e44847e385610b2202a412780471b120ae486883f11b6202fc8d08139264235b4138825e817f23047708fdb1e8e3f3c9d18fd281531644abc8251047a0fc405481391ada274c12f40a99182353c794407b8566))) (q (ReplayFast.packedGroup 6 0x4f2c21a41af800a094a0c8c82d0f59060e12d8bdb23ba0ac20c0c24704ad05fe6f383e71bc905ee1f383dd1d4505ae7c488451da90586101927082bb3f9424e8fe282b337f477a8cb31e61055e5348802829b074cada414b99de044a098c0c1298104be86184b6823f0304a4a4113a92a1a84a8140ed8ab258fa073ca7f143d038e52a8a608133227cb05407989d213b42778c36808b030469140158746582a002c021000a005403c80ed0042001400a85590bc61c34389804501c602644b585e701cd038e33091451bf1026600a8045000a179c01080e31d4e001400a804501c601e4a7c88c1068a1c4c2f187190ab21ea433491ef026249c473587ef049e2a3436383812cb6026203cc005002a179c022807912d6039e3d495cc80f3005400285e7004a011401080e70e1a178cad285e7004a1c4c2ac8079227e56b49ee82a3012e202c133841306b501e638685e32b4a1c4c18887a923de4d2a022c0150bc600142ac8021008a044c0108005002a01e4022812f01da047a097c7130e1a178c2ac93152316190c6e7411f80f20114071860b00f200540028ff70bce2794022896b0e323d84b3388e71f3a132c59b40e3800a19f400a404580f20c1c00a8079000a179c01290730ab20a8c33e866924ae0e0400780450fce446c2794079800a00542f185590042038c03c81138cc245142c9906280f3038c00a8005004201e4076c5e30f5219a42ba822a80f3005407194f9000a1c4c38685e30bce1bdc2ac86510042279467d96a701da41cc03c8035118259647638f591eca376473f8f1f0a8a4cdc26087c90f9e32cc838880902ce331cb6b833281db1c3438985e719f65a9c01a855929f2178c95e95ad1c01038e00280150ce2005400285e7004a008407180e78bc6156433e87a90cd20e042ba808d0459038e00a85e7004a00142f185590042038c03cd5ad0ab219f43d493b500f1038e2f380250ab20c44151867d1cda01e692b96970701016e00f829d04990106103822a806f19942ce4015808200dc002855919ce0eec64386d1012e01e4128801501ce53aa00ac041000a156401b8ce707761b4404b807904a2011c2f582a5212a321cabd85bb1296016c010883d002a279410c80e301da48ac9ce8cfc81db1a8cb17939d0d7e3dac7bb8ec91c163c82071c005006e01042ac8ce707761b4404b889500f1025e92b825080f3010401b8005190e15642f585bb19ce0eec36893091296016c12880bb046a1afc03c822b29d6023404282a904a2025c63a821e812f00844a482910836491c04b4079806e00142ac894b0bd616ec0208c8719ce0eec3688251017608d435f805b01c6094405d82a92af6008403c929b0106022c8e789dd0fb2096414f40e399ce0eec3688021002a46a44a4841a80f300d44f28933146e29145188a3513162514520404180b6010405c80050cd6113401b855907764c24368807908da047a05cc3af076208c203cc05b00820aa403c8479023a001401b85590cd60eec368825101c617ac4a580ed03fa0424a228677089a19442e68021264202e408982d5241a0a7a089c73726420aa4205911301da07f4084821f0b0e0b44299821d074202341da857f022604bc5a541138ba626344e683150ae6402434288452ad209aa071c5590cd60eec3689309129603b433b8021083605748d480e3043e2e9c089813b0266491ca2f832e82274c244a583bb055211e43198db10efe532c9d0407980b6010407681fd021200dc0028559004211cc2f580790552149c2df85b90a0a09444ee9321017103b611583b3045102e63198e190ff6482c10f4079800a19dc335807908e601042ac80370bd616fc12880bb046a016c15484650042106c076901509c22774300922907520b4c9dc4041800a19ac02d80370ab217341dd894b0bd61b4405c91130816044c128804108d20dfc23a83b12a1a31d40c589e5126628dc5188a3d146a29044828a388083156433583bb0da2444c2f5894b089a0104152813b02664254b7189e512a9010688985590cd60eec36886770bd64c2422685cd0042010400a86310b0e06dc6b793a1273a2a34610831709460564137404184a24c842dd802113ca2d2c9ce92190fb245040d58040825f24cc4c241138172444c0028559006e17ac2dd866b07761b4433b955f1296113402d802108e601e4282850704a20aa499081130e7a27945a5939d0fb24504020c0412c064f7a089c63326f502e60028559006e19ac1dd86d10cee4c244a5805b083646a4128811302ba04bc23682a9023a15644a5930902ba008420d80e307761b448d480b9006a022c1d5816a817315641dd86d12abe4c241da839301a24724914835d017104be2ac866b07761b44984844d08f2047e15286b0822700142ac8037089a016c010807908ca03b44f28b4b09c24e740cf883281db0d5427081ab1065038e07183971da502be39b96da80b700dc012800500b6495c6ea405b800a00dc01285590cd60eec4a586d104a2016c176837f18ea0eec5cc83ee80b700dc012800506fe156433583bb0da2252c1288c75054611a4a9b815d222610fa01bc00500b600dc2d186290c460304b5a4037815e016c01b85e1000a1564010822b03fa0424a0389710d01039e04a87cc81631d5c38240af80b600dc2f080050ab20084a03883b013202bc01a80830116) (q (ReplayFast.packedGroup 6 0x2bc07e811306b61d541758417013201cc20c80e9074607ac5208b7116ee36ac59c4113818a031c010809900e6106407483111c92575c099811305620a4c14882c51fa2013c0dd8c1706d2276411a413380e60c4401083a305620a441629134815f031401082b10abe094c08a82171fa21e444438063036250640574113818e0084158855f27de0a4c1d34099860a01a203bc07722563312034c069075e1064012815680d3055c08984190896055c089806905fa04cc010813b2112061c2e682a105da0484170841901d20944012822d0b664b948b9948b243a4b4c1d184b70926588c03984190132079c0e0924928d2130c0f18749144d079e039841903cd061e0ef810082af096c034c113083201a40ab82c30459055e07a80fd161a0a84010804700e610647e88315004a093c09e8065041a11c4235821506ce0c0434b4069882e0bf408982a105da0b840348223075e063c07a80fd161a0084023812100e6106407480c51fa2094c09e804f00be11342d085970752103c0dd8157030e524409f81b504de05b414c833f0eaa1cd43bf83250e461364039841906ca291c50c827914550d9696a9468867f00842e18b67191d09be0908073257e229483d8747011e5a1421b92f1130a01ec8804069882e044c150822d01ea03f45868021008e01cc0628fd104a601a409e8205041a522c1be917d004203a4238846b0e462fd418e418784de211465141138226084c12d8113030e084e20c82c2830f044c12984170b2e1684010822305da0ac4b6181870e46507445283af01ea03f4207821308fa425c0da865b09bd061e12985970b420ac4b6183af031e03a419f83a908fa1394b65901b030e12a21aed1312a46138212cc5af04b1055eaf88a6902ae58da1a9c3e1201d0cfe73b8dbf00a60cfa0ddc39b03750cfea7290671b7d0c562ad802485330a645298f31260a37f214ccef51d764e146e8414b88c60e02089c315083200942ad822d0042105c176830505fa1d3c08985e305321c4438b918702950a6618a8417045a0bb418282fd0226178c20c80250ab60ac401088d705323db4207801d06a64b948b991b9092e36c423d833f07010d4e2ad80f501fa031c0629257022a00a423f847a8533178c158855b045a008420c80d9040e081474c907b24d6093c11f829925ca00a484e833f87460dfc197c3d10131044e20c80250ab61d3c01080e907764e343bf8ce70da239f42dd8113282a025c7b6800d079e138418ec07b2c150c5e8bc871c84d7531c13586151499085e0f68115042e094a18ac25b01fa03d411681ed062a08146d28fd0862b0bb412d80fd01ea08b40f682530562045410bc21300ca3f420f5d62320be4e649b886150f0a075e02a9036838307ac58841bb9c8a52420c3c80300aa014c79a4179891215dc32286a082b33a2458e414f829e36320a8c2d71ca64782048cced04a501ce060809100e501f6374876f0e3901ce039807d03ae06340a78e27232d01ce03983af00e60ec417f815100e6446c0c3951f0a3a35b41d184170042075c08781b705de0c1c18180e925ca094c7e886c5009e086411e8159246e32ec7f8415981d208d420c80e920be0c5454c861503810546039818702a2474c07a8d6d04b505460c381d7038e478c0a78151018e3f44292838080eb20dc96683a080e710640128303030e075c0b180e90122103c18382ff063a03d406280c7065e2c340bc82a700423f440e3818f009e01cc1cd9171246e568c6c583b5023616ac65d939317ce01d2039c04f081e106401281d701220c1c1978253212e0a9c0c7817905fe0bbc20b818702c603a403992bf02b232fc91691330376063c391845100eb2b1403a41bb883232fc0c384e5037617c43aa857f03830b8454b8dfb03822a6a0acc091030e058c074917d151a22940ac8239011e139410b40738122058c20c80e9062e585ca598072865f49e4296955706d90c7620c831b804a096a18bd1290f1d0c569248b770eca2dca110c54b04410c4e7c190230c2a409217bcced0a110b562e6857f2a5d06ee25784de816702cc0dd85c7272d0b2e574827915490ab6b048230831f0ee40c7406983da01a40144271a92209c214ec1150636386213fc171093109c6a24964880eb09bc03a88451b9909be6f987851dd109aea09901c80e73c946ef80731d9d085684a821484b3151c2ef88232169090e1f3888080eb01d401988ac84730f9cafb40af815e14ea05ac4ad016908de4bb94c2830f04e40c342359f3e3b3ca338dde8443088478c85471e3508862a285410a7e3c7210ec7871e1d085e79d8e0d00e63c3210acc450a75061e04881d7030e053c01081511fa245ca109c1c7022a1e420f5c2f715d5078e2618b0083973f44080414d930205320e0c503177621bc59a88ab12fd060e4c08183039627a20dfcb7116b217645ba41b9937627042ec89c48363091412941afa246505a0c1c981029a2992026c04d054200140c1404d809a0bbc1818163035e103420a847d0902183422680050562096c5ed8faf2616334c99080c911c20914850802b09c206c42c8859b0c2d06c6010855f04fe14ec2b08f0516f60562026c1af000a008423e82b104b63ebc9868cd3009a16442cd86270c5e14ec12285c72bba4c2a026c2b11f5e1054226855f25c245a4a8b83b512161dec965804d0622) (ReplayFast.packedGroup 6 0x1c5c1f78cef175e145c0fe81090a4b023c864451787de07f40848093013214921f7c44d0e221c5c1f7852d0bd200842f186cf0a62024c28b453188325a9c1d789fc8a5b0fbc20c8025075e14962f485e3246a008438b80732bde0b3c18843ef883228541f780248a2f0acc38b93670042113403980e9243a0b3c46085119bda3f5c79395751f91142604984f78182026226ac08f292912868b1844888ff02ec7e041578e7e1cdc6778156882748f4462436da642096a1a2c07300090afe002946284f3179ca8b4195a4be096a07bc005012608c454640bb8176269c09f82bf09aa2bb407b8aeb09f2065413c82d5860a2a3213cc02109aa2bb42f180f715d617a48a2876b0ce202ec4d380731442023c5668279154a0d144529185277d0afe05d89a709aa2bb407b8aeb0ce2023c060876b004208dc4bb88690bd2178c2218cd9274903de56680bb134e1064574807314420afc09f40bb959a0cdc56184d515da11fc574876701ee2bac16a8ae70ede0db420987072da22b9457084eb0dc213746268ab709421b9439084bf017613dc571869f28e21d4a27bc6e109d622fa250c4d515da104c27b867b09421c8a27bcacd08fe2ba407b8aeb05aa2b9c1b684d515da104c3838ae509d62b0c37084dd156e5b44570827d09ee2884a708ae321e62a3227bcacd08fe2ba407b8aeb05aa2b9c1b684d515da104c3838ae509d62b0c37084dd156e00842f68a8c89bb1d9c19b82e50d0e25844be4413959a11fc57480f715d60b54573836d04fa074426a8aed004217342f485e318ca0b941748a8d156e17b451040f781d2001456680e908fe2ba413e80f709aa2bb43388413151903de26a8aed0ce200149d984052a5e12fc07b82e1240a2b9a23fc4d515da179ca8b84d515da1db42f3847f0e42128605d825a88ff13545768021224504b6010867102590fce209952e870b0fcc4ad4279839a13545768671004217342f385e90bc62ba429885f504f215fc30c82e3151a2adca5d91ec86db17cc2058ade85ab2bac54682d505ca2adc15f8a2100e6269c1a4830303aa1d8c561890d12220cdc26a94d510d621c4875889908fe2b8c342838515be0db42fa816115490db62748763066e567c30f853f0b020db21c2d4d510e22264435884109d217cca1888510c3e14fc1c2836c88ff01cc4d3833106d332445d38aa503fa49dc46342d5857e28840398a07134d0afe54682e90ed213546d584f106d22adc13c8ae305da0cc455241958ce21dac90b4189800a096c5ed91dd031502ee0c489a701762a341708acd03a22b0c19b84d515da0c0c18282ed14422bac55b8763028a36ac57384d715ca13ac0ca8699102a1efc4be80cd15d2104456f4189959a13545768021097e106403980fb018e03d407e808f15d228840e68a8d082e2b9c28088711132062455283450eee22942d98e1f161a263c0c6c2b10cf641ea0c4c2790a6a48142bf93e2827f105c57340bb951a04fc05d8aa504524db40d340bb934e2b3426a8aed0176483c3d3889d03122bac95d8ae90a6a1d9c16a904083132b3405d89a7241e41b440b887103a212fc3b1919b11da2b9c17282e90a0e313455b8a2102a646fc915818c827f2b344d381d113ba2b0c26a8aed097e02ec0fe8109057e141c26d84d715c22b94275819508fe061c55287c3241e04fc3d187291b32217c8ee84a1056606244b78ae30ce242b4493447f89aa2bb426d8ae1159a00841018207156e137457582e509ee19ec38c866923de14ec12985c908fd13de26b84db05665584a9d44dd8ce2242443a42bf83fa2b344d381d109aa2bb401084bf01762b9c3b4919b10de21c443b87ff20da206c9078aa504062adc15f8aeb0ce2192c00294cc857f269c4ee93210d0e0b944be82bf15d20a1487682a9008e42ea26acc471599131620c80048987412c24844c188c23a4a25bc3eb21ed12be0748fd1009e419a256c65b09c112a62dd86be8947159c3f487cb20ee1f24838855103fe4a3c982449d8a8a1aa499b44998a8a1aa493a448d80aa07021bbc6150a7e17bc28883768913510c893448587fa0ed223fc6e523f111d6aa9905a88a31fac887444b97b64b0221fce5b28fd10de47782b088675074af5442d84ca094a209c0210ed616542cf91d0853f00a4104829e87e303041f844058e6e56f2201d3b706210fe638a870f0ce2355c2d543f380424534a6643f18e2a1c3c69195c687b33b7c1ee8ee4879f152c2ed417b9d3605ec74b83e11d210f0620b8004877308ac01a43a7838602621d2c10d2bad033e083802f0aca420c42585b510f2337c21683c1019e0fe21cfc77b23190e7624681c6873703ec04c8e492bad0e6638c80ec809b106402643978bb23e821b6c60f0db9082e24f8a0d0de2082c39a95f50a2d0da63b481cf03660e1c5dd8dd70f261d221b3c1cd0d0a0ba463443658d2a23a219fc5f325010c0663288190f4e211c9bb80ee859b0b343b293d0859b2dc43af8b72858b127c8e3424384864a5a14cc0c128e5090e12193e9203d0a4e54b8a93153a10c4262426f88322672121c3e907ce399210bd3991bbd085626c95b683d7117412141e79a820c220f1c4d50862484c285873f278d070601892d8830f2a944d382771599055e166821882671d846d54113967e2d84593884316d902be12d80f501fa044c175889106b6))))) (q (q (q (ReplayFast.packedGroup 6 0x12a2193c0210d2a082a136c23d211a09b4102874121ba5a441934321847a0c840db8412877f365477043bd81820124b5f4391876613fa1c4c3890a2a28921c4cbcd14f50dae7ce901b1e76383478684a320b10d8e9258c1881c7123c0718a7481cf29240734125820a049217dd3470a1d0ad613789c082ff0ff486f416780aa15a4854416582fe378a0a5c64f062104a680f86ff2041048eb6295af08ba4172081c0c12d7d01de02a8076814b131401240a3a8d6118c1c0800f00220bea004d04507ca398c82283dd00124072003c03b19fe429c00387d0813f0e94a0540098b6a01249878f0f018241840048eaf08e20ec41d183a51c1e40dc09e805502c64b6a004cf0f0b6a4c3c83080c1009207948228363007633fc3e487d10f9e420c3d8879711260dac827846302960ec4859851d0746383c81b80550012027c3c080a5077a3d44980838d1e7a120c8968447003232246a08fb7193e099415a821e813f383c81b803b02463252004cf0f206e015482790830076364c6cb81e5208a0d8c0048781020644b424183910a262214800400980aa002404f83bd014604a41c6838f02ce059434591a30f7d0dae78790450aea11641df8635020e00ec0f2836319fe0dac3e4884b0f0210ac1c483a3206d16d682283e120b10dc61b889dc858b05546cc82c48b67141438a84e4874b043c1d289dc8aeb3304a9c453d818256ca197c52f065d05d6338817487df1c641f7443f83de10fa25acdc30bd9117e06090b6879b03046a440df81be0f320c1c1972d1d05360c184f90299100e08c8790862b179418a40158832005216cc1d509f2352c03982d887e700843cf43d183e212d210dc01704350e9e0108b66868300843ec432f8a6e198a162c07312a50ae601082b881ff444c07f42c383de3892139c559227d093e337871a8387106412d801504a105d618283f282df0bb43fa410983b6508a05cc06d0afe08c204cc5a10a79005620b801500e616fc12780990bd624a418a86cd2572024c0e180691e2e070c03492b90d9a0184496939c8133023c0498015049e17a408481c300d2026497282290fc215c4368840f017205bc05f909702ea1c5c9f541758e3e3644a7641098bd2093c03985bf03de00d40e181092022164ca404109a46a17a400a82c3021200940ba94b282130b0c91a94b3049e01cc01a9173246a17a406c8273021201cc01a801501d22a5c1598121059a285c7ed8ded1dc24b542a7805120cd0b0e1278073006a45cc91a85e9002a0b0c16280d904e644742fc42c580e64af4039803501d216fc0f7956b17424474b1142c380e648d4b12824f006a4b942f4801503de00941888403059e05d46a98a5a82eb01cc18881ef01b208fc139928922164e24a8f410983de215446040f7862a17aa00ac09301ee00542df81ef02121c34389824f0386355c5d78661197e51d4114840f2509042657f801481ef0b0c00a401d81b21a6a00ac0f70462093c97285bf15660f04a5f80bf0e1a103c00e84bb17d603a400a802281ef093c97285590b7e009455994bf0e1a19f41c083c1081e0e8c0078d0f09760cba05fc5e7017e00941d780bf01ee2a3400280930212015c01086550459042600280930cfa0e9a07bc5e7017e0094002809324ae2a3411687a9074d02fe0028073246a024c2f485e30dee03dca1e81090b5215d411494bb0cd20aac2d9817511e20acc05f80bb1ada117a0bac0050caa05ba084c005124203de07b8005246a179c2f485e30e9e00840ba81fd0ae24474084880682eb008403988cf02ea0b1405d8cfd1eb216d49aa42c5919e05d4010807306821ba416285b52d4e1dbc38b87131ec605bc1e88d892392103c84b45b58b264f022d9c7a90ae20aac14b8bae8b3f036483d459d8b3a1d9c3ae8c2c8b3b2fb43ac8bf0845f0bf41174589a62e1294297837b089232246a04577812600122adc3fd1a210b5e0ad82d68a870f9c5e24535a352025487491550f5e08ba299d1612ab25272298d36f153514b637789b486ef00cc1bb4517818248aa23fcd8123c111de56c9341134911ae113803488774d4412642dfa0560b7c063917284e3008469c909284270ebc870419f833e067414f4069813208c202bc40f1a22084c91a83ef11ae05bc049841900ae093c06280c707461f14138822d14ee01a2138c8d70f8a03f407a802100e632b47248311073624e413893ef021e11ac6948696846b0454a2d829f05a23662109c16f246a0fbc47d8093083203a412780c5238608c401082b3271252cc027823482df0fbc2a985e302de084c01080c7018a024c1d4840f075e03d400e843b08ee4824155926b1b6248b40da91b882df1064161923507de024c28b88d711f605bc39a917325ca0ea420783af213211dc24b852d219e19346d383250d8e11fa296c093075e103c97280210bc648d420c8baf0aea3a142b884bb114a1e6429687bb02e914b67198f591ec63d6c1f480ba82df0fbc47d80210bc6154ca9f871f0a521d14373809322e60ebc733816e8a2f178c91a855307de024c010852d2a7e1b3c2cb91730a2d14b61f780210bc648d42a980930ed645cc1d784770a2e165c93582aa8a2f154c0398419223a55b21f7c51707de14c438b852c8a6307f408487110e2e106411196a70d7a38f2296c1fd02121c4467780210a4a2eba28bc0210e22) (ReplayFast.packedGroup 6 0x36746b3886507d646941fe8d8f094a304a2f2cda30072109c6bb45e1a632064c6c183b318e1129e25396008bbf010468345db87be359a0b9c7df26310206039841906220ac4164817301021dfa2e2c00506a6105ca9645c380ae495a2e0d2ff1699041e21481070f1116fe42784288b73152465e419389de13b40c943c387ba0f0a2dac61528a5169615882b305e213522ced1c300d208621a9c40f000908e611c8353203d11d623a901a8b2b226c9708a0e8b130ebcaea457580aa12da2a3c51f0a5e16fc21591688a7b0744a30408981120612243c155205a43a21c4c9d9126e097407941cf85c255e20c6cdb5076903ce5488aa9039e0d1c0c6826d01b201cc56281c3119e031406381df289603cc111806883bf19ec334907a831b2aa406c81cf00e648042438777119e023c00a81c302ea031c1c481df0ede5ba470f811f03190e261a383890a7a1b6c53c453d9572274457e4487839e2aa420b892500e6480420c8afb068e0e246a596cb296e2064439850115f1073e5688891255e2c8a0d9c1cf028e1a143af93ad090e480c437886b00aa22ac42081470d0a073c24381b30ebe4a8c5dd8749240618d42c1802f019e4e0a293c2d922c914962a585471dcd14561168f6d0461143e3509600858b194439140c181820b1227ac0c10b110e9606083a489ab0304a2d44c381821492138c0c104e108d6060823480d3030403444bb818213521cec0c107390e6e060839a84eb030413a439981820e621fcc0c107f1128e06084c283cf03040f340b7818202da057c0c1015d0a76060829c855b030415640ed818203b2040c0c101010a0e060828289130304b704459818217021ebc0c107ad113e06093be887303042e2442b8182170a203c0c109e90d36060869686630304afd43298182575a18cc0c12b0d018e06080628603030470c429b81823662142c0c11ad107be0608d4c83bb030446541c78126415a0c3c27d28f505a694384310cbd043e227955b02d244ba02dc23101820a140f7805b28e6165433a405b8182548431e863f0aaa20ec6299631050a061c05585a70452036c02393d7021a043c02d8bd304ca1d4c0e391dd03be07743bf42858aaa36d4060829b030e02ac142429b8b26597a142c5552c62036ca9085ab008e354414d91a704bd061e055807323ba061a0f5ce8d1eea3dac76481eb1ef1061eb08807329a1058635286f8827f1174215412f83a209f42f980cd060225f204fc0c1013d03860608489034d037686d92c511b9010609f828501c204bc02084190a1e037418c83290b3a2a340c38ae9159a2bb455b8aeb15c607340b082e9294e13b43428adf25562042194c319050a04bc020850f151a061c19482032656229411e8bd717c22f7c48c806d05da2f4a194c0e100822a340c3826d17610c660708041151a061c18c826d151a061c1948bb08633101c2878285066203840978041083203742ce8a8d030e2b340e6834d156e20441018837100a0c64995440781c20374546818706522f1a198ca8d030e0b841988bb2850b01040398a2081c301040398a210a1e0384566413f8082249454640e1830e04fc1208a8d00820b8c20c850f01ba16740e6812f069a20543ff87b901c205140108305080e22940fe8207293e19d414282af02423062203c09317a504fe17180410832143c06e859d039a04bc1a688150ffe061c99581fd293e0a1454691c30c06181c07080210cea2392097c0410a1e2a340c3826d0175038617181cd0082106428780dd0b3a0d3440c887315d64df409f40dd808201cc2878a8d030e09b405d80dd0eee233c00a81fd02ea2884566890715d503760c38a8d0082233c1018ab68083010428784588083105402080dd097e061c2ff8a8d0042562403d80050b4e10348c6941712ce22241be84bb036e0384251812f271210e4159840706fe013225dca8d030e46ac83d90970cb22b9a251c1b701c204bc25d931107aa10e421884690a4e4b0485740dd882a0372194c2ed066103760208aeb0a1e03741948acd01762a340c3851514e227445e182ed094514562878329017603745108acd05d22072194ca8d030e4afc316832881bb2a3418180dc865317842f285ff004208f48ec90f5036e081c29d8c790c8e0ca2020ca8d030e0c1406080210d22169498987730bfe1b2469180412241143e0c38891030e2a34254c2fd2af212a227fc6690cf614ea136c0d9004209b222fc45f055112b633b86ca895347cc45a93ff2482259c21e8241095208c4494825b23ba27747cd44a9834e001412d44a38406258c3f8822888b32ba439d89a681bb11c40c58459151a11c40c38229098a081406e91ab047e123e01095ca81bb01cc06e91fd04ca477a238c09515191166574807308b2269a203c40712bd1166682873a8827397c29d42cbaaf62baa0c3ca8d030e3ea45748aa5059609ec4d342cb830e03e69578a8c81e70304010853d01e603e46d2807e830f2b340c382ca82131de408441878832061a193c5a71299067e1828326822b03042aa847308de131438c955519ce0eec2098025000a024c2cf822908b2031c06282a901fa03d420b81150c72067c270445ba65a42b48aa441381821c642aa841288b3024c38c84c5269e1554232955507764b9420b84ac80b7008429d824d0dda016a215c45b1d65104e559955f1296)) (q (ReplayFast.packedGroup 6 0x314c17a80a514be0b221d6c07915190e7620683a307520eac20c839d04be47748aa80a7814e02ac8d582311d690e761d18419016e0a9c026809e871b13141d4831e86f300847e3966e86eb39cc2308f1286e758048bb83d686bf235435a433b86be0d8480542d387b23b72164ce9520363bd480f902100761bf41e74285806217f20f3c0790081078e0ed933a838b404c1ee903e8303239c0c08e2b1ba23bd47888eff01d615d20c0ca531bfa407c84f900b0a963322096d3411755046e08d83b30315046e262811b080a586cb3095450c95046e262812d21fa00842aa8669038a48c41f8856d054a459c3508155098a008408d91a104be57cc98781812b95046e39f8139075a020c0be95a32b96046c6cd839c838b1db401091232c0106be95f89e4834b0b241698228832741bca6a417384ba1c9c72d4171835e59ca000c00109b904fe000833a824700044b2410780021e3207dc0011185037e000887a814b5b14091813f1d5901e611c8474807337f4706845d1b89000e2aa80450a7500060b983a900023554052817101f601e40018d2119ae35dc0938cb1054a34543f4933506e9000e66b80fb0c8205c403c80330072365c6c7846501be000c6ce855919f21a8c3f492250f92158484286d1079233d201cc07914a600e41ed83e71ace156c6ce40a580f205c407d8d9719ae02946bb81070325029607d80a503270a9c65840a586de2114226845d01be000c0528d9c82e700046aa417198ee00041d58d54820f115ca7f8a3280f300042138d54808711b4a56400383f643041e14001800600046cb9319106a335c3e98732800316641d98079000234fc22680430a92041c1f38373103e420c2f085ef08161792083c44d008603ec083851706f2207c841819318e2119463e410781f611cc2368d7c800301e469f8c77000215240c99083103e22dc1f380431aee037e01c8d8f09ea359a001c0791a7d000627784ed0a920f741e18003210a0e3440f800080f303ec2ae8043007236d42348d76808700e407d841d00864c3c6c7907319620ec422984c118ed010e69f803901f6010c226845719620a9404f8d1500e634bc8ee89750156359c2178cf48087010c214837501f632c41528d14808721344168193263231dc1d98d96807303ec03c80df0072141c0838d770072105c002804308aa32646588d9d07d65402083c4a506f6079a06fc0df00f200e427784ed0816105c00283e9181e17940e28c1081bf115406f845d1b1d037e0218cb0807313ac2748b0709de13a45798039081e26aa01ccc9908aa13a457383eb09de2bcc48e84ed160605c4021803906de0d7c07480bd01be00141c984a51972361c6af8d47020e05cc02a8dad076632120b8c171081e54b20b8c4e9000a0fa457340df88aa32641ef83eb000a35c2021c04300f3115464c85db0bbd010e021840b00f20f141f484ef15bd010e03c83c507d213bc2748c1500f20f141f483fd008617b42748d7f1785010e1fe840107fe01e41e283e90bda048422a836f01f613a40f1913d096212cc06f83cb12e605c40d286932cc64ac4021848482e313a44b985ed01f648dc14281710aaa12120d2c4e9185603ec32881a50e5628b453841e387fa01e41e283e90bda048407d865109d6069439584e90922215c24995a30e7e06d425c8c41145a29f20e2c4ef09d607141fe8c1303c61cdc2df41c58922071424943c586a616121ccc5590e2618b42f540798c0203ecac883c500f210441cc8d9d0e3216f4a5f4399993235dc66b8d1506ea338c4294079878a03ec22a8c9909d613b42748079184630fc1f583cb081a181a03cc3c507fa0ffc03c80fb2b2211cc0908455193219440d2872b09d2414c42b95a30e6e0e646ce83eb14e22f0c5168c2a878b153407d8455193213bc2748c1507d60f146ce454d88aa326427783c11b3a0fac56f407981f656442e290ad0a9a01e2303cab31b39171607d959107fa32d422a8c9909da13a4205840f184600142e24601854a03ea2e2c3eb1b390fa622a8c9907d60fa46d445bf8e6a05a22a6c4ef09da102c578445588aa34fa260c193106216fc6bb44559932115466b83a3098220d40c98d5489830ebc9a18d9688ab0ebc1d183b1190231646359319269a20d2213c3a31a7d0f162ac84c5158d0dd631d810b06e905ce0b9926c81f703ec1d883af084e420c1d183c52a1e32021e2c0fb084e420c1d183af03260f146ad442781f61f241d885c51b4631dc6ce910519ad03ee07d8d3f0b32363c68383e7008103ee69f854d1b4603ec63b80330c0232c422a8427098235dc40f84a5210643bc0c983fd1aa9180663b80330b8a36746d184271aee119c27a8d6719ae0f745294517806600f462a44558b8a368c6ce8cb11ace00f4230860081f7153407d8da30c0e11542308d771962145ca014607908a335a300c3c3218222e22a6c54d193117be27584ed09d2308c2188c248bdb13b42748c228a9b17142a68d9c8b3317146ce454d8a9a0e8c1d783b11aaa16646cb454d9a7e15341d48d55007216e440f90830a9a0ecc0c98c768a9b365c69f80390a9a17b22cccc770b32341a2f6cd5502e616e22f2c4ef09d613b46088c130862303a2a6c5e51b4615345d285ed0b8a368c27784eb2a1236746b384a507d60ff460945ed9b4615345d280390b8a13bc2758917104a) (q (ReplayFast.packedGroup 6 0x8c46c48434810301ac002840f002a0f0495c80810e3213842728d89089a11bc08a846501260ed407482310fc614449ce951101f1035e16084fb07690206159806b800a005404983c1062a00941d783a3243a04841f7846f06fe118c27080f72aaa0eec984894b0ffa47c432d80d7035606d4035808105d61672040c0d709ee339c2d280808243487418a801509ca137c1c087170e32362400982cf09760eda085c0952229007620c8cbf22c2007207cc073142d03c634d8c8e81df01240028b90819f469c8e68e351aba0ae49fc941a819b18bc26285ff00421644129824100060aac2ff81ef098a00842cd85910825030e1d48490813b1854004402f8e1e1c54b00402d84120b5a000ca8d01e22b3406183c5082a03c4566802f14420a1c55b800115c6010406180cf0ec600bc5108073134e07441a888150ffe49bc95b88ab15d2205c44c8819108e21643428c690d6a479c34686370a82042c2058adf01de03348de861d0a7a16bc04e802d0a7100be0678763018600045718041039a53840a3836706a22b841b18651102a048442c92c9083a11ec26d841515da00bc57440f185fa030c069c0411ec1030e54680c3159a034c57482e1255e001414140d38186073c56640c385c2033c17282e9156e288454680d301862b9a069c073134e0d1c1938ae9030e535405d886b093e177487582030466443c5524001819e01040008ae701a62b340a484f11441034e067800115ce1d8407889a701f22a346828a21081a2b7ca1c886b21d6034c92c8ab681a7010417988b51922034c55240f981f2288423881d905fe43a207ccae9151a033c0008ae701e2269c9be886b21d621bc45587b90ec203e455b93af254a4e7c0fe806d0afe08ba07cc04105e622d41b4400184c610540208acd01e2052453f80cf0ec628841748351102e226440c8847134e102c56f80cd090624344888ae901de17cc30e88bd2172214429e85af0b02160c1c192fd013a35fc417882d156e20e428d83c7000103c60398a21019e010420b8ae709e203e456640cf81e20b84067804105960f0a078c2cb159a01040788a2102aa2adc1718f6082ab0b2c5668aeb0d2a033c487804128f602ec1058a8c81e32bac078830d159903c657580cf068e2a34020858d012a16a43da911518520a941928154819f2b9c20a80ce81df269c5748767008203c456f40cf95ce105c5758ae705aa2bac5468ae90b52033c5109113159a1dd4486891100821ed452e894915c62adc171942b102a21643ff926f0ce22bb40028fd70d1a479c7ec85650c7617542e79266819f2a34033c40b061e0254474858d0b521ed48c0907300ce0ed2061c2e5151a0a1c55b402f8d4600bc0e6804105d22ffc40c887326fa2b9a017c1cd00822bac1748bff102a22ac37b802f15c2195ca7088dd15c62adc54682ed215a3f6c0fc9310805f07340208aeb05d22ffc40c8847102a21643dc8759121a244422683c90b06030c57191cb06ce051c96f92c90ca60d8c01790b1019e1eaa061c1cd00822ffc40c88470f4e120c2058adf082e269c42880cd237a03bc078809d00e24bf43ce80c28793073402082e917fe205c44c840b15be17cc83a426384c61e921d0c0411f410a0e4d384a90f4a5aec5528ae7046215fc869426385fa2a320aac0bb28f50526566815515d61a4c0a491c5061e2a320aacacd00e6269c020815505062b9c1d082e105ca2a3455b8c910d3e4d7c5d393fd03fa2a9456f80bb0196098a1d0c04107410f16573804121950f0e8658acc87431d8c03989a703a20d4440c8873050650e45734283850611c491d428386062a320a4c073134e2ba43498d3b070605240ed8283154a102c2fa80cb15be0e841fd4149860e2b9c1e28877103601cc4d38d3b07060f0c56f890f29f624fc1a387670082519405d890f121a2444999814923b22a921e2c99515cd0f0e0e88767008203342f9885121ca439c64688490afe206c4be946505c21c0cb3c8aec850734ec1c1869300e6269c57481db05062b7c42883a1890e21241708a0285070a243ba81db29f634ec304828308450e7e7c3907d1ef90e762e089be871b00548e1431f9b8a44dc70440078a82001a164cde91be25a546db41e781d200120d1c4f7045105a600b96de82b30ed42ae818c814f13142d1831e814b1594702404d8746106400283a9282e0e7420a840d0756094c98e804d045a455428a889b014a06d424591e900f635840f38158814b165403c80a8809b10641d180a7000a094c98e9321073a105420683a907560e3405281ab036a446c91383112a2e05a45d08075054601320b4c1b7036a4b84b5683a1141e0eb2052c41907460014129931d17b60ea4a0b9321082a10340528529074205a41cf889b047a47a427090c7151905a629794190499029620c83a3014e001412983a9073a105402680a5073e54c415189e0814b0ea41d18415073a029c20c800517b603240268253263a505c97089dd264210341c680a50a3a0e841be8169089239348f44169a23e1ada052d41700423eb48b495eb2a520a8c1928a8d273a068c445404d88320014026843309ca029454840a98082239a053c40d07460ea41d5825f22aa029c20683a30756097c8aa80a9073a10541d4838d0832183400292e1282e08c49bd8ba102be17fc44d8595075a0f4c3f781690b5a) (ReplayFast.packedGroup 6 0x45208ec3b1075e1b348398115831601041188933146d043604986c08203188407cc0052d7503de58a82e9145503b64d58b0f25522aaa071c0bb23ad012e025825e8027106400940d395162a6413e899c819f26dc59e827d168102fe296841f1a3d02e6023809780b6096a040c40f08b60ed203fc5912cd901de122832280db50a43b586710e7e15b42f8406b9c7e0f3403f810080cb1ce4a6940618e621462029c47d1b620ac2019c85b230100a60148ded0126034c0148ded21ae00cc0028fd880670dbc0148ded0b9a50441ee86c11f9d00a6019805300b600a2019c033075e3f5a014cfc91fb235d462b844d07ba0f9c01480651f9d014e029805b898a004a021c4c50085014e01985891fad00ce2bf803300a6523c7b040538afe016c0198fd900da02e415a8d4f00c202e47b080331fb2014c793857f00da3f241da837707ba0f9c5d08fcf1faa02b498e850d094a0bea026c04d076900ce2bf803280a7159c7b080531fb214fc63f888d0fa6440c77040539dc2014c2a281e720cd01967ea84f512ea556a030cfd71bda3b8499b87cb20ee0e8c7e694891ec100ce02d80048053016c0498ded083203a4009840f075e3f647e480330052390ca0885b910521e846368ce121aa3d1a014c05b075e3f2420c80131fb215240498ded07523f3402a833b081e03a47b0804107ce0f747ea8fcf016a437c84b90ef065216b47a384a5005207a47e98f27194e059c2b493cf10061f5c210851a80b724847eb841900263f647b086151531015e02b83af1ae9015e02b955b089a00447cb4057823a0aa2014c0570052426c15940578aaa426c0148065037a06b40da805702be469c198907b0c860aa202bd09b00ca015c02d8a8100520aa202bc2d10052426c154404b819a4732014d09b00ca016c08680570096071c0de81ad0052011c08080052ba900a608680652136015c0fc91cd03da00a2025d1cd03da155c0258029805208fc0674057875e015c086805b00ca426c0f6804700524384a284057844a426c0de81ad0202015a02dd09b0ae2216c0da81ad044a054c1568073037a01842aa907b03be19ac02b800500b6094a030c073000a426c2b8885b044a062c039909b00ae426c2b8885b036a06b41128153055a058c03281bd03da0f34b01908d0a6a46a4056860302724c1c030804105a60b2403580551f9901ae0e0854f0a4a3f7a030cdd91d8e3d74539848c80af00142c4404f853609d412a403d807e0f8a01dc03d00764dca012cf6f1ed60f747bc40238082589200dc03100ed005600490648027006c1e0800501d2024c00980230086249400a83af0746139c17a960a802b001402189250046004c1dd955519ce0054049807300360f0412880c5018e03d40128d89030601ec014804f1aa2512c3fa855923ee252ca5482192cc60daa027c005124a005404984ad09ce19dc1c683a92c0a24b410c83f2804b001400a825101ea031c06283531a2203f40218925004a008c00983bb2aaa339c039801b009e1a543a18e591b5e0b740b4834d165245f43f0865d2761013e43a84d50cee3904154404387820094009877f00460014aaa8ce7002a024c039835300361734027857f075224a4aaf82bd045209446a580c5018e17dc0218d890b0e01ecb0e84931cd2084c1fb80e30a562962021c0f501fa01cc11a82a90556010c1d2950d0699013e0118005012608c401280132aaa005403980e900360f0412880c5018e015c159944b2712013c030939d1b1224b403d88c11bde1e147714057800a005412880f50026024c1e0802304620094546877f07765554673801b297e592c31885bb08821134035939d153a594402b406b818e031404983410b0e59640dd86a080af03e46108fc31bee41cca73402580464ae40024023800a015c01283a3075e004c18a930901ee0eecaaa8ce70126006c1e0806b002a03a41758023063901ae0028015004a025c00983a3075e03dc04980e900360f040404057800a004c18a894b071a00941d183af261203dcaaa809301d2006c1e080570efe01ac076808188d2543418e406b888216ec1d183af000a0054049807301d20f0427b831102ae51f404b837f2b520c7202bc025000a024c0098315129603dc2dd831909ee1a8c1c683a3075e4c241dd955519ce005400d83c10f060bc4011807b1fe64e741f9837f012d008ea8693a103324b3c96982b0802717a42f18023004a0ebc02b8381002601ac221811526c101ae2f48023004a001402b8381002635b41d183af246a024c039801b00d613dc18888d711f6442c8a3857d175d01ae011802500ae0ebc08a40578cfa001402b81c28047008c1598081075e00842f1800500d6186a040c081017e045601081150bc600141cc801501260d4c8b98097076a01ac5d78641087218f424a88f2822b178c0028399002a024c1a980c5018e495c0ac806b175e10e431e832f11e502fe01182b28103326c011c005002a006c0408023022a0942011c00500e602fc1a98c090046254404f411580e6027c23680568103001400a90730b860942035c09307321c3406b401b800a024c0358081243a006c38b87110e32035c01084c3175d006e002806b012602041e084e508ce005490e84e1077611342399555022a154c9a7865b25720ea40ce81b723e2339c43a93890036197208ad2b90126)))) (q (q (ReplayFast.packedGroup 6 0x53e43d28f8d1e4a0354b79883a81ab19447ab82b705162af41008f990d0a3174941893314ad034623984bc811711b4988405f99063a5202cd1232ce5007602f85550d8601fc00e830307f232fc340846f2836556417f82ef05465284039805b04a6034404581370296522c4f2824900b1034600e805b17b6096c03980c880bf025c153805f0aaa1b0c03f94a1003a01cc02d82a306060bbc17f80ef0b565564a0d917104a603e40a580d1191d017e153805f0d861554151807f2942007402d80f92236035465f955904b61a6c27993f281ab0c0c00e405f803a03e48e9405991ce5b3c86f88d0803b0ebc02c801d0d86016c47396672d9e2344226840b03b5016600e8417003a016c0208253012e0ebc205909700f2141423585550d861054a508bdb23ba0ea4889802105460164188859700be14ec0f384ff0c8219ac12e823d01aa0c7c8288e1b038a152c88187c90fa241c4413939503f6233202fc01d2226016c72f811280b30bb41018a992836584c4d9401d875e00742cb8223044e169c02d8bdb012e094c01086c305c215542bf83a905460bf417680ff01ea03f406380a900be234403c811702da016433e86691e5e13fc38a9601085617dc9d4819d025d01662aa877f00b2000c0b8d3a90855045e2cf88cf02e103fe1298651083602a402f927111a208e44cb81171319007603f83af0d8615542d5856f2ab2506c02d82530042086418882a3003a120c79c84a3041e06ecb0980591e0e522c03c401d8d86086415382a306221554328857f05c22a6c35988b110e60b34aac85ab00b6094c5ed8097043648d400e9631049a03fc068421b88122a5a10cc0350d861554328857f05c2528454d86b3116221cc16685ab0ada5564a0d805b17b6008497a82eb1a96140c1518b4d04060b7c459961303f1045e3598b2f0685034623c952301a2045c1b8420f804213fc9bc910c83f3265c4c68387139900ee01d8e70803f1294184801f07a503b626780ec83b7016c87790df0e0e314a0dbc46509e906ae0f6857103563cbc8af9129036e06ac2919160836f088c8e6805b036e10641b641b78446016c0f6857103563cbca66916080971064990804a835706ac2a985210a3e507420281db0446096c1298bdb036e323a0edc5530e46096c129851f0356323c5ed8405283a14840db909b25160ac405c83a523ba07e485d834d09b235420dbc87525124fbc05c906a835714842a9851f199623842ab81ed257e096c04c91cd2642103c86f80a929662342060c1db018104660db81ab1c7e046415841dd8ca244ea0bec05b070905de0398307057d05360a688d881f3024c07c416f81265aea070c09501c105362a1839e8107073442e8c62809f15dc041817d02ee013cae5412d8d1e14dc2908529089e0afa089c477025a26b203fc5a30b36164426284190042169c3178627075210341d7814d0226094c1888195212e0d6c12d8bdb02de06cc08f81ab035a277403f83a70a8e221c24982b100b20eb2089c4c503f2077402083b32236053420684150c4e18bc2d1859b0b220b8420c80210b4e15fc12d8bdb04a605bc0d983a713ba425c90d8c8f110e58042a382b10d0647a4328807b022507e605b825a83bb0ecc8c483af081a189c317859b0b2213142d3911b04a605bc1d3909701c64e74012414d83ba106426281950b4610541d782ef01521064175814d081a189c31784c505c200842d3857f04a605bc0d9811f212e0e7403f823909fa171c437960111561a0c1af8a9a83bb0ebc054840d098a272446841b38c5e18ac2ff84190042096c5ed8253048201fc8ee811e82e319ac272416f8bce546c2bf816e82272a6c08987610d5e22c4439919b0392489c16c416f8042016c0b886c30eda1c3c16084bf0042169c32884ff082a0774341816f153607249138527152d05be54d9165152d04beaa18269094104261718028800b00142db8417025e00142db84bf153a13240848a94825f00142688a90821307844ce8a8b0212285c0d9812f05c605bc543412f933a10540978a988367267454d8139082a2a6209cc2e9025f04bc0d941099516074414481db02122a6413e8139237e58d419f81b388162a3a002c005152e06cc54884c7152a07e4338833883f3001454b876f097e2a6c8a98a17236a078420a81f88367001454b81b315361fe450b8415289e105c0fcc40b15322a2c4ce8a8f03c70ba409741b3800a2a5c47b897703f1001625f9653099659040f195b70bce285c00286e703662a4c21884b91a52103ca9541b381d22a642e688f511f223dc2078a8f123e15fc2f485e3246a537c5458a9b05d206ca0f1c4bf2c820d14adb419ba22a46840f1416f8d2a19dc17892d0817f55ec68292b9017d00b6147816f298a00b4023819b2ac641aa105c8c1062200a2101d559168907f65d3841a83f3136c1e0824e83e30c3c3da41ef801a083a0f4c2fd0565038631080e082bf06dc0af40778de201da01fc03f0509079e21c853a83b307c411a41cfaaae14ca0e3c1f1053d06ee14982f4833b00340dd4183803e086a0b4c3dd0935059e2aa83f082a3054c0a8415f83560a7205bc073016d056603984f70621055e8d482f724e10556267949882930acc05c944a824352eca2b89390d3a184208ec76b046e485a08ac3b1023a010408a907329ae08c45ae41158762) (q (ReplayFast.packedGroup 6 0x4152001c041012600b44928003045a08c4176807b0312049a001c4170832010495789250efe103c0e180c5018e024c009825301fa03d406e85970b420ea494286390166000c0d2815e80070374111802105520aac035808b000608240b84041808255dc021802d01ee2a740398417008255dc6a5802d0086004c95f8001273a4b0c54440f780e62a7420b8d4b083252cc54285f5033103a602d92be808301045458043153601cc0c08a1701ab04cc5434041868e010c54d8073083201049ce8a1709e20ba49be94b310de0c843dc87ff11560a3c06a8a868083010c54d807326d6285a016c4191532024c0398021038603d407e80c7018a004c1298041046208a42b880e904da06c40168639032e100c9eb809881d3106454c81a300864abc0398ac901d2207449280f681d3106454c92af1592068c021841700e64a649b58925101d01060d1841915324abc02182e1060a05b40208ac9103a4dac0ce404188322a6404984f705460a9c00e801304a6010c00d841701d209b4a9185152916309c270814b00823c240bd8015201a126481e83dd2061068e20c8a99255e2b620cec417101d06663ca800083030bac95c416d80e61064515404380864abc0b64043808605b620b8a9681b31764000404382da024c49280d9033208c41148571033a087c0d1829100860e9401c82ae8087024c118801b0086095420783a92a3a06020d1c16d124a03640cc8127033b105c0398093045208241fb80288333024c27b82ed003a00840e1822d00f63f440c4c20d0036579203dc09309ee070c06380fd01ea016c129801b0546522c00e822d17b60bb420b801904d2087c21d91f10f1658c41ae807b089a0c4c00088451e11036620b84190efe05b400d809300e6097406c8021240209b41fb92f100ae016c27b801d054e070c129822d1d1a03f41338205039609a4022907b0cfe139444480f31ffa0c4a02bc021012608c4114820503123f441d280568313024c11880430b1105b620b8419161d056618284e6828b0b8c5c04117812648d40ac401b81260ebc00983a3028a006c08b841902da3c3c1df850915321854767416d802605141d780930746045c11080e9031205b47074189802605141d78093003610640c48e130d5600a428482171531062604983af00260e8c0a2801b022e1064074939120761aac0148509153218547c6411781d2417a00dc3a300260ebc04980e920be05141d780130746045c01485090126106407482211532085c0c48f9f1f1a006c7674189a6e218540b6c1d720cd045e04982e1022d05162ae81451b6a025a0a2c0e901260ebc00983a320be0dfc237846902da05147cf8ddf1f1a14fc02a8ddf20ce3b3a0a2c0e901260ebc00983a320e6051482f804107da06247078e63206e02b402a933f043906260748093075e004c1d1905f20e618540c48e031b8a12646e84189812641cc07483af00260e8c82f84190082051420b86150f7a14fc1f6840f0312395c0568021218606642578efe831303a49c8947926d105b60748093075e004c1d1907308de0514b11804100120f847508e07294a40ba0a5cfa51bc23e3c9c88ed0828b3834756905920b640d4a528f9c826f0b0c452412f8a7e42441e7412780423f440e141178d9a043e1188a9a81ff0b6cb0a954f2462314a078c0b90de503ae02d844a81bb024c0d1801d045103560e68145171e0372068c5a7009902fe01f81f680bf03bc12d4039803a0ecc0188073031100c602d825b075e0ecc1d4801d0aaa00c435c85930b52016c01c805f1bfa38444228a5307ce0f742268e0d1c0e027c05ac1b7063d017e02d802900be02d452987e9000a1f443cb882701e203fc0fd80bf1d3e40bc09381b7206502fe3f487d10f2e1544422802900aa358c7508021036e034205ad01f201642fc74a405f8cee027a01ccecf0062016c1d78ef51e2201041f383dd1e1a3c0c5bf80ad0956598a018c3af07660ea400e8029017e15c402d80311d9e374477f8ef51e2201542a4804107ce0f7406a8f0d1e0603a420780f501fa2dfc05681b7100602d484b908d1c3602e431c4031803a00a402d83af07660ea40188f8d1f42377cb3380550a961134641809f1d0d00c600e83b3005202fc1d783a900be2114529844d013e00c40758e1100720c7c1ee81b71c0d03ae334801d0fd21f443cb802901d603c207fd0351ac63ab2078d0391ac63ac2075c5550fd21f443cb801d0ae200a41ee80eb1d42358c81740eba2ae094a018c01d006200a202fc05f1bf900c602d83b3075e155407580311bfa38444228c67089a36ec988809f063d00c6075805b076602fc1d783a904b6007401881f30fa2209c02d857103da155402f88450aa211343409311013e18f482881fb01a2015474f81272065034622681c11906043c75085b316fe02b41b9405f8062407c805854b00aa017c3c280e91fce03444ba901b066a403a075c05b003a0ecc1d783a90aaa374477f8ef500aa3c442a480eb100612dc2268e2b2622027c70d40eb81d203ac715804101ab3bd42a483e707ba3c3478181b701a2386c78591e522ea15ca05fc3b3075e0ea400e85550afe035405f82290415035600e83b3075e097c00e85550452555caac8cbf039e55ac02d828f037a094c078825a817f097c91080d5045202fa06ac3570e6e0d540d684970392) (ReplayFast.packedGroup 6 0x4dc029405f8cfa00c4025805b0e461364202804d008e01240ad8052809b016c0a4404b80b65b42022c03100ad010e01880d28083016c0504031812e00c403781008063010403f80308083029c020940900de010c025804d008701bc024804300ca17fc684808e80870ebc0378a9b29ae41cc9ef404180de017c0208049260e34d42fc4041808a010420a84e48083010c02f806f098a01d4abc804080eb3d6c7b380751ec5010e021818a80bf01bc03280cd00de01942ff8d09011e105402282f500921314272805e806300c402640a1808e0522037c0f9006201ba04dcddf1d9e12747c6403181de00c2037c0d10061008e0118722801717d4065833d03a64eb4073929f21a603b4435887700de01c4875910f118e16c404d800b01421e6a005c13f020e331c00587da81070ba4041411d85f20d9208bc01703dd037604980dc8223016c90b40ff87a2045a078c55507f103b60c9929c81cf1fdca6a40bb97b603c2032c0bb01c2039c0768065150a09bc13b8a8a81ef506492a807280cb016c12d8bdb04a64b843bd95312b3217ec032947f05460a5414b855f06f1039e07380ed950a2a6413d808081cf01fc05d40e180b6000a05dca85010209ec54c957901750306063825a81772a145458277010102be15580f1056502ae05c80a580b6052404b4069ab2e01a2049d57b014e034a044c0a51c2901de99b9223025d01d61f38000807f099483d403d80b605bc01e840b007e00f403b867d018e1dbc66e82a30ce200741da8185011213ec38781e10a1606b403a822d062100fe01e80c70ede19f466e86710cd219ec03b801d22a60bbc070870f119204c40c6403d8cfa337415186710cd219ec1538077003a011402d803d06063fdc17780e1223644c41da805707fa0d3c1ca809300e61a8405780450b9600bc05d403d8cd219ec01e804500ae0eac0578e1d022100f603b867d19ba19a433d801d008a015c24283b5015e0e5404980730002016c2e586710cd2194402282e100f21c5409882eb01ce090407688d0807700f401f803a80ef016c1298077018e19f466e86710cd219ec00e804500b602ac088843f01fe1c3c38a802f01ee1a7c120814b018256c402b40c1a226030418840ff8156044403b867d19ba0a8c33886690cf60074022805b023a1cd490d86e701fe444c060814d0586006c188414d845a368207fd231015619ec334843f008a03fc02b82c30036055a08ec05b24620a8c33886690cf60a9c00e86890e421dbc02b80bb023a522c8ab82c3003615ec91b8310823b015c1c980e30e4a044c0a640bb845a2bbc93894b3029a02ec0f540778cfa0a8c334867b003a011489886e9245e231403b81b5023a05047b6860526ea015a0add11700ad03fe07f9600829705bc5ed8253087608b2095d4db2cc9017e095804d1531000e001805e8293000c5c840ed800607e2027c00301d90086010804e8287000c0ca4141804213fa01bc021006d04de00181fc819f000c06740d38006034a077c00301dd04ce00181ae81cf000c073412d80060ef204cc0210131049e010847e8227000c08941218042059a08ec02104fd046e00181b88233000c204411780425272081c0030205044600181a681ff00846cf40fd800626e207bc021080d03d600191dc81e7000c49a40dd800651b2064c0031395031e0019320818b000c2e940b38042438a057c02110fd02a600189dc81270084797408f80060322045c00313750206001899c80f7000c4db4073804214ea036c003133d01ae00189ce80d3000c4df40638006271202cc0031311015e001841a808b015c13c85a700fe06cc02288a3023600d2022c279008a01fc98785a70095015e13c80212246457a022c4c5232257ac262802100b1010e20c8047098a2e42020c531142d00c6262825a80470a9433d80fe801705040a1800a8037077c3d4842c802b0dd477a40138e5e1be2001c0730006023c00a80130ce200c400d80210416178c139401b80e600c400180130cd219c433d8015011e1064011831104a604dca5980130046094c00182a30ce201cc00a8031062219ec0478669026e522c00d88d1015100c691a80028047004c0398031081e000c02082a906b2006c33680030042004c3388015082e01cc20c8a990046082c148858f00864dc47674043812612bc10b40418006004c33e8073005b027c12d40138386004c02d8021002a000c049807301ea03f491a80c7018a00b408b839b1c9204647e880412dd24fbc1c880ae8083031c00a8003002600b408b808f246a0084062839b023238d4724805b0e46101400d809300e613641a693cb276a500c0d58080805b016c0018021082e0472009c02d05560acc088800306b2008400a801b012601cc0e1814901fa3f4400982530e4613649a2832900c6056c1da88c1042500b6001812d00da00b200ac01304a600542cb80130006024c039825b17b6037407a80fd018e088c0208043055a087c20180190351010e70f81df0555010606380fd01ea000c09089230412076422f402daade000a00ac09300d2000c00d80131c9a576400186690b3d000e0208003240209740e18001018e024c009825301fa03d4957802d0086006c20b80730832103c49290970efe2ad402b84f7003a0a9c1168267088a0114813826920f619fc27280f3002a05340bd83130c2a))) (q (ReplayFast.packedGroup 6 0x2044875910f0466032c02d91ff23b500b6073808104a608cc024401780b6003c04082530466000c0738049152d004e682801300b6003c02c80cb002e01940738a3f01da475402440178002003c8f9806f00b2016c13d8fa10bb228ba009c77d27fe510450b400f950a003c9c58012801f005c542802d001e0c2c009c013154500b600b8013005a015c5c94017802600b45c640138096004c5578031002e2aaa018c04b008e004c0188a4a8097011c50c804b150a0c0c143802905ca2a7a023c01302c600c40338b970026058c018806700d6017c557882b102a0d1c174808f039a1d9c0f18b9b008e2e8c5d3869916f9019e0098aaf00da017c00081e300fd012e0098aae8063012c0184013950a16a40ac805f00da09f40e88a850b522aa40338083099a077406c80128107021c0be8067012a01b402f8a8514a2020c503408782fa019c04a8a850b520c3c0f8858d021630a4152832480cf2a1404380671555021e50c8a85060a021c0848a85023a2a7a043ca8502fa2ea42d4913b0ca20c1402f806d04fa07443518767066e00a41718b7d033e2a8436c832b11fe021c8008eed1022183c2c5856301bd020e0cf814480af016c54281750106015a04acab100be00b416c8aa115461b6419581550001020e00b804a80af05f4557404b80962a148f98aa280972abc0368a1905d2281c02f4017809600c401680168097016c5ed8a850606008e15980f5012d005e33d867d150a0c0c02d80d11546005c54f8153096a025411482090096123c01182a5048e015c093404b950a0254a174031801e2ac2016c05b01062a1200bc1d500b61a1c1728c69005a4812007c06d155e005c04f805f03a62a14054886b00961854309803101622a8411d8a19001e218454f40b18eb61b640b08122806302a4438889909f200c2025c1d3013e005c054804b155221c444c886f115613e406680b1006300c400040cd8eb6016c54286511a0a07a450c813b273e043c54f40b190de22ac02f875b0d5a1cb437c85d91549012e438889910de22ac02f80b100960002058c4cd0cae21b4450834711fa240402f85830b021854058870b0dae1b5436c832d0f8d02a6a6a805e802f017c02d8016813f017c5519341013e2aa42788a19288a2a1204fc33703a61d6c32b93cd099a432c0c38013295e21ac35386fb0c1e037a007c6df001d020e17e809717b603d40b781e9007208c203fc40b154d00de02d8143056600dc02d825300fb0a641594071847a01fa030c0c51f410156a1280448097195c2ec80611a35012622894d4808f07441a88815115621643dc814723964fd41b380832592246c02a80710b020e3c0c890b0805b12fc162401781b23e82007d3af233221bc45587ff0f721d9417390db254a4f949cf810500e207fc15d87da8007003c001804b008e025a007c003001e141c3b7801700fa1c3c024802d050e042c04a80d721d20454156402d800601f4007804b013e012402b805b004e000200bc003001e00b402d8507015201f4387814f026a03340818271002e008487480fe820704d40da810304b501f6016800300b61dbc38e807d0c9600840cd40a980b6000c007876f00920ec403e871d0336192a016c00300b6012c01640038006044c007811b0006016c283876f056201f4a0e8097015204b416383008237016c00784d70a0e1dbc000811b2a4a332c158871d283a45e424480a906f6009a08dc11b00b6012c3b782b10e3a048405b8097278a02a48bc4121801e135c02d84050ede000404b845911a1046e00784d70096046a001c0030565046e21b95be8007003c38c80030242003c38c805700021c3c01380c70072046a090c7a5001e135c0258eb70052549c3388ab4823705bc07fc76f01ae0612007c76f00b638ec39087070e4603fc025811b04ae33b490d800f1a6a2cec000411b8ede016c39086e51c764fcc07fc05b0236012c3b787230e421b9433d8141024204bc0549153013e0aa48bc821101fd04be12b81218e4619ec3b787212462464408d825b047e1b8c05480f5055245e416192628237016c391803d04b5045633881410cd2180c2874113807a025a087cbdb016702cc9ff4107815204f2015c02b022902ce39b80b28203013c0bb8a9c809f000404980e700b60e5a018c031009d03c60188afa81cf00c454c40cf8062033a06ec0310635034e018813281a300c408940cd806203c2064c031037d0316018811a817b00c465f40b780620e22053c03114b1028e01880dc814300c4aac409b80620322048c0310189023e018946880ff00c4564407580621dfa037c0311455017e0188aac80af00c4037805707fa017c38c800304a605bc2e48121076901be38c84d70121017e01883ff1716135c02b40498aba4672015c02b00b63e82015c02b0092017c03783e51f223e8c05183a31f163e647c6863500fe01d4767407f8762377a03ac1e50aca14fc99b849d18a21f22037c0ef1c7100ae0778e39009253f4015896d00be14fc1f283a31d9e377c04d8f911f1a07948bd85d101460d842b293910f9221e47cc80bd0849017e1d78f9e809303bc0248e3880a73e847d186ff1ee50136a6b810e80930fb47ce4047816e027a008c05b042a01340238c9b0062017c026804700920044025805700de1dc402d867d0562014c5d3831680df00c40be83110cfa) (q (ReplayFast.packedGroup 6 0xb41be866b04a60014077844d008e009c01b800702d2043400c4017802e016c1be801304a62f6c1588faf125e00949608047808e0ed2012c0250621011e11680590029005e1bf80a4802700a402d809701de0bbc0b7805b04a625340b183b5069e005c0098009009e4e74023941c801f01c4007401784ba005a02cc25d0a2900fe12e8064802b00fc00740018002005202bc25d01a1015612e843a80a310f4007404f8c9e003a026c0011c35012e910800e80934eec0074047a3de003a021d271001d010695f800e8077097404d403780024dc2019d07b001d00c6132800e805f0004765402d80023b3a013c0011de9007e0008e6e8037000476a401980023c0a009c23d001d00460008ecc801b0c14183800480170bf417f80048013000477640079e22000602d8007000203e400281430315001e0008007000a0bfc02140078002001417f8a8b060e0bbc7d0854b02c6039c170800701f2050c12d8253056200f411980c512fa496c40a800f0ffe4afc9ce8df51966000454d81c100a241a4543400180b6050c00080070551000602d81430002016c00680090fd21f2483f80e105da0c1400380f90022007411683b5108a11348288179002600f4629817f00f2400c005834b0b66129c271401380b6009c12183fd003d0046004800101c2016caca8844801b016c00083a08013000402d80e1203d0006000804100190006070805b01f2002400080e501f2038400680090022006442280b501f2038401d93f70f921f44413800d0012004400c803d003a0c146fa80130ca20004422844d07ba006c0038c53015a0f541fa817f0f9641dc3e788090f62420c02d81651c2a381404481250b6a33441c58a6f06ce0cca00dc0e101f2371c6e081b7063e2112004c00d01f2038401d93f70fa2209c18280110032007400d803d125600240568845089a314c24283d4803703e400c801d045a004400680e100764fdc3e590770fa2209c3e487f30a960bb4182805b000e211471b81fb089a00f462996310036031c10f825d076a05fcb4388d1013a3ecc63f807705020414289832b0519006e0088845089a0064182800d01f2038401d93f70fa2209c01e8c5303f600741da817f1d41006600382b080271f4441383e7125500460038011003a0ac2008c0e1203a03e411682fd01c2001c15882ed00b63f9c7c094f10c2a094c00d8070801b038406e400b9f723d4c9939046800f03840068005000e016c15082a305de0bfc01780d32cd1001e0068005000e002c07c818b054a016c01b80bb257e02f408b8874801b0034151805b031e07d43e788930016001c17682a1257e397c98595bf0132211432382a1054656fc23e80c300310036003800b01f208a4103800d0c86155402d8e5f00e50036159800b01f208a4102802c800f004400280e7001a016c15082ef05fe0a8c00380d304d64c2c23e80f2801b004400280f903164b7415286cd00860032008c00b01f208b410382310546016c2af803105422a0c98595bf108a0ed423e866d017e1f3c44987d110ce0bf45ed8253263a423c01f8647023e00cc27c80130a0a0042019c2a1054656fc23e8055003100c614b807302e6092c5ad9218805f4c2c23e95bf15210066151805b088e40847f3901302525322005c00b05460a8400c80650255001ea6d8006804b0bbc002400781f22114af8816b1d023e14003816300090066005805b05460a8417682fd003204ac5ed82530b2e168401996c3125e56fc04d401981f25762009d30b000656fc562400d81f20132005c05b0016030405d400b801603e40c58004801703e41188031054a190c00685d729f25484009844d108a002a006c0f9006208c411485710c861554039805b004a087c0c1800d003206c40e3402581f206941478031054a08c40c582290ae2190c2aa807300b62f6c129908f243601f46a9960101c600bc0019521089a21140058091130a0092017c075005e01e2018c0f9046208a42b88031043e00340524033880603dc4434031856603e41148209005b016c05d4011911622040d08fef1fda0574269400b9e4637f2002c049142e00c4008802d01ce1d6402d811910da21c445088990016490454486d90002039c3ac80050bb21c14328825305d608fc08b80ae80170204073800f00ca4aa4005402d8066285c54d8047005901260238a968023004454e4047a22600c601880338022013c54e4031808e00c402d80330022018c50b8a8b15360ba40e692bf0116031407e80cf000a5a22023c033006200440318a1715162a6c17481cd01ce2ffc40988a101160314002870901d201ea019c031002201940234031942e2a2c0188a9b01ce04e40004031800200c402d8a17151607340738011000a140443590eb00660ba40519159273a02041298233047a443c007404780b60182019c0e7000a140443b881b00b62a2c4be8bff103a019495f80fc8063016c00880e7019201a47d040118062000c0084031800605f450b8a8b15362a5c02184f0805b035454b400b81ce020447c88f500150046a7c8771012e00f40088110802f005c032805b00263e840738a8b0ece003c2fa8a9b067a00b406280cb00624e74129823304c2496c3f682e105ca2a1c9fe828f093e1a0c2bc815101f600cc37d8b748063019402d8fa1002e0314073800f00262a2c3b3806528ca) (ReplayFast.packedGroup 4 0x70072000402d8bdb00450006005805b0286001c00e80e1000a000402d82530b42165c11182ed05625b0c23e9669007601040218009158a000c0224005800e0074070805b000a1a8c049801f005e006c029856a800b0014003801d01c20004050805b05de025c00680b700590036240847d11764c5c0698011003e3e84017801b00a60f7412c400781560034003805b001e004c15992dd055253e4abd825307722e0c01a80db00ba043c2ae8f7f009a03c401b96668027003411880071a0a0012007c007001a016c00992dd001e094c00a8035010a02341548bdb01661bac02a4015801a08c4003800d25ba003c009803f159600ac1da4013801a001c028804b0062341402d948706fa00cc002400d8016001e009800700b6005405c800d09ce041c12d401580260064007805b04a6005c0038bdb05660aa458b80050cca53ac07580850dd600541488054803300340034017800e003427380130d9a0014a75808d1a69004e0038013002e00841188100802f001c2c6810080270c1c003c00700ae00b2003c00700b6004c0168007129a2a2c1a48008802700b40028049006e029a003c0070051003e1158004800f02ac0038097007a016c129802d00ae002401b800e800f001c02d802d01c2000401b80f0800f016c00b80970026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38219 : (runProg 6 (evenMask 217) (s38219,get4 s38219 0) p38219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h14 h20 h44 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R (R (R Z7724 u44 44) u94 94) u108 108),(R u1 Z3 1)⟩,⟨(R Z941 u20 20),Z4886,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2007 104),Z5744,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6847,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z174 100),Z3774,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5054,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2188 u108 108),Z6019,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,(R Z7085 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4131 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1433 90),(R (R Z5178 u14 14) u78 78),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2478 u40 40),(R Z6370 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3196,(R Z7266 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z605,Z4706,Z605,Z605⟩,⟨(R Z1763 u102 102),Z5442,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2652,Z6662,Z2652,Z2652⟩,⟨Z3317,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7762 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1004,(R (R (R Z4912 u14 14) u78 78) u102 102),Z1004,Z1004⟩,⟨Z2086,(R Z5801 u102 102),Z2086,Z2086⟩,⟨(R Z2885 u40 40),(R Z6904 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u1 Z211 1),Z3847,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1317 90),(R (R Z5090 u14 14) u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2318,(R Z6114 u88 88),Z2318,Z2318⟩,⟨Z3068,(R (R Z7147 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z459,(R (R Z4176 u14 14) u78 78),Z459,Z459⟩,⟨(R Z1494 u94 94),(R Z5214 u20 20),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3227 u94 94),(R (R Z7309 u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4755 u14 14) u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1817,Z5492,Z1817,Z1817⟩,⟨(R u100 Z2689 100),(R (R Z6686 u44 44) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3380,(R (R (R Z7559 u44 44) u88 88) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,Z7804,(R u65 Z62 65)⟩,⟨(R u86 Z1053 86),(R Z4934 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2128,Z5864,Z2128,Z2128⟩,⟨(R u113 Z2946 113),Z6974,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3881,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1364,(R (R Z5127 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2349,(R Z6182 u82 82),Z2349,Z2349⟩,⟨Z3110,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z513 15),Z4328,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5255 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z6552 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),(R Z7399 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4781 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,(R Z5620 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6740,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3463,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R (R Z7847 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1153,Z5004,Z1153,Z1153⟩,⟨Z2156,(R Z5976 u88 88),Z2156,Z2156⟩,⟨Z2992,(R (R Z7027 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),Z4044,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R (R (R Z5158 u14 14) u78 78) u102 102),Z1394,Z1394⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z6226 u82 82),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3140 63),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z562,Z4528,Z562,Z562⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5288 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6598,Z2594,Z2594⟩,⟨(R u63 Z3270 63),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4847,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1932,(R Z5678 u102 102),Z1932,Z1932⟩,⟨(R u86 Z2783 86),(R Z6802 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3521,(R Z7688 u94 94),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R Z7728 u94 94),(R u1 Z12 1)⟩,⟨Z951,Z4894,Z951,Z951⟩,⟨Z2029,Z5750,Z2029,Z2029⟩,⟨(R u127 Z2852 127),(R (R Z6869 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z180 100),Z3797,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1257 u26 26),(R (R (R Z5061 u14 14) u20 20) u78 78),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2229,Z6028,Z2229,Z2229⟩,⟨(R u63 Z3031 63),(R Z7091 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4146 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1437,(R (R Z5184 u14 14) u78 78),Z1437,Z1437⟩,⟨(R u104 Z2500 104),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3201,(R Z7270 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4733 u14 14) u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1785,Z5457,Z1785,Z1785⟩,⟨(R (R Z2670 u20 20) u36 36),Z6670,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3323,(R Z7530 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7766,(R u65 Z34 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4917 u14 14) u78 78),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2105,(R Z5811 u102 102),Z2105,Z2105⟩,⟨Z2896,(R Z6911 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R Z5095 u14 14) u78 78),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2328,Z6134,Z2328,Z2328⟩,⟨Z3082,Z7159,Z3082,Z3082⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4184 u14 14) u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1499,(R Z5219 u20 20),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6498 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),Z7339,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4761 u14 14) u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5505,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2693 100),Z6695,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3399,(R Z7563 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R (R Z7811 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1063,Z4958,Z1063,Z1063⟩,⟨Z2134,Z5872,Z2134,Z2134⟩,⟨(R u113 Z2955 113),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3885,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1371,(R (R Z5135 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2356,(R Z6196 u82 82),Z2356,Z2356⟩,⟨Z3119,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z524 15),Z4360,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1617,(R Z5261 u20 20),Z1617,Z1617⟩,⟨(R u49 Z2547 49),Z6564,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),Z7430,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z758,Z4802,Z758,Z758⟩,⟨Z1897,Z5630,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6747,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3488,(R (R Z7647 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,Z5010,Z1171,Z1171⟩,⟨Z2170,Z5994,Z2170,Z2170⟩,⟨(R u90 Z2998 90),Z7031,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z353,(R Z4056 u20 20),Z353,Z353⟩,⟨Z1413,(R (R (R Z5162 u14 14) u78 78) u102 102),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6276 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,Z4546,Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5297 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),(R Z7511 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4855,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,(R Z5719 u102 102),Z1942,Z1942⟩,⟨(R u86 Z2797 86),Z6819,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3536,(R Z7693 u94 94),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7745,(R u65 Z21 65)⟩,⟨Z961,Z4900,Z961,Z961⟩,⟨(R u104 Z2064 104),(R Z5790 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2863,(R (R Z6876 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u100 Z185 100),Z3813,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u90 Z1264 90),(R (R (R Z5066 u14 14) u20 20) u78 78),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2236 u108 108),Z6062,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),Z7129,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4155 u14 14) u78 78) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,(R (R Z5188 u14 14) u78 78),Z1445,Z1445⟩,⟨(R u49 Z2514 49),Z6426,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3211,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4740,Z618,Z618⟩,⟨(R Z1789 u36 36),Z5462,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z6676 u44 44) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3328,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,Z7772,(R u1 Z38 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4922 u20 20),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2110,Z5818,Z2110,Z2110⟩,⟨(R Z2907 u88 88),Z6922,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R Z5101 u14 14) u78 78),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2338,(R (R Z6151 u44 44) u108 108),Z2338,Z2338⟩,⟨(R Z3094 u44 44),(R (R Z7165 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z489,(R Z4203 u20 20),Z489,Z489⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R Z5238 u20 20) u102 102),(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2535 113),(R Z6518 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3241 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4767 u14 14) u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5589 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u49 Z2707 49),Z6710,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3418,(R (R Z7592 u44 44) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3704,(R (R Z7835 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z4965,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2142,Z5954,Z2142,Z2142⟩,⟨Z2965,Z6997,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z318 15),Z3992,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1381,(R (R Z5141 u14 14) u78 78),Z1381,Z1381⟩,⟨Z2365,(R Z6210 u82 82),Z2365,Z2365⟩,⟨(R Z3123 u108 108),(R (R Z7211 u82 82) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4428,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1631,(R Z5266 u20 20),Z1631,Z1631⟩,⟨(R u49 Z2551 49),Z6578,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3262 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4811,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),Z5640,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2756,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2756,Z2756⟩,⟨Z3495,Z7663,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z152,Z3761,Z152,Z152⟩,⟨(R Z1179 u88 88),(R Z5025 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2180,Z6007,Z2180,Z2180⟩,⟨(R u90 Z3004 90),(R Z7043 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z378 u40 40),Z4116,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u90 Z1424 90),(R (R Z5166 u14 14) u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6314,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4604 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1729,(R Z5307 u20 20),Z1729,Z1729⟩,⟨(R u113 Z2624 113),Z6623,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),(R (R Z7516 u88 88) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4869 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1948 u40 40),(R Z5724 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2811 63),Z6827,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3547,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,Z7758,(R u65 Z25 65)⟩,⟨Z965,(R (R Z4906 u14 14) u78 78),Z965,Z965⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5797 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2881,(R Z6884 u82 82),Z2881,Z2881⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨(R u90 Z1271 90),(R (R (R Z5070 u14 14) u20 20) u78 78),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2241,(R (R Z6083 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z7134,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4170 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1469,(R (R Z5192 u14 14) u78 78),Z1469,Z1469⟩,⟨(R u49 Z2522 49),Z6438,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3220,(R Z7290 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),Z4749,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1799 100),(R Z5478 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2684,(R (R Z6680 u44 44) u108 108),Z2684,Z2684⟩,⟨Z3359,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R (R Z7789 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z1046 u22 22),(R Z4929 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2116,Z5844,Z2116,Z2116⟩,⟨(R u49 Z2929 49),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1345,(R (R Z5120 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2344,Z6163,Z2344,Z2344⟩,⟨Z3099,(R (R Z7177 u82 82) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u90 Z501 90),(R Z4244 u20 20),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5244 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z6548,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3250 127),Z7387,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4773 u20 20),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,Z5604,Z1873,Z1873⟩,⟨(R u113 Z2727 113),Z6721,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3434,(R (R Z7625 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R Z7843 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4988,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2146,(R Z5963 u82 82),Z2146,Z2146⟩,⟨(R Z2987 u26 26),(R (R Z7011 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4020,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,(R (R Z5145 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2380,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2380,Z2380⟩,⟨(R u63 Z3128 63),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4506,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),(R (R Z5281 u20 20) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2572 113),Z6586,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),(R (R Z7501 u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z790 79),Z4835,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1923,Z5656,Z1923,Z1923⟩,⟨Z2767,(R Z6794 u88 88),Z2767,Z2767⟩,⟨Z3501,(R (R Z7680 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3765,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1191,Z5038,Z1191,Z1191⟩,⟨(R Z2184 u108 108),(R (R Z6012 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3008,Z7062,Z3008,Z3008⟩⟩,⟨⟨Z390,(R (R (R Z4123 u14 14) u20 20) u78 78),Z390,Z390⟩,⟨Z1429,(R (R Z5174 u14 14) u78 78),Z1429,Z1429⟩,⟨Z2454,(R Z6350 u88 88),Z2454,Z2454⟩,⟨Z3182,(R Z7254 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z594,(R Z4620 u102 102),Z594,Z594⟩,⟨(R Z1736 u36 36),(R Z5312 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3298 127),(R (R Z7520 u88 88) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4873 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2001 u40 40),Z5735,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6840,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3559,(R Z7710 u94 94),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R (R (R Z7725 u44 44) u94 94) u108 108),(R u1 Z4 1)⟩,⟨Z948,Z4887,Z948,Z948⟩,⟨(R u104 Z2009 104),Z5747,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),(R (R Z6851 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 Z176 100),Z3793,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5055,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨Z3018,(R Z7086 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z406,(R (R Z4138 u14 14) u78 78),Z406,Z406⟩,⟨(R u90 Z1434 90),(R (R Z5179 u14 14) u78 78),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6378 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3197,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z608,Z4708,Z608,Z608⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨Z2658,Z6663,Z2658,Z2658⟩,⟨Z3318,(R Z7527 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7763,(R u65 Z30 65)⟩,⟨Z1005,(R (R Z4913 u14 14) u78 78),Z1005,Z1005⟩,⟨Z2096,(R Z5803 u102 102),Z2096,Z2096⟩,⟨Z2886,(R (R Z6906 u82 82) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z212 1),Z3848,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1318 90),(R (R Z5091 u14 14) u78 78),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2319,Z6118,Z2319,Z2319⟩,⟨Z3071,Z7148,Z3071,Z3071⟩⟩,⟨⟨Z463,(R (R Z4178 u14 14) u78 78),Z463,Z463⟩,⟨(R Z1495 u94 94),(R Z5215 u20 20),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3228 u94 94),(R Z7311 u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4756 u14 14) u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5495,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u100 Z2690 100),(R (R Z6687 u44 44) u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3392,(R (R (R Z7560 u44 44) u88 88) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R (R Z7808 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u86 Z1057 86),(R Z4935 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2130,Z5868,Z2130,Z2130⟩,⟨(R u113 Z2947 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3882,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1366,(R (R (R Z5129 u14 14) u78 78) u102 102),Z1366,Z1366⟩,⟨Z2350,(R Z6184 u82 82),Z2350,Z2350⟩,⟨Z3112,(R Z7201 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z517 15),(R Z4336 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5256 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6558,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3255 127),(R Z7401 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4782 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1892,(R Z5621 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2739 113),Z6742,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3464,(R Z7639 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R (R Z7848 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1154,Z5007,Z1154,Z1154⟩,⟨Z2167,Z5978,Z2167,Z2167⟩,⟨Z2994,(R (R Z7028 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z344 79),Z4048,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,(R (R (R Z5159 u14 14) u78 78) u102 102),Z1400,Z1400⟩,⟨(R (R Z2399 u78 78) u102 102),(R Z6230 u82 82),(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3151 127),(R Z7234 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z565,Z4532,Z565,Z565⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5290 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),Z6608,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),(R Z7508 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z810 u78 78),(R Z4850 u102 102),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1933,Z5691,Z1933,Z1933⟩,⟨(R u86 Z2788 86),Z6808,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3522,(R Z7689 u94 94),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3603,(R (R Z7736 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z952,Z4897,Z952,Z952⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5751,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2855,Z6873,Z2855,Z2855⟩⟩,⟨⟨(R u100 Z182 100),Z3799,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1259 u26 26),(R (R (R Z5062 u14 14) u20 20) u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,(R Z6034 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3035 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4148 u14 14) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1438,(R (R Z5185 u14 14) u78 78),Z1438,Z1438⟩,⟨(R Z2503 u108 108),(R Z6386 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3203,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z615 u108 108),(R Z4734 u20 20),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1786 u36 36),Z5458,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6672,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3324,(R Z7533 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7767,Z35⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4918 u14 14) u78 78),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2107,(R Z5812 u102 102),Z2107,Z2107⟩,⟨(R u104 Z2897 104),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R Z5098 u14 14) u78 78),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨Z3086,Z7162,Z3086,Z3086⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4186 u14 14) u78 78),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1504,(R Z5220 u20 20),Z1504,Z1504⟩,⟨(R u113 Z2532 113),(R Z6510 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3235 63),(R Z7343 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4764 u14 14) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5506,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2695,Z6700,Z2695,Z2695⟩,⟨Z3412,(R Z7566 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z7812,(R u65 Z70 65)⟩,⟨Z1064,Z4962,Z1064,Z1064⟩,⟨Z2135,(R Z5887 u82 82),Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R Z6988 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,(R (R Z5136 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2359,(R Z6198 u82 82),Z2359,Z2359⟩,⟨(R Z3120 u108 108),(R (R Z7205 u82 82) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4362,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1621,(R Z5262 u20 20),Z1621,Z1621⟩,⟨(R u49 Z2548 49),Z6566,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3259 127),(R Z7434 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4806,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,Z5635,Z1911,Z1911⟩,⟨Z2750,(R (R Z6750 u82 82) u88 88),Z2750,Z2750⟩,⟨Z3489,Z7648,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1174,Z5011,Z1174,Z1174⟩,⟨Z2171,Z5995,Z2171,Z2171⟩,⟨(R u90 Z3001 90),Z7032,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z365,Z4072,Z365,Z365⟩,⟨(R u90 Z1421 90),(R (R (R Z5163 u14 14) u78 78) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6294 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7239 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,Z4548,Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5300 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6614,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R (R Z7512 u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4856,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,(R Z5721 u102 102),Z1943,Z1943⟩,⟨(R Z2800 u102 102),Z6821,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3542,(R Z7694 u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z7754 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z962,Z4901,Z962,Z962⟩,⟨(R u104 Z2066 104),(R Z5791 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2866,(R (R Z6877 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u100 Z186 100),Z3823,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u90 Z1265 90),(R (R (R Z5067 u14 14) u20 20) u78 78),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2237 u108 108),Z6064,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),Z7131,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4156 u14 14) u78 78) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R (R Z5189 u14 14) u78 78),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R (R Z6430 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3214,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z630 15),(R Z4742 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1796 100),Z5463,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2681 100),(R (R Z6677 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3351,(R Z7542 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R (R Z7782 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1023,(R Z4924 u20 20),Z1023,Z1023⟩,⟨Z2112,Z5821,Z2112,Z2112⟩,⟨Z2912,(R Z6947 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R Z5115 u14 14) u78 78),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2339,(R (R Z6152 u44 44) u108 108),Z2339,Z2339⟩,⟨(R Z3095 u44 44),(R (R Z7166 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4204 u20 20),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),(R Z5240 u20 20),(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2536 113),Z6534,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3247 63),Z7361,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4769 u20 20),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5599 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2717 49),Z6713,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3420,(R (R Z7607 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R (R Z7836 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z4982 u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2143,Z5958,Z2143,Z2143⟩,⟨Z2966,Z6998,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z320 15),Z4000,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,(R (R Z5142 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2369,(R Z6212 u82 82),Z2369,Z2369⟩,⟨Z3124,(R (R Z7212 u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z544 79),Z4440,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1651,(R Z5267 u20 20),Z1651,Z1651⟩,⟨(R u113 Z2568 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3263 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4827,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),Z5648,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2761,(R Z6760 u82 82),Z2761,Z2761⟩,⟨Z3496,(R (R Z7673 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1180 u88 88),(R Z5027 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2181,Z6008,Z2181,Z2181⟩,⟨Z3005,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z380,Z4118,Z380,Z380⟩,⟨Z1425,(R (R Z5168 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6330 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R Z7249 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4606 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1733 u36 36),(R Z5308 u20 20),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2632 113),Z6624,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4870 u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1950 u40 40),Z5725,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2814 63),(R Z6829 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,(R Z7701 u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R (R Z7759 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z966,(R (R Z4908 u14 14) u78 78),Z966,Z966⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5798 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2882 u40 40),(R Z6887 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1277,(R (R (R Z5071 u14 14) u20 20) u78 78),Z1277,Z1277⟩,⟨Z2295,(R (R Z6084 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z7135,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4172 u14 14) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R Z5209 u20 20),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,(R Z7291 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z658 79),Z4750,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1800 100),Z5484,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2685 100),(R (R Z6682 u44 44) u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3372,(R Z7553 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R (R Z7790 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z1048 u22 22),(R Z4930 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2119,Z5850,Z2119,Z2119⟩,⟨(R u49 Z2932 49),(R Z6955 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1356,(R (R Z5124 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2345,(R Z6174 u82 82),Z2345,Z2345⟩,⟨Z3101,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u90 Z505 90),(R Z4245 u20 20),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5245 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6549 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3251 127),(R (R Z7388 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4775 u20 20) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1874,Z5605,Z1874,Z1874⟩,⟨(R u113 Z2731 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3436,(R Z7633 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R (R Z7844 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z4991,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2153,(R Z5964 u82 82),Z2153,Z2153⟩,⟨(R Z2989 u26 26),Z7012,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4028,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,(R (R Z5146 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2386,(R Z6218 u82 82),Z2386,Z2386⟩,⟨(R u63 Z3136 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4511,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5282 u20 20) u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2573 113),Z6591,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3267 63),(R Z7502 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z791 79),Z4836,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1929,Z5662,Z1929,Z1929⟩,⟨(R Z2775 u22 22),(R (R Z6795 u88 88) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3505,(R (R Z7681 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3767,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1192,Z5040,Z1192,Z1192⟩,⟨(R Z2185 u108 108),Z6014,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z3009 90),(R (R Z7063 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4124 u14 14) u20 20) u78 78),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1430,(R (R Z5175 u14 14) u78 78),Z1430,Z1430⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6354 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3186,(R Z7255 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨Z1737,Z5432,Z1737,Z1737⟩,⟨(R u113 Z2636 113),Z6658,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3299 127),(R (R Z7521 u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4874 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2002 u40 40),Z5736,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6842,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3561,(R (R (R Z7718 u44 44) u94 94) u108 108),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R (R (R Z7726 u44 44) u94 94) u108 108),(R u1 Z5 1)⟩,⟨Z949,Z4888,Z949,Z949⟩,⟨(R u104 Z2010 104),Z5748,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6852,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z177 100),Z3794,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1235,(R (R (R Z5058 u14 14) u20 20) u78 78),Z1235,Z1235⟩,⟨(R Z2212 u44 44),Z6023,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R Z7087 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4140 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1435 90),(R (R Z5181 u14 14) u78 78),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u104 Z2494 104),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3198,(R Z7268 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z612,Z4720,Z612,Z612⟩,⟨Z1782,(R Z5455 u102 102),Z1782,Z1782⟩,⟨(R Z2668 u36 36),Z6666,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3320,(R Z7528 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7764,(R u65 Z31 65)⟩,⟨Z1006,(R (R Z4914 u14 14) u78 78),Z1006,Z1006⟩,⟨Z2099,(R Z5807 u102 102),Z2099,Z2099⟩,⟨(R u104 Z2888 104),(R Z6907 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1324 90),(R (R (R Z5093 u14 14) u78 78) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2326,(R Z6126 u94 94),Z2326,Z2326⟩,⟨Z3073,Z7150,Z3073,Z3073⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4180 u14 14) u78 78),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1496 u94 94),(R Z5216 u20 20),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),Z6486,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3229 u94 94),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4757 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1847 100),Z5496,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2691,(R (R Z6688 u44 44) u108 108),Z2691,Z2691⟩,⟨Z3395,(R Z7561 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R (R Z7809 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),(R Z4936 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2131,Z5870,Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6978,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3883,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1369,(R (R Z5131 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2351,(R (R Z6190 u82 82) u94 94),Z2351,Z2351⟩,⟨Z3115,(R (R Z7202 u82 82) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z518 15),Z4340,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5259 u20 20) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),Z6562,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4783 u20 20),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1893,(R Z5623 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2743 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3465,(R Z7642 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,Z7849,(R u65 Z128 65)⟩,⟨Z1167,Z5008,Z1167,Z1167⟩,⟨Z2168,Z5990,Z2168,Z2168⟩,⟨(R u90 Z2995 90),(R (R Z7029 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4050 u14 14) u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R (R (R Z5160 u14 14) u78 78) u102 102),Z1401,Z1401⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6232 u82 82),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3152 127),(R Z7236 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,Z4536,Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5295 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z7509 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4852,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,Z5704,Z1934,Z1934⟩,⟨(R u86 Z2792 86),Z6814,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3524,(R Z7691 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3604,Z7737,(R u65 Z19 65)⟩,⟨Z953,Z4898,Z953,Z953⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5752,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2859,(R (R Z6874 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u100 Z183 100),Z3800,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1260 u26 26),(R (R (R (R Z5064 u14 14) u20 20) u78 78) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2231,(R Z6036 u82 82),Z2231,Z2231⟩,⟨(R u63 Z3037 63),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4153 u14 14) u78 78) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1439,(R (R Z5186 u14 14) u78 78),Z1439,Z1439⟩,⟨(R u49 Z2510 49),Z6410,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,(R (R (R Z7283 u44 44) u82 82) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z616 u108 108),Z4736,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1787 u36 36),Z5460,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6674 u44 44) u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3325,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7768,(R u1 Z36 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4919 u14 14) u78 78),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2108,(R Z5815 u102 102),Z2108,Z2108⟩,⟨(R u104 Z2899 104),(R Z6913 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z5099 u14 14) u78 78),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨(R Z3092 u44 44),(R (R Z7163 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4196 u20 20),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u26 26),(R Z5235 u20 20),(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R (R Z1521 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2533 113),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R Z7349 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4765 u14 14) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1854 100),Z5507,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2700,Z6703,Z2700,Z2700⟩,⟨Z3413,(R (R Z7573 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3699,(R (R Z7833 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z1075,Z4963,Z1075,Z1075⟩,⟨Z2136,Z5919,Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6993,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3976,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,(R (R (R Z5139 u14 14) u78 78) u102 102),Z1376,Z1376⟩,⟨Z2360,(R Z6202 u82 82),Z2360,Z2360⟩,⟨(R Z3121 u108 108),(R (R Z7207 u82 82) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4364,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R Z5264 u20 20),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6568,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3260 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4807,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,Z5636,Z1912,Z1912⟩,⟨Z2753,(R (R Z6753 u82 82) u94 94),Z2753,Z2753⟩,⟨Z3491,(R (R Z7655 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R Z1176 u88 88),(R Z5022 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,Z5998,Z2172,Z2172⟩,⟨Z3002,Z7033,Z3002,Z3002⟩⟩,⟨⟨(R Z375 u40 40),Z4074,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1422 90),(R (R (R Z5164 u14 14) u78 78) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6310,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4592 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5303 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6616,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R (R Z7513 u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4857,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,(R Z5722 u102 102),Z1944,Z1944⟩,⟨Z2806,(R (R Z6824 u44 44) u108 108),Z2806,Z2806⟩,⟨Z3543,(R Z7695 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z7755,(R u65 Z23 65)⟩,⟨Z963,Z4903,Z963,Z963⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5792 u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2872,Z6878,Z2872,Z2872⟩⟩,⟨⟨(R u100 Z187 100),Z3826,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u90 Z1267 90),(R (R (R Z5068 u14 14) u20 20) u78 78),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2238 u108 108),Z6066,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4158 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R (R Z5190 u14 14) u78 78),Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R (R Z6431 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3215,(R Z7287 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z634 15),Z4747,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1797 100),(R Z5474 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2682,(R (R Z6678 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3352,(R Z7543 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R (R Z7787 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z1044 u22 22),(R Z4926 u20 20),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2113,Z5822,Z2113,Z2113⟩,⟨(R u49 Z2920 49),(R Z6949 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R (R Z5116 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2342,Z6158,Z2342,Z2342⟩,⟨(R Z3096 u44 44),Z7168,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4212 u20 20),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1553,(R Z5241 u20 20),Z1553,Z1553⟩,⟨(R u113 Z2537 113),Z6538,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),Z7366,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4771 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5600,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2718 49),(R Z6714 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3432,(R (R Z7623 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7838,(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4983,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2144,Z5959,Z2144,Z2144⟩,⟨Z2968,Z6999,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z328 79),Z4008,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1383,(R (R Z5143 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2375,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2375,Z2375⟩,⟨(R u63 Z3125 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4464,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5278 u20 20) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2569 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3264,(R Z7491 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z768 15),(R Z4829 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),Z5650,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2764,(R Z6763 u82 82),Z2764,Z2764⟩,⟨Z3498,(R (R Z7678 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1181,Z5034,Z1181,Z1181⟩,⟨Z2182,(R (R Z6010 u44 44) u108 108),Z2182,Z2182⟩,⟨(R u90 Z3006 90),(R Z7049 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z4121 u14 14) u20 20) u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1426,(R (R Z5170 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6331 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z591 u44 44),(R Z4608 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1734 u36 36),(R Z5309 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3296 127),(R (R Z7518 u88 88) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4871 u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3555,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7760 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z967,(R (R Z4909 u14 14) u78 78),Z967,Z967⟩,⟨Z2083,(R Z5799 u102 102),Z2083,Z2083⟩,⟨(R Z2883 u40 40),(R (R Z6896 u44 44) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3831,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1280,(R (R (R Z5072 u14 14) u20 20) u78 78),Z1280,Z1280⟩,⟨Z2300,(R Z6102 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z7136,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4173 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R Z5211 u20 20),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6454,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3225 u94 94),(R Z7292 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4751 u14 14) u20 20) u78 78),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1801 100),Z5486,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2687 100),(R (R Z6683 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3373,(R (R (R Z7557 u44 44) u88 88) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7792,(R u1 Z44 1)⟩,⟨(R u86 Z1051 86),(R Z4932 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,Z5851,Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z6956 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨Z1362,(R (R Z5125 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2347,(R (R Z6178 u82 82) u88 88),Z2347,Z2347⟩,⟨Z3106,(R (R Z7188 u82 82) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R Z507 u78 78),(R Z4247 u20 20),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5247 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R (R Z6550 u44 44) u108 108),Z2541,Z2541⟩,⟨(R u127 Z3252 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4777 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1875,Z5607,Z1875,Z1875⟩,⟨(R u113 Z2732 113),(R Z6731 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3437,(R Z7635 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R (R Z7845 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1129,Z5001,Z1129,Z1129⟩,⟨Z2154,Z5970,Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z7014,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4036,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,(R (R Z5147 u14 14) u78 78),Z1392,Z1392⟩,⟨(R Z2395 u102 102),(R Z6220 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3137 63),(R Z7228 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4520 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1657 u88 88),(R (R Z5283 u20 20) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2575 113),Z6594,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3268 63),(R Z7503 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4838,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1930,(R Z5673 u102 102),Z1930,Z1930⟩,⟨(R Z2776 u22 22),(R Z6796 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3506,Z7682,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z172,Z3769,Z172,Z172⟩,⟨Z1202,Z5047,Z1202,Z1202⟩,⟨(R Z2186 u108 108),Z6015,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3010 90),Z7067,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4129 u14 14) u78 78),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1431 90),(R (R Z5176 u14 14) u78 78),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6358 u88 88) u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3194,(R Z7256 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z602,Z4646,Z602,Z602⟩,⟨(R u100 Z1752 100),Z5439,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2645,Z6659,Z2645,Z2645⟩,⟨(R u127 Z3300 127),(R Z7523 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z917,(R Z4875 u102 102),Z917,Z917⟩,⟨(R u104 Z2004 104),Z5737,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),(R (R Z6843 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3572,(R Z7719 u94 94),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3598,(R Z7727 u94 94),(R u1 Z9 1)⟩,⟨Z950,Z4891,Z950,Z950⟩,⟨(R u104 Z2013 104),Z5749,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2850 127),(R (R Z6858 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z179,Z3795,Z179,Z179⟩,⟨(R Z1256 u26 26),(R (R (R Z5060 u14 14) u20 20) u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2214 u44 44),Z6026,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4142 u14 14) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1436 90),(R (R Z5183 u14 14) u78 78),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2495 104),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3199,(R Z7269 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R Z613 u108 108),Z4730,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1783,Z5456,Z1783,Z1783⟩,⟨(R Z2669 u20 20),Z6667,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3322,(R Z7529 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7765,(R u65 Z32 65)⟩,⟨Z1016,(R (R Z4916 u14 14) u78 78),Z1016,Z1016⟩,⟨Z2104,(R Z5808 u102 102),Z2104,Z2104⟩,⟨(R u104 Z2891 104),(R Z6909 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1330 90),(R (R Z5094 u14 14) u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2327,Z6130,Z2327,Z2327⟩,⟨Z3080,(R (R Z7158 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z4182 u14 14) u78 78),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R Z1497 u94 94),(R Z5218 u20 20),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R Z6494 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4759 u14 14) u78 78) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1848 100),Z5503,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2692 100),Z6694,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3397,(R Z7562 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R (R Z7810 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u86 Z1059 86),Z4955,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2133,Z5871,Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R Z6982 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3884,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1370,(R (R Z5134 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2353,(R Z6194 u82 82),Z2353,Z2353⟩,⟨(R Z3118 u108 108),(R (R Z7203 u82 82) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4356,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1606,(R Z5260 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6563,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4800,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R Z5624 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6744,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3467,Z7644,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z5009,Z1168,Z1168⟩,⟨Z2169,Z5992,Z2169,Z2169⟩,⟨Z2997,(R (R Z7030 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z349,(R (R Z4052 u14 14) u78 78),Z349,Z349⟩,⟨Z1404,(R (R (R Z5161 u14 14) u78 78) u102 102),Z1404,Z1404⟩,⟨Z2401,(R (R Z6274 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3153 127),(R Z7237 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z576,Z4544,Z576,Z576⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5296 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R Z7510 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4853,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,(R Z5718 u102 102),Z1941,Z1941⟩,⟨(R u86 Z2794 86),Z6816,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3525,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z7743 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z960,Z4899,Z960,Z960⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5789 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2860,(R (R Z6875 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z184,Z3810,Z184,Z184⟩,⟨(R u90 Z1262 90),(R (R (R Z5065 u14 14) u20 20) u78 78),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2235,(R Z6046 u88 88),Z2235,Z2235⟩,⟨(R u127 Z3045 127),(R Z7124 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4154 u14 14) u78 78) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1440,(R (R Z5187 u14 14) u78 78),Z1440,Z1440⟩,⟨(R u49 Z2511 49),Z6414,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3209,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z617 u108 108),Z4738,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1788 u36 36),Z5461,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2678,(R (R Z6675 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3326,(R Z7535 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R (R Z7771 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z1021 u88 88),(R (R Z4920 u14 14) u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2109,(R Z5816 u102 102),Z2109,Z2109⟩,⟨(R u104 Z2902 104),(R Z6914 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5100 u14 14) u78 78),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2331,(R (R Z6150 u44 44) u108 108),Z2331,Z2331⟩,⟨Z3093,(R (R Z7164 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u90 Z488 90),(R Z4201 u20 20),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5236 u20 20),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2534 113),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),Z7356,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4766 u14 14) u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5508,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2706 49),Z6706,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3417,Z7591,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R (R Z7834 u44 44) u108 108),Z88⟩,⟨(R u86 Z1112 86),Z4964,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2141,(R (R Z5934 u44 44) u108 108),Z2141,Z2141⟩,⟨Z2961,(R (R Z6996 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z315 15),(R Z3984 u20 20),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1377,(R (R Z5140 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2362,(R Z6204 u82 82),Z2362,Z2362⟩,⟨(R Z3122 u108 108),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4422,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1630,(R Z5265 u20 20),Z1630,Z1630⟩,⟨(R u49 Z2550 49),Z6570,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3261 127),(R (R Z7479 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4809,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1917,Z5639,Z1917,Z1917⟩,⟨Z2755,(R Z6754 u82 82),Z2755,Z2755⟩,⟨Z3493,(R (R Z7662 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z146,Z3760,Z146,Z146⟩,⟨(R Z1177 u88 88),(R Z5024 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2179,Z6006,Z2179,Z2179⟩,⟨Z3003,(R (R Z7039 u82 82) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R Z377 u40 40),Z4080,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u90 Z1423 90),(R (R Z5165 u14 14) u78 78),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6312,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4600 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1712,(R Z5305 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z6622,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R (R Z7514 u88 88) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4858,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1947 u40 40),(R Z5723 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u63 Z2808 63),Z6825,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3546,(R Z7696 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z7756,(R u65 Z24 65)⟩,⟨Z964,(R (R (R Z4904 u14 14) u20 20) u78 78),Z964,Z964⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5796 u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2880 u40 40),Z6880,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z188,Z3828,Z188,Z188⟩,⟨(R u90 Z1268 90),(R (R (R Z5069 u14 14) u20 20) u78 78),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2240 u108 108),(R (R Z6082 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),Z7133,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4168 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1454,(R (R Z5191 u14 14) u78 78),Z1454,Z1454⟩,⟨(R u49 Z2521 49),(R (R Z6432 u44 44) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3217,(R Z7288 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z656 79),Z4748,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1798 100),(R Z5477 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2683 100),(R (R Z6679 u44 44) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3357,(R Z7544 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R (R Z7788 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R Z1045 u22 22),(R (R Z4928 u20 20) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2115,Z5824,Z2115,Z2115⟩,⟨(R u49 Z2921 49),(R Z6951 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R (R (R Z5118 u14 14) u78 78) u102 102),Z1343,Z1343⟩,⟨Z2343,Z6162,Z2343,Z2343⟩,⟨(R Z3097 u44 44),Z7169,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z500,(R Z4240 u20 20),Z500,Z500⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5243 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3249 127),(R (R Z7383 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4772 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6719,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3433,(R (R Z7624 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,Z7839,(R u1 Z104 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z4987,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2145,(R Z5962 u82 82),Z2145,Z2145⟩,⟨Z2977,(R (R Z7004 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),(R Z4016 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,(R (R Z5144 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2377,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2377,Z2377⟩,⟨(R u63 Z3126 63),(R Z7219 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4466,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5279 u20 20) u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2570 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4831,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1922 u102 102),(R Z5654 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2765,Z6783,Z2765,Z2765⟩,⟨Z3500,(R (R Z7679 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3764,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1190,Z5035,Z1190,Z1190⟩,⟨(R Z2183 u108 108),(R (R Z6011 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3007 90),Z7058,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R Z4122 u14 14) u20 20) u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1428,(R (R Z5173 u14 14) u78 78),Z1428,Z1428⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6332 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z7253 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z593,(R Z4616 u102 102),Z593,Z593⟩,⟨(R Z1735 u36 36),(R Z5310 u20 20),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3297 127),(R (R Z7519 u88 88) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4872 u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1990,Z5733,Z1990,Z1990⟩,⟨(R u63 Z2826 63),(R Z6835 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3557,(R Z7708 u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z7761 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z969,(R (R Z4910 u14 14) u78 78),Z969,Z969⟩,⟨Z2084,(R Z5800 u102 102),Z2084,Z2084⟩,⟨(R Z2884 u40 40),(R (R Z6903 u82 82) u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u1 Z207 1),Z3832,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,(R (R Z5089 u14 14) u78 78),Z1287,Z1287⟩,⟨Z2312,Z6110,Z2312,Z2312⟩,⟨(R u127 Z3063 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R (R Z4174 u14 14) u78 78),Z455,Z455⟩,⟨Z1493,(R (R Z5213 u20 20) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3226 u94 94),(R Z7308 u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4753 u14 14) u78 78),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z5491,Z1808,Z1808⟩,⟨Z2688,(R (R Z6684 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3378,(R (R (R Z7558 u44 44) u88 88) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R (R Z7803 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u86 Z1052 86),(R Z4933 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2125,Z5853,Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z6972,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3880,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1363,(R (R Z5126 u14 14) u78 78),Z1363,Z1363⟩,⟨Z2348,(R (R Z6180 u82 82) u88 88),Z2348,Z2348⟩,⟨Z3108,(R (R Z7191 u82 82) u94 94),Z3108,Z3108⟩⟩,⟨⟨Z512,(R Z4248 u20 20),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5254 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4780 u20 20),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1880,(R Z5618 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2733 113),Z6738,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,(R Z7637 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R (R Z7846 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1130,(R Z5003 u102 102),Z1130,Z1130⟩,⟨Z2155,(R Z5974 u88 88),Z2155,Z2155⟩,⟨(R Z2991 u26 26),(R (R Z7022 u44 44) u108 108),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4040,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,(R (R (R Z5157 u14 14) u78 78) u102 102),Z1393,Z1393⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6222 u82 82),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3139 63),(R Z7230 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4524,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5285 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),Z6595,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3269 63),(R Z7506 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4840 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1931,(R Z5674 u102 102),Z1931,Z1931⟩,⟨(R Z2778 u22 22),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3517,Z7687,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z173,Z3773,Z173,Z173⟩,⟨(R (R Z1203 u20 20) u22 22),Z5052,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2187,Z6018,Z2187,Z2187⟩,⟨(R u90 Z3011 90),(R Z7083 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4130 u14 14) u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1432 90),(R (R Z5177 u14 14) u78 78),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2477 u44 44),(R Z6362 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3195,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z603,Z4672,Z603,Z603⟩,⟨(R u100 Z1753 100),Z5440,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2647,Z6660,Z2647,Z2647⟩,⟨Z3316,(R Z7525 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R Z940 u20 20),Z4884,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2006 104),Z5740,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6844,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3575,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38219 ok38219)
