import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 945847186716147748) (lf 57349)) (node (lf 1826967) (lf 954868679756480547) (lf 1826967) (lf 1826967)) (node (lf 133605361361107) (lf 1135007173199233078) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175177963) (lf 134155384815652) (lf 16175177963) (lf 16175177963))) (node (node (lf 92918464454791) (lf 3359055) (lf 111062083518506) (lf 92918464454791)) (node (lf 10994736881380117200906) (lf 11543904272) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 105565599039546) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415253) (lf 122608700391484) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892706439) (lf 3187075) (lf 1044953867785797692) (lf 13892706439)) (node (lf 136352328237224) (lf 16643981336) (lf 136352328237224) (lf 136352328237224)) (node (lf 778327) (lf 8265105228598277226574) (lf 778327) (lf 778327)) (node (lf 16712114393) (lf 76974940848136) (lf 16712114393) (lf 16712114393))) (node (node (lf 48929945329673) (lf 1134996726765027356) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821735768159698950) (lf 8265096193911231774748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 9396019212) (lf 7047274567) (lf 7047274567)) (node (lf 1827007) (lf 666609713080860684) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1335431) (lf 3244331) (lf 97860561813540) (lf 1335431)) (node (lf 12953329821) (lf 16912449571) (lf 12953329821) (lf 12953329821)) (node (lf 64327672045651) (lf 15033794656) (lf 64327672045651) (lf 64327672045651)) (node (lf 7449927727) (lf 1062940778773078054) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 3391835) (lf 14093533244) (lf 10403029131)) (node (lf 15839109290) (lf 8855364976076177129488) (lf 15839109290) (lf 15839109290)) (node (lf 66526426865689) (lf 113262583201856) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104933028053) (lf 972885278027612228) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422724115) (lf 878287698908119056) (lf 9003074065242245660740) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 6862945485923151052828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272225) (lf 9150593984532266614870) (lf 15101272225) (lf 15101272225)) (node (lf 16846315739) (lf 882780298319003656) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 100067102187574) (lf 10537361547) (lf 10537361547)) (node (lf 99740291233317385788735498) (lf 864785697729937448) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 1004396185324437524) (lf 66527500754985) (lf 66527500754985)) (node (lf 17249050817) (lf 118756651761676) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 115454895603748) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 981902379597906006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134704738771155) (lf 1135043457082949752) (lf 134704738771155) (lf 134704738771155)) (node (lf 13577380161132323242088) (lf 14966882372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206980094371930116) (lf 3195235) (lf 129755660517446) (lf 1206980094371930116)) (node (lf 1466419) (lf 1116985074618007576) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 9298276011418640646208) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986667575) (lf 1062972120894373958) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496389) (lf 107214061027352) (lf 15944596496389) (lf 15944596496389)) (node (lf 1441187619047702560) (lf 95667980976156) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925351) (lf 860264503768612872) (lf 1925351) (lf 1925351)) (node (lf 114852675792889672121417788) (lf 118756383326216) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 13087653934) (lf 51131384569877) (lf 51131384569877)) (node (lf 129755929673868) (lf 9297996775047603634216) (lf 129755929673868) (lf 129755929673868)) (node (lf 9150666052579048063144) (lf 972858889748545556) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3318163) (lf 972858889278357524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 127554489745446) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 702640708586242064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48934106587207) (lf 138550143057966) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896947) (lf 15838576703) (lf 7986896947) (lf 7986896947))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 16375513180) (lf 6346382602072256233604)) (node (lf 11437512784544503578646) (lf 864793387331960856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725987057755) (lf 131955757547606) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515496) (lf 1062964968028889170) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910035) (lf 878297595318222876) (lf 1677910035) (lf 1677910035)) (node (lf 1459221260487139394) (lf 8265006121918684200988) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852630117) (lf 1004411577682149384) (lf 7852630117) (lf 7852630117)) (node (lf 909375) (lf 8560172030501967134728) (lf 909375) (lf 909375))) (node (node (lf 221199) (lf 1135014320695902262) (lf 221199) (lf 221199)) (node (lf 1974497) (lf 8265123222106065813544) (lf 1974497) (lf 1974497)) (node (lf 15906726059) (lf 12818284580) (lf 15906726059) (lf 15906726059)) (node (lf 3277077) (lf 134150351650836) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 90119) (lf 3522847) (lf 11408850980) (lf 90119)) (node (lf 1318945) (lf 14228414548) (lf 1318945) (lf 1318945)) (node (lf 133605092909203) (lf 1116994973712973882) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980517101) (lf 882796792805621798) (lf 16980517101) (lf 16980517101))) (node (node (lf 756683911430455428) (lf 3227987) (lf 1098971775352143914) (lf 756683911430455428)) (node (lf 102815948431499) (lf 1135001673762045968) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798002144061571222) (lf 119859250413626) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936103172250681444) (lf 122610042732604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9346855575561) (lf 3416479) (lf 9002920942854914785348) (lf 9346855575561)) (node (lf 67623924949035) (lf 1008923970718318616) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 8855446074954330406990) (lf 1827031) (lf 1827031)) (node (lf 16712016089) (lf 630578720796672008) (lf 16712016089) (lf 16712016089))) (node (node (lf 10330573011789929414664) (lf 878304193193394216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1035945575865442498) (lf 8043744272225569259548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577798375) (lf 909804096918732812) (lf 16577798375) (lf 16577798375)) (node (lf 8658067569) (lf 8707529812508821061644) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3440943) (lf 127550328635428) (lf 1597579)) (node (lf 15101075617) (lf 963883580894396494) (lf 15101075617) (lf 15101075617)) (node (lf 64327135158293) (lf 1008919577772163150) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194319) (lf 14966669354) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3277149) (lf 15838576700) (lf 13624270987)) (node (lf 1433647) (lf 837755296490422296) (lf 1433647) (lf 1433647)) (node (lf 136903762043093) (lf 123158187999296) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712114389) (lf 1044942872669577284) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570453523) (lf 878301992559493136) (lf 972892974407680082) (lf 5570453523)) (node (lf 68723839311901) (lf 9150341751067296202780) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 9298276025712291807322) (lf 942181) (lf 942181)) (node (lf 16846119099) (lf 1062924286098178056) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 116559776604244) (lf 14698111123) (lf 14698111123)) (node (lf 14698504331) (lf 1008900885806055464) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960349040680) (lf 801722103908155412) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17248952545) (lf 134149814779916) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 1098997064119549988) (lf 10000343173)) (node (lf 30239724199943) (lf 1135024764781297750) (lf 30239724199943) (lf 30239724199943)) (node (lf 134704470319253) (lf 105564793733166) (lf 134704470319253) (lf 134704470319253)) (node (lf 1657395039200706664) (lf 13557555274) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95118293049483) (lf 3342691) (lf 129755928952906) (lf 95118293049483)) (node (lf 16308953267) (lf 105564659515416) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 123159127523406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 972888576562495562) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981044251920580612) (lf 1335320) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441222253865320480) (lf 8855220867485170778140) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990891) (lf 74773166325768) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975724) (lf 134149546344456) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127663781805736280076) (lf 1080971124630487086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 61028197523471) (lf 9298023796645367906344) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117024664621449384) (lf 1044916484390510612) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293449) (lf 747678906030800916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 972868784883204134) (lf 13355835527)) (node (lf 22542605918217) (lf 6198808649475800924176) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426781003847) (lf 8855446057362144362542) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 16375513183) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 3195253) (lf 882803388063383602) (lf 5301739535)) (node (lf 12282290327) (lf 1116994970222805016) (lf 12282290327) (lf 12282290327)) (node (lf 68725718605853) (lf 131956025983066) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710125199448) (lf 122610042765400) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 5838659603) (lf 878304192388087836) (lf 5838659603) (lf 5838659603)) (node (lf 11953940565910645915652) (lf 113260167282716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564517) (lf 74772965220360) (lf 7852564517) (lf 7852564517)) (node (lf 2105583) (lf 8707754990291166740488) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 954865386523361338) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728595) (lf 864786797510000686) (lf 1728595) (lf 1728595)) (node (lf 16846250155) (lf 122608834625572) (lf 16846250155) (lf 16846250155)) (node (lf 3408153) (lf 945837291111677972) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 13288128548) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 14631329882) (lf 6509830173) (lf 6509830173)) (node (lf 8929206032956583854226) (lf 1008911881190768704) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104127590573) (lf 1004413778718703654) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1138699) (lf 3359063) (lf 115460666966066) (lf 1138699)) (node (lf 129204361715851) (lf 105562780467216) (lf 129204361715851) (lf 129204361715851)) (node (lf 53332287348821) (lf 138550948364346) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724936103172250566740) (lf 129757338239036) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1224996691971784716) (lf 3408255) (lf 972885277826285636) (lf 1224996691971784716)) (node (lf 102816351084699) (lf 1117012562409111576) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555800609) (lf 8265105231896812109908) (lf 53332555800609) (lf 53332555800609)) (node (lf 8389615723) (lf 666607515668217864) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378259) (lf 13087604776) (lf 1946378259) (lf 1946378259)) (node (lf 8486466157489704943750) (lf 8855446047466539712540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1004421473555382284) (lf 16040911015) (lf 16040911015)) (node (lf 8658034785) (lf 1062926485121433612) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3309875) (lf 945863679390810148) (lf 1089541)) (node (lf 352291) (lf 1080977173353726030) (lf 352291) (lf 352291)) (node (lf 64327403610181) (lf 1117009267364134996) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040911055) (lf 1004421475568648234) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 115461874925636) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 981870486713761816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159866687700) (lf 8265069192104676802624) (lf 123159866687700) (lf 123159866687700)) (node (lf 9298276040563618513108) (lf 909835982755938374) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013723795) (lf 954870333050617872) (lf 1098997064119582808) (lf 12013723795)) (node (lf 516155) (lf 11544002588) (lf 516155) (lf 516155)) (node (lf 876579) (lf 9298276037806919712880) (lf 876579) (lf 876579)) (node (lf 70926889492573) (lf 747672311108517896) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043618171440365453450) (lf 119859855065178) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1941707) (lf 95668786282536) (lf 1941707) (lf 1941707)) (node (lf 136905372803303) (lf 882786897200971796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 8707809035685718540300) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 1062977062656868388) (lf 13221666949)) (node (lf 100617059377319) (lf 1117012567442522202) (lf 100617059377319) (lf 100617059377319)) (node (lf 134704470204565) (lf 9298023799943902789678) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177961) (lf 14497079384) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940485) (lf 3244397) (lf 129756465823826) (lf 9731940485)) (node (lf 1466517) (lf 131952938975256) (lf 1466517) (lf 1466517)) (node (lf 138003407855771) (lf 117661971955796) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577650871) (lf 1044946171204460618) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 117658683621400) (lf 117108525670547) (lf 117108525670547)) (node (lf 581699) (lf 102265050841116) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 12818907144) (lf 1990819) (lf 1990819)) (node (lf 139105000128748) (lf 882780298319200264) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 720662262378037388) (lf 837769597188259894) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16040714439) (lf 119858042454056) (lf 16040714439) (lf 16040714439)) (node (lf 7315742763) (lf 91265840758820) (lf 7315742763) (lf 7315742763)) (node (lf 3293453) (lf 107762072190996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 8707745999584586399782) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 85771570872336) (lf 11342766217) (lf 11342766217)) (node (lf 103367511432038939215151126) (lf 8855301946572114755638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 3342709) (lf 107758314094652) (lf 5301985295)) (node (lf 1499305) (lf 1116998268757737496) (lf 1499305) (lf 1499305)) (node (lf 68725718556701) (lf 136354475212896) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905775456473) (lf 127550328922204) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159239) (lf 954852741669879836) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 123155772080156) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1062924286098661384) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 8560235080896750436360) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 1008913531397734458) (lf 1564833) (lf 1564833)) (node (lf 102158438020456222141603906) (lf 981880387821846574) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727060930667) (lf 122609640030244) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522841) (lf 882786896999645204) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 753700) (lf 1335429)) (node (lf 4362346513) (lf 16107044931) (lf 4362346513) (lf 4362346513)) (node (lf 48933972369477) (lf 13825835086) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 91265841201190) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3539287) (lf 129754318340146) (lf 2885902347)) (node (lf 8633913990596238000266) (lf 123154966773776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53332287348761) (lf 9150566947541339553850) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664576213) (lf 909834883244310596) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731940489) (lf 107213658325027) (lf 1044942872669552708) (lf 9731940489)) (node (lf 855786745484361882) (lf 1117024657037197336) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106390194929471084095537184) (lf 9298140914424935563348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599027) (lf 8707529810309797806088) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107127819) (lf 1080971124227833896) (lf 6107127819) (lf 6107127819)) (node (lf 12175328519692063694914) (lf 9298275991627431346204) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9076870068535266164902) (lf 1062926485121916940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657838145) (lf 107761535320076) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 1062957271447273508) (lf 4630585349)) (node (lf 1466531) (lf 981901280086278228) (lf 1466531) (lf 1466531)) (node (lf 51132995510293) (lf 1135026964408533082) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974385) (lf 1564732) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 129755526299716) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 94569274605592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136354476007636) (lf 9298140903429819285568) (lf 136354476007636) (lf 136354476007636)) (node (lf 8121147447) (lf 108858027245638) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 1116999919636250640) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 1080958479038808092) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 122608700391487) (lf 1925349) (lf 1925349)) (node (lf 68726792364093) (lf 9127297032) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129505521685) (lf 138550009159804) (lf 51129505521685) (lf 51129505521685)) (node (lf 1941701) (lf 7084387486198430908456) (lf 1941701) (lf 1941701)) (node (lf 132506789388457) (lf 909808494965243924) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227907) (lf 9932406804) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 11140562982) (lf 4764803079)) (node (lf 100617059360903) (lf 1135030264486920288) (lf 100617059360903) (lf 100617059360903)) (node (lf 9002984002601856041108) (lf 119858445107246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 778332) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 3285391) (lf 129756868477016) (lf 95118293049477)) (node (lf 16376021140) (lf 11677319192) (lf 16376021140) (lf 16376021140)) (node (lf 1126021967331868826) (lf 136353669906516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 66528440295513) (lf 1004421478253002834) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14295474325) (lf 131954482479128) (lf 14295474325) (lf 14295474325)) (node (lf 1630403) (lf 9150422815860589019164) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 122604673794056) (lf 7315726437) (lf 7315726437)) (node (lf 1056863) (lf 1062924286098374664) (lf 1056863) (lf 1056863))) (node (node (lf 87971467526284) (lf 954870335600754742) (lf 87971467526284) (lf 87971467526284)) (node (lf 1974479) (lf 138549740404776) (lf 1974479) (lf 1974479)) (node (lf 7181262891) (lf 1564708) (lf 7181262891) (lf 7181262891)) (node (lf 3490065) (lf 118757188632596) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 1098969576328888358) (lf 22541666230281)) (node (lf 127554691580040) (lf 7822176171160722800656) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311441748119) (lf 131953610063926) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 97862910967858) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 3449251) (lf 972886377069330492) (lf 13892722831)) (node (lf 1581225) (lf 14362001432) (lf 1581225) (lf 1581225)) (node (lf 12839492372788973043740) (lf 138555109113976) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956283609) (lf 1062977062656868447) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13745439023113) (lf 981891931620196380) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027736550504854511682) (lf 7896134290838605381660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1099008067021611204) (lf 76972189581324) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2023647) (lf 1044909887320719368) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 1135009371618508858) (lf 1564827) (lf 1564827)) (node (lf 102158438020456222074355730) (lf 12215222326) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1639378441600868458) (lf 14966030372) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3473693) (lf 1098959680724238356) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 91265639432228) (lf 90117)) (node (lf 1564815) (lf 954868679756505152) (lf 1564815) (lf 1564815)) (node (lf 120410819158163) (lf 864793394579767354) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980484331) (lf 12819152934) (lf 16980484331) (lf 16980484331))) (node (node (lf 92918464454789) (lf 3490127) (lf 118758665027626) (lf 92918464454789)) (node (lf 102816082665643) (lf 927836090902626320) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804116164759) (lf 7822284280641524072506) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867093) (lf 122608834625596) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892968591) (lf 3219847) (lf 1098997064119550012) (lf 13892968591)) (node (lf 1531963) (lf 16912449560) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 9150548944137946316878) (lf 778319) (lf 778319)) (node (lf 141303956185305) (lf 630578718649188360) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330320810210796666888) (lf 1135014318951071772) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 127008023109831) (lf 8855392004271011168284) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 14966423564) (lf 7047274535) (lf 7047274535)) (node (lf 9445859000902036996286) (lf 81373255860236) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597575) (lf 3309867) (lf 107756703416356) (lf 1597575)) (node (lf 15100813469) (lf 16912449603) (lf 15100813469) (lf 15100813469)) (node (lf 51132995624981) (lf 16107536496) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449731119) (lf 1062972118746890278) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3490139) (lf 14496235580) (lf 11476770955)) (node (lf 129753983303820) (lf 756690501989793816) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769369) (lf 116561118134336) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980582645) (lf 1004421477313478724) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570207763) (lf 878294295977984016) (lf 972886377337913414) (lf 5570207763)) (node (lf 35738222026781) (lf 7084306414808068325404) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564909216) (lf 9298167937122211463254) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 16846315707) (lf 891787497707962376) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 107214598930486) (lf 12550643867) (lf 12550643867)) (node (lf 14698537163) (lf 11544100904) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642341) (lf 12819005460) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018097) (lf 9395994636) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 1098993765584617508) (lf 4630683653)) (node (lf 1315106069256880132) (lf 1008923977362178134) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119311307530389) (lf 7084369475098456277038) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662171752) (lf 13289119814) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720907) (lf 3228003) (lf 115462277578826) (lf 86321394720907)) (node (lf 11289920813158002606098) (lf 95669054717976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 50033349713947) (lf 116562057658446) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130803) (lf 1099000917913403462) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 107214597963800) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441222253865320508) (lf 7600842270470639566876) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1990887) (lf 630578720997998600) (lf 1990887) (lf 1990887)) (node (lf 114852675792886373586534460) (lf 9127559176) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569869) (lf 927848737299611694) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695823) (lf 105564391079976) (lf 1695823) (lf 1695823)) (node (lf 1080992019110461608) (lf 1004421474092253204) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326211) (lf 81370034765844) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 129753513033766) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 864770297587499024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48934106587159) (lf 9150512897748741242926) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255332435) (lf 15839256684) (lf 8255332435) (lf 8255332435))) (node (node (lf 1171471) (lf 3506545) (lf 129757942218856) (lf 1171471)) (node (lf 11437512784544503480342) (lf 12482723864) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332555816989) (lf 136353804124246) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259515480) (lf 1062972121699680338) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3691192343) (lf 819744752848519196) (lf 3691192343) (lf 3691192343)) (node (lf 1459212463387459588) (lf 8855301932278463594524) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315693637) (lf 909801897895477256) (lf 7315693637) (lf 7315693637)) (node (lf 115457138689183988937637950) (lf 9002893888271801679880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 12483584058) (lf 778267) (lf 778267)) (node (lf 1843345) (lf 8855446054063609479208) (lf 1843345) (lf 1843345)) (node (lf 16040943819) (lf 107758515421220) (lf 16040943819) (lf 16040943819)) (node (lf 3293461) (lf 882786895388966932) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3178789) (lf 11945787428) (lf 155655)) (node (lf 2214830105) (lf 14228676692) (lf 2214830105) (lf 2214830105)) (node (lf 8929206034056162730178) (lf 1135009372222488634) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104396091565) (lf 1004410480183771174) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 92368171745412) (lf 3277139) (lf 11945869362) (lf 92368171745412)) (node (lf 129205167038635) (lf 95667175669776) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061472918) (lf 123157785346106) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724936103172250681428) (lf 6376095804) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 18143082815497) (lf 3539325) (lf 7969939303522319876164) (lf 18143082815497)) (node (lf 67623924883483) (lf 1117010363385823256) (lf 67623924883483) (lf 67623924883483)) (node (lf 1827023) (lf 9150593980134220103758) (lf 1827023) (lf 1827023)) (node (lf 9445854497302812360920) (lf 8707493781512778776584) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573015638421454856) (lf 11274616867) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 963883583311200390) (lf 8265123215508996046876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257863) (lf 1004413776973873164) (lf 15638257863) (lf 15638257863)) (node (lf 8658067553) (lf 9395535884) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3522863) (lf 129749620326436) (lf 1335443)) (node (lf 1008911880453062800) (lf 963883583041880142) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 51133264076869) (lf 981901278542774356) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194287) (lf 882798991828877354) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3293533) (lf 16375513148) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 864776894657298456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136904298930391) (lf 131954281152576) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549861) (lf 1062957271447494724) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 10939924496) (lf 9002984000946279481426) (lf 10134659219)) (node (lf 1423172670715281436) (lf 9297915703657241051164) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 876647) (lf 9150666047623862812768) (lf 876647) (lf 876647)) (node (lf 9298289549712696230074) (lf 1098953083654012936) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 117659288232022) (lf 12550627467) (lf 12550627467)) (node (lf 129207314800843) (lf 1116987276863143976) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196222757368004648) (lf 1004400583371014164) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17248952513) (lf 882782497342455820) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3326269) (lf 127550328897572) (lf 13221568645)) (node (lf 56628540203047) (lf 1135024766928781398) (lf 56628540203047) (lf 56628540203047)) (node (lf 134704738771141) (lf 7822284274044454305838) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 14094426194) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246859) (lf 3178857) (lf 134153975529546) (lf 10537246859)) (node (lf 12550824083) (lf 1409048) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 131955220676686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 1004421477716131914) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 1597464) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140750441922720) (lf 9150368772665060474908) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925315) (lf 122604673597448) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975724) (lf 7748434226463977652232) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86322065875085) (lf 1116988373152940067) (lf 86322065875085) (lf 86322065875085)) (node (lf 12322920488879339945998) (lf 113260972589096) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1925227) (lf 1062930883168428052) (lf 1925227) (lf 1925227)) (node (lf 3326217) (lf 7453232284685629177876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 1044926379994873894) (lf 11208417415)) (node (lf 57727112241189) (lf 6420169578360718196752) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834326425623) (lf 9150593962542034059310) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846332147) (lf 16376389748) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239499) (lf 3228021) (lf 1098976173398655026) (lf 3154239499)) (node (lf 16577388711) (lf 1135009369000722456) (lf 16577388711) (lf 16577388711)) (node (lf 68725987057749) (lf 136354072559706) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554793) (lf 1044953867785855064) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 10940022812) (lf 5838921751) (lf 5838921751)) (node (lf 15369674949) (lf 116558702215196) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 74773166784520) (lf 6778560549) (lf 6778560549)) (node (lf 2105567) (lf 909801897694150664) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 963872585778118714) (lf 1319067) (lf 1319067)) (node (lf 50033618231379) (lf 11678351406) (lf 50033618231379) (lf 50033618231379)) (node (lf 15772246187) (lf 111057050353700) (lf 15772246187) (lf 15772246187)) (node (lf 3424537) (lf 81370034962452) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 13556596772) (lf 1106053)) (node (lf 2214797329) (lf 15033720928) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056095482002) (lf 1080969475228827712) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 15906676909) (lf 1004418176765280294) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885787659) (lf 3408215) (lf 118759201898546) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 8265006115321614434320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526426882133) (lf 8265069188806141919290) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028083) (lf 134155384815676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784712) (lf 3441023) (lf 8560262135479863541828) (lf 1224996691971784712)) (node (lf 138001260109995) (lf 1135026961187029016) (lf 138001260109995) (lf 138001260109995)) (node (lf 70925010313249) (lf 9150548947436481200212) (lf 70925010313249) (lf 70925010313249)) (node (lf 8389615707) (lf 7231790284410349322248) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 963877533915988008) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 9150593952646429409308) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 76972190040076) (lf 16577781959) (lf 16577781959)) (node (lf 8658034753) (lf 91268860657676) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3326259) (lf 972885277557686308) (lf 872488965)) (node (lf 417827) (lf 1117005970372755534) (lf 417827) (lf 417827)) (node (lf 48933972254741) (lf 1135023665873649748) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 1099000916034355242) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3408225) (lf 118760409858116) (lf 1155085)) (node (lf 96218744414351) (lf 1008892084880637976) (lf 96218744414351) (lf 96218744414351)) (node (lf 1117015867454570708) (lf 8855365002464456196160) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2023543) (lf 1004413780866187334) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 9003056061838852423768) (lf 14161207443)) (node (lf 516151) (lf 954857689472204828) (lf 516151) (lf 516151)) (node (lf 942115) (lf 122605479125012) (lf 942115) (lf 942115)) (node (lf 68727329366109) (lf 8707610875103090622472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 131954482970736) (lf 1286173) (lf 1286173)) (node (lf 1663117) (lf 100066832859176) (lf 1663117) (lf 1663117)) (node (lf 132506789404841) (lf 1004410478975811604) (lf 132506789404841) (lf 132506789404841)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882786900221427845) (lf 3440961) (lf 1099005860212703268) (lf 882786900221427845)) (node (lf 96218610196615) (lf 1135026965952036954) (lf 96218610196615) (lf 96218610196615)) (node (lf 1098997070630109380) (lf 113261375242286) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248952557) (lf 14496292952) (lf 17248952557) (lf 17248952557))) (node (node (lf 95118293082253) (lf 3260781) (lf 134154512400466) (lf 95118293082253)) (node (lf 2007219) (lf 136350985551896) (lf 2007219) (lf 2007219)) (node (lf 138003407790235) (lf 119860995244116) (lf 138003407790235) (lf 138003407790235)) (node (lf 9150697582724241866934) (lf 1062960569982378058) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408787) (lf 117660831105048) (lf 14295408787) (lf 14295408787)) (node (lf 614467) (lf 7600896313666168111132) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 9127583752) (lf 1597603) (lf 1597603)) (node (lf 140754468897004) (lf 972852292208787464) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 87971467575444) (lf 878304194132918326) (lf 87971467575444) (lf 87971467575444)) (node (lf 13893165199) (lf 123156577386536) (lf 13893165199) (lf 13893165199)) (node (lf 7449960523) (lf 122606686879780) (lf 7449960523) (lf 7449960523)) (node (lf 3326221) (lf 108861583835156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3342663) (lf 909818390368567334) (lf 1122313)) (node (lf 15637749927) (lf 774711504548462608) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038939215052822) (lf 116560447045686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880243) (lf 1004413779524010034) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 3252619) (lf 1044942872669356092) (lf 9731956875)) (node (lf 2039991) (lf 1135012667535654936) (lf 2039991) (lf 2039991)) (node (lf 12839492374438441861204) (lf 138553498501216) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712130793) (lf 129749620613212) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642887) (lf 963859940924637212) (lf 14429642887) (lf 14429642887)) (node (lf 56630687948871) (lf 131951865233436) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 1062972116733624328) (lf 16443613413) (lf 16443613413)) (node (lf 2056415) (lf 8707809033486695284744) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 1080966176089964602) (lf 1826977) (lf 1826977)) (node (lf 102157552558725185994768402) (lf 1008901985586118702) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727060930661) (lf 118753631862820) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244315) (lf 7969939277134040809492) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 15570108452) (lf 1597573)) (node (lf 6509830161) (lf 16107724912) (lf 6509830161) (lf 6509830161)) (node (lf 64327403610195) (lf 14228488276) (lf 64327403610195) (lf 64327403610195)) (node (lf 7584211023) (lf 122606687322150) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033385995) (lf 3211609) (lf 134152364916786) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 131951059927056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526426882073) (lf 9150593969139103825978) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549875) (lf 1004413780731969604) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715081) (lf 107214061027363) (lf 1098986069003305028) (lf 10805715081)) (node (lf 1126004372998078634) (lf 1135039055815114776) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450695200) (lf 9150593983432754987092) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599019) (lf 9002677715489687502856) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 1116999921246863400) (lf 6107389979) (lf 6107389979)) (node (lf 12175256455500754599946) (lf 783720904437121064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1908841) (lf 81370236092436) (lf 1908841) (lf 1908841)) (node (lf 17249050873) (lf 108861046964236) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 1098986069003108388) (lf 1409392645)) (node (lf 1315073083908046852) (lf 1008922877850550356) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 64327672045589) (lf 1117015864433901664) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856946281) (lf 1826876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206973497100812292) (lf 3514795) (lf 134153572876356) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 11274616856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 8855446067257749012544) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986896983) (lf 122608834805830) (lf 7986896983) (lf 7986896983))) (node (node (lf 7748434236364146507923) (lf 85766403489816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 1116987276057837596) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 122608834625599) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419804) (lf 107761266884616) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129505521677) (lf 878301994572759086) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613965) (lf 102265856147496) (lf 1613965) (lf 1613965)) (node (lf 136904835899561) (lf 1004413777510744084) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260675) (lf 81367887282196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 107763280150566) (lf 4764917767)) (node (lf 127005875364007) (lf 1117024662070427760) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098995421161226388) (lf 123156980039726) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255348851) (lf 1826908) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537246853) (lf 3375473) (lf 134154915053656) (lf 10537246853)) (node (lf 1499191) (lf 954858784151683096) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 138552693194836) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 70926621122665) (lf 115455097012306) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14295408773) (lf 136352529055768) (lf 14295408773) (lf 14295408773)) (node (lf 1663171) (lf 105563585773596) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 882810539452432392) (lf 7852597349) (lf 7852597349)) (node (lf 1007735) (lf 7305793433487435923464) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 963877534855512118) (lf 270359) (lf 270359)) (node (lf 1695889) (lf 8265096200508301541416) (lf 1695889) (lf 1695889)) (node (lf 16040960235) (lf 778276) (lf 16040960235) (lf 16040960235)) (node (lf 3522833) (lf 9932865556) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9739988966106397196292) (lf 3260747) (lf 8707908129171172032550) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8264898028930557345808) (lf 1400875) (lf 1400875)) (node (lf 135804250415303) (lf 138550679928886) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 122607492628530) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 3473785) (lf 111056849027132) (lf 11745222795)) (node (lf 2040001) (lf 14630469656) (lf 2040001) (lf 2040001)) (node (lf 1826911) (lf 8043735292514105196622) (lf 1826911) (lf 1826911)) (node (lf 17249018101) (lf 1099008066416705644) (lf 17249018101) (lf 17249018101))) (node (node (lf 48929945346069) (lf 1008913529384468508) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027664488512300269574) (lf 8265069172313467502620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 1004393985764278284) (lf 1892455) (lf 1892455)) (node (lf 2023615) (lf 1062924286098636808) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 12885426211) (lf 1826971) (lf 1826971)) (node (lf 120410953392339) (lf 954863188104085558) (lf 120410953392339) (lf 120410953392339)) (node (lf 1639378441399517284) (lf 127550328922148) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3490077) (lf 11140382756) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 1062940778772611108) (lf 155653)) (node (lf 1826959) (lf 963875884313002048) (lf 1826959) (lf 1826959)) (node (lf 133605361377491) (lf 12483657786) (lf 133605361377491) (lf 133605361377491)) (node (lf 15906726061) (lf 14966636582) (lf 15906726061) (lf 15906726061))) (node (node (lf 756683911430455428) (lf 3162451) (lf 11409260586) (lf 756683911430455428)) (node (lf 96218878664843) (lf 954857688666898448) (lf 96218878664843) (lf 96218878664843)) (node (lf 9076798002144061571270) (lf 8855301948771138011194) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306045013) (lf 111057050353724) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 127550328897596) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 1008919572671741976) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 9298122896727891165262) (lf 1843423) (lf 1843423)) (node (lf 17249018089) (lf 7231754255613330292744) (lf 17249018089) (lf 17249018089))) (node (node (lf 84628054144109948558278664) (lf 878297596123529256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118211393151111) (lf 9150539909450900865052) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 882782499154460684) (lf 6912794663) (lf 6912794663)) (node (lf 2105473) (lf 7231790286609372577804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1204363) (lf 3326251) (lf 118753161871396) (lf 1204363)) (node (lf 12953329809) (lf 16913031292) (lf 12953329809) (lf 12953329809)) (node (lf 64327135158341) (lf 16644407416) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194347) (lf 1099000915765919782) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3178845) (lf 753724) (lf 13624254603)) (node (lf 129753983303820) (lf 94568469200920) (lf 129753983303820) (lf 129753983303820)) (node (lf 12691792317210438565912) (lf 117660629778496) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 136905641205973) (lf 107758515617860) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422773267) (lf 107213927612432) (lf 1098987168514932806) (lf 3422773267)) (node (lf 68723839311931) (lf 92369446043676) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 9150593986731289870426) (lf 843877) (lf 843877)) (node (lf 16846250203) (lf 74772964999176) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 1409187) (lf 14698127515) (lf 14698127515)) (node (lf 15772278987) (lf 954857690277511208) (lf 15772278987) (lf 15772278987)) (node (lf 62129454227497) (lf 9932890132) (lf 62129454227497) (lf 62129454227497)) (node (lf 17249018081) (lf 127552744914956) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3178813) (lf 118753430536228) (lf 4630814725)) (node (lf 1368103) (lf 1080981569252753494) (lf 1368103) (lf 1368103)) (node (lf 134704470319301) (lf 100067235512366) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657395039200723052) (lf 13288333382) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 95117487743115) (lf 3260771) (lf 118760812511306) (lf 95117487743115)) (node (lf 11289920815357025861650) (lf 100067101294616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694811) (lf 117661569302606) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130791) (lf 945866978798223434) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 107214866432024) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11806492703664705601568) (lf 7822203199355556839452) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 666607518017028104) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 127552476479496) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127537679366701088780) (lf 954870335063883822) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 61028197556295) (lf 7822284270745919422504) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117020816129425576) (lf 81370236551188) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3350935) (lf 1062930883167944724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 134151559610406) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 9663873040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 65426915254343) (lf 9150539919346505515054) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255332403) (lf 15838576735) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973575) (lf 3539313) (lf 134155988795496) (lf 1140973575)) (node (lf 12282388647) (lf 1008908577555300376) (lf 12282388647) (lf 12282388647)) (node (lf 68725718605909) (lf 138552827412566) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872496543863466164312) (lf 1099000918718709842) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5838675991) (lf 878301993364799516) (lf 5838675991) (lf 5838675991)) (node (lf 1459221259480481796) (lf 9150449837458353291292) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693605) (lf 972852292678778888) (lf 7315693605) (lf 7315693605)) (node (lf 2105595) (lf 7453376393276635529224) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 13087752250) (lf 188431) (lf 188431)) (node (lf 1974417) (lf 9150593959243499175976) (lf 1974417) (lf 1974417)) (node (lf 16040943787) (lf 122608700391460) (lf 16040943787) (lf 16040943787)) (node (lf 3326229) (lf 891794094777925652) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 491556) (lf 155659)) (node (lf 2214830097) (lf 14362894422) (lf 2214830097) (lf 2214830097)) (node (lf 8043744303020015894674) (lf 12886310976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177901) (lf 1004411579695415334) (lf 16175177901) (lf 16175177901))) (node (node (lf 92368641532038) (lf 3293523) (lf 107764085456946) (lf 92368641532038)) (node (lf 129204227498123) (lf 9297942718657935556624) (lf 129204227498123) (lf 129204227498123)) (node (lf 9076798001593970114710) (lf 131953878499386) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724918087124272316500) (lf 14966030396) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 945863680062013508) (lf 10035172900632860393480)) (node (lf 94905178124558541550665754) (lf 1135024762163740696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 9298167932724164952142) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 666607514057605128) (lf 2056315) (lf 2056315))) (node (node (lf 10330573015638421438472) (lf 11275624488) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1035941177349128326) (lf 9150566931048665137180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257831) (lf 945832893937762316) (lf 15638257831) (lf 15638257831)) (node (lf 8658067521) (lf 76969840771084) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3162419) (lf 134148203708452) (lf 1597587)) (node (lf 303139) (lf 981897981551394894) (lf 303139) (lf 303139)) (node (lf 64327672078421) (lf 1008922876307046484) (lf 64327672078421) (lf 64327672078421)) (node (lf 16040943823) (lf 1004410480452206634) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3342685) (lf 108864805060676) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 10469212184) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 136904298930389) (lf 136352327729216) (lf 136904298930389) (lf 136904298930389)) (node (lf 16980549845) (lf 1062972120760156228) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403094675) (lf 13087408144) (lf 1098993765584699474) (lf 10403094675)) (node (lf 1423205656064114716) (lf 819749700650844188) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 942183) (lf 9298240000213807661152) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 117660831809622) (lf 14698111115) (lf 14698111115)) (node (lf 8634058124478159274122) (lf 1135001675372658728) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860044840) (lf 81368088805396) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 17248821441) (lf 882782498953134092) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 129749620588580) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1008926176385433690) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311307415701) (lf 8855301942174068244526) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194349) (lf 14093639762) (lf 16175194349) (lf 16175194349))) (node (node (lf 11610988683) (lf 3211625) (lf 118761349382226) (lf 11610988683)) (node (lf 16308986035) (lf 116559775957016) (lf 16308986035) (lf 16308986035)) (node (lf 138003407855819) (lf 136353267253326) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781975) (lf 111057050501194) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187332) (lf 113262784528408) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1597507) (lf 100066027552796) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 747672311309844488) (lf 1925283) (lf 1925283)) (node (lf 140754468946164) (lf 8560090965708674318344) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 88521223348365) (lf 1116988373153112110) (lf 88521223348365) (lf 88521223348365)) (node (lf 12322920488879339913230) (lf 116559507521576) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255283307) (lf 1062972117538930708) (lf 8255283307) (lf 8255283307)) (node (lf 3178765) (lf 8707610881700160389140) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 1062940778772791334) (lf 13355901063)) (node (lf 57727112241161) (lf 6862891436130552741904) (lf 57727112241161) (lf 57727112241161)) (node (lf 103367511432038939215151174) (lf 9150666020136072118318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 882803389875388466) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 3277173) (lf 945863679390810172) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 12885426200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 138553095848026) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775554777) (lf 1062972122102333528) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282159251) (lf 13087506460) (lf 12282159251) (lf 12282159251)) (node (lf 14295801989) (lf 117658213859356) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 122604674056200) (lf 15906709733) (lf 15906709733)) (node (lf 2105535) (lf 8560199052099731406856) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 963877535123947578) (lf 1319063) (lf 1319063)) (node (lf 50033618214931) (lf 927837192293302318) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224444023324234301610) (lf 122609103093796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473689) (lf 7748515297854340235284) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 14093533220) (lf 1138821)) (node (lf 4362346521) (lf 15033983072) (lf 4362346521) (lf 4362346521)) (node (lf 1744981) (lf 1116998272247857216) (lf 1744981) (lf 1744981)) (node (lf 16980484269) (lf 972868785353195558) (lf 16980484269) (lf 16980484269))) (node (node (lf 5033271307) (lf 3424599) (lf 11946131506) (lf 5033271307)) (node (lf 8633913991695816810658) (lf 116557896908816) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48934106603545) (lf 9298086856935755857978) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905641320661) (lf 891820484734795844) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1224996691971768328) (lf 3506559) (lf 8707836088069808390212) (lf 1224996691971768328)) (node (lf 138001260109979) (lf 1117015860944044056) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695256) (lf 8265123246295321624660) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8389615675) (lf 7748299118475156291592) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 981891932425502760) (lf 6107144219) (lf 6107144219)) (node (lf 58829979639883) (lf 9298167905236374257692) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 122604942491660) (lf 16577781927) (lf 16577781927)) (node (lf 8657969249) (lf 97865930522636) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 107758314094628) (lf 1409359877)) (node (lf 1368227) (lf 1135020368882270286) (lf 1368227) (lf 1368227)) (node (lf 64327403610133) (lf 1008923975818674262) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040714415) (lf 12819251250) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559947) (lf 3440993) (lf 13154091076) (lf 15944059559947)) (node (lf 131403384971431) (lf 1116978477548142616) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354006221012) (lf 8855392024062220468288) (lf 136354006221012) (lf 136354006221012)) (node (lf 8121147507) (lf 1004418178912763974) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 1008913528579162128) (lf 1099005860212703324) (lf 12013756563)) (node (lf 516143) (lf 981879287236476956) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 122606687084582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366077) (lf 93467615510536) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025429) (lf 136350985904248) (lf 33537051025429) (lf 33537051025429)) (node (lf 15906463941) (lf 7822239234749645635624) (lf 15906463941) (lf 15906463941)) (node (lf 136904835915945) (lf 891794096455729172) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195139) (lf 9003074034455920082956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3473729) (lf 1099008059235991588) (lf 1105927)) (node (lf 127005338443943) (lf 1080987068958376032) (lf 127005338443943) (lf 127005338443943)) (node (lf 972894631594852500) (lf 116559910174766) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17248952553) (lf 14967046232) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537279629) (lf 3309933) (lf 14496268376) (lf 10537279629)) (node (lf 16443138197) (lf 138550008840216) (lf 16443138197) (lf 16443138197)) (node (lf 1126021967331868874) (lf 123159530176596) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2039929) (lf 1062972121162809418) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 119859854393368) (lf 10537312389) (lf 10537312389)) (node (lf 680003) (lf 7822257242551085383708) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 14966390792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056887) (lf 74772965195784) (lf 1056887) (lf 1056887))) (node (node (lf 87971467575436) (lf 12215148598) (lf 87971467575436) (lf 87971467575436)) (node (lf 8781650092016033906830) (lf 131952670539816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255266891) (lf 122606955348004) (lf 8255266891) (lf 8255266891)) (node (lf 3375377) (lf 111060607123476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 1044926379995136038) (lf 13745036271623)) (node (lf 128104447402121) (lf 6715371526736136437776) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311441748167) (lf 117659958689846) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315731) (lf 1004418177570586674) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 3375481) (lf 1062957271447273532) (lf 9731956871)) (node (lf 12953510057) (lf 13825064984) (lf 12953510057) (lf 12953510057)) (node (lf 12839366271999406669852) (lf 136355548954736) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16712130777) (lf 134148203970623) (lf 16712130777) (lf 16712130777))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 14429905047) (lf 14429905047)) (node (lf 47834057990151) (lf 136349911810076) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 1099000913752653832) (lf 15906676933) (lf 15906676933)) (node (lf 2056383) (lf 9002956938666584981512) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 1080971125435793466) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 1116988376643207214) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13429788193594314408036) (lf 122610042732580) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375389) (lf 945837291782946836) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 15838576676) (lf 1138823)) (node (lf 6510092321) (lf 16644333688) (lf 6510092321) (lf 6510092321)) (node (lf 48933972369429) (lf 14362706006) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584210991) (lf 1044926379995160614) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3342681) (lf 13153894460) (lf 5033517067)) (node (lf 130303739125901) (lf 136349106503696) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769429) (lf 9298239979323086733370) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443662549) (lf 945863680263340100) (lf 16443662549) (lf 16443662549))) (node (node (lf 720655664502898824) (lf 131954482479139) (lf 8707908145663846449220) (lf 720655664502898824)) (node (lf 1126004372998078618) (lf 1135043453861691416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450662432) (lf 9298167936022699835476) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980599003) (lf 9127100424) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957988797898440714) (lf 1135014319756378152) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12175328513094792527882) (lf 819749701456150568) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642343) (lf 747678908379611156) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050865) (lf 111060070252556) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 909835981346619428) (lf 2483134469)) (node (lf 1315106069458231330) (lf 1117009268907638868) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 64327135043605) (lf 1135030262943416416) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186217) (lf 13154902084) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206980094371930122) (lf 3539297) (lf 118760544075846) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 954855485616750616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978123) (lf 9150593972437638709312) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986896951) (lf 1044943972181205062) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 107212852920344) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 1135001674567352348) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 122609640030271) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658419772) (lf 111059801817096) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 878304193596047406) (lf 33537050976269) (lf 33537050976269)) (node (lf 1941645) (lf 7822257249148155150376) (lf 1941645) (lf 1941645)) (node (lf 136905372803241) (lf 945837291984273428) (lf 136905372803241) (lf 136905372803241)) (node (lf 3285391) (lf 882786895388770324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 118758396592166) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 1135039060579942512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1098997070629994644) (lf 131953073193006) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7852679251) (lf 15570821224) (lf 7852679251) (lf 7852679251))) (node (node (lf 11610988677) (lf 3441009) (lf 15570108508) (lf 11610988677)) (node (lf 30239992635415) (lf 1116988373152940056) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 119861129461846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077785) (lf 122609640112210) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 954848892909928580) (lf 138551552344088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1728707) (lf 7822284264148849655836) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 882780300131205128) (lf 7047258181) (lf 7047258181)) (node (lf 1007711) (lf 7748515291257270468616) (lf 1007711) (lf 1007711))) (node (node (lf 270351) (lf 981891933365026870) (lf 270351) (lf 270351)) (node (lf 16175079631) (lf 9150539916047970631720) (lf 16175079631) (lf 16175079631)) (node (lf 16846266603) (lf 1826852) (lf 16846266603) (lf 16846266603)) (node (lf 3178773) (lf 127553281785876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 11408998442) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 837764098355052560) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441649815) (lf 9298167919530025418806) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 1099000916571226162) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 3506553) (lf 115454895603772) (lf 13892706443)) (node (lf 2039977) (lf 15033171992) (lf 2039977) (lf 2039977)) (node (lf 794719) (lf 8265096221399022469198) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 5460866824533992112136) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 48929945346057) (lf 1080971123422527516) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736546106338197510) (lf 9298086840443081441308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 9395757068) (lf 7449944167) (lf 7449944167)) (node (lf 1958111) (lf 1098953083654471688) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 12885450816) (lf 1237135) (lf 1237135)) (node (lf 133605092925651) (lf 1008906383632629814) (lf 133605092925651) (lf 133605092925651)) (node (lf 1639378441600868452) (lf 129749620613156) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3522845) (lf 91263491948580) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 1098969576328445988) (lf 286725)) (node (lf 8191210140627507527822) (lf 13826023502) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410953375891) (lf 1008908582655885370) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175177957) (lf 1004400584578973734) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174032212100) (lf 3195219) (lf 134151828045866) (lf 79174032212100)) (node (lf 129204361732267) (lf 1116987275252531216) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191327264458147414166) (lf 9150449853951027707962) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676557187077582389332) (lf 122609640030268) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 3391869) (lf 134148203970620) (lf 1187857)) (node (lf 32439015923739) (lf 1117005965339246616) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 8265123242996786741326) (lf 1827035) (lf 1827035)) (node (lf 17249018073) (lf 7748263089678137262088) (lf 17249018073) (lf 17249018073))) (node (node (lf 10330573015638421454868) (lf 878301994170105896) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 127008023044231) (lf 9298113862040845713436) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1004411577950584844) (lf 16040927463) (lf 16040927463)) (node (lf 8658067577) (lf 7969660049559096819724) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3359023) (lf 6174507044) (lf 1335435)) (node (lf 15100813457) (lf 954876383787122766) (lf 15100813457) (lf 15100813457)) (node (lf 46734814781461) (lf 16912842876) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 12819185706) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3244381) (lf 15570108476) (lf 11476787339)) (node (lf 15839109260) (lf 783712100156669976) (lf 15839109260) (lf 15839109260)) (node (lf 123709622509781) (lf 119859653066816) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712114405) (lf 122608700588100) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 878297594512916496) (lf 1098989367538188362) (lf 5570256915)) (node (lf 68723570860061) (lf 8264898035527627112476) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 9298167939321234718810) (lf 876645) (lf 876645)) (node (lf 16846250171) (lf 1044909887320260616) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1597612) (lf 12550627475) (lf 12550627475)) (node (lf 15772377291) (lf 963864889532268584) (lf 15772377291) (lf 15772377291)) (node (lf 66528037642281) (lf 14966489108) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018049) (lf 129751768203276) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3244349) (lf 1062968266563715108) (lf 9463472261)) (node (lf 30239724216359) (lf 1117010368419266646) (lf 30239724216359) (lf 30239724216359)) (node (lf 117112149942421) (lf 102266258800686) (lf 117112149942421) (lf 117112149942421)) (node (lf 1657395039200723048) (lf 14966898758) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731940491) (lf 3309923) (lf 13556744266) (lf 9731940491)) (node (lf 12550856883) (lf 102266124582936) (lf 12550856883) (lf 12550856883)) (node (lf 104575551798932480008470554) (lf 119860592590926) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187346) (lf 286744) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11806492703664705601568) (lf 8043564128240474112028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 1004384089891045384) (lf 1892515) (lf 1892515)) (node (lf 141304224719085) (lf 129751499767816) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 1008913530592428078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 43435743043599) (lf 8265006128515753967656) (lf 43435743043599) (lf 43435743043599)) (node (lf 1117024664621465768) (lf 122605479362580) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3211529) (lf 91269397528596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 882796790993616934) (lf 11208351879)) (node (lf 1384489) (lf 1008885487810838544) (lf 1384489) (lf 1384489)) (node (lf 48934106488855) (lf 9150566940944269787182) (lf 48934106488855) (lf 48934106488855)) (node (lf 7718199347) (lf 16376127604) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 3178869) (lf 134156257230956) (lf 3154255887)) (node (lf 12282388631) (lf 1080966172666970136) (lf 12282388631) (lf 12282388631)) (node (lf 51133398294557) (lf 123159932829786) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872528070710259417176) (lf 118753631895640) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3691175955) (lf 837759151358033948) (lf 3691175955) (lf 3691175955)) (node (lf 11953940565910645915652) (lf 9298023790048298139676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 1004421473286946824) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 891787499184635912) (lf 2105591) (lf 2105591))) (node (node (lf 778255) (lf 927848738104918074) (lf 778255) (lf 778255)) (node (lf 131956429406352) (lf 9150666016837537234984) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846250187) (lf 108858027065380) (lf 16846250187) (lf 16846250187)) (node (lf 3375385) (lf 909808493555843092) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 13153894436) (lf 286739)) (node (lf 4362346525) (lf 14631067738) (lf 4362346525) (lf 4362346525)) (node (lf 8929188018558074372242) (lf 954868685662224448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980484325) (lf 909818390569893926) (lf 16980484325) (lf 16980484325))) (node (node (lf 92368641532036) (lf 3342675) (lf 111062620389426) (lf 92368641532036)) (node (lf 102816082649227) (lf 102264245534736) (lf 102816082649227) (lf 102816082649227)) (node (lf 1777753) (lf 136351925076026) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 129749620613180) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 9002956971651933814852) (lf 1224988445433233416)) (node (lf 94905178124558541550600218) (lf 1008926169741606936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 70925010313305) (lf 8043744303011894837332) (lf 70925010313305) (lf 70925010313305)) (node (lf 8389615731) (lf 81372987424776) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 11274838056) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 9298140883638609985564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 972854491702034444) (lf 16040911047) (lf 16040911047)) (node (lf 8658034801) (lf 1044912086343516172) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 891820483057057828) (lf 7158066364012550996100)) (node (lf 319523) (lf 1008919579315667022) (lf 319523) (lf 319523)) (node (lf 51133264076821) (lf 1080980470345105492) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040943791) (lf 1004411579963850794) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3318163) (lf 111063828348996) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 954848888546885656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1117015867454570708) (lf 138551351017536) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16443547861) (lf 1099000917779185732) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161191059) (lf 927848735286345744) (lf 1044953867785830488) (lf 14161191059)) (node (lf 532543) (lf 864785696924631068) (lf 532543) (lf 532543)) (node (lf 942187) (lf 9298276029010826690656) (lf 942187) (lf 942187)) (node (lf 68727732084845) (lf 747672308961034248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 119858311487578) (lf 14698373275) (lf 14698373275)) (node (lf 1663173) (lf 7084333443002902364200) (lf 1663173) (lf 1663173)) (node (lf 13282196226605860028456) (lf 81370236289044) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 9482761497348356702400) (lf 9002920912068589207564) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 134148203970596) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 1080983770423492698) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134704738771093) (lf 9150449847353957941294) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194345) (lf 14966997074) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321394720901) (lf 3178861) (lf 14093615186) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 123156845821976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 138552290541646) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 122609103241290) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 116561319460888) (lf 10537312403) (lf 10537312403)) (node (lf 565315) (lf 9150404801462079504412) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1004393985495842824) (lf 1990851) (lf 1990851)) (node (lf 140754468946156) (lf 9002812823478508863496) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 720662262378037388) (lf 1116999921649516590) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13893198023) (lf 117659019165736) (lf 13893198023) (lf 13893198023)) (node (lf 7315742795) (lf 1099000914557960212) (lf 7315742795) (lf 7315742795)) (node (lf 3244301) (lf 9932603412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 7453367402570055188518) (lf 13356032135)) (node (lf 57727112224777) (lf 7084252365015470014480) (lf 57727112224777) (lf 57727112224777)) (node (lf 103366625961301253300994070) (lf 9150422830154240180278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 1004410480989077554) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 3309941) (lf 972885277557686332) (lf 5301723143)) (node (lf 1581239) (lf 1008911876090232856) (lf 1581239) (lf 1581239)) (node (lf 68725987057693) (lf 131956428636256) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130805) (lf 1099000919121363032) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276495052932) (lf 119857237147676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 1044909887320743944) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 945830694713180168) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 981886984287633466) (lf 1319055) (lf 1319055)) (node (lf 63227757748243) (lf 954858790057574446) (lf 63227757748243) (lf 63227757748243)) (node (lf 1941613) (lf 115455096930340) (lf 1941613) (lf 1941613)) (node (lf 3490073) (lf 7969876226739257507860) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 14496235556) (lf 1204357)) (node (lf 6509830169) (lf 16107044899) (lf 6509830169) (lf 6509830169)) (node (lf 51133264076883) (lf 1135012670757371968) (lf 51133264076883) (lf 51133264076883)) (node (lf 9298240007368016167084) (lf 1004421475300212774) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033287691) (lf 3490135) (lf 127555295051826) (lf 5033287691)) (node (lf 8633859947400709554314) (lf 119856431841296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526963769431) (lf 9298113878533520130106) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114419) (lf 1004411581708681284) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956873) (lf 3539327) (lf 9002983993249698086980) (lf 9731956873)) (node (lf 138001260044443) (lf 1135030259721961496) (lf 138001260044443) (lf 138001260044443)) (node (lf 12986944728738600517664) (lf 9150566961834990714964) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8255135803) (lf 666607517815701512) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127827) (lf 1008913530189774888) (lf 6107127827) (lf 6107127827)) (node (lf 50033081278475) (lf 9298239962830412316700) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 1044912086343999500) (lf 15503777959) (lf 15503777959)) (node (lf 8657969217) (lf 9395732492) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 1044942872669356068) (lf 2483101701)) (node (lf 1400995) (lf 963886881576763476) (lf 1400995) (lf 1400995)) (node (lf 64327672045637) (lf 1008926174841929818) (lf 64327672045637) (lf 64327672045637)) (node (lf 8855513644349823500462) (lf 14966734898) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559941) (lf 3473761) (lf 127556503011396) (lf 15944059559941)) (node (lf 855780147877691534) (lf 1134992876326060056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 136354476007638) (lf 9298113881832055013440) (lf 136354476007638) (lf 136354476007638)) (node (lf 8121147479) (lf 1004421477447696454) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1080971122617221136) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 1008900885000749084) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1564767) (lf 1892581) (lf 1892581)) (node (lf 68727329235005) (lf 97865662087176) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237069837) (lf 136352529481848) (lf 51129237069837) (lf 51129237069837)) (node (lf 13624713357) (lf 8264961092519480180776) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803301) (lf 1004411578487455764) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 747678904554389524) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 97867675353126) (lf 2617319431)) (node (lf 127004935774343) (lf 1117015865977405536) (lf 127004935774343) (lf 127004935774343)) (node (lf 1098997070630109332) (lf 117659421818926) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153054011731837160) (lf 1564764) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11611021453) (lf 3342701) (lf 127557845188696) (lf 11611021453)) (node (lf 2007189) (lf 864786790262095896) (lf 2007189) (lf 2007189)) (node (lf 999919527894007962) (lf 131955623329876) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 66528440393833) (lf 1099000918181838922) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117108525670533) (lf 123158389325848) (lf 117108525670533) (lf 117108525670533)) (node (lf 1614019) (lf 8855274910680699322396) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 74773166522376) (lf 1876069) (lf 1876069)) (node (lf 1056879) (lf 1044909887320457224) (lf 1056879) (lf 1056879))) (node (node (lf 86321998758028) (lf 13087719478) (lf 86321998758028) (lf 86321998758028)) (node (lf 1843407) (lf 136350717116456) (lf 1843407) (lf 1843407)) (node (lf 8255266859) (lf 516132) (lf 8255266859) (lf 8255266859)) (node (lf 3457297) (lf 115458653700116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 1062940778773053478) (lf 13745036271621)) (node (lf 15637749897) (lf 92368640737296) (lf 15637749897) (lf 15637749897)) (node (lf 135804250415315) (lf 123157516910646) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315699) (lf 1004421476105519154) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 3424633) (lf 1098986069003108412) (lf 11745239183)) (node (lf 16711606441) (lf 14227767320) (lf 16711606441) (lf 16711606441)) (node (lf 12839492374438441861148) (lf 138554572243056) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283625) (lf 134155384815708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 981874339434151964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 56630687883271) (lf 138548935098396) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443547845) (lf 666609717040283660) (lf 16443547845) (lf 16443547845)) (node (lf 2023663) (lf 972852292477452296) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 1116999922454822970) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 864791195556511798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1639371844329750628) (lf 6376095780) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391773) (lf 972858889547218964) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 16375513124) (lf 1204359)) (node (lf 10805813393) (lf 16644595832) (lf 10805813393) (lf 10805813393)) (node (lf 51132995625029) (lf 14631141466) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449960527) (lf 1044957720237375526) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 3359067) (lf 13556596796) (lf 9597722763)) (node (lf 11611226252) (lf 138548129792016) (lf 11611226252) (lf 11611226252)) (node (lf 53332287332377) (lf 9298276008120105762874) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104933028069) (lf 1004418178778546244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 107212047581200) (lf 9003056050843736145988) (lf 1204243)) (node (lf 1126004372998013082) (lf 774711505353768988) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17248821465) (lf 9150566962934502342742) (lf 17248821465) (lf 17248821465)) (node (lf 16980598971) (lf 74770817515528) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 107214062059566) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519691862294538) (lf 837764099965665320) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129454243881) (lf 1004393986301149204) (lf 62129454243881) (lf 62129454243881)) (node (lf 17249050849) (lf 115458116829196) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 1062958370958917668) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 1135023667417153620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311307530437) (lf 1117024660526923888) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577380161132323242088) (lf 13154115652) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1206980094170578948) (lf 3162467) (lf 13288308806) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 1008898681950502936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398212635) (lf 9298239982621621616704) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986798647) (lf 1062958370959122502) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496403) (lf 107213658325016) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581121) (lf 6715398554930970476572) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 122610042732607) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672658288700) (lf 115457848393736) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 11678277678) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906414733) (lf 8264979106917989695528) (lf 15906414733) (lf 15906414733)) (node (lf 1117024664621465828) (lf 1004418175557320724) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293443) (lf 945837291111481364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 11140825126) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 1135043458626453624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1761367) (lf 136351119769646) (lf 1761367) (lf 1761367)) (node (lf 7852679219) (lf 15571083368) (lf 7852679219) (lf 7852679219))) (node (node (lf 11611119757) (lf 3457393) (lf 15838576732) (lf 11611119757)) (node (lf 65424633258023) (lf 12214255640) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 123159664394326) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950943320) (lf 1044950569250971730) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237015) (lf 878294296783290396) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 8043645193033766928412) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1004410478170505224) (lf 7047258149) (lf 7047258149)) (node (lf 974959) (lf 882780299929878536) (lf 974959) (lf 974959))) (node (node (lf 221207) (lf 1116999922186387510) (lf 221207) (lf 221207)) (node (lf 16174932113) (lf 9298113868637915480104) (lf 16174932113) (lf 16174932113)) (node (lf 15906726091) (lf 122607492284452) (lf 15906726091) (lf 15906726091)) (node (lf 3195157) (lf 129752305074196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061028098481635332) (lf 3342667) (lf 107763548586026) (lf 9740061028098481635332)) (node (lf 10994736874783047434250) (lf 864785696119324688) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 9298276005921082507318) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 107758515421244) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 3539321) (lf 118753430536252) (lf 11745222791)) (node (lf 16711688361) (lf 16107044888) (lf 16711688361) (lf 16711688361)) (node (lf 778331) (lf 9298113889528636407886) (lf 778331) (lf 778331)) (node (lf 16712114409) (lf 630578717038575624) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143619751945) (lf 1116999920441557020) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027736550504384708614) (lf 8043735265026314502172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 12818939916) (lf 7986815079) (lf 7986815079)) (node (lf 1958079) (lf 8707908112678497615880) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 13087801408) (lf 1564823) (lf 1564823)) (node (lf 118211795902611) (lf 1080963977670688822) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104396091627) (lf 129757338239012) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359007) (lf 882796790993436708) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p31951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d42fe526d830e49ae45a87eb91f21faa934d01f0e664062933c04306cd49960a58f6f06cd225e45d8896906f23e441b52638c56195a930c2830631497e0d181cea4bb1a341b3886511dd496e110834aa4b31f8c477439180de165c1c8525784721c7c38c82cea4ab03fc07d802e86cf0d3c1b352538a8a008c130525189fa1e6428c4ff39fb642940de8fa29fdf3fbc20d843508623fb27f7cff3085210947f74ff39fe610f4885440f86ba103a927c33d01ee45ca926c20f0646492e0c981c68ffb216c3fe5235843a48d2924c19b0e2e0fac26452478e3e0c6a7dfcfbf20623ef421190348a3b13f428e436f80960dba922c58d0b892c26250849d09262c22921c6270c4a1552920c8b511ef23e447b4f1789fa084427685189e23034c0eb4f039e063c440e081c31df93c4678b81bd1e113c0e7888f03037e3d527fccff92236109c896523f869e010c0a48f6f06cd103e33c840e9813302459d523d9b9e3b942138eaea47742ec7f0842721a5103e09c840ea473266c4ad8079127148de580807915392bc6578832315d148d627e87990a32473c1a34c09982a0c8c60452338a8a008c131431d86720c72412c5d1012614d413f88c9109a2092918c12f0821021600d8023010948be2848505096548b60318262a457141c284840aa45316542c88782a44f0a0c18d42c384660b0a912c35d025e103a911c71f06393efe9118fbf083e3f0a911c439084e41028e2c79d238948861ae840e8f9322bc3e4521f8092022a90ec3590b160e3290dc2350b1a097a90cc0e70561485e10f9214863f0ce418f521583460752909c5eb015e0a6215ec33d057948462ae85aaa41f0ae4906c6330c5e15521b1c34f06c5482e11880930501482624d849919e1481e2ae8366a40b1e2439f5149807e0da204ec231013a0a021b4c56306d1219645788648fc722bc3f14f7d869e06fc8c391bd1edf219c3f2c84d0fc9209e7b78f7d084a3d7a411c5410a861caa410c59722911f5e3d0874e8d7b086c3ca84fd0c3a0cd40738303116222dc48788e10ffe209c48687d711be4804158811102261914323827b0b06015c04980330ba215641408823104222bc47987bf118620640088535049e059c35e81e90ec6063c386831ea4071eb4114834aa403187419a80e7055d47fe3d0834a868b1e341a251fd89fa1e5428d51fb844a0d2a8fcc34f0ac60d928fbc561006e46ba8b5c56122d547d62b285d10462024c8cd827f103e202a8f9d1db0f361e0a8f8c3590a1614241c851ef8de61c143c151ed830210d40a4482d920220b28f5cfd1030242ca890d1eb0ad2159489051eba072158481d51e9a01e09a482d51e78272104a170c33305c11f1e3e3885ea3970cbc8e551e580720d928f1c50922a200bc0cf8206a3c3243c4134fc79f7209a47e351df89fa146c0e291dd91661fde48487f691b7191c46d8880a3b71c6c38c855484c308d41305149846a45228ecc56f0dfe17028ebc71d0e9d47560ca84caa3a7187432344018e42100426c51d189fa08748e5851b239f215c45cc8bb1171473619991cb843a0d228e4c04d22da00ba8e3c3390e4e471631287828a47141429151c38a0e0ce43948782a3831a843a651bf81ee0766112811c83af075c0f581d8a33f14d48cf85faa37b10f4090814a8483157c12051bb8b0a01741bf51b98156151c2a285410536069c01751b7847e46d603e91b3901a1f1e48187c6a363046404451af845a090a8d6c79d0e9146ae468880ea353224448787e6a34f09bc11f51a58e6617ea8d1c7b310b9468629e85370719467e4678901117d4676399843b0d1d466e116803d048546662e785f68fc306cc0a547bd90c61ef43f0814aa32f03840e581cd040d46561b291938bf6464643088d191e623428c7c7bd11da1a3a43ac875120221728c6c8751202202a8c5c01d002a462608c8086a30f159c021843d06d1461621481230295460e2b48242a3031b440ba8488a2ff08440f485190ffe243c458517d829645ee408880191b21f8237bc1e91142242440046eb8dd61bdc3c1517982ca1adc8bbc18b0dce45d63f788bb11f945ce31582bca2e30ccc0b186b905c61b9c047c835121e23d2046c08f002602328b7c5bf0de21c0c3c145fd8b1a09cc174806b04c517e62fe85270bf120762e785fa800f001c002881ca2db04b4095820685770cf415d47538a1618d41ea47518ea21d943a9481d8cbe0b0a3e2c7c5103921c6457887091b7243c46d4869920221d23d9c7b310d1207e480881ea2d71cd42fd488b8f7a222a8b4c58106f923362d587b78f6e23328b3c5ab0a5a1a1a435c7b710d545961eb84b8a2c717ec8b0c8751202233a43ec7890c8d0ade19e82b68f831f0443e515f8f1e1b8a8aec44d22b5205e4808816a2b70d5c1b7482f905e23cc41051598f161e542fa5157822a455645b915391c21f5a8a8c16f02e600ba8a7c17102da00ba1a5c3370695453638e81a509b1452e0738112a29301bc131514784420d2a8a2c83d121e24121a3c32f068d450e0408083005d2c2e24f849d09222c2a8a0c1ed03ea075289fc1ef03ee075211fc22d047d44f63b6876503460c7289dc76d0ed6019c0358206a2731dac3b281af09b13fd620c842b1fe944de1a7843306c53e0689b9139006600dc7c05139a26e3c3401e8efca26f00d401d80411dfd) (ReplayFast.packedGroup 6 0x1dbc24452f98f62202c8d752f786520d1297ac20d25e209fe193827ea5e7039c08852f189de1e2c28d52ef85061d943b4831f03ee4b0a8e9c8b711be454c45891e101ce18748e9890f04da044a976d2c325d71dc418f52e983264b9e38a830ea5cb178414a52e391da2142970c8c5112a11ca96fc71d25bb0694957528da51a191296dc5ef07814b6628e926b03154b5e06d815703a14b5615b82bd0c5e0a6295ac71d25694b4e2b592d1808a0d84967c23f259b205443352cba2aa1472964c347234b4a2c0c544dd8e52137235fc143030d18860b5847284ff1c540c9833109de1e2c10884fd116222cc41e87f711da0c3c18681c703921d0439f91a50126174432f81210bee233c40f882d101209fc16186bf0c42230a94cc61b25314b1e1a392a102214b0630e92c0a58b03dc961c28305754b06952928f0c894afe3a087fd8ffa242a95ec06304c14aee1d184d6a4c3498428d52b982ca062a95bc1a509b54ad61fd84d4a567186c1e544cb832a13a438984caa56303a430d811304de191a957c3a309b54ab62b29273255746ac2fd52a987464a9e0d7872909b51d5e0a181c68c931ddc24546438c921d5c32152a5841e4a8e3cb8346a5431f6442b529f81ee0aea94ec799068d4a6e3cc8347239e146a94cc0e907954a5e2b785c4a52b237c32352938e3a136a948c347251f2164472528da50a1472945c7ef10ad4a260ca871307d61322943c51b250b22e4471528391021f52940c62b057549fe31a82ba9fdf3fbc91d527d9e823cec2188f48a4f7044c3ed8646a4f3222c43152778e26132293ac51924c31d04924c8ed1165489e8e5915502254866136901aa41f2194402520780be018410347bf8f7e20128abd157239547b60f488c68fb71f6c47251e58ace4972481c7131205477e0748112a3ab403c2b3901ea3a31e2c8e6c4ef0a3147162128fd0a38318ac15c4843908622f28dec27b061d46c67a385631e75469639f85610e811af619c86bca32f01348cb4825846220928bfc4fd22fd46561a79194a2cf156c8b3519d867a483a8c1c21123bd45e624d9178a2d300d48f6514b8ac2467289bc56123493df619791d0922f0ce4930491589fe4922489c039240d244638d91c4921f0cd490c490d867a489a1a2c32f06890da61a7836892130d3c8f2490780863df2481c4ff23a924061a8916891f301048c14241845a0902479c7992399238602191bc9177011c8d848af8f36470211dc22d04750d261978348855f0cd4157428184620a0213fc23104fd0e861a983a0914708648a5451b89fa146a1bcc35106f10dfe1a8837e85c70ccc171424f845e093a126c22f04990ac619a82b085570cd4155439d86a60e72156c335055908f6116823c858b08cc1624343865e0d0a1a0c32f06810d961a7836490b7010c89b4361869e0d821fac35507e90dee1a8837a86fb0d441be438186a20e021f8c35507e10fe61aa83f887e70d541f944c789fe131a265c4ff09950f2e28183ca8fff216c3ff485990b62162421c85b108520ee42d883a9057216c41547f190b61fc23edc85b0fb507a645d81e88ff722ec3fd48839176220a426c8bb11451f6645d87d88fdf22ec3f74011909a0042425c84d1095205642688148fa721343e947cb909a1f2a419c84d10651efe45787be915722bc45547d1915e1f42446c8af1119237e47088de912b23e444a48ed9212241a450c909114120fe484883e9187243c46147c3921e1f0a44fc90f113d224648788909103243c440483d921e20f241ac90f1069236646c88ec91532364454484991b221220cec8f30339229e47988a690f323cc43c484791e6211a3e7c8f30f9d226e481889a9013240440447b192021ec2442c90111091d8e48b8762919324443b148c7922a1d8a462c9130ec5230e48687628a6b231429a48c1918614d245fc8c10a69202645f8534900f232429a4805918e14d20f4c80703d1200e40281e88fff20240f447f3900607a23e1c7ff03d106763f9819c80231f0c00847bf8f7e00423ddc7bb00211ee63dc80108f6b1ed400847b18f620042121c22d0ac2090a186c33106190c3e198830e899313fc264446d8a0211b2238c50108e111be280846e88e7140423943cd8a060f321cdc35307350e7e1a9839e87330d4c1cc43f786aa0fda28cc4fd0a31145627e85148a2f13f428b4ff588663fd2928c21d24a1491e19c924686df0d5c1b7522d846a48b2911c3392445485e06a9216a4630d7491851cb843647f22ecc799239502762ec809ca3cf19e48f35187869e461a939c565233549c61118522a34301948d051bb86a246ea200c507080145ce19e9172a46715c48ae42b9867a0ae215fc33d057d0f5628583d4852708dc1494297846e0a5a14ac2370529135628384d4875b0d6c1d642ed86760bb2205c35d08150c8619c832086370ce418d431986720c62131c23504c5097e11a825e84cb08d41324299846e0a62209c35d082510361ae840c84bb08d412e438f86b20e3a246c5090919122e284848a8913142424451478672451a167c239059d0a6e11b829a871b0d641c6438986b20e221c5c359071510461ae8410890b142424244878a12121a26ec50709b9136628384d889af141c26b44db8a0e136a1c8c359072148ae1ae922aa42708dc90945538aa648ca937c22123fd460628491808bfb)) (q (ReplayFast.packedGroup 6 0x155295fc7670eee195a930c0d5043e0752924c1af0e5213628e4c78b249145c607980f5005d451e3d292709f0f4a841a4430d83261c541864bff8f3e18543a74b1b8d9e0bb2573c78b09c2146a562c7a50a451726360816b05c5154e15e92d50ed2451a068c22501ee03448e482ba861f059435b847081a30c3c06b80d124063082068c2fb061e0be45ff80d101ae2ae2068d2bf044a03dc187926105f20bbc17d8bff23fe3e1c2e4917116061e5410880a3016613bc5628ad30d72169c06885530e6a1b8447e88b925e12b46160867d05b1172695f821105f62ffc993827b061e02cc8ff8b1b09de2b4497685c915cd2b4617d932717fe2b427c3d2bf0422089417d8bff264e03dc1879261056a02cc8ff92e916322c6c3c884ef1f0e2b9c9618ad0a5d30c3c06b830f05f20bec5ff93270b8e0ef487185a715a54b662d38b00a57f0bec5ff830f01aa035c552513b8ad60d9a5ffc30f01ae2ffa2e4c193064e17227c3c327257d154e112834b01ee0cdc2a9818f03921fdc459851a97ff2ffc61245c98b924ba25ffc30f01ae2ffa31fc8b5116e23dc46f863f0dcd2ffe112930d05f203dc93082ef09461b547c3878b042e091428e85c7116a22dc41b88f711be14545ff913b0b4e2eca89dc6e90dce326431fc75f0c7d326639a87332209154e2a9876b0eca44ec103826319324e8a7c3d2d91f0d20ee41d88bca5b308943c2834a9f0f089407b9261048a0bbc7c35261857a47263b4834aa2e3035c1874f87844a0d2c3d391ff042e33e4251851d116a20dc28a8c7a9a23028c11b91c8993713a42738d1c861f0be4187451582c61ae4171430f8a2a46fc8fd87a70f5603dc3b482bd0f5a1d9c3c2938d23fe0c3a64cc237051e4cec18e473d89361284688430f85de48b42a185371042171c031824504f6022c00b804918424bb415382cf0bde0b649d2867d0d622bf41878c99091e2b8c2428cf316e22f4c6778c8b07f60c9c2d38ce709d24412187cc9b1a5e2e4c38a832703260c3c8a2873c993333c45e98cef18ee169c8b84c8f95fa2b8e9048cde8a2b46fc8fd87a701ee1da415e80630ed61d9c112938d00e647fc19b851502660bbc045922d1042005402493a50a6e15042a18ae325864ea258ed39316012b8e14c82cf054e0b642f786b108822c7424583fb02be2b8c9c78c99191e2dd467c832721452b8e57d8aad15c62c0c38982111f0d326610b84a319d6323c5ba8cf919323e1e2719260963b4ebc85190d5163a07040e18f86963b2ab458e939f16e914561ed91bf23f603dc11291ff0a2944e689c8c3909c62cf289cc4e109de2cd258ecb6d09de3392574c175091914569c68769057a018c04593a50092005c00a939d0f4e1eac122876b0eca1e14039833705de48b429b85410a8644e42f783b10c2e4bb426a82cf03620b6410386b102be115424785150eb7085c96c45158eb622d428e851504222ac456fc4e1156d1d6e41b8adf05c61d6c35c938315d22ad458e821124c30c9c9305139854e0a641e0913907594ece3899260a763085c0c553afa75a338c2518af8a75b125c24c8b00a7571adc37153a9984a2b2c5fc93a782c64e3a9d2c04903ad4e8e2a08298a743067c0e74133826e04cc103539f82ca4e3a9cec04b01154e6e1fd8484a73305640e7539783aa48540d08298a72b127c66c5393893a2bda9c8c015003a022a9c7c791042e128c96c538d85760adc31982f905de48b29c5c4e9073d4e2613985c4a70f0ce40d18206a70b06941d384daa7072c742708b10a7030c3c41fc83f10a14dfe051937ca6974d2c1b2537d8bc20a5a94ec21d2539480606f82a690830864900879723c2213c1a445c9908207222e3c5c70a6e17229bdc0e9041a4bc49bcd1550221200e401811082f7086c27e81130faa454c3e188b702f614729bbc3fb09114dd602b824ea6c718d49b15373856e07f417653719082071a9b7c049010d4db606f9214a6d705d424552498a32492439f53698826116a930c78b24c14d9e92a82bca6bb4d741fd876f09b14d961ae835b09ad4d8e08182bca6c3068c0e9535f83ca044a9aec3fb09ae12241d49150a5074a0c0894c998e2a1c4c64c48418ff6210295fc1930e2a4afc0e447f38fd61fca9adc55d06c94d663fe873ea6af01340705355850a0aea9a9c7b7117d4c0e1e683cb0b024c0c1cf535187f646029a7c59700de0e3a93fc10324fd4d363e98866a69716ac9a4c7b710bd4d1e3ba874ea68b46941a4531386724c4a9a1c049240e00ba9a0d2490a314abe3f58853069141b638e92ae9eb33d64836826920554cfe228915aa67b087494d533b826200ba99cc0e30f8511be24c81650a3a11bc44a88b4838b050c0e25337a542176299ac07902254cce1a381c926631fec42b532f81d20442996d2cd06cd4bb69778283069607ac0f792eca6571dc4961532989721212993c7ab23f5478e0cf81a12285033e06791e2a5cf064c9735325833e068401752e7864e4b9a991c163031547fe11291fea64306940ea4803a2a6200a98fc51d24d6063298ec7670ede1d3a98dc5fb26331f4c46b53178f3e1c7c3a753158d921e0a989c723063a4c463398782a61f0884986c7ab06950abe31182aea61716ac984c7b710194c1e42b930591721472981c7c110094c060328086a5ff17a414d52fd8e4e0c7a97dc3fb09b2) (ReplayFast.packedGroup 6 0xfc1b384bb10ba2214a2f82d51bbd2e2672f841508a2112422780b30a1207cc0fd850703aa45647518e9f1d363a9c74084bb03862e2435494c6a2b300f42af83670abe219c40a94628f7b1ef41b14d1390c2234443188a91a2613d4279820b0e6211a2689c21722b211a239ec73d0a0a142468984991a351cf6282850909461cf2a77c05d0b0a0df2a76c4bb16dd1eee44587baa9d71e4428c92410dcd53a622194a0a9cf197c34754e582ca085c24c878b24da1462a71c6d5096d538643a8368a9bf173c444888b10f2218c1cf800306d1537608f923ea9b71f940a254d98976535e3998d18a9ab12ec3998ceca9a7103491580170a76456aa68c445293d533e380922ea99b15dc22593bca99714242859496a993463c43154c78a0a141c5c584971719531622394a0a98710fc1b754c18a92104a68ec5050a0e2e1c68c84e31a3952fe283850b297b02bc2f583aca9772004431836288d311ac23483c7078a47b2a5cc01d01c12c1e2828509096103be282850b160d03b607680ef0f6152de46c8686960f2c1424b8b06a4b31424283949a96271424283850b07120e2c2a0801d07592c3e92c868e95632ac4a5b8b0f09de2c4aa5bc4e309d22c5a157c0f1055d52d6a4d845aa9671424668489b894a226c42f47bf824619743df54b1832a460aa57c7970c36086494ad295069152b63ca91cb29574a1432354a98f2e0d0a94ad29510a9529e971873e95c71b54282850909462b8aa52c0630115528e0978412a9431424283949ca93f19b4915549d825e1032a4dc35d23cd526616d82c29b0f361c1c88d7aa92f01941c547438f161d0aa4ac79f24e1524e2708b7e95c31ca40d7831e95bf0ca41938ae0800f159c47388ef105a2194003836695632ac456f8ab2a92311141b745a9a69216a29f8c55b27e122363f1888d0292126c1fa548f80ba0932a46c52f07ed522e8be9272a91322344185487902a49caa42c3f500160dfaa41c71d09a952060de917d235d51fe04a80baa8fb015c126547b812a0e72a3cc58100b20df21cec5cf073951de1728262a6eb160c9ba54758b0216aaa0cd4190a6951ce355874aa8e31b445745163812a173c8b1839c908f46bc1968847101d3c1601e80371e0951be14481ab063151ae09482c528d646baa36d27906cd44ee022913aa8d720b44055469a5ee1f0c4275467a55608fa999c20f2665517e094945ea8cb15aca31c045235d51862b5932d808a4cb2a2fc66707ed4ff69fe88c6849335041178339067a092c12488070f62172c048829aa8bb37649f78e3ca8b7060403f5459801a0b12a2bc81310ca51562b5804506c9514e2e885faa8a3216447f544f8a520d9a8c4c047231120ce1628833100d513610a8348a8971e4c37188ff289321641a454478f260d22605c329181551162a486b0a88712ec1fb53e786524f9aa20c27706760cdc3848300a84b15b4a12543980ca507aa0ac6590d194fb62e89136a717025425d839e9c0708f42fbd1ab0bed35069f683bb1a8250e46ec8e0304ce09bca0a4d41a87235046ec855f047e202c409880f10d21f44468944127da35046ec94390abe35fc1d78e491cae20742e7938aa883398c1dc93ed9c7a35049f65415a75235429f6cdd92872157c9f68dd92872157c8d74d5b84de09026a0ce03282a376401b803d008a356c1dd8d40a87f4f7411f53db860a4f6aa1ec5810b5150ee031936ea8733974701833b067a09cc90d54378cda4882a1ac56f0896456aa19c733232950c639c93f6a85f0ce419e9428a85b152414d542b8dfa16faa14c2a7053e178414d5427a7da08faa12c6510b7d21be8c7886ea8471f2c03f542182521ec2a0fc11926dd50760b293ab283745d40c3541991b21a32a09c045282608faa0bc05900fd505613893a8a82720343db93caa8030ce419d833d04ba097c00f9400a823028c14d540f812602eaa06c7b70b51502e4338815048150262f580af0535501e01b8240a80b4f048a55353a6a616aaa01d3090b514c169828838a803150c16753fb8ab64fea9ffc88b10dd4c2e2af930b048146ce8d9823ea7fb140c07881e88f6b21ac3da517b824245ea9fdc65f27e14fe62cb806f04c94fde2b291af235620729c5c095271602fa9f7c56b008a4fba9fad331038d4fa604a93e8a65b4cb48d753f38b020de28c4c06523114fc636e84350d194fbe8d793ed90264fae43283648fdf20e43f78186a7d3204c3e880be8d13204446c8688a7cf0c9c64053e58cda1ac29f1c33906764f8609c8679059d48ce0289232a7bf08ec9eec7cf01754f6e0018005050220bc162482b8c3a0ab44158762a7b30ce419e8292a7af0ce419e92e4a7ab024c05f520b860a174490547cf8f9e203a99fc051267d4f4e2b8915a8527028c14953d1837e052a8bdc14922f609029e7c58100b20dfa9e6c041029245ec11f53cb8b0248429e4c47524490e3e23a858b071d4f1e333812907e94f162bb844b06dd4cfe2bb933ea78746bc34693c191b220429dfc451277b01448ad53bb8aee0dba9dcc65f0d194ede2b8836ea76b19b491853a986760cf49d2c06304b90c3e24d830ea7470cc438a88c2a73f20d442753938f2e4b1e10c92c6a71b21643b153838a860e342045355846e08d415c440988121232988c67726211d0638a8740a67700bc92a9354a5d30aec15e828704aa))) (q (q (ReplayFast.packedGroup 6 0xf1c2e8805b007a397c2af83ed1c9e5314a508e410892396ca198e6a87db08b42af803d07da2c4c72343ed86aa17442c083af1c82396c8ca83650e662174735880905aa199c71b43c780b652fc7144395807a397c2af83c710ce0d941ca43c79cbe20548cd439580b60ed472041bb836602fa0b4c03f1c81059e09482c4824b178414c410b8b0616046e983911bd103be10e87990692473c928405b8166397c28481f303f613ec28583ed01de371c6dd8d3303a2373c1a980950ab637b46d9803f086e0d9c42e886710be205c43487cb0fa61edc5c2848f1a2e016c1cf85310ba617540928db70722532c6cf8d4700ae042c13687b1242201fc12781670dae1b6c3f88186824b373c6e38db3086e156c01f836710ba21a404a80b303e607ec0e8848f00b60e7c2ea85d30a6214bc1cd83530a12141c1e3816919ba10dc2ad803f06ce21741ba81250f6105a66e78dc71b6610dc28383e908b6334a092c169086e156c01f836710c622a446c8d330a1213ec2838dbf06ba479c6d5812503761adc34641bb88e2226444a87ff118a06ec28984f480b7345c21b855b007e0d9c43188d910ba1ecc1a98d330a1213ec28384bb097a36fc1ae91e71b5608cc32f93b90dae1b6c40485d3072a231c44b8b7908da11c402d837c96f31414284850b1a02138c5bc4d178a12142c2c185811b3e0e446db4b859b9e371c6d984371cbe1dac28287790a0e370c385845d0dba2e1468b4ded9b9e397c3b585050ef237b46e1870b0dba3b3c7634b859a36138c5c24ecf96ea138c6784ec78a0e33aa6f6c55b1aea36fc32e84211d8e36dc2c08dec9d8f142428583890af637b600783b90b9e37326bac5090a0e34e621f94d29a3f005c8ad40ef87da396c0778d1f1a721444a62876b0ef21c2c58885071db212ec6754d399cb60fb40778d1f298a397c69c8d751bda156c36e8ed90cba105472f8ecf1d4e160c7634ecf8b023b1e00785cf07723bb26f6c5050a0e3bbc77284bb19ce1424283849719b935d628285090a0e35d47778ee5082e50526bace5f0ee61dac28386dd1db2108425d83b90e92535c7764d398daa35d268fce5f1dae34e468f86dd1d9635d6226922e9a731dac28285090ef21c2c22684b09a3f2c442888eca962314142848cf1275a338a288c44d160d03be72d83ed1cbe03bca748e41069e157401f851116223b1c76b841f0cba0d9c42e8d1f101208b46f64d1f8a12142c2c185811c220e447594b119cbe1574588803f083e4e2c43a83668a2303bc2888b11a9d2393a085c03f0376042c05c451187da2c442888ed68fe31fc43b14d038a5e14aca424b119cb60fb4720803f1cbe157420f836710ba22148ac851105a239f2288c52f1cb603bc720841f007e397c2ae836710c6236428848058aba09bc2d547c181d2086c3ddd2cb0225144634685050a12538a007c4bb06a64e2c43d87c11116201400783f68a1f142428585830b02382c1c88e96897f0d4c8ac81290f7503be72d83ed1cbe1dac3bc870b1a063a6c7578ea30dba12fc70580ef1d46141428485071a3e349424c8b1081df160c11786dd085a156c1a984bb1d3e3aec0778659283112fe7578ea30dba34e4284850b07223a5c232c5050a1213ec283850b199a33c46758ce3078e0f14288850f097e12f4233846523d9340e3bc83ed0ed61c2c72d8e5f1aea340c36e8e549a073b3c6814ea78a12142c70b83911d6d35d672f8d750b0616047404d759cbe3bbc01f855d25b60d9c42e88691dae3a9c43387cb0f660d3c3bc876b0e1614242838d0328c63aec2a194a306ba479c73e8233101252cc7128e0115c6531c6ba826f282d531e02494b784e25292a59c5050a0e46eca778497072a339aa51c5090a160e2476154639dde1414284850708a63b94a0ac4bb1a2a125c68752db886e10ac7774ecf807e157428285070a5a160c2c08e811d9e10dc22983671a2e346c43184e1296d3b3e01f94a1082a4972740c5090a1638941c88ec29a0700fc2ae834f0a12141c7408ed71dde10ac1b3885d10d23a9c767835d23ce39f4119880919d603be28285090a160e546858d03093203ba767c50708a63b9425d8d169d77142428394a29d4f1424283852f0cb24e2ca518ee49d0300fc2ae85050a0e10dc1b3886311b23a042298d171a3613843484e81886e15742848507025e50542094e7b80ca487a5c4c05116ff15d48ad4b338a12142c2c185811c360e4475d43ed9cbe2e24a4f8da728c62dfc76e8ea707da106496d43ed9712397c6d3946316662dfc753803f0aba527c76e809506ce217444283ed28be39ea1f6ce81293e3b741a983ed296539ee16a8e7a87db0fb43d88ecf1d76118496dcb071dd13b3e02a85090a160e2a740c22d1bf12dfe5bf8e81083e3902740d49f1c9d2dfe599949f16fe12ec7274d198bc2185a5bfc507016607cc0fd8d1903aa2dfa68cc0b31a320f02599d49f1d8e3b3c74d855d007e107c1b3885d110a4b6c599945f1d012cce767949f1d8e107c76a8b330a0a3352599cecf016607cc0fd84e109c62ccc0ea8b86966702cc0f981fb0c2a075459952db81664b6aa31c57727793466282850728c6345461584ef0c2a3462a31c5050a0e13b42788c370c2a349a8cdc55f23352e265c48da6a2b312eca2f4e8185aa39ca5c4c44908a2105472f8b891bca37e46f88ded0aba) (ReplayFast.packedGroup 6 0x53620dcc4651c2e003c04dc5d31b4d003e70d840d0722003c7058c9b0aba0d9c43088d110ce1f9442e888510d2144c7098cd31a6a13ec4188b071c2212ec1f983f70a5e198c1cf839901360ef47118d13028a06e4234863d0e6217d2583c40d001e382c64d855d06ce219c3f283b31063334c9e88d7a8aff12eca46938a801f144c709840d08ca385c085857f0896389470d855b0cba0eec6bd83af0772384471185cf001d15fe2328b071c2d144e20684651c2e35d4705855d193635d470585090a0e0d748f38e070a0a15fc2208e250cbe144a2bfcd751c16142428284af293e48ac36a8e250cb24972232c3910ed6141428487790b36123c2bf8e0b106210342328d4f03022bf457b8af908c24eb470984450e1520c602d83bb1af515fe1c8848f02161dac3bc859b0aba326c2bf8da71ba608b46818e132942112438588311621340e1a8846108320d9c42e87b3110a340c404865d0cce389416a8e068aff15fc70d4cd38a12141c09181211c26526c703457f99360e442ae840d06ce21743d9813d0216141428481f303f6141c2bf8cdd19be0dfc271805500b22db46a781d101b60354043457f99360e442ae840d06ce218c46c813d06be123c28285090a0e1184709835d23ce15fc703845d024248fc3549208993701146e94b8580020d9a2bfc5090a0e0d748f394a1293e381c6d393fb1c491196247840d027a1dac282850903e607ec3bc85070b36386c2328e11076e35ec0e881bf16d62db45b88b6f092e13847678b770d421c2a232c3911a6a04f428481f303f6386c2328e250aee15fca488d7b03a2384c0df846116d91196247876b0ef2166c33e86dd0e1611922bfc3b71c22142428385771c3652442bf8e129063389436e8e168aff118425d8cdc881b1054206949f0afe10cc21394cf1db115fe20a840d293e15fc74f841d299e3a8a206c57f1c822e14020855f0afe105409e83910a0a1424283843d086648f47128eef06ba479c206922b1cfa047c00f85430cb220c416182db04c6099ca0986d5095d20c69f58830970b15fc5c28de5087a38025c2cb85082a527c6f84b858afe109c6f2457f8afe105429d922b0aee326a2bfcb85082a15fca678c9b99363bdc2148edc993710ec2118ee4970b105428485071a3e103236dd4790b4321c4409457f882a15fca4f85a11dee10d477445a1887610bc777457f8afe10bc2118ed88aff3b7420e8ee88a27538c92e43918a12142c72383911c091446220949e8a1f10a4346410b8b02160c2bd85131d4e16842878d471c1a15f46b9810b0a22369a2bec04b296d042e2c08583170a3a042898ea70b42143c669857f0afa1494296850909f6141c01a810b234e202c4098811110a1f8c46c86db1a72361a36dc12308520fd40a483f70d1a1a3c0b286db0e264b825c2c5a10a1e16042c185131d4e20e622594ce8b4316042c18c9b0b42105421e84271d02527c6c345a1993616042c185131d4e15fc292852d0a12142c2d08e810e022e141c894cb1ae620e41698e06970b326c02185250b02160c2898ea70b423a04380836710ba20b42bf852d0af6383468b8b851ae620e41698e709073010c1b3885d110a20b475385050a12048491f82c302f20b8c25988390882225c6c3847307e9345e16d82e51ce2048416145a19936010c2d0810a99a714242858d3b072234d22d0c5250a5a168264dc5810b06144c75385250a5a369c08594e90ba601146c38e81084a168692e83670b424b3a39ed3c1047d144e2c185810ef2123c2cd876b0a261c2c74086dd1621144e6d585810b061494296857b0a12141c39e8d8706ba479c289949f088a19b468b850f0826010c08f801f06ce48fc8f8885d030238346b08e71105a334a39ec73d07d236ac2c085830a4a14b42bd820103f60b5c169810b1a2e04ec0208123193605243ee8801105a204411f826f1ae6532c7068e7119a752645c24c9b80820d5c3be8205030235cca65804b1c1a3a0c11a827100c64af4a40802f19a6028c15d473d8e7a0fa42478b3385ae115239ec50f1b562ccc25e85250a5a14140918043247e0d9c39e885d10ce22143f283f507ee052c24c86a3193536ae2c085831b8e36ac7404dc7885a2cca6d5c4150b02160ca4f8d87082e2cca6c3c5090a16384c1c88eb49ae714242858d610722353a6a3c5090a160e22699c26f280d334e284850b1b0d2e16138922c96f30b446d3410b8a12142c085489981460a5a2e9c7010ba51fc61378d548bab1f2c43945d3889e48ba298c045284d144e22494a0897b0b5c6d340a58a0e142c05283ac87db086c8ab43b59df63bdc39c8e92872b3b5425d8ee282d304a4333883280b7016c1ca83b502d2141c28585df075a02441da8e5f1c824d6c43387d3017e38ec0e18e5a878f070c05f43959b4e0f1c1ca805b297e397c6ea8df907da0ebc6f243ed8ba2024c2ac834f007e0fb470084bd1bea53a46f8841f229221744338861110a1f4c46882d5017e17ec6ef84e928bd12f61f68e01007e174404985590a0a141c215919506ca217443388850fa60b5405f8ddf09d213bca2f8d15089237c2236d34924210fb61a7843727da46448a443c79bfe0e5602d8e5f072a0f1c6e6803d0abe0fb46b98d5b10262194484846c87db157c01e83ed047e204c432836508db0ebc75643ed84d6531c71143c79b4e)) (q (ReplayFast.packedGroup 6 0x52062c0930aa8ef01141b35473a2da05daa35c4a31959518e24f84a31861517e35785788fe71fcc0c351778d72058c8bb472f8e5e230aa21c4b907f612daa19c5850701509e0d781a7082146d601b8d3300b246d28bac18b22ea1b8aa0ec045047d506600f8086a82b1614a47541391422142a03c03d0f9e503a9f5c03d017a1f3e3e7823ea31b1c242e341dba31a0e7a0c6c4a724e106260c681db03114f460ef81c6a79304848b453bf887a518207fc38d01fe0ada9dac58500ba4b3c12653b3834e450a9d6c79325914e7e0358262a72b0f8c25b52c9842a4b229c1c06109194dfe0378260a63f01ac98f537599ea128c67752cb81f64b2a974c793042a4ba29b5c34728a21b9a3dcc2f90b8d06760ce87b8963b384458e4d1b87f6114a57acaf51a354d6e35c816323d94d2e045934980c60184176533b8f22085c251851ca65b004ca5c531f85d2098a749c0391d254ae624d92b8a537087494d530787a201bc1c65211802a4842978c49b23754ba628a939f068d4b863d9837ea5b700d479052cf903621c48dd52cb81460ada960d26d0a394a760fe811ca5371e64983929ca513160c77b5267804a0382060c6b90dcd02f606080030179497616881ce80fb00e403e523f80ca487203ec07d0f8f1f1c484523da4821472917c0f7056d48ae15a8636897f025425f5211803a021a904c1eb03ee04728f8c21f039d479e032838ca34f197c09082c48b5316a41b2519587a2345a8bec2d703ad45ee0a59157801a02fa8a6c21f02390b0e09082c2a29323d43714ff78ee20c6c18e82b501560a5a7bec7710ed251ca782c53b0a6e0b94a3b801f059d05a61aa8168897f08cc25f4ef78aba4d2a701c5651c053ba6333946a9dbb00f4a454ed7895a2b1276ac49b28393b3e9aa933a9d8f48349744ea7842e4c7a749c56323293a3604983c69d0700fc1b24e81807a520273ec4e12765391e020917a96131e5c96049538422254a41ccb09107120c610d8830898f138c2634e33807a08fa714c041047d0dd621183749c3f157493348f9845a23e270dc03f06cd384e2b1881c9c23128c9ca4e0d84324bca703c21b253537fe27392889adb09d46b64ae98da22ba26fcc26d26e937d62bb94909be3011478244098d921022186c327061937b622193c897ff1c7c5ff4de9841e4bda6efc2232641375610892f09ba70d3c8a44913869e244a6e3c29d26fd36ae22493b49b2b12b48a34d918a0e4532007c00f1c3d362e2ae89089b0f15ac21c932c9af7159c1b34d738da24daa6b6c56f0dfa49126b0c5870b121e0a6acc7b1101608ea6a7c6b905c1351e1418ae09a7f069426c4d3d8eee1dc433d92429a731c8469c4d3b83ea07b40e84d39834a101426c4d35803e05bc9c14d2184ee023268bc58f0719344e03482069a1f299424f8a949a0733cc669ccdb093e2c0a07ac21f01ea081a64dc2f305fa097a5bcc58304992c5616881d2962335041348d5081f3142c07c8206961708540c34ae995d205d4220848a92a7138c28c495192a2254c2aa4b07841e086410a8a6095eb1b54647446b892e11aa573c8a71111251e24f84ed1fed20e65858b1516161254690462d8c5a1552418c0e726f2472a401c7991ef91cc6074861b07991bde11487ad0a45198e05182988ba71da43b887488a271e6c38544c7832a131a288c211038d13ee10d8ae6898f08440e4446b8f224eaa232c8bd10b21762206ced7297e38ca161c65f058503b6282850719ce2dbc2778cec813707cc0fd859b013603b4a68840d08ca364476c805b027a07442cd805b1dd206fc28383af29da3b2a232c0ed29a2119476e80ed0aee4efc1c884611b4e1034232850903e607ec6ca81d116da06f4746446587221034076859b08d6118428481f303f6131c5b681d1027a114402d846509760ebc6c544c788c21414284850719ba138c66f446b81da534472744658a12141c23084171a1d10361dd80ec86eb048ca2140ed897a0b4c0768e41081a157491f811f06ea0e5e09181211ce90dd628485070cda104a076c00f01da018c720840d01360e442ae804306ce217c3db85090a0e0dd43368413002e3954571808b04ce4f2a1bac37507220e5c2308e4e872f1034282850919be0e5c28484a30d52338a1cbc5050a12119a076ce41081a026c2ae804306ce219c40a87e5027a141428480ed072e11941ba845508cf334424c8cd488cb11946b391a71be91196283866d0a12104c08f8181029607046ac439781da026c77481811ad90dd604d8e5481db026c1c88e41081a1574021836710ce1f2c3f2885d0a0a1424283850b15f22bdc57d8af515fa251c232851101da048c76c86a9275903b61ba835109f6051407687b1042206541cb84671a7e359c76c807b08d602d4401446789f6119c2308d3d0dee131a288c5070a1219b4a6e841288cb04f4284850709c611540a2866d023e104a0dcc04122fa08fa04dc09b10723902052c89111e9026e04d85111c9d026e04d855d081a010c091836710ce1f940a58e5b038238ea007c4651c2e003c6d394e91c2602942e98e250842386a052c4651c2e166c0078da700b635ec6e994e91c26157c116839106a2042c0dc8e250cba144c7058c9b06ce217444288091c36172c0528e1116f2456470345139c4a53a470987730ed6141c22683b7077e384470d8e230e92) (q (ReplayFast.packedGroup 6 0x515ea2b953a8c6f18dca92557585fa12e2aafc6792afd4f7e04993deaa9b0104789553b8aca08fa98dc5d101264c6c05d52cd8ac644826adc0391b164b346ad5451a8a2303257ad59f15e953f63ca94aaa8a32cc41918c04a75f12e4a7e84b6991306540c98c8895eb559c57a4cd18f2651441a44c71aabe334466c849519c52c663bb858f2a22555250ec215041e2ab231bc3e30c6e18cc31a8c51076231c404191e7143a0bf43b8835d09aa00a43b48777193e1d3435684b9163128763b887690c1e18dc6288a1d241931c631b80f7077a0ec4628860907c6482494e954d18e114460ca84e30a2131c63b884db0c6a183c3bb82fd04f20ad49d780b12a7648341ae801b091a327c25b8b19a18a435486684bb1421287634d874c8c6f287430480d524c20f6c0d0819f2412549c31b9142943b185430483e305f217bc17e8b1918e1252650e95751291501e7d090d7202e420c2af94069c23138c5074b1d963a384457e554d85fa5532ad7c797069156b68598531202d56ae2458c8ea51b1e5c32251c5a38a3f5a942d2850c853c5e10a818498e318646568f1705e232a457695670f224a343c887710ed255b46384f17ab522bb265ac7952519251e0a1894698e331c45b18f17196956a62518ca8838b082c0e254f7a2fa1d329bac03d26152c66acf94f72b3e18649ba8c3b10ae21543cc88b911be14743228b18a9ef18643c9944710ae2154ad488b911be53dc3228afeab53186461d87930692215446f864519dd19063cb8640ab4f1e5c320928f2545518e923946324454dd6acf95a696334dd458c55a786921e5c61f55a596e2128c55655a39842128c56555a19596050c60d559faace08541078ab2ab3b12e41ff84b6ab371c4c0ca84e90991566616782d8ab2f0a0c15048439baa210c973558981ae0a9a64fc48f2b112d6664f832506522d6264fcb990646327a91ec791092e48f423555958d06127427591c8a8a351443725593846e0a7a127c05d049d56460ac81d68eaf13c43ab51cd8f0e128c8e6558f827a061aac6c1ed0a45562e34d82d8ab131d546474a6d864a0ca453653aba8a24eaaac3c7710ed255b2537c215041629ba5afc4e116bd561610e851cab0723b439d55818c2a1f5aabfc13908214dae35c936a8a6315ac298543380ba50caabec047010d55ee325954ca36746cc03f4e11963a38442508cd4aaf30a841a580a303d655aaabbc12f08a5059e32f8166a68313bc9a0525d8346497418e53b383564ecaabac4a3142555ce11c8135228518de2a3854d0c6d55c63c98346992b0c8c64a556f825e0572ab6c6ad0e992d461928b5099771e443c98cbaa6d71e4c9b5556b8ee20c74aae51b7806e46daab4c3ff0911559e10e95658422085c5555563837e4faaab0d49b08ad3346250849b19a1557e57b8af909262c02aaec5e50535556e6b98c8eaab315bca8d5557843e034c08e55558b1e0e2294ec1ed2539552e29b954a990b32fc5b1832719094ebe0378d1695a71ddc2468ad306ba18b265ccb6709c632e2647d3af191d31d60b2816318e91d56a87875495eb2bbc1058b60907320e458e8af4aaa708dc15155518f261e5c67a554f892e315aaa6c56d2a35552e29c8636aa4f1514a9355498142027c103554780260054082406980d20e32708ce1119e15516012815caa8712846ff5541832a07a2a9fc4e3032a45fa3e2c7c511e154f644b885695a72b4c246553b8d364f429b9c237046a08e49b95539893e2b2aa9bc9a7134a1552a9ac88310ad54ce2c385c2aa6300841c6408f811e0302202c4050cf554be10d851c868b083c194834528a25462a96c5430a9218da6ffc143042a0ca4278834510a6215c3f587fb1bfd54ae68b848caa53058c35c941aa8c706ac14b4ad3aa16122a4dbc3fd09111ba63748ad328c630ea374c6e9136e30b278bc1631e2d549e2a58636aa4b1dc43b4874eaa470e34a3855218bb6185aa8fc1a3058e0c72a8ed2410dc94f463b887690e9937fe9e88186919314046ff871311422322a8dc5870b7d18b6318862caa331e1c34186e28a2f13b40a1851724d60612a8bc77f0efa45b40ae5515984a2b2c2508c1a935b068c91149a386ba0d644d694711345544e026815caa23122424281730719543e1ae83590909543611c835d0cf21552936c499183926de3749463159926d64da89b70aa93c5e24f8217028649b478b550b87fa12e2628c237046a48ba3aad15109151ba6250849d159d1b9637487550dc9312e6258c50aa130c9438a95078d061cfaa59c48b29661212a82c0a7052d540e0fa848c8ffb1c4c0ca873f0ffa071a625cc4f0d06312a964c16525914d069a08740a9f312dca7c84b8aa030a5c053811ca9ff048c0dc54fd887e1232a7dc329166d53e61fd9470a837506c37154f7894653d63c8851ca9e705d417654f1891e35ca3a1c20b0f0e13bc25193410e8553b60b58470a5974b2c96a54e980f24e9aa6ec07304f1536610b821314f52f9e3c88be6a9af1e2c2758518a9a70b1c16c54cf83d6136207cc21f01f146a68d4818aa97313bc1949234a96f04f422d54b382de1042a51c1d71661527e0b1875aa9330b1c9115491858e488c0fa82eca91f058c6a74b9f963e0c8c5cf53058f224c12a46c6b708e54c1610b9304a9171e5428e548582c6061a600c32918014c1628a84a32609) (ReplayFast.packedGroup 6 0x13f42818cc8accb07b4243566380b20dea1cfc5cf073d381e27783291c0d0b8e359877705c6091415e565f80de597ab30c5b70b621552b2fc59707195976366848aa78715a49e1537183264dc49735179842601e48bc565b803a03ec13191728ce319d43388782acb31b243c18675091940c62109030acaf10dc820c4252081595690e858b00d201bc8b951458f0e1c5497391450e7d594e33586690f055946138808cac9f09cc922564d84324eae3c993ab0691592e38984e50e7559260a7815524a9591e1948510ac8b15b42df4341838e1fdc4288340ac871b1436185548c8b186c3224f8784323e1ab20c6b709361b9ab1fc6c709521c2ab1ec21900f23e1e7c38112ac77059435b87930692214c3f5889511ee2c2c18784290dc552360b2849b29194a2e94595aeaa5f1e54a9756398f361d2236fc78f2a5e22d445b88f711be1b7cb1bc75f0c8d58d6363848aa7a7013c9e9563382aa036c0eb5631a1b6438421590baaaab0e24aaa85938b261e0ab17cd610b7d58b63d6925aac574d3c15e86352aa958a69aa802f24aa018c15e5627846a0afab12c35b06ae0f02b11c219068d58867c38110a88b15cca228616ac3f19b420555e98a8616fa90cc61d118541aeaf4921920d554c62a39530934b26944d3802eac3b150c034561b88ba115434e8412ab8b571485a90e1087a3f6ab0cc4392161585e29b85410c2d585685a90cf084e3f6ab09c6150ea158463b887650cad583e3568750ac1b037c0eb560b8d461d42b04c5b70b62476ab03c5b30b72476a0a6c09b1cbd051e0a68005028d58162c585c28b8315b42a085dd23de17026acc22d04d2015c6ac560384e64632b00c58728552c861928b20abff06fc0e18fce97932eec592832317852ee65918bc9064e2ee25cbc325172d574e15a95d2997f1e543c58cbea45733cc654832916e13a0e2b18e828bcb179491555d58ad65752966c5ef259929be1098a6e936f1b244db4cbb8f1e32ea69ac6c91a6957f62b28e32abf71c7495b537f8b2e4dfa204c16f08114e16392938488d3140c2344833846620ca446c123111957e638484b890570cd4415535da6ca4d729c1c065270553f6a7e948aab7f192cadf55f7837a4faaafac7910a3157ce21894608c6f18dca9255f1802e007c04546378c1218daaf7c065011518de31b9524abdb161c2b885c2abd341ac21884331fc141a608c82a69fef09ac29846378c2a18da5cfc0190042022a50ed0ef20d214c4812463787b628748ff8636943b03547fb463787c61ddcaf486372b7e567c50e95ed060235cc647860f0bb61ddcacf83010ee21da43a6869b05a64d24045801900364834ae99463173d57b60328d16a0d34404834826b20492e7e80b90d7214641741358b9eabd7405c86b826b20b957a69e883e32b653c5ead7928b1e2d545e0249516aba7018cae955e78ee21ddc24695dd83ea1362ae6c4f32477229c4304b9f973e2e828e2d5cd238a48eaab2d565214d5716ae28fe1086e3f42ae2c43b087242eaab2d00d04d64162a7bc4ed09ce2f8250eca1d0c9a549283ac20f2519412e07b811c9e633cc4825826f04d241d2a24d49105352bc62c8825e956b2bc455a52878f2a4a1c3224a1d943a1854a92528dabce56ba472d28d0f2e0854a2488e4a74f0b1c923522b8b2248aa50eca1d2a494c7e16982eca60f4144871507b973a2ea455c93a7175541467a3826f20393dfe983907b20a209a47bf5307a60e3ca41358f32a60f09bcaee4a1d87c61ddc31b95bf2aca567cae28a1d1fef1dc43b494f6943b47fc50e94512bd218dc3bb8ff7260e52441804ff7aaca18dcadf92910bb61dc43b48ff705a61d3250ed5e90c6e56fc2f78a1d1e5e4c1eab286370eee164498f93072b5557a631b8ba2ab83579c9515565a3fe5592ad9c6ad0d4612e2ab2c3e3091e18dc2f795c50ee21da4904874d24c21a8c16992232b665144ab255a7886e0d9a50ecaf514395596ae086192b4e57a494d9564943b186450e95c0abd3186465a95a6abcf4a3c94655e5886e107c7ba4f319e623c941358f78abc73e2c7dc81bf2031241e7d290e5216e3f7484b890721b9578621b9460a097412c1369002abbf096418050538ace414aaeed00504da4142aedd4611e75576617282d8abaf15a487355d58ac61574828511d8abe15942b5911caba7164413055d1a1ce10f47ef55cf8b064756135930a9e97110cab74f1ba3aa15a42b590ba9e2b197432f8f4a9e27573c7898f15084a3c6aae7d5cf087a109c7ba55cf9ec610a47ae5219a1b610f47ec506ba17642cc21a8fd0a0c341847a2906b1e39418683092191ff54186137826920c1573691d8429087a42c2835c26f04d63cb27abc65d0d1d3cbe8358f571e3e09ac797506ba0d640a41368ffca0d709a4137906aab973d0482e95c984d2405aae3c1af244557161de9524ab87169c6784a1d996a287465455c199de4a6c65552919e82435c136905c943b1e5c50e9291251956fe2c3856d0b8556f6a3884b6ab672f0c5928bbb064656caaddd0b728c2406aadccf41202e09bc86b55b795da127c65155b599be125457e4bc78d562f1a7bec7710ed21d2c7be8bc78d36490a5dfcbc7164e0c8c5df49499292327aad9cbc325362f4aad3cca919e233bc5b8820f0b4e569aad8cbd717a6128c55d559f8d46144aabfc7010971))))) (q (q (q (ReplayFast.packedGroup 6 0x27fa499c2ef12851d6e0b284990eb524a61ad835d13ca137450847f9925251c44994553925a27fc2a987f893e33dfc79887391e5d26761ab835d02b211524ccc999149e29542708f30923b084c9ad455385f2008c2a296cd123a00a42a981f70442152c92d8b150ed244f414c82b8923b0be406f925b0ed2008c2a2913f14991fe64ff96f50052006c48e80b301c24bb44b682f924065c0c4f887f914a629745168a3f133a0d5c1ae808512ba01e44134a5d8a9e14f417d86b094a7008c2a287a12b020d2c3b881ef149b5b3415e4a2d94a629624f8c9ff123a02cc014801b01c225b417c92032e0628b4b7a89f107cd28d61ab835d0d52114a4f8c60d13e228943508750945b5bd497687f9ae021fe24f8c53d0a8a1eac30696ca8ff308343fc81c913e24dec4f347f9841a1fe43fb9153116637549978a2e93eb2594a388974923b25b4b12891d0c1a00b401180290036269248eca4d2c4a17bcb7a853d0a96185c976820d24065c0c48e89f514b227c4b808327214927d694389e7146a28b41938e7c923b0d3452e891d13ea4bd452a570386b60d749b284d503d61d941a552878c364a1c2778a5389c6294a526d6250c125bd490183e684ff09fc6ea47fd949a27c419387fcae035c0427484ef14995c064bd84e112f15bfe363950eadfb056422d56fb8d5a114ab7cc6c70956543ab7bc35b06ba520ab7ac63506b20d6c08183d4ade707d40f681d2a2630d641ad862907a944a68949111084a44c2b77c1a526c928f625184992dde28f43638a36ade30d641ae816302ca2762b77c48f0932543c51b475382061d4a4ecc9d928e228dab76c5370a8616c4b5b56eb833e053c0e956e9894254a2b73c22103a520ee10b91cd1076523aa35d46b15d956561929594adcb2d6c6578843190120fe41f8de8adc74d8c68b82bcadc31e0c2669546993b15cc64e56df87b6597aaa3c67108210f4e1e99546adbb0b1c17656db88ea116aaead61707b6479a2eec5db0bba1e0aab4c4a302c64ec2a06d6db06954a7e30986050aa9327690685550bc20aea55ec49d157932162ed85e1253d2af655e84a317b92eb655c8ba917422c7c5d58bad094652e25cbc6a70af12d5e6428b9716ae0ca464e4b9786462e5a88ec66d082140e636395688d3f4474aea90390ab240da349c6930d3e1552594c23d1c062034295940c95472c9c59484a3154549962f09264adb707bc15e56d980860d922d4c55d0b0616a2446c2a701460a8220ec41d111951661829459050149960928295014e0af28d4c04308724992310c49b02ca46a4a4644c181ee0af2238c3930d821884238837109820f5430c88c2a9eb086ca7a56d797462a0403c8acaa9e71b44a79446d88da362a1f7c05906aa1ecc3d883ef279d505e1e7965e8bab1754a0b56d58a8614ec2df56d3879e0e32aa0c88507ed4586074820f065e140cad794af10ae550442a88df10ae220c3ec87970432191430d80e90ab20f2c08885cf016a17ec8b0839ea5434a8408741c983260c9c0e451b584de46d2b68c0df03a90f1e04a83c6ad9f10dc70d520ba416207c4059272a62b142498a56cd85de098ab65c5c524c55b262a1853b0b895b1e3069200ad8b0fec9244403a6220b3a0d4c1a90806135ab1bc569235d0776abd82bc822b087c0e9410f821e077408a53938f1e214c42a88f711be58dc37347ff8666058c3ff53338f1a06542749332a70303a49c9528381d24a0c39852a586464a940c99380aa5f597c6b95285a50a472aa55c795295654bab61c189255f08549574f17842a58ea2ddc163042a3c5a2dac5b50b761552a39d473040d5b0601e8ee8ad7f1dbc24640b9a69a02e2b5ec5470a7e16fa829c55d20a55aee2a085390b7d589e11b9626ad730cf43d4862b0f05073e99281cead6f490c32b56b58aca17dcafe52978dfa4a5a533c2150432299aaffd5ff1f0607047cb42318462024c3d856b38a12142c9ac473d8ad21cf47ab56b1824610a4b57c65d07ed4c262af826f1a664c24a3a56ad8f56195ab55c4ef042247228e7d52f239e56bab54c1a52d4f088c0e956a589ca2452450c6c70909224e45088928d2b1a9434a8554ad430cf43198782aae3087c06981d4a6b3162c1c452e38cda11143584e7f835a5a826d7ce8b1cfe10e46d745dfad36177c26d4d3f8e7e4b8cab843abad3615541d584da8e5319ac3368d3e835f06bc394831c9217242c42c83468eaf13c49ac8756ad4715bc35845df86b615cc2ef56a1835200bab4fc3a709a94cc69988346ad3b162c24644dd835e1372b4dc7210e4a1552b4cc56908421cdc7ab5697902a57f2b4ac4ff09fa339a67dc50309fe13f468384a719f5551600a9544ad2716243648554ad230144223915aad07140c27f9682809f013c8ad45df8bbe1552b47c03f2cea21d41b2566bacee59acb3f568d902a34cab45c7a30d8e1c2ab44c01f02b95a1e2d093f2ad0b218c1b0568390da1ecc43c885d0736000c1b256758a0613fcb3a5681886210dc773567f89fe13f4b3c567d84ce14c2b3dc4ff0a0219741f84ae789fe140432e84212cf62b9c1f8567b89fe13f4399842109e559e639984f2acef140c27f85cf07314fce281850127e559d604a839aa4f349e4b375673837e59bc57384f4ace306fc27a566f89fe140409183f2acdb0e6cb35c869114959a63d993ceaccf) (ReplayFast.packedGroup 6 0xcfc2a9849509de1e2c1088519116a1fac45c88bd09fa11ac0af89270e761ffc17789ba82bf1254277878b0422146445a87eb117a13f41ac835d066a1d0c8bf87ff02be05943fc91fb0ece123417789da8ff30d641ae87f888d70cfc2a9892508d64c9c4d94743892a24b439dc1e501c6035c0ec807303151af619f8553139e0cd435e80f101ce28cc1ed89388d7b12541088519117a13f41ac835d22fe1ffc0b28a4b13bd043624a84ef0f16084428c88b50fd604343c584ef092a084428c88b30fee591c4a1446b933e0cd430e88c70d6e1ae44d14469810a0d5c1ae84692dfa24f2234c08506ae0d7423496fd12fd11a623487eb116a4cea234c08506ae0d641ae846928e25bf42354197832e49da235c50d092a25d40b293b100e612dc5274469842e0d5c1ae845b092a04f40ac818702c62592086c18702c6275a042c08514be257433e846911fa0432234c8b9267504363c8849506b20d74371846b0d722782042c67d092a1e2c4ab80850aa604340da89190dc623f445c9584836b1254a5c410d86b60d744bf832909de2514386871309aa2942042c46912ae1e2c33e850d092a0d6c1ae810d09aa260c04289ff2ace494445a88b3117a23dc4768859036a25fc528832924f506d624a92f7127d02161ae835b09aa10543c5867d09fa12543a180850f5606d44ad8955127a25044ac871312a60cd430e88b111861ae449941b58f560d741ad84d506ae1e2c27e84950a9e14f42a58545042e146445888b311da06d40de86bd14a226d44e78a5b0e2620c439d89390bde035c1e046bd892a085c28c88b511ee1b8c35c82ef13ad06d64bf896112f225f448c83350e264862042c67d0e860d741ad84d50f16125435e82170a3222d447b895f06ba0d6c26a867d0e861af43c581b523f60be424a8085132624dc491898501ce0cd48bf4937810a264c24a82170a3222d43f58937124e01e40c54937866a125410b8519116a23dc33e8085132645fc07180e701e224e449786e52262169c49b499386ae05e44c3cf5f28c23c9235ec78b092a255449e894112a608440de91fb116e247c8a992f2821b1e2c33e850d092a1c343b286bd26ca260c4a2810d12aa24f44a0895304220ca40de88b713fe454c8fd92f3123d043633e870d128a1d943c58495042e146445a88b711ee454c4cc8329037a27fc4c389cf05f247ec91c893901ce04324c3c78b0cfa125410b8519116623b439d85ef116a23dc371867d092a1adc35c86e50b360be48fd9253010a27c41ac835d132651c44c34999892a257e4bf893f8dc624661ac835d0d6e1ae44fa46bd8ee21c343b7878b09fa0d641ad835d031e07d40fb848d07aa1af4277893d12fe25844ba896f042e0cd40b286b7134d1af61ac876f06ba07d424681eb0eca1c3433e8495128a1af44ff9251065222d44bf897511ee11aa35ec0230a8a0bbc17c826523f64c3404291d91e62266c49f892312be261410b91cd0d7a0c9c4c446bd923214341a6835b06ba137435e8998934f188c9fe474386ae0d6c1ae89450e1a1c4c38784d514a225e44aa8743027e43c487d90fd29be0fda4abc46912ae269a4fbc1a32dcd255e09e960c88d31054234815912ad26c6520947113b92676ac188b292af5bbcb068357136213844ab8ff088d31ff42278468928b1254b5591c9042e24f2234c78b0a1a0d641ad835d128a3f9c7f28dad1fd23fac2779701127a4d9426a8217031e07d40fb876f0e1a1dc424683d512ea11a44b749458cfa14344a289831fb5255ea308fc2928b1e2c24a835906b60d7426e936509aa07d43b7848d128a0c9c49e897f12ae25d24a2c78b092a27dc4a289ed12af1adc0b2821728351ff652e849586ae0d7424787fd092a2ccc51e44958ffa123c24a96ff28391ff6247835906ba125424381ed2a1e1d9c29196ff06ae255c52b84a12b02114c3fe86ad14b11ff61ae8357091e12541ac848703da543c3b3852312ae5bfc52b84a12b02114c22a82d5027a19f41ad876f09aa07d43968787133a260c4bd820b063a1ff24a8c61b2b811256247854f0a7a152c2a296cb092a25445218a35228e267452384a1146d28d6247835706ba28d4599cb3308a528d624a89750a96151429e854f12a200b41ab801b06ba28dc0ae81431fea3fc420b8fec892b123cb668a3509295b364a5849b143d5b2eb658a0c813b199c04e56cb8932252aa0ec49f283928f651e894eab931e347c349c7865e0cd42a989c6945f28bcb7a89c6892b252c24a8a0aab0328f451d546d81d224c2a0ec49d12b51e9e3d3925aa7eb480c4ff535b85f627fa97cca072dea270297ad3f52c4528c630e8a30a50f09a479b527b8e261e3439f515983f61e0a89ec0450ad651b48ac482f8ad6507204ec129060a0b14417809c87f3140427f83f89eff08b401e809525f139f63d391fa962b474c35e4a5d94ba4fbc80b4a5d86ae42ca52ac0370aca17dc11f4a538aa62702527d01706ae42cc2b58f4106b2293c13390bd00b20d7486682fd05e20be48db92d3143e275c4ff894b084a109c3c982192a51293e011853d0a8a264480b95c904de417486b826305e649123e3d1a306cd01fe3e3807e849f16141274a4ba8e2291a4f0c9e128e2292a516c333066a26ea4c1d701145a260a2a9c55301a227fa526c213266928fe3c780e90c36169c93d494385de)) (q (ReplayFast.packedGroup 6 0x1f9c0ae88912dde130c50843c5892a08a20b4c16907ca286a1acc2f3002109964968079132108a63cc822882d324b44c88079129505064968219092a1e6428e8141116e281c8a996f5114627020a0c0e90f75025e197819528d101fe38f88ae805300e403f401184ca00444b68495143e00a450a80971252050445e885902d247fc2ec89fe84cb004404b921713c900460148011092a008c00d84b908d100a60b48097005a008c014801b13ca2ffc4d24169944a152c50f87f90a061e1c389854f0a7a004435886210d06139477a81692c96241413283cb078a230c35c847113ad05a60b4862109ca152a132c359224905a63108a1f0d0611c401185450d7a154c132854f0a7a004435883cb0b9e18842a7853d00221ac404b835706b20d7488d9125225a3fe483c856305a208bc2c2816921d51af62388621143e1a0c2a7853d00221ac41ab833f0602099c88d8531209d11c63108a1f0d060d641ae94710c42153c29e80110d62025c1ae84712259152e04b892889671c4438788be88e328341f5892887970d6c89343c98d721b8a0cdc76f0e99025e0088a0b033612cc23883e306b20d7438b947107c2153c2a583032dde1cac2828a1f0d7a1e1c38a83310d06025c2a989ff066e1eb41eb83cb2a4e1e0c35983c911ea230c27f8a10812f1c5419280970432085448f40978d061e1c24a83471a7e214c27288f7012e5462238c47112d912ce50a80111416287c35e854f0a7a00440cd86b1060600b4014854b0d0613ac43784b30aa60b3c14d90eb21120c1488343cb879628c44e1486f8e2a0874aca48318986224cb5244b386b20d74a388011092a12cc52e471787c61c5a35ec19b144911c60cd8a25002211c42788a0a88e31af4008894f0d7a11c41938a1f0f0e1c540c983310022082cb788831138a21bc513889707b6039c4984897892a45fc1eb8a3a90df140c4d3483180225bc410584952dea154c51392351bd2140c51d885703d20f8ca3646bd8366153c29e801103361ac4016835700360d740ae91c483375bdc35e83e303361c5e00884950046006c25a846883371af41988a110e2e1fe41f0819b09fe287c1ac835d28e2252c50d892d13ae1e3c30d80e912391fe650383d70d791d0e10a95ae88e3287c008835906ba11c235ec4950d7a297239dc77709191af600884b88c43004450544c387d653b2238c6b70d7227621e5c61b0c46272204bc35906ba1adc35c89b0810b18dc2604011943e021450a801112964cec45a88f706b20d74a388791092a0d5c4eb8163036a04f435c80970dc50f2624a86e30d72275a114c4652b0906d610b92c080230214008835706ba12dcb7d4085810a00443cf8a0d06b20d7425396650a450216042894a82831e444a9410d910a239c7ab408580220214b7b8a10810b00443568165036a1adc280849506b20d6c238822909860504042832f0f264eb40c586210fce1fac41a810d0f3e561c3a6870d0e3e23141e587c301c60f241ea89e7064625ba1e5c195079502160a08165092a02143f3818a810b27fc3d083370aa6050435681650a02117cb7b802d004600a41ab835d106a0214086c97b138e24d40ca810d0f85130e11484c302ca12543c98215268908a623881b500221af43f387eb10a608a42618793289908a60a09447028220d435681650a02117cb7b802d004600a41ab835d0aa627fc19b87a10e760216282822908b61d34177871f145a06c4042947303364ce235ec0110d5a05940da849506ae0d7435e81412b1e116a39dc93500f20be44cb46bd892a0044356816506ae0d7426194b71615130e00891ff13fd11c600886ad08be143425b835706ba114a235d26b2be911a60438a4e8797063c0cd896924465264160948f12c90d362ad886f120106d6008835706ba1ab4b7e415f843e034c82541418416084c49040978cfa116a008c011142a0f8c04b896d092a008c00d8087149e129c51283e1036a5bbc0ac814102be252c10983d7125d06d63c4878714b5057eb77814106b20d6cb5381f702be18641ea8a0682bf5bbc0a0815f125a039c97c415fadde06d41e5834d02be287c35b8a0c87970cbc19883350aa627fc4fb89bc869b140427f8a40836b1c4c508415fadde050411181d3031e47b41eb894d02ca28aa0a0c5031296287c50d8a0d125a28440b287870d6e186c07482130e26050446391ed112e220c18784c307950506197833514a5025e5128011012e2852086c0e901ce28ba04bc35706b6025c08683c107ae0f842f793f5041e0ca450389511435043605980d707c20f5c9fa8329140e286c9c0892c812f06cc014801b012e0f8c07040978a7a152cb1283e10c2d021619f8553137a0bbc17c89d31312091c28a4011929628942348085002206d44ff809714a21254277878b0422146445a88f7106e1fac17789dd0a2a55a4060826d05f22652072c3272495025e24a84ef0f16084428c88b30fee0d5c1ac835b06ba137422d936509aa04f40c781f50ede071c246832729ca27b2008c49509de1e2c1088519117a21640088de913fd004619f8553021a050409f84ef0e2612543c582110a3222c444f81950992240c45a889509fa10541a686bd02be0bbc516846b01c6079404b80e701d2039448d89bb1386004441d8471111e4f1a235c211092a13bc3c58519117a13f43ff89d682bf) (ReplayFast.packedGroup 6 0xef43a749bb8ee61dacab649b9a936393a4dacecb09763b6234cc6990aa925b622e8ebb08a51f263e4896c9367156c2af8e009363104433687190e9926be10a92e926d6058c122859b29ba4eb22a6c5a70a9926ae5a88b5a93532b7c55483251555180630086070aa9269e30a960a934b180c307895493471a9c34b85549343268456d84a318c9268624e849f15b9267e4cf8abd17ba127c560499f957e2f942508bda93374dfc6b9436380860d8a4ccc65f0ac21cd42e8868f11ce207c4169458932f159c21b873329920da24cac49b2591044610d811092ef13a44bb499387f6121a08ac1a5022926462b68616931b01b468949898f4255b24c2c93503a117ae05785eb052d260e35184b493030914914858d029925fe080802e92fb07940c5497b89c22f424bcd427244525de0ca9277282637a24bac21b244d25ce09183f692e3151c2c6858b00e200ba488c555122216fa4b7c4a70a4607b49bb45afa59e093a222c66d088a48822d6c5af0a4a16b24b6c03528b5164e2c785928023004464e469380221a4a4b5c011253d25a600896ec92cf00449b345b5802216d234ac0110d29177e00885de875700441d5496580225a6a4b1c0112d25258600896b692bf004473f41cf8022073a4aec0112c51033e00880ce92b7004499249598022581a4abc0112c112556008964292a70044b24495180222f1a4a7c0111ef9253600893b2929700448f14945802255ca316c0110c59250e0088d3c92830044767493f802245c249ec0111d8d24e60088d10926f0044906493580224d0a499c011248524c6008919c925f00448f9492d8022476a495c011229d24a60089150924f00448a1402f802200ba2aac0110aa9249639985f8924714bc89b40b9807e02e41b349218cbe4f0a419c1210cbe20ca48fc1f922b121be108886e8a2f127c28b46238652188a1abc42d06ad247620f913c923700fc1b1491986524cca48bc71d0e91245610e91ce920b15bcb004903814655aa414c3fd105123d6254903891e72c446ec48c9807a58da463c5672d9d22fe2b59052914708745334897843256ba449c5052d7122463cc8cbe80330044154801924a921be3c593408a2f082c28b4831807a4f7a414c5432a451ff63c695088ff3082c8e647e78f2603022fac5630be91eee251933b0f5b16ec45a47278f3e475a38bc0371ab11bb63dd82370dd91c469bc851a8df3037c14f46ed8f5a564a360c66727b63ba2184c22126410b7e0d296d0805709a479c4019937e08d411b922f137e00ac00c86c107cd0b7618482dd05be47b2360c235046e4702320c0e91f0d1536320928f2951130ea7984b48643186c83a423984322542015c1030c6a589a00cc9bf046a08dc628935526c6470415b8239064200843b892b703fa1da42a8802b046a006493886ed08221c5c04384b50e121b12190c5510a7e15342a383208473154429f854d0a8e08e4190c3b107661c4211cc9bf18a224ac4df93550ed208dc11a82b703de31448e0877103ee148c24784db0eee4dcc37c823906421c9c4b589d50d82283c50489e30986139c44989148f77154429f854d0a8e54da393c9bf18a24d5411a9363046e470415b81ef0eee4dcc37c853f00321da43b881f722b600840fe85230aa200ac26d84110e2e123c11c83210c3228a43dd8727078218544d547bb937e08dc6288027003203843d6c3bd05411c9e39387bb12c6259c4bb89710f5a26023ddc7bb13de27444f489f313f20ccc360878911911eee29f854d046e1eec14f86168f77554c4d789b9134226a43d6c6c110611c9e52489eb12e60c9c10687272aa626aa393ca450bde25449018a048e2f1ddca954711aaa654da37cc7690a461bb6010853f046a0064256951b010e1b16830827913191af613b85c28c4713a493d46218c5e0afa2e4c22303a116ee35c81630fd620dc47b8187291e1b8c2a9c13d15a1153e2c682752459152e23a934e800f197c003868c8a8b186c00d453d895258d2052d641014a523226ec6ed0df21e0a24ad41f0232462c030805f232d11c66798b7109d2339a234c5830abe09ac2d5441b8ad6157480d43df84d6391a1e5c7770ed21c2a1e2c6c50b310d0e3c694a706850d7600887230e4e59821adce1114250d6678a8f4f0cce3dd21abc43108364432158c42d0856105c887426589ce13c42768d26828357fc7f9402d8422083c1068a9280371e5c94a4011803600441e2935a804708549458b0a80370ac43fe801100460d5c2a2835d132228542568a0b005a006c136826f0e020bcc1318fff20021094803401b9296006c158802301161ff40a08011092a0d5c1ae870105f60bcc78989ff13ae04f42dd402d8ffa004425682b11296006c011808b0a7a15140a086390b8600b41f18264805b3c9c008854f005a0d5c1ad835d1ee23db47b08f79083e12ec89e8a391e9a0bcc26e82ce82830504158c2fd0021091e3d1926282d34b0c0fb89168283286c0a0899102d2008c1ac854504c60f2c00889d7125a0f7c9278a07138203c43118247056220a48f08837109e17244798a0d2df228521e5c0230a8a098c00d855313ae2704123808b1e5905061ac89d702d20d6424a801b0046041c0448a4f00221c049ad84950036008c0838089149e0044016835706ba050410c8a152df212b44a58a0d141631d40c586c11e26))) (q (q (ReplayFast.packedGroup 6 0x46ac8cc4505a7ba466a25ed273092300f49ee43b5901a1edca1e4397ab6a0e46248849f15f10dd6652849915d90d6e46688e884cb04842064201952229b454f41fb804a0a62086c10d06e907ce43488850afd0536a5d814881db118410293ff278d026e57d8afd09c22c0a007c09b001e09941cb872d040205341c8835b0e5a141428481f303f6323c0768eef03a21ccc4e1439184ca003c0a6809b0721053612287810ee61dac4c0814d0d5e4e22100c09b04ca1aa41cb872d04020e461da845c8403003c04d876b04ca1aa43bc870b0b1a0bf41cb82350ee60dac2e1839105a25314100867b0c010e4613286a907210fae2c685c2872f09940f981fb13760e5c1f5813d038226ca1f5c35b1b4d0ed60ac80ec86b709940ac835a872f09944dd809b138e3a221c8c09b04ca1424283956105b10d6e4dd80ec840327041da417f860a1b02085d4c10759026e00782650a0a1424283809b021609c42be8063298e12dcaf8845b0826150c17982628217003c04d8265021611341dd81f303f607443b9876b0e9a03b2085c00f13a6397c122839102fe042c13284150aba0d8442f87b70a0a14246a584b70daa1fc49e5410b84ca10544e98e5f0aba0d8442f87b70216141428484b70daa20146ee417f93a6357c6f28e5f04de00dc08585050a12538c985409b848a1e043b9876b130205341399296801f3774007809b1cbe1bfc2828509191e026c72f89d31ca9026e007850b097a0b4ca6882650896010404d84150a0a1424283839702fe0f7c73b8e7504020fac7388cdd19be46ec27194db10e508062838b131ce612ec57d417fa9a20994225836b06da026c085867d0402532c589835b0216141428485071ace26d44e4817f19ce48f466e4201872e01042af809b04d6042c2cd822d04ca10543be87790b321af476c8e77040209040dc83550cce008440581b3101203b42e586988d7b042c1adcae3139108061cb820103f604f409d80410abe09ac1168265082a14142838ed91d6e09040dc835500ba202c1ad87b1012200ba285c4bd027a003c04d8265082a1ef435e845524b223ac7518ae30a1523ae1358265082a4b4a3dec5050a12003c38084b6897b003c1328da7089e12f436a85050a12323c72a44bd8b3612f404d46bd8216272225ece5f0216272425e450b9bca0f7c737440d80861ef2102c4612375003e007840d0a1623ac2b6826513a625b42a183bd040903b6282850708e203b427184e116ed081610281f307ca1af408e49b9807a4f0a475c00f0a1634847028ddd1aaa09a413284151e3637749688e408a170ee4206c00f0a12142c20688eb26b23b0a475c40d1bba26e43b587730e92003c13284150ad227444ea96b31b6e3b04a62844d0e663ad475b865d137a1a1c47388eb10d2221446889d71d6612ec4ecc39f001a5aba4ebd4bf27da38ba4eac5090a164d6474b49d1881a003c284850b13a21ccc9ac8ec093a337742b48265082a51dc43188d906be103400789bf13a2274c22949d18a12142c92c93591ce126fe2b494e6881b37744dc800f13a226fc20689d306a209944b6865913aa16147118e0b008a265a4eac569045a099420a89d528ee3ab434788e71012173c2e88e9b297e38b24eac5692991103600789b91bba27441a8822d04ca10547128efb1d5e1614966947710ba274c4b686590819274e282850913a526fe00785050a1226fc4e9c709096d26fe4dc8ddd13a20d441168265082a25b432c89bf259a1ccc7128eaf0b0a51dc42e840d9012173c2e8840c937f26fc77d49d18ed61dcc3a482650a0a14244e88dcd298a11347718eed08c227544e349d184ca0d44116876b0ee61d24283856513a6113421f8dcf1b3e36fc39985850cba33b46df84bb1b7652fc4e88da093a71dac3b987490a0a14244e98dcf1dde53144e38ee508c227564ea84e119bd2756284850719b9274e1a885070e66271c70b8dc30b0a531476c865d19da26d4a5f8e3113a317448cf49c78a0a14244e38d23072a2c324e3c50519e6126458149bd8a1226f424b8ce4937b141467949b99cd61dac3b987491c7604f40f981fb03821cdc4d9c1d316ed016e11e8811101e2364468868f0a5e45aa007c00f00b6397c4d98265082a3774720826b25a1016e1dd8e5f1366099420a85090a0e37746c1826b00b606fc0dc8121024626e471b49ab93562dda1cac49919c9076606b81d884cb0e544de82650a0a142435184ae937b271c4de8e54939f1bfc2e349c7872a1a8c13249c583862cd21cac76b0ee609944e2874884cb0e5413289c71a390996282850704ca273c26f84e51729273e283850504ca2e3c2758b8a938b273c4ea89d12942274c21d89c493a7373c21c89d293ab108420f89d387723aba4e8cee5086e0ee474f49cf872a1dcc3b589c70e9a34724e3c3950a0a141c4e394931701271e282850709de13a468a49c5938e27124e4c04123a9271e6e78421086e36fc6ba8db2938b10b46e149c3877e3bb24dec5050a1220e21f5ce7508c239c21cac1f303f6141c0ea80df137a0e541f58c3309c230aa1f5c4eb09be30e21cac1fb03e6075406f83950a0a14242838c35186e0fac6164395937a07cc0fd81d32942075406f85051d0e270c1d983bd072a1ce461e49c38a0a141c693873705ae3b924e0c733137f1cdc74849bd83e607ec0ea87730ed6) (ReplayFast.packedGroup 6 0x12dc36893ae9c0300f42824ba797422eac55c8ba71e2e2e926f2d5a31849377602495f102b9373e122825f0fe335043f84dcd981a4a6c610499b933653ca4fbc26920b111c623889f716ee138c6764dc397b22f4c2778b249b7f1bb40ea81d70092256a6ddc95f09ad282e0fc8a0a9b6f409c7aa826f22090c5618a8135059d36ce3c592749b5b1de40ae4a2d90be28b26d3c9810d6136864dd965d0aa90d6e32f835a9b3f012caf74d838d9a16625cac16f172935d68f48f3a9acf24ac1804c9fa722327a6b0c5370a861ac26afd391052d356690e8389002612a48ad4d558bd20a526a5c5e90ee534fe5e1822917a534f631289a292db1e8c385877b0f461c2cb45876f12d934b610383170ee5349ea9794f29a47323c55f965f29e5347680690a704de3ce268ac5890da5344eb2d8294956f26a455b407180e2256a4e4c583139134468068531213907ce0f98fb8997f4034968909c997b046c08c86ed12964e6264ec55d0ab242e249fc93f229931960218fb882cf059c8584c5195de56a465e4c398aca575a61ad00b202a059c80f4c2ba12a43840b390ce95f72c0c5768aad12322bea5eec1630fde14522fec1fd0bfa0af252ec98114b92f1e0558298972b0ffc2434b8f8ada2c3258dd24516352e2e3c786e697031e443c38d2c96df159c2b592cd20a92d7e4c0867108b12d462c5965c95530ce43b987818f022aa22f6c5ed12c52cd60a9802e82cf059ca4493c69627567409d494795762f4c5928947179925564aa870a96231dec0ff95ab1ca12c3e2778b5e961b177430b40cf8186033a57cd3e108b5299e25b8a6709712b8e30786030d952b7e26b872a95bb19c4910420383e2080c08e4adb93ce09721a2c6b90689098e0338262946b007451a4ad193460f2a560c05122b92afe247955a944f15ac5134abd8422083453d4aa98e46155251ac013146929b698a86cd0aa9299e23b845a94bf085c53141778a42129c0bb4a5d8ce2116a52dd213078110164b284048d9f164c1c646cb8d9e1b2c2aa4a5992be136a2f3c5e70ee5295e3c7879119dd294e37786fb0ee5294693282b8949f17842aa4a4ba0663f0421c904482ef081c25a89c102ee04cc22d437586ea32a2524c6f50e0e1dca523c9590e9d291631b952094870e2c8f3847d2372081a520d6db096d28f6587814a94771d343b78599125928e690491f0929f1bb43ce894f0cad28de2ee8554946b007c4ae4a3389524d3a518c1f703de074a517c0652cbe5b8a49ac981126a0b623c1c56d0bc21e0a516c177040d1e0e30b833d056a16342df89550f0528ae3d0940c94531d1c4c04a2788724b42512c7330e7242aa50fca1f1f2215647c74a1f8abe15947d94749925a1d220f9d013203240540f98f8a9437284440944d992be136250ac96509a9284601d87e30fa245ea4a2c0ab1289283e409823a804309dc0104a0d8dfe17141808589263d282e3ba84da940f15a47144a05a35624923e7c03d0f9e00f4a3f49ff8d8e54422c2c5cf2d69076e2e781da8a6b42f482e85850a69271601e892089a7134c48fc5e707591346268891e8043008404648c192ca136a3eec1d702822cc229ec33906ba1dca0f9c123037e00ec0f987dd029514d686c90cd218a417486a88c121b500869ce804b07ca57b42b885c3276e171c08d83af07720eec83486a90b8e041c0108063003e259c2a0801d052e48fc030853d0af6150c29a8dd91afe398c5038e488a6b0bcc031801f00aa105442f87bd138a0b3c29a84d1082514d620a89d913fe0d4c5028569141614d47d390d1213204a47bf49c583464a9c18a841313b227fc50289c51417437c504cfa3140f025425e4a05a13642ac843809d21a527fe7ce90c9213e423c9059080938b14d47d390d1215212ec4e24535845a1ccc29a85cf255a3e7a4ecd01f202640747fd9019202a230611785358ac2173c1a984bb0cba230429a8879111627621d4c95f075202c24fcc3a909ad27de27784e116dd02262b889f700960ebc1ed83d5020202224fbc6292a651196232933a93eb03f407983e693e72b84aaf49f180f2084c8d2889693df258c3aa428f87f65a7a0d5c28f035627b697582ba93d715b4b0249e98f3e148a4f3c06b00ce081a4f2c26f25a5238621e88e11ede35ea4f1c1cb040d278638f874c80231a7400846bf89421afa4efc0ab040d27762d386e493b71c5419396aa93af407c4ead0e504de3d224e9c2b52ab919a635889d10cd219ac32786550ee52746af486b0931b159411e400f801e26322c9c00f0b25261600789849223003c4884495801e125226ec00f09b9177600785dc938f003cb7049c3801e551a4e0c00f28e5100e0078402937b003cb5049bb801e59624dac00f2c5d26ce00795488ce3003c3384981801e594a4b6c00f2aa9170600785c081eb003c07a4939801e358249ac00f262124be007938691d7003c49c4133801e04ca466c00f126921ce007931290bf003c9034805801e465a3f8c00f24511ef600791ee8f07003c49746eb801e1baa3c0c00f238d1df6007916e8ef3003c8b64773801e1e0a103c00f040d1dae3c395068d83050cb7446bd841e0c8c998924c8d5f003c4c6838c8d33003400280ba8aff003c11a87450e8e180c914855486b7156c1ad868c801f003c72d457da69a461a285c03f23c91426194933c8a0f)) (q (ReplayFast.packedGroup 6 0x585caea83e3076248b450d85e126fa04944d184c1254e485c1e5848f08e234fc82f90dd04d6406250dc6d51d823b3c7c590091ff6403c80c803f0b06106c1b28ef710ce286cab248319f32403c83f8e011061185e29d86169c2f385c6064e019dea42da591ceef23c90b2677685c705910cae88893ef20890b26164808d044a47fc0688e01240647ec3b2832b077212dc9c884b928524974b628471216a4fbc80c432b8592380404691fb0ece1bb490180d105de4e94083833f07724e44a148303174e56c458e8b232aca105401880492b763bd420d832a9c0302341f182c9011a0bbc11280731c02123c1a58e7b8f0a39ba700c3b91bca3ada425c93705790cae9f783651f163ee443381bd10960caa642cbad1f3200ec7e84bada7de00fc7c54abf8e3e50a24cdc76f0ee21662164c301011a1bb45d68abf053e17849c882c90c6e184426086cb28910b264cd808d0dda0c0455f8efb1dda171c14f85e1190a0b5c73d8613059132161808bad157e0a7c2f086ed011a266c30986cb07c612dc7888141097205d420a96dd1356390255fcbad060202347769391157e18dc260937d274e321490f82d705a24d240cdc767033532162e381071c02075ca284abfabe24e445d68301011a266c7768abf190a0b44a7993949df74e441808d9f0096359c1f186d0957f1bb42f08d191abe04942b982c7157d321677685c7011a041c4cd848f00e6380408d83e3180e05040eb8b2e975b321430a8c85053e266c180808d1dda0f8c031921f2bb21ebc25b84b9175a4dfc5744e8da01a4fbc84e4c8586020b94031833b190a487caec958b0afd32161808063011a3bb4b0b92bd190a185c2b9921f2bb110362068ec08a0b3e647e8900f0076141250dc7d31d19103620693ef0abe3e647e890b5037e286a206cf8b1f72403c80c81bf08193bd682d826b201d3b0685b93ef203526563c989949d67096c2aa499b9dda171c4cd4abf85b20124a638d67157d266e4cd83e301192eb62b986ed0676574c7608da693370234083899b174d0b2637686cb272257c4164804905a24d2401742c98dda1b2caec82d9058e0b24a1485550c6616625d3d0d71f42428c80b919b10261f4405e81c321a92b8e86d90d5216610dc71d4abf92ba1ddc176499b95c60c0455f82d305ae0a7c30a8c8f0ae61bb48c094f313363b049f24abf86022afc3768ae30c0a184c3658ba700922c8a5d3c6130602181477686150f5e1bb419d82d9058e0b9c16485551d6659742c98b1d1a361caa55fcd9f157d2b8e180833b1dda379457182d3175a1ab434d857f29e657ac5d34bad8ae60c0419d87af288a185cac885dd175a0bacaf54ae39bca1bb41808efb15c63bd4aec81d72bd6050458f4efb9bca023408383011dda1ebc77d876f0eee0bacaf5940724ca547c5d64efb86020cec77685dd0c2e15d47358ef580920b449a54cbfaaca32fa777c65f20153bb61f2808c9db3405c8418fa123ea4362767d3ef215a42dc82d8f990b0209ac9ba4ea3812a420229ec7a30a791b0610586c08aff183c2bf4097841e025a5c0c2151db1291637681ce93f3085476749e187ca2912470c04311c1259e2b2945287931e4c1e4436388720d8a49ed35512cd24c6376893c91eb1bb449847238e463a8a147c78f170106b610891d081131c941474021811200820d5c1ad13f103ee07d81aa8cef1e844f046018dda180218ac677062905be0b788f49dcb1bb42aa47f1848a1fc2771c20d25e91d5e10587568c7f0d4c7bf409789fe025a299c78f0c7d0fbe29983ee9db318749464ecf892658ea765c32722893b1e19393708b83176c2e04ec388824f9250dc40d201e3e6450d91ae881b5184206812120153b06aec82b304b60042620cc4118293aee08282069d6f405c9f790b2829b010c0a64eb595c2526a759c45d107139ae8358e3a8cdf19bc7354b1b96361712757c03d287d3ab625b84b90da22ba42bc4829896e20a425c4c9f891e56aa5e0c5890b1612e425b8929091a0ffc4b84135826a081a5dccdc317a64cf45e14b2b964a2f641948bc29647022c0328c9e96432c845dc832906462f02590cb2b16422c8a751c2cd0635322e6798afd19aa32a46ff8b70907f33cc5b88ca9107e322a74fd101204a3d4c8da90f89d3725347434c8b96e24b9c6454af995f20b6274bc92909113a468979045224646d47bb4e89864632424b4c79d12d2195c312869307953a1e055829a9cff3d0c82f8269203139de22a81332c35267609989c28a371e2c4ce851a9ceb046c08b820694db29b43b94e739c5e382c350963e92af255c3de4e718f4625a256acad5159d2b1e5638ac890df0c9c4374ad595922b54a5c8aa49cdf2b2c5fc949f184100ae806802b20b139ae336813a9c4b38946084e5f984208a46064e5b8c562bc272acaa9059d393e33682d89c8f4094a3090ee9c834034a30909c9c7742cca3090169c6f12dc25c8e31888651c2700d0a71f2e403483e80931c01033e0b980ce9c5f306ca9c8c209c5b083c1a44c03864e300a620cb3b06523102605c323181530ee1148c3a980f08a460346bf84161afa563cad5064a2b1a712d4fb1879301e5678c071879388e0a78155005d301e194878d064a2cdcb618c07027a497a70bcc2706522cc2708cf1f27de3d422f6c76f0bd9382e565926d1841381620a84b88da3) (q (ReplayFast.packedGroup 6 0x15942fb91ae881719c42054b5985161552348c0dd00a5119e6b98690872f0e5c2334aeb8ae24ef2502c565140a08fa55bc5cf14a926a64d48ab715e60c8c575461796b2185a6d0c01f1b413bb653b8bc3179608e45ea4ed9979a2aec2508bd69d9f162c1ea4ec1abb63c72472c8e5040d3ace49c85549d5b4bf42aa4e8182b2117273dd2d31e39380655d8bd3093e2f326d0c01d0362279a6cfc0db005d34ae2b883ea80f700e403d4cc1a5b22bfa65fc079042628fa348d39f09151a2e34885290d152cd60ad8b34992f160c2364c95a46e01e42518a98990f4d3c641d181104212142438595273d314630e8cb4983b15c4b024c0781ee541255fd46b18a1267655f90f1133a06fc7d54b6596422d5c5b285a70c2d2ba6ad78349197634aa30bcae9190e0c9c66045498a92185a5a2ccad0b4e32aa4d1cb45134632dc1938c828a9b330c66c8bcd19ae328c30d854c97bf2f645e1832517752f166578ca909c2329a4bbcb7119ce25dc6794bbda4ae1d325d3c47106552e7e6518cdb06522daa5c1c1bf142116be23085ae96cb2c845ab85a716b12d767df93ef21e23f8c21190ec968b268c1948323192d2d0e1948c9491d3187430d8b4288d323bc47488650f6e0d8481190f308d2419a55fcabf1f5a07047c24ae996b22d9255fc1c3037a3fc2132cf8d20423eec8118265204d0086010811901192abe30a960e826b1dec3b6870a826304c409a4a53a1ea43dc39990f091c33f3c84e90ab11c2422a4e2cba3184a169c611499d9f764b4c7f14265837e099248fc71d123e0f02490cfd1083e3f5a472c4d113391f6e3ed86448bcf4034969909c8bc7178c2f3446788ce2bda466c56d07d519263248da090633074565849b184920a6b1a8e0a8e5733d458088e519591c8e3cd874c8da307bc1ea42c7858e571a34bc5a1237518be3cd89548c2305042c8cb5d155e2e0c5c08b44859f0c44a1682ce8b1f0a1c759450597b22eec5e989db1649045627684eb16ed02f6655822919dd008605e82a70041022e0df8fde8043045417d808d0c5e141405e804b0116018404694a51b3e008408a82fb00e658d408d83e32c16382c85195eb180e2e82282c08d020e045436a80bd0a0a1c2437f8f1b0b1e0b444f786108b1f3c6c8358e410b2242e47cc900f1fa2163c25e45058a0a023408a82fb0c5f123c2c946119c8216447cc900f211a271485d4593981a08a41f18c208a0b02f434f808d020e045436a85930092141435483e31c5e3ada2c9c08d011601940308eb72c6a0f8c7054505a0d63904add85911f32403c7e885050b1f0034740454f80ca46521e5c76f0eca1c2a08ac0bd054e02347768073022a367c025808b294a01841f185c70a9e0c04112834b0ece4ebc1e5454f9bca171c36895eb17450456046811b00e6045417792030696379473d4115817a023477685c70dda0c041f1858f022a17ac1e041159dda02341f18de50602041c2e3854f1d6e12dc25c9471082a2ba422181148a9f023405e8eed07c60f6c37685c70602163c6f2810700ca4dfc1c5808b29e620c402482d30a9e3814735458f822e37941ed8a2f0b1e3adca7c94bd0781163e51782a9056e0aec76c806305d2096c31788291d5a15522bed0a31f4206f47ec440da34653ba1e5d07b1bca57aa1e2c41f22550e463958bc525362f6a164c723284e0c6208ad5bb0a9e3e6483f80930a0902f6046810727222e7c1e582c905f6045405e867d0df61c0437786ff0ae61a8c34b86a905a60b5c4b5836f174e15f41e28e8d190a1dc449b9429063a06bc0d194b307c648ac1c8840c8afb4e44a178b9f12d602342f785930b1e1c3426081d72852470c1f18af51a0605045b884710a35142e0eb95c502822daa18bd22b04522d6a05ec50b017a15d41b740bd8a16045404695f127222e7c1e582c91dda02f42b685c30e0a54cc260942f053e50a449c8313062e0b646ee821f119902f678d850b022a0b2404681070daa15f46ee81b30c2202f480793eb1f3102f678d80bc8e572ef45e2832517bd184678d8e01017b2eb41b293ef10ce3e2c3e980bc8afb3c6cae28cbf0b2238048078f992bee3f42285c3b9082a023408382c90daa3c6c72085912176403c7cc803d1242423428582d10e121172285c2c90daa0f2c0468107082a3c6c72085912176403c7cc803d1242423414f9391285e045417d82f32be22e7c2be811b022e142c2548a2d1c024fac0d9831116411646a308f8b203e00fc1b3886710c61f4c46c80bd277206f480582d11f71142e20a95bb0daa142c82d8e01201e3e642c193748a171054a30901f0a16197c80582d108b915f614f85e1285e18443cd863712aa130455f8a488a9f51847c5901f20123ee401f857d281d045616482fb05e6023408395f107964ea4a5294c70a9e48b49d2804b0a82150c2c892c5059e0b6438086a30d52294c1f18ba70e563a34681811527ce26aa739c32919011b0e361896a93df58c44f790b3086e43525c3d0ef27de40925aac23702724f8450dc289005d27be218842d2169142e4f78f8b203e142c80749efa7de3e644dc90ba93472d545c3832516b90f2e1dc82c91dda0f2c2b6808d2c0a2e7c9c885c30a82585c35183e30e122b8c7178e0b08ba01244f743cb8592023417d83cb0f360f8c7398e5e87970b24179808d05f64e445cf83b91dda) (ReplayFast.packedGroup 6 0x8dc30a957120a64dfc30983b1127e11c495388c1135659741cb90a2822b080c827806b04f6057c1418311091e185469c89ab107e36dc94d811519450c46827828300d6057c14e929d0c2a414c4d590a3163a0e5cb6f96348407413c03583110c2a09e42cb8ae105fa080a2f2c86f195d080e25b87af046e0a7494e82030bc24124178861307b63dd42f2848d13761104221959d12d6014c57c825714352b86827806b062208dc14e815105fa2b820a8d20902a247c2570c6150f5e413c03583110b2e09e414e929d0406041c2f082372092184c1d88649191e3a7c5d392a71355165e13d85ef02be03dc14189ab107e165c41cc48f25363fc22cbc27904aa09441298285053a08dc82e431185fa12e430a904f04f20a740359209020e2c741ed965f2ae23a446458115173e391a035d04f0bc20a7413d859720ea420483088f31f7618545d6841b0c260d9442e87b300d620e436a8415175a0d9443188d905e61aa4ac88e8d27de419c11589ab27722b6c188900a907342047dd95911d1a4fbc810901b0b4e317c6568841153901ae13d90811f76418411b883900d64dfc64d82f327de15ec12e84b120220154844406ba0c20bcc75b825d072e01ac570483989724dfc9f78eb720223c7480d883900b21604844c45f06fd42065e18bd514ee21045d8507d891e56449158af516c541d617e904f04ce41d420a85e7053a410c49f81c32b223bda83ad57504ce56b47bec2fd1639165e2cb8f7d1f1e41f417988209efb0bf42cbd04f050a0cf411b86150f5e3e3c15a8f7d20fa01bc2cb90749f1f4d8c1f34f7d9f1e18543d7904f046e0ad415984b91efa41f61f383b10ea53df619e962b0b2e3df4641507b85b2577c59a4f8f8c2a1ebc8278285067a08dc13c825304aa0ad44b589810ce23e3c59a8934a0b30a1482c4f8faaea2c741588f8ea0b308dc82c5079a7ca0b5cb0689a316422d7283acb35126a25aa82ad05503ad41a65d68e8d27de404c1e38f8a9f77403c85b826f1e75103e2078fbb05b1419e80f905fa7de42ea82ec01120b32cd402982d916aa116282ac14f02aa2502829c2792081413e1de829e859326ac74640d99f0a0ac416489aa8193032406c802ea09742cc96990169347268c7205049a0924dfa63ac12d063125fe0a0897e90df32a44378b5a961331d40da40bd817a2bd45b18b089d774894a4e8543118123d680f8531217523864f382e91d750ade93f965f11ea587415b431782820c5c470504985e24fe2821cf8b25a63e6264bd0a71e72427464b9058927f40a4816415787fa25aa0a8c15102ae24fa820d06117711b1611a86c4a073006415d503587624a9c818c471205b406429890b4a053406486e826f1e8540963c391789d132f6454f8b03199e32fc67b4e7388ba0b4418d49ab93563a247398303064e26aa810ccab19ee0ca45b94007a04640b48129021117e001a7a8d46104de3d42812d0250dba40b265ad02928c243ca5b1c0bd045231446244af1a6fe0974578806707a92c266548c5b16122dc24bfc22916c623a465a428f851e1e2c3ca8d3081fb03f44bf4e31a6fe38c4aec50279be215a48d793c1137d19ee22182d10cf5401ea5a82d8a0032c1c9464ff98706360a7facf4f09113fce10c928c9fc74b4c0dc8fe29bc338f49698de09fe32d6c657886f90de32027f6c5690d1246ba1a1c32506851cae62f8cf50c3a1caa261c4c306013fae36e95ce86570cac39b8fc89f1f33546518cd7122a2a527c2cf8f1f093fa6496874c9fcf4e4c3a14fe5917e15a42af911e9f9332bc6308cf717022c0a7b8d50309ad3d8e816853121ed3d767ae8f711ec52f7e5ef8eec86370c6c18c876503d6148a7e1c4ab07153f066398cd719462f3457b89f115293eee33892249f6754f4a4643579b6e409c96990f085630ac41ab4fad9f663e3c5b28fad085610b488f4fb39f0a2d948979135086244627d6d133086e444a7b1d03120753a267448cae9ebb413c82090349d5b01e410043c5abca3d742108f6285630ac41e284371d590f1615883c5222d3eae57b8bcd00f22a527c7cf8f085610b487b4f8fa20610dc8774f8d8ece3dd2570c2451042350424587670c910b26570955f05910d5e8948357223610648964f85a1fe441c21890f09eff069426b4f7d8ce225aa7bcc5a70a650c56a00831493e3058c4f84f7780265a227bac76f0eee29b24f9c2d113e6471218ac25f15b60c543f84f71886e107c8214f6f97923bb27b6cb6914e219045ad4f61aa5a24d275ac2d908b63ad457c4f5f9f923eec7fb8fe29ea741249f791169e9f1dbc3bb877b14d93ab6210910a93e727cc9f04e4fa04e3eec0df8f8c8807557c727841083f717a418981fb080534e65e98bbb17b2210c5924bb996562ee25acd3851a721552439c87316b23ab27a6c00f040e1abc07e802e814f003c10380a7005d291e3ce8a469e6313b407749df814e277a756c8731d5926362fc91ab13193cb600b9266948f1bb45234f2792b246b278fc477138d3c5e1c987529e2b2ea41148ba0980b2cc41938c049e2742ac854873321493c462548a5d26d13bbe77783689df7085c3dd4d4ba7b2352c33146019b06180277bcaad16b62dc42328b749deb05440e5800f005d298610d821114c13bbe8c885f49a4b13a46924d7399f2128c6794bcf97ae2aec24d8bce8bef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x480c4d58f1b20ce004425a8b9f2b8a0c0c16881af2462123415a8929201e42c484680311dd1004620a9043002240b215ad3ef2cad05a62e18169000e15b430291470b8e16fc2a180df04460a7c89f893101b105a62e183e30c2a170c003856d02d21bfc17583eb24063c6c15a8b2b2b9635d4833843106c2219c3e98e7f077a0ec483442eb85fa05a600386150b86480c2b685c70b7e55ec133854310de0b4cb51841505ae05a474689ab20420c6c13d829d05d505a60b489ab0bcd21be003856d0b8618542e382672c9e480c15a89ab13de2e7c739829d018920d68f58f3a8f73407c83282691e91170e1de85c28e0b073477a45c38b86001c17d87b88b87185400385c30e1217bc38285c704ce10542f3829f2b2241f414189aa8e0b001c2e187092aea171a15ad00d1e7227dc15a45c38c2a20d44378007119a15b438295910b863adc1cb914116a11c1614f87050dfe1b542e190671d1a3adc59589ab11e635d449c8bad27de10c41898b22919b001c41a88cc90df20d42e3800686573d4c1958b86906b0bf40038615106a21bc41a80070c2a0a7c37682670ada16fc2c585892b5a0b5c64f8c8f1a22014c4948289135521be2b6959113a120d641a82672b222c74ad648358c2a1f2e13380c48d971d143a389b48a6755dc22e41d983ee0f52003c0072406001c29981d903ee49848fd87650762136c07b80e30f0a089473e833705f20bbc56d906115762f4c5d995b1164a2f4419981632a7d14ce1de800705f6001c365883505f214cc3e54835ab222c72299c5ef05f214cc10d925b0f0a1474437876904421bb417783b107ce583489f81d52c660f5409e895b070a2c22299ca9b14ca2a7453b85a72676128c29947cb927e2a62365c5ef000e185436582f9127e0bbc3e588352b6225546b98c95137713bc7a1495595fe330458184ef250924fe5e98cef15fa33c403c85a71e8920d600382ef0c2a17bc36582f9051e086c28e87cb106a21be57f8abb198214cc5804835828204f4753893f00f2370a3e5caad164a2dd4a748b4c8d9729c454d8a9f1532299454e8dd509460be47bc8a768d8b349469746c384221472335c2cd2851153657c92a7200d0d5e3c886e28593075c0a08a7116b62dd4b268b6c80d7419c36e8fdd20364efc85b4007800e01ac83082790c2a1b14309860501be033406e82c90daa2cac64b42c98602359c36596dd06ad01ae03583e30591103e111936c85930b242078605000e1854035829f20c23a3412c8b2a881f0b2400386150bde4d8c14f906105062f7a204c2d1035d0d5e5908e8c859309e4003c3bd000e01ac30282c904b20a7a164c6150592001c03583e3053e09ec16b8e8d20420bae0a08b4116b6210453842e984461be414e82db8bc20362164c0070c2a17bc8338e8d1f921cdc49f42b5a13a42ac2f384312145096611180d983aa485474340c593de410c2f3902d20ce00460e1873716ed001e00380d90c2a1b14062870106020b5c12d825912aa096412d85730d8a0a0c159858f10de0044336907913463efc0afd3ef1f750316827800701b21854362806b050603148a382c8818b0acc2b9830104b6163c008866d1d6e320c6384007800e01ac06284ad091e036430a82f302be0a7c15a82d913e6035c7e042b5853e0b4406f951318ea0b220afc0c505e6001c1228d4100d61e9425584ad091e036430a8283056a103c164815f1f8209462cb93ef1eb9031600380d90d8a0c0417582e905ca5764062927f053e037c0268f4b2cbe123425a80cd20f5031606c830104b21854335400780d61b1412880d900d6185436285ef06020b6c1728259081249fc14f835701be3eb44d58cb50a9a001c83d8f51018a3dba204c2850f9641ec7c28cb519b22f342d38cd684a31e941e5870b0fe21b0a06cc25504a2094c30a86c505fa036420482d7106a255693f829f12aa1a7634e896a92ab15cc25a86b11a6a033406e802e906b15cc12285e105661f2c2aa80110cda2d7441a440984a61b14035840904465bac43780c9053d21be14e82b520a9102606c825104a61b140358409094e21bc14f8eb5019a2cd2437c283050a2cd457c440981b20bf412a825104a6091430a86c5096a20d4335927f053e27ccb2f82d92a2610244b5466b8f963a32188c2830591036612a86150d8a036418880110566413a188c25104a60ef418840d985fa09441298245106a03642b986b105a60b5c335890d10de58344d5486f8ae620e69f28b5c906b328c66b8af719b231cc9748515173e20d40af884f112e2a5206ccf850f961be406c47cb853a0a0c15a90551355165e85890bb084242d21abd2ef0a4607ac0f789ec8623416414f420383aa05544ad4115ac2a108cb0c407b8072010c786406ba09e0a7403582370bde04540a88af50622185403d848f017a2d8c915407b8c2a0c448278237053a01ac08a8151082a080c083905317724dfc7dd8bad08360d9c42e88670f661f2c40a91af202e40348088f1d203648ac02c93cf093201ea188d04f046e0a74035811502a209ec2f782830c2a26ac41f8839209e08dc14e806b022a054430a9053050626ac20a929d24121784851861307b60ec4b2f835708e2264c26d8c8f0eca1aa44aa4115a09e0a7403592092ae21854188848f022a17bc57a8b6319150c4608a8203209e0a74035929d2412) (ReplayFast.packedGroup 6 0x41a4814494da502098c15c40f181ce03c454146d3926a1b4c51b4945813e04124a0d061027124fe5838aaa926f13f428085031a0123961dc88cd8c1a001a45fcead135121ce120855f280521be4ad813a80b71cd402d42cf81560b3a425c79f0e9920e6376884a84cb019c13246318c623fe2147c50d051d151e2a38e70904f0bc401044d3815a134a3e5c237149d05de25681768f77151c5e047af80ca290a16ec33105b91dfe3ca8b148e5715bc5064341841e0d022f6c7770bd91be62c58d588cd315bc334405b8ac2016a2efc5730bbd04e658f813917551b1661e8c3709d22cda14fc29f0a76489232cc65917262e642708b8c8d3b552c3444679959a2fbc6078b81185d04e65ce8ba915722af43c887ba803304e433c80188d134f44a90467b857a29440fb92228ce73c9479584371e4119ae4ad81d48cb31b1427784e31a51184e2f0946325c918465648229159d18165fb822917f907ee0fd87728bcf085c53045db985a2fec9828c3080e344fc8a0807103a9006600c89370575165e3b38f4e878b0f14413454f8ece5632234c8210ea62bc2174c65d0cbe42420eec1dd21b90a7ea4e81a51d750996159825c83ff094c4a041dd9e86406498490be82af0ee4003409da136434c843809d2195004684190a3218a424c04e90cc800f001c008806b84ee0082008c00700420be400381dd0102020c03582d70022034c10f8a448023077406b806b05a60b5c00385c303ba09c40088615053e15cc2f086ed04ce0f8c1ed81570f5e0ce4141894d1ec20c744cd855483bb01ac16b83bd03ae001c03582d30b86185413882d70ae6099c03985ef077a0a7c0ab82830d120f5c81a41579356099420a8838817b110cade406b80d6037cac880bd0eee0be400385c300221854b069141029e055c1748c9f09722b8a0abc29f0dda186413385ef050a249c74688f5205a1cdc54f8caf1fe633da07fc017283103667f288bf2076156c81b406b877a001c14f80bd0bb61dfc3bb82f10b86004430a85ef0c260ec403582d901b2020c040811b022e0f8c4a28b55026228b422d932881b30b6414f86ed05f20bc490880d92aba19ac165862d0bce07741f340d985b218cc141950d15f247144d1406b8dda1dfc17c82d101b2046c08b87792a2e249c20a946f00d503661688049053e1bb43b8877705f209c41339211010e01547bb841501b219ec22189372aba3c6c195830301fd036613381570dda1dc449b890d0cb226ac7b18a1d196a156c36e84690d1902f605e960d07620ef43028613017a0bc400385c304e2004430a86ed05b21f2c06c8d8312d65434339845b0972123428f81ff126903662a684b4818b11e423b88e4817b0be4003826700221854062854f000e181437682710982035c14f8e9b091e184c17c85c3002218542f7811b07c6036425b87af1b0621cc4d580bc8a9f0124043805f146a17bc1d883d507ce0ba47bb841502ad03fe07f872a82af3f2472088f50e6e40b2062c6050dda001c17885c304e2004406284c10102035c14f8e9b01ae0a7c30286ed0092046c08b83e301b22c442a789c108a6360c0ab40c5800e0124043805f146a099c0088615077a0ec41ea83e705d203122a7c15d2a8a50bc3bc42899eba14c42cb4011800e153c008406b93563902008c06b0c2a004437c83e3000e1c0425c844f082a4e5423e847b004209c4260808304ce019408c811b022e0f6ca9881cf05f21ebc14f861114860a2434e46f980d6004430a83e30df11cae807908d21625b047cc46f9800e008413884c1000e008417e84b9082a035c9ca847505f2020c13380650236045c1ed845b2a620b440ac8b35053e51bc521869d935637821e9c6b902c645d2195d01925a642d2008c00700d61bb430a80110e020cac1e983d707061a7425c43d387ce479c2538d608023001c01082fd07621814003806500d6021c024957d242200841388615065611ec23a847d08b612e428f83d70a42479c00883d30c2100462a180112dc626f414181f715bd0cae25b83d7292d01ae035854f000d01ae1958007004209c403584c1000e046c08c8021010609c413380650c2a0bf417c82d305ae1bb4522829f0bc23a6c1ed91e7292e358420a8455090239d419c82648657001c010827100d61304003802105fa099c30a85ef07c60f6ca4b832b163a3a0468d903086570be41954611853e50bc696942880d7001c03585c385fa0082053c0ab014d01ae2e1800707ae479c2a186f70c2601940438049004209c4133957d0c2a01cc2f7960d00d60b4c35884150c221a267e4872b02821e1c7b64611853e0a0c132c9ab04ca32d4298855f1ebe43a44ce81211fc501ae0038065010e012401082f123ce150c00b85ef00d6004414195988bcf11740eb9429254e100c7f7861080d71cac0358e6a8b87001c1de80650042021c02482f92c1a050477b45338cbe1a2411e44bf80224fe218dc4b728863dc2175c43725a50b267dc94611fa10ade13983ea856b114c299841283bb480cae281410b2205a6253854c81ff51845d690131f16402c25f9014802349fc15b965f0a6e03fa003c5c307c6001c2e1816900221be406f86050e12096489f960303b90046827829d0b86480c376800702d21c2424786150ada171c2df82670a86162c2c48e8d13560a24008867d2d460b5c25382c88023)) (q (ReplayFast.packedGroup 6 0x23417e921101fe4df40b382d305ae1ab420195150021059e00c83b911ca0f8430783b10dda27a40f58adf03da180c3cf808d05fa099c07f83d713de059c032949726de3fd422e840282cf1e7c32488312095054e04682671c2e344209bc4751b0500661de801911ca0b5c3ee40bd8a3e0f842b994452a42585c25386d2814f0e0c2454019877a0062037cb071e89014e238832a8033239405381dd026e06ec00c82f105fa55d417c8245091e1824ac88ad515e2269200cc1dd014e04dc30483b90376123c037801905de0b940eb8316803301bc47281dd026e194c32681bb0772182430383d92cbe054c0eb893505b2059c02986ed060208ac36a8315017a006422d4153848a075c17d8152826f077405388e500de06ec09b820385fa0be4577413787720ec41f3848f08d20bbc17982e5026e241a0ddc0a700de06ec17883b9076205a60b4850a8377029c0ee806f037507ee84b8f3704de402a0ddd20303ae57640a081ba83bb029c03781dd0ca619340fd82fd07720f84aba84b70c22297430041fb91ca41845d141dd84f2029c472806f03ba0f9c1d883b926c607ec06c870705e657142f781d702821644b1f854c83f7571437682fb097212dc22d847507fe0fec0fd83d50ed21dc492d898908e2418419541fb80a603f20eec0a711ca01bc0eb9203028206ec17980d883770c0425683b92b8a2daa0a9c14102a5059e3e5859503f5054e5528b37165a4c1459d40a7877201bc22e850a80df0ef4053806f11ca054a053c2f905fa029c4728aee82b73e2c780826f1f490556adc8ba2814f2394053806f02a70ee407dd6d724fa3b0206cd6d7138a3d12053c06f11ca0b442f782f105fa0be41f083b9014e03642a483d705f2054c111832081b352549238279048a514457c40a785a223941f080a70c261bb413c82550f3e183c7f440a78bc20bf417c82f10bde0f5c3768279048a036412980a70446080a06cc2590641029e1a28b3501f626ac57c406f91ca01bc0aa83e70762029c06c82ef05f611a425c8159128103661dc80a70762123c06c41558772239416881550e5a056cb6b8f431e923c7479b8f3b086e409a0adc15500de23941eb82f90a3e1d3429085ef0dda183c49686ed04f2095c101832082ab148403783b911ca17bc2a483d702a7054cb6b8f431e923c74af08f3a82a7480c376826704f20c840ac81551bbe19ac918825302730a2433c406f8c1201ba053c48f00ff0be472f406f87c2193432983b911ca0b44037807f2dae029c36a82fb05e61bd409c841508860d647a48f0113723c7209cd6d7091e12c409c882108ea41841e28ba4827302f40a79141091a271c06cc9551e2902f660d8a4f03b9029e16884b9096e05640a9815b088640e40538e3129e5029e1808139261a41840f684bf2d7e373a03fc48f05e20bf417c82792aea09140ac8af115f101be1f0864d091e2394168806f05f60bf452480a70962056403f8dcc814f0ee425485e101b25b5c60d83c50ce604bc33a8df1235e104440981af0fa20a640488f0103765512037c3e111ca0b4437684b9096e05640a9815b014e059c17780bd29e608ac0374167877212dc22f84b9088610542f0864d05a21bb4180930d03da181c2cb848d104249948308166814f0f8425c815b02a6056425b85e1091e239437682f105f209e4115824500de0ec4303859706362bc44fb406f80de11f40534b1f907e4a6cb724b15ab4a2dd2588c47d096d2c3e20a95149613574485c4a09a032437c50490c6960f06047ee4ae185fa18161f283e315c2055c3024aad889a0f024bfcaad06522bb2474c14112fe2d845c888e900352b861f195890c0b379417c8604868b54541a24167860630d4969908d02ce42ea4d2cae11849144e376851307962694b1c49f7960e30844fb8b30960f308491a8c0c948332ac5b98ce9123233da308c2fd148255d2302c2f107ca18145838cbb0c223bec584821518212c265838cbb1df616ec608885315d125de4bb847110052c1e61d8c1495f330945fc8c0d25d22b2a578cad5188238949828b2d18022fda577cde51cbd2b865fc89af18192b7e94996171181289639b8a2521cd2b6e86f873521c12b3e6018c16959b48c4a9689c2957b159495595fc86432cc46118c0d06423062555d2411715035e1f280d71527055c1534a83812a0e7a532cb2516ea169c5b94a4f949e13b42758b3c94c3520c0d8434598362fe46068c2516620d146134a5f96de4482037c23500de00ba527cc3d09e22cda521d1bf0cee4b9251bc597091926664cc8f46945b1db49a3407fa8a201fc70b4a1da01a427401592d2943751449118e16941b301461349f393e62f4a4fbc4e3183d04de4fb8d3e8217001c15340ad826e02b4267810a859f156c1674725987240742ac901a82ff17440bf44d5a492484c14c872509a927de4f9822916890b3e36e86868263081c09882ce8d8b44e436249f3ab8633ba397c63b0e5d266e451899a93db228c4f68213152524ae85c92d320392386376892b11c20bb24f6c8a313362bba4dec78b0a3926d65878cb88bcf179ca7540f1a3be044c0788bec8fbf21ac3ef49999e6a3ce47a489991e6d106e20d900f0abe42da4d1c141165d26762dd88529337086c52f486f8dda00bc43780e092d739ec79d45db8bb62b324aac0d91f762eb41b288670fa6) (ReplayFast.packedGroup 6 0x125602c87b5279d10162c1887285cf1b24202417785f208aa050c71309c236ca04fc2eb0e06028404f801d092a113c22687a90a4205dc05182eb13660b9c20a83bd05e25b5c4cc47a98e0601341d986ed088600746dd844f016604f406583bd0ea22cc46138c2108e2307c3c594b08e0705649ab423384665082304d51b1d9e16fa2abc6090ea114fe7898a2515b5104e8529095060a4212175c3bb1c7a0b5c0c48dd91cce0bac72b418984ce008447940f1889a37741f19574813b0274226836f0a7e104c930409d813a11340469575089a0dbc29d808d01fe01240ae808700c206cc13393010aae088c402923105fa12d4246877b0e060ebc84f900d0a6e3e5a04ec049010e017c030844d01fe05740468b7f013a082449780f105f20854109920114fd0276226804901fe0574043805f00c2023404e80f10f5224ba078c44d00922dfc07f815d27761d4404682f924022b1a04ec0ff0092021c02f8061089a0574908808d26020dbc29d853927761f2c497957505f20b4417e8189096a1fa43f688ed22a62014918848d0eee1dec400895d0e060ebc1eb9429053602740788737150a29fc53e87fd150d20160d28ddf10be0edc505480181fe023422693bb242201240ae808700c2017c49782fd2aea2dfc3a887770ef6257438183d7285203c454447cb8092113407f815d011a1ea611195748f4b0484365c1c123510ffe2b983ff0d951c1e22593d28e0703fcabe84b92a26018402f822313c51b4e2b696170da616fa378c6f1087210cc86a46f19fb210ac7ed46d38e061bc45c7441192be104234ec20b041e2b2233cd32b1219143e32e850e8ceb02cc15346738f2e0cbc35c938d112d19ae7c684848ca740447fd901501da402a326c5770896013a325c271004119261398d2a8c23162c303c56f285505261f1957e828f10bc0e08146814b1974091880111b23d5c0a4868d0f0e0292300c0491e9517fe13a806311750ed62af826f076a34ca2e0c5e11b8e54022cad2a1112d164606f81d7267e584a2a6c8a30691134ea4c8300833f1854900418d80ae09a407d410583ee067c4b840c589a652543a88591020a525429081d309a64c74a9281d70f3e036c376895b0e9e07dc51687512de6063425580c50a9a12322c8c6ad1305153635686ab096a0e1c49644d3820a0ef40eb4105820a0ec4269454987ae52f2269c10507660414a4a85210f3e07543a783d709a5131691d8366820b0414a4a854901be13122a4c6150209033e37680cf22810416a4a95fb020a13141f18070820b0f8c1eb83bd019628b43a8931d1b56152402686ed125212344028069070e254c0824549877a52543a8844f130514de01e93e91c65142e01e80371e0113163a894cd078112fe9ea931928a511f63d59262864301c412fc60708fa097c1ed85ef0641097e29b856d098a0bbc17c80d104be11f42ba857320c212fa262c5750b860f8c01082671bca56b225fc6f7051211744a3447d80e20ef410f853f08d70754904841392960082201c1d70afa2cc21ffc79d0ade1d142ff864b14523aca1e2c56f0ee625646d34359935620fc99e96e4868b4d8cb2a431ba0164a1c82b43178f5249c2185c65f024228f20cec21509364eaa0c5c0211e8102663c786b7093618740738213066a059428087431082214c42b884f0fd622540f488c303160c3c04c84c5024e0c2c03a8077033903be67780ef19550a2609e82ef05f60c5c8ff920315762ecc5eb8dc305122f4a18bc0d517460c561f28a9285cb0b943ca8be685cb2f8c3c78be48513058c251821708d6061a12cd6bd2d7615b4b2289632d39095eaac85d284ab296420842038ade27420eed0bb25a6407a0ddc3e514ed05a62c596d282cf107c89d415387f625bc291876f299d0506341951d29ad04e6043938318e212d472840fb806e46ca05ec6fd0cd101c61de80118022239419c81f103f20cdc0ea94511c7100461de80110ca2348403888e50772080c2e386ff0e1203ea038c3b911ca0044328856d056e348403885c12b7e171c4c887bd05f61bfc3d287090e3e49c44f79451143901c647280110ca215b415b8d210bde1bb417e82f92d7659144c8858b07ae1e7c05e8521064258cc03840bda4e20c8200cc2f90119004600c88e5011a0be417e8aef077a006437680110a3e148404680ff24220bf40a08985034a02f4ac881d71b7e26c425a82d703364e0a05ec0190022023417e88e5104e1bb405e83d70282075c0a086ed00320ee400880ff242214844c281a503ee594404688e503464b5417c82670a3e17bc0ac83e1159a04e20a0c3d702a60f8400c8011011a0be417e851f11ca17bc376860f0c06059c16b86ad0e8a12d453686190282268c8008b3882cf00640a9801101fe147c413816702d22ef416c4169a6de4f4451a416782a600641dc83e10762004428f88e5104e05a430796510dda4dbc032869d1475054e00c8011011a0bf447288270dda02f41d883b9104e05a41dc83b1011a0be416880491e96385c84f908b213a4294806891d214102f616b80bc80230f5c37b83e111ca00641dc86ed011a03fc90882fd00221524b0b815323ce088c93889850ece07d40d2848b08262ccca228c7115c5004600c808d04e20f84472860f13d207bc0088839057a1a6c34440118c1e0ec447283e10dda27a40f58adf0032))) (q (q (ReplayFast.packedGroup 6 0x3042b6809112761c5a075c08f1cce5174a1a8707002a03066bf8135067207c40fc833d03a650a430940a5826a368c0478e6728ba0ce40f881f9066e029437f8e3903a6302430b86ad276e354406094350e0e1542060c339066e39440c08ab4814b04d46d18dd900823504ae78e5c811f376409a8da3008235042b4808f1cba09ac120881111b2029472593e31c6a197c06080eb0d19030609a8da3018203ae21d8e5681831b5409a8da31a8237640478e5d04d60104120880b105a029472593e31c6a0b0c8d3865f024204e4728945d087e204446c88150b0615a4117833b067a0cdc4df81b9279a1cb41938301135e280c6258807049209f471340a59a8237640478e5d04d604d46d180410482204c3f1880b110a1974214873d12e646142748e56811f04e46ec81351b4615a40208d410b360624503880b1022205c44288d9018238d49f18e4b0cba048c214873d0a1e0fd49e68787014a023c12740c19bb204d46d18189140e204446c88130fc6202c442882d102e350409c8e512882354402b859b0ad2010469b81210cbe0b0c1188e4b08521cf41198973278e461428793cd0f0e0664052820b018203aca0a42319a8204e472894411aa2015c6ec81351b460624503880b28ba15c42b4804106720cf421f93d322b635fc009863f071e3924721940906a208c471341399bb204d46d1856906760cdc21a81391cba06245038813102210743f188d91c964f8c71a8121277245a436a8d5104ee0c020c4c06b11e504e66ec81351b4615a40208d4104d60904408841d11b2392c9fd93e31c6904d66ec945d05d60b446bf8e35007a1a2472e81391cce197c09a8415089a4f0c36e8e5082734cfca2e41359bb2062417581350d1239746bf803d1a8204e47f58e5082735174028813d1a82091419d877b066e123c180827900e602747a580f1027104d634482d11c6a517436a933f1cce04d412c844d1712398c3998e568d1351743ba83390eda0cdc71c82d715d60ee40ac874b13550d5e35c83568cf70f9407b4677919a0a9a309cb310adb15b46d1460981fe0572302c7971c5917ae0df8f7a828b455c0a245e18ac61b2a2eec7330e6a3d522e0c47509610d6623883588b53284446a458fac7e151c1c4457f96fa0c945a94227844e1552060c7ff11fe03022bac83903de148a2b6c1bd1c71154600a942e8a671604a3a930b1196000497045139f720ed49e28fe129863f5c1b78fdb082a0eec7c1803d0e7a1cdc7e744db8aaa24b42ee874e82ff15940bf44d3800a46ba260c7350d15107640888d91026010432e841d0a1d096e013825a86ab32f4010423386aa08ca0edc56503b5089e2a8822688df194452344678ae21be222dc2eb11d50ea63cf8916860f012c98040a78d9a029a0a9c4a702a50b9e4f6850d133502161f2808481c3013407082dd839a0bac4f142db9e22117214ec30705b90a5e10d877e852b17645744285809a1c1212fcf1f15b909763a2891e84b700741d442598ad214ca113c54305cd066e11b858e82ab069437692df25ba0e8c1eb83d919ee1dc47bf81a919de1e2c1ed83e907f6055454d8ce107aa086c1b8846f15fd05560f792d701f904de3499638824b252c90440f780e2195a068c78f0f1233e2063c20b041a083c531408587c623940688d19018e01ac03980850afe144c01082710d12130493286130e3e066c3a694910f0a0b441dc845d163a39ba063c0c701a3183c07b40c781a202ac93088e50bc23464042857f044e144c570819b01a2031c52180ab09a60a5418083db02aa56c464782591e5e096cb2f846681a302142bf88e51a32089c2898ae10bc2301c9be812501a2134c0f5813682ab23945708085044e055212cc0850afe239468c82270a262b8406380ab1486134ca28422791ca4f5c5708d1913c208943de83eb0b51089657085c6826f0ef408e40f791ca021412f8d18811f023ca47408587c603dc325808481ef2b8407b861507720ef404281370afe08dc3c183b112aa2e8a042c0f7010a04da07bc1570bc2264468c857501ee089457090291745089680c90b52cfa008207bc3b1077a178409b80f7091e09ec11292a7178e136c3b88a510c9646fc4d58b1e844b03dc238413781ee178409b81571a324b942f58575254e0f8c1128d5f04ce40c2112c5e1052e0074b0b89910b822b841128261208104de30a8259044e183c1f184b70972178414b939100d615fc972823704e24f4430982d1059a155409b83b908b50966972857f0e3e1c8a113d2e50e3e15fc391861305a215fc9e880f71b8e17ac2f0950525ca19dc1428227077217040f68259096e12e414b801d046e116c1fe860f0aaa04dc302825c84b312dc25c8af5091e17bc2cd856d04b2182422188e8844f089c2e04285a5ca178414b80ab293103de16d821f0bc203dc06a939681ef03dc19e821f046e0a74aab82850042249c3bc93a085b7371c10f82da8c6f08dc92494091b7515fe47285731a324f5c34d82d30c6e15fc33d86128d9303dc41c45a98e3e29446aa446d81ee24c21dac267004109be17c802080fb01f4136c7910f2632a203eccf10f3232b2014c0570072158c6c5826d0b0621742d4807d005211b440b863d042654a46fc41db812a57f40ed85cf0a6e13a455e40fb84de016401b80fb047e46dc98483b50426202c3c78ed52cd1) (ReplayFast.packedGroup 6 0xb3c3b943a98a0613f466a83d719850b3e01f856106ce218c454967f10ce20549398df6807b01743b98e690ef60ea41d7803d027a1cfa01ece690ee601743bd83a9075e3b34b3f88ab11de22a446987330efa36e42238aeb007a3b447648923059d1cfe6f58ecd1b7259fc39f88f88efb1dec02e87731cd21df4762967b1112229cb3f8ecc8efb0ebc1d4ce690ee61df43bd8e9900ba1dcc3a98e690a06140475287332cfe22a446993ed1c561e042a483a9074634141fd8cfe8f035a541d1877f8a0613f449b83fb19f91df674e8ae71d491dee02e8e690ee6140ca3d887b115259fc6fb850328f6521c43f47798a061404a19405d80ba396236dc4ff09fa599c1d18ce680bb105473487730ac2140c3998437084210ec02e803d1d3a0ebc8b18ec480bb10b421b87330ac2140c75083af22c63b2201ec7731cd21ccc2b080b30a0600f436d8779075e01723bcc503075e4ef429d8ded22c63ac236dc7531d2a02b41e0403d8e66158471f83af0a0600f402ed1631b7100f65758ddb0a0600f48b18ed100ba383ca638d630db634ca3bac0950a0613fcb36876c8ee71d4c73240ad88ea0f3c1c58937015a1484007475387721dcc7348753077a3614b3a887f102a23246f147738ea639a42b3968f077a36023a9c3b907620ef47348d891d323b343a987371d091db627f84fd2ce11d4e27f84fd118e10dcae6474dacea21d470d474b886e39623a3cd7b0e83468c9f9473f902a22b221ec437087a3712135c5030a02598a02ec5810a061404135805d047e16841c0409381263a8a391c733085a26fa38bc8972a6a1cc2383c2192c411be6237894e844b0f9411243ff8dda0ffa375cde50805183e375860f0d5a013c37c8615054d1c162b294668b334c742cc808e8df31bac1dd86f88e07405c86c8fa121aa076c86246f9a67e1f72375c3b90ea117ae78c85eb1e15183e30785770ea1136e33e8750811f023c26d40f9811e03e2369c08f1b591b3e04786d287ff023c1ff46cd811e277a335c08f0cd50f1604783c4819f023c06740bd811e02f2357c08f11c104c60478130850b023c142425f811e097a205c08f08150b6e04782da8d27023c7a6468d811e2b72345c08f1b411a260478b0c8bc7023c2f14679811e255a338c08f1ced19a60478e748c7f023c5af4613811e1b3a2c8c08f13cd15b604787ae8abf023c3344551811e1aba007c08f001d146e047891089bb023c26e4509811e270a27cc08f138110a604789b2883b023c33843bf811e260207ac08f01e90e3e04789388267023c099433d811e217a19dc08f0dd50cc604787788613023c3b94207811e081a12cc259120a0ea2147c6fd0882080a12cc08f0a3e1c741d489390ade1df2108d37707f657720e9d6c92d4506b67e790a5213a289c80641a3ac2a0caa069c9f317b22f5419d80d314ee086c12c82111776068c0d691fc8347068c11084eb03a605645e6421184b227cc0698a7704360cec5ec828f042202cc18495b113790c265eb89f3138a22c438a8a7704362f5427e83310612146c31d93a30d720bbc5d9430989c20c245e843318d062f34144c1592c1909660698a7706762f5c5ea8bd913e60a3c27e8a651b86375445888b311da06b45dd83310e2a0c9c3a0873f0dae1cba0d6cba3131e262c97682971761034e19d8bd717aa2f644f995b11576034c53281ad116a1fac47b82ef176620ec35c915f0aa60962069c33b1746034c144433b97862f5c4f9846515750a260108289147108464f98bd9042229944e2833981be0cde47282a6842313bc1088dd523ba072207dcfb91fa63f7478780eb01f50cb63318a5a86330e8c3a94305842a4c8a175cb3118162b3a161cb4517850a0604787bc84fb1dbc3c0425984165212124cf5920564b4c87a41ff83fe24f2119c4ef0a1108c625486c726ed07e63a382d703f23cec8d88f431e1e10e4021836710ce2054a328f1c83f307e47a18f3905ae3c3c0e086ad166215dc02781d683f315dc3a386ad009e0a9a0f8d3ef1e7502fe0f88cdb017e07e44dd8cd483f302fc0f88cdb07c60f5c54a8cc3041a477c8a988551bd2480c65141f183f23d1c39681f11e020eec1d98f3b23623cf41b0886111a2384a0f8cf4303e202fa0fcc0bf077a3d0c78081f183863ce205fc1f1077202fc79d41f196d63d1c0f883e307c20f5c0628a9519ae330c7a18cdb15ee03a43c487390426044cb169153194621541a341f19e8633545b581f109c2336c0cf8c1a83e32dac0fc8cdb09f207c44548f3b23625a120fccf470e723ce205fc3bd07623c0479e803f1236025443387d3017d07c62c88c1a83330ed4830418987460f52001c3050aca1ce42e8832d108a212440f88110502000c8d741478082211a09cc4a9114104d6141831903ee19e2075c5650abe438a063c81111b2143a060d2af161502960638a6f127d023e6a08dd9011e09ac0c48e5c811f023c733945d01d64f147288dd9014a030472e855f026a368c1698e35024238e409c84a10372070472b41399c72023c733945d01d64f147288dd9026a368c02080c11cba090440987e3028e395a075c0a501821b546a0824506760cdc13c8300818304d46d1945d067207c40fc833701d6394471c81d300d635440c089a901820efc51640c1826a07e40f8808f1cce074c6d182d31c6a04846ec8d411afe)) (q (ReplayFast.packedGroup 6 0x54c41d884c51b3a372c6a280291b9215bc37e858b26b216fc2e284a708f6193c1e2403f9b0203e421e8425007a0d7c01f8dc90762372c6e984f710b900fe6c080f9007e140c27f850109fa06fc27a88a5115a22a43d987e510c6386c29283810016052a262c1e30a3e10f401e83cf00ca4654a4b91a11f86184c1df84a719f61c7435841c381f213140e18439084e3b9c76d84dd1d7213cc1af8ef089e703e40e18439098a3b9c2138edb09ba3ae401e84151b0200fc37e80bd07fe13cc2bb87b310ba47e22bbc03d04d61de46b58d6d1c31070e262842501f200f46e28dc1083e36f426e8db506be37240e188a509ef1ecc13587791a8a35b46ce44dd815a10f21afc0f90aba360401f874106c9070e01e842501f237142628dc1082a0d7c27f84fd017a1cb427b81c31b5d131621284dd01f110f621280f9087a131426ec43308563712262cd81098a59d4434885d123603e2262c43d091e109407c8d8109fe13f47668db909ba06fc27a88a910c6216a21ec4251b0203e401e84ff09fa10f47668db91d9206fc21c84c509ea22a44318e1f1ba63b4476986fd0ca20ffc147443d884a360407c803f007a13fc280967510f621a444588a910ba15dc2d082cf0e9a44ec21e852907e2172437e865107fe0a3c6f745c981f236043a6855d084a3bc43b68dc88b433604b3a886910ba109407c84150b4217246e4855d2d1d172607c835f0b9200f22d0c41501f20d7c01e84390b423bc42e4c0bd0dfa0ffc1e045a181f21574b6c4577884a03e46c08ee71b8210e43b6454f884e59ba26ec42501f213746dc44a98b42078e27f84fd19ce03e41af81e30a060f6427e8c290c1a1b6c1e041e38b92041c2a784251b0203e401f835f0a0613f41ed8b7b1a122c140e185df0aee158c0f18d0d263647fc65884a91b5e1dfa254c50309fa153c5bd875d24924a9464941e38a0613f42a78b7b038624dc2128d8101f200fc1af803d0cfa1d7427f81e30eb214043ab877f19fa374c924845510ba219c64984a9110a1f4c6858699281e3b2c1f981bf1b79177e28184fd0a9e0f6c5bd81c3160a30a408384251b0203e401f803d0cfa1d740f187590762021430a80931a1a02ec3ab87cd0efe21a4b3a84c48b930f9c1d1854f09fa17240e18b708b93109407c835f1b023a147e78daf0eea3a2a0e1c4251b0206f40e18dc48aef10946c08dcb037e3bca2a7c42503ad13ce21280f91b9610e477944dd88663b22212c2d70079054e0a9876708491216242854f090d0e0e2818501070510f621e8dca898b13fc27e8ecd1b7259cc762443d9de61dd476944258eca08421d5c4232cdd03e6281850109fa03e466f838387ae33120f3c1a50b9103e6212843d1b62360407c84f31d4903e621e803d0a0613fc27e80f903ce339c6648a130e5206941e783830bbe0f020f3c4250c0103e6212850309fe03e411181d1034a131207cc43d1d2a109469d8d81007a140c27f81e70eb213f46738cc914261ca40d280f903a22bf454c81ef044232a4b1e83ab0ae615bc7558ea91bc65a1cafe43ab875618b42a080a707aa28dc22084b9099a137221ec425007a140c27f850109fa15dc21e83af0cce339c6648cdf14261ca40d283ab0c5a07441c186d08ccf10f4300c22303a206942d0c50309fe13161eb8cc6887b360421e84c5037e396221ec3af077237146e58db92cea21ec454843d1f9d13ce0df84c58a0613f45b483d716e110f627f84fd03861ce427b42758ef209ac7048d5d04ea0082212ce3f267e00f21fcd3f304d635ba094c66702520fe21b3c55d06cd01763a08e1e807b00f42128d93007a109421e8d770ea6366402e8e69087659ac1d78d88887b109401e843d1b1a1d4c6cc8e6915ce364a21ec43d00ba00f43a984251b3239a41d78d932cd6362221ec05d007a1d4c2128d991cd213fc27e8d79087a350c1d78d931b1210b439996771b1e21ec30088a9036613da21ec03d084a01742238aeb1b2e1d4c6cc83af1b1259dcb46887e884b0eec02ec03d0ea639a402e84251b0a3aac6f1843d101647da21ec869076610deb3b8e98884b10f402e87531cd210dc21296811de63b6c6fb91f710161ecc434826b2cee3ae40568ecc887b10f402e80390e7e1d4c1d984c51de60b3c76644c59cd2159c1b3886311521d4c27f84fd098a13cc39b8e8e887b00f43a98e691b0a3aac2d08ea480bb00f43a98e69087a36147558ea500ba1686b3582dd87663a6202ec43d1aba3a9401e8d8500ba39a4216843b08423a846d882dd1d3910f602e8e690e96168421b8425087a5a046b58edb05bb4dbc300806100be0b722d0c74b0ea616847798df7008a0b3c3be45a18e9601743a98e690b42010c2628d710ee6011c7348043098a1d4c3a393011d7d16863a5805d0b421e0c3c280450f011e163a98e69098a1d1c6e58d7128723afa3c1c7531cd23be46fd80450989168602e874b0b421e063a98e691bfa366c6a4967f26de50ec45280651ba21ecc3bc8de68b431d4c7348045098a372c6b8941f0bfe01947108ebf28ca16843bc477380d63be23a5ce69007a364c21b873f008a35e202ec74b00ba04646a9474b9c7e39a43b9874b007239a439f82cf098a1df61d98ecc898b159c262477b8766358a39fce690ace00f43a98d991b261316262967e859f5384b3b405d9b0200f602e803d1cd2) (q (ReplayFast.packedGroup 6 0x1f0a0a3c0010ec5028e00088c2800703e435682f1018a03e4351819f0dd2078c0e1826724de06cc13582d305ae28c405192cb0526000c0a38c0f045230b2001c0032171051ead986f0814703e416b86a3033e031412280a30bb6051c9f7904d08723f120a3c1c3033e03e4351826b03661cb433e82672a4a078c16982d7146209cc13880a3018a09142ed81470cc6172c34f86e90bf6235c40a823d2b66292a0a3c69f057641240d680fb087240642098146814709c413980f905ae0b4c0cf826b03c6070c13386ed036609d485c800301460a4c1298d9e800741fc0d6908d201e000c85a427581f20b5cb7986a305a603140cf86e900da005c012801f10de09d425c911484eb03e4169819f036609d4196907f211a403c81680031d1909d634f80f9018a1cb42e593850bf6587c46788d708be1ecc40a823d1e4240dc81993cf0b8240ba135c0f905a626b20f1c1c301f21aac02741c3a2fa03e20b4c69b0d5618b20b3c16718ca403a0b3c04500823f42030c06126dd052e03680708253094405fcfab017d04560658e2281f301b4038875080db035403640ad822a2484b0a406d843e1bb4235405d891e20a46f24055818a12e201ec0890b2d00a61ec8cc8801b15bc1df8554800b162c4ff9358800300147298001015a00f42b7858b0dfa16fc07c80010dda02b42c5803d0ade00a428184ff09fa0ecc1f083d9142a341a000c0010052015400683bb1d29003600080551d7a00346ad8de680ab01b4006800500aa3bac6f98005007a017416b8dc080bb00140e189e480ab00f438082d700aa3bc46e4805d1dbe110423a84b480bb37ec2a7888b10c6059a02ac03d05ae1c0400680f91c9a01546e2841f00b903e601e85030a02110423a8cc507ae12ba006c03d09fe13f4006814b1a920b5c6b58d45087244ec43188a909ea07046ab400d800200a401e800d01f24f148c48e9481f30034014803d0c9a357202ac42724f2244a006c00500520eec7504005825200146fd803d0dfe02b42c5856f000a052c006806d0866010c28084fd1a9250940c085c501f21294133805528462272002c14b1aa60034036843303020012094c14b001a04a40c08d52829700a48c480ac8253003403684330086140427e889b06cd03e6056800d00da10cc0218dfd02d20b3c6f540ad80023912036c14b1c7d018e032957c80bb00f4489885d110a04a41698da8801b10946d2400980da007c02681cb039a1a4a002c50109fa226c89d40018002001400483f8800b000400280290a061404023805d001a3b7c6e4812f0dda00241bd8055231600ba006d3f30013018c006802901f20ecc004405d80c6000400680ad1dd601740e1c4391dcd02b60318001086601746fd806308660174000913b10ba1ecc3bc864b1c39018e000814b1d52070c9f9400182960004056887710d6018a000c029076603e4006800100131ecc42e81e300123b220f1c86d10f2140c27f96830a4e0e62004ced31d9a158c2158360800300a41d9850309fe1404135877906f60de400480010a4a0d9442e88690736358c2ff8e0e807f0ffc3a2833a801b052c006803f1aba09ac0e1c86d10f202b601483bd076610dc755403f801a052c014803d077a0ecc7558e992cee21dc435877927e638246b68ea8801b00fc2ae800d27e500fe01f886d0f6621e442e945501f237f4b3b94551bd60ecc014403f8a0613fc280826b0ef20dec1bc800900020154292836510ba21a41cd80ad007e00f46fd8d6d1ba102b63bd8028807f00a4b3e88ba801b00a43d9968310ba51541d98dea800b00a41dd800d000a00f4750803f1b62113c056403f807e00340028ea10052140cb37888710d61de470481e303863aa408c94791ab9070e3bc8e090386078e01e856f0dfa593a0e1c7791c12140c75494792ca2357201fc005082a02b401f84231d4902b600680051d4200a40568129110e21ac3bc8e0903c6070c6ae41e3807a140c2808059279e0e04754857b0ade1bf42df83e1097102b601e82d51cd900360028029001a105c1dd8ea4801b02b4006414b877600a2056c88710d6001401483bb00c74fcc13a8ea8801b0014014803d0a0613fc280966f07e60fc4006800b0a5e14b41c0886d10f20e8401f933f05b900fe01483bb1b61001628184ff0a02018c20c80ad07e60fc4002803e815b140c2808887111621ac431837906f614945c2406380c6107c7738063083e109c0568129111e221c40a886b029502b66e2803d05aa39e2031c06310ba219c3d98885102a09ac3bc93f32cde02b2031c4ff0a02018c1f983f1000a513a031c88f110e2054435826b0ef2018c9f980ad815a052e9f98779029601ac0148dc91c3a070e08c943a82971de41358d4d07f200f42b786fd01f249146b88d4904ce0114a9d4063910e21ac3bc826b111e205401e805d015a018c6b78d4d0ade1bf407c92451ae2099c2b18e291a91018e021805d110e21ac3bc888f102a00a40a58e1d00c637ec45d856b04ce38a20a5c779005217fc07c83691c4103e61de8028815b00a46b28e150bfe3baa01fc00b0a521f1c1bd402983c600a40e184a9007e054c1d4403f8706078a014c1c3087a360407c84ff09fa396401f8029037e13d445288a9110a218c1d58dd3076210f475f80ad1dc100a60f1851f091e10f421280f9007a19f46da83cf282e) (ReplayFast.packedGroup 6 0x1bcc184853d026e2594179894d04f60d6209bc7a30dda0c2429e92ff054103861de854701be0f843d186ed048e195cb088625026e0bf417d8c9b03322ee2034c6ed077a151c3d18d3d0cad019e033894480c71e8c376862b24c60aec29e8d4a803b1bc47e8842f2165002600e87010e120f641de87a30b1e007437a87010e120eec1ec83e100d2038400f83e500c6597c37684b10b820e1c0d180091eed068e1de8b970f461bb43a482fd05f60bcc8e281a31286195a0d1c177059a41841c841778dda24cc72a401d803a0ef43d186ed02ee1bfc0d140e1877a1e8c68b921d0cad01a61f28063091e0f64b2f801d0dfe09e4034401d87b2597c1dd83bd0f460f94376801c80d3123c1ec965f07c20ef43d181770dfe1e8c376896120c21a94700401d92da16c42db864f243a4d6414086f304be01a4a88896504fa0d1400e801f0a124bfc16d82a101c1068e353896082ef0efc3368629163105ce6898298825f0f9472d83010f5603da044c05f07a9014e62d81f91531003e29f8c268007000c1f0800e80274844030936f00be0382006d04725a64452001c5bd00260f840d180130b7a013c2de8013001a0f8464780890b6616e41dd86ed04ce1954327863f08ba11542aa83fb0bd20c2435980030d5a105402940038b7a004c647800d08aa0fec22e867d0ca2166c1f28003261e2afc03e854d10a6215c47b88b90dc233c454e8cf909f633aa044c5bd0ca200342d985b900260eec37682670caa193c02784150c7e15541f083b3191e17b4044851b065611c4b068de4809f0f8458e4013801a3f6432890d90c72099c80b8041002618e4328800d21b2099c097804f202e3e84afe880f11a217e439688131fb20d7c20a8b8321a9013e86c90170aca3f6431c83b7009e4312097c00d04ce56b201ed2d32171003e00782770b7a323c006865104ce18e486c90171e823adc01b933f0027436c50290d4801f00342dc865104ce1bb431c800f21b2405c70185cb0b9e17442cb90c5210602bc75b969100a23a5a007c173001e007401e400f82e606e400685b90b7a19442d983e50dda097c009812f08fe5a4401e8b1d136e0fec49983c1050a195455481b102ee003a01ec3d92439004e2de8b1d02e616cc328800d0372097c24483d9071a007c00985b90dda165c2f685bd007a05641f281770dda1a4c0d8828b1bc9097e0fa81ed07b215420b9c5bd0dda097c0b98b1d166a003412f85bd07b206e42dc86510b661bb419d95110cd617b41468de486772c740fa801526ba0fa41fe84832d22146c1e080cb12ee0be455f425f801a122c2dc8487025e1bb43bb87670b66097c5ac81590a11097e37686510b7a003424385b92d22099c58e841513261124793805283730ecc2de81a38ca200c61538de4801b0cec0dc80310b7216f432885b304ce1bb431c86550c9e0de400681670b96068c12f901d1f7210e477787392019068e2e5901921be20bc40788d1034617d43968ec2867718e432882770372097c1c18f1d203a407c01c892523220cea1c1d01904bf099c29881b98062194485c803104ee099c31c90b5201e3cec2b28037047e203c46885f90e724272086c8110a5e463a05ec7330e7243da047c0372a9900d685892d3202900c6018827704ce18e401a83bb075e023c7928f090b0a3daa047c2670c72431c2e78a55203100d632890df0063023c05e843b006200d432886ed0b7216cc13386390caa193c0868399202a0f842de81b908be12da0dcc0bd0246023c32e803107c21bb42d985b90caa193c08683af142a194421d867d1e4e0fd444787e508e200d43f0410d887e347c12f40bd8b7216cc37683a90ca21bb4047867d1e4e48cc2dc85b3075e28547eb8fdf29aa3f52047d233011e3f84225846f0179023e04783e12bf1023e22583af203e10fc2258415006248cc13b865104ce18e41dd83a107062adc7d7404f8a0e38a2018c277246600c4047804f1e1d023e13b8f48809f194413b808f076e16e4027843f1e8e105439985611e7e3cf432e810c811f09dc3288f470c7209dc0188f012466099c7a48925011e235cb4b8f0c811f18e413b8f01037e10ec2d48924806348cc13b865104ce18e43269435011e00c41d583c51dfa3c1c77f84230246159411f898d0bee06e4405852f09d255021e2cf0f037e3cfc21181231dba3c721d5c5eb1ee63c647858f290846284450743a9887e456c00b86550c9e097e12f868d0a12230423b84d0811f16e421f915b002e16f42d986ed088a4f9433684770f3a023a1c1cf911f123ed47c083831f610e860df8c3929fe434a1ccca07101e23441c1892521a10e0e50388130fc6202c442873d2d6213a48c2437b959630945fc930518410de622785bd08de157a1b3c09f1e5a544a1afc5bd0abd0cee2b395a682f7086c3c88079094653f49c78ea70ec207940ef817a865b4444298904485db148411542dd8fe2098216ac531203907e60738706829756e478a40f980da01c407c82d72de64c740a5802101f21aac351869b033e01b4376926f05a60c0417681f90e9e023c2c6961101b107e607c814b0042067c03696d703f10b3e365900e82ff406486790df210a42940bf90948297052c0014001800219ca14ec0010e5d0a4e000829c84eb00043f9426b80024e8a129c001105507a600088c483c700040f441c38002))))) (q (q (q (ReplayFast.packedGroup 6 0x6c38080670dda004c1dd83b3053e0bf4094406780ce037c04f40678396498200dc0df0036035404f401b8dda072c00d80cf018603d4711401b809a1bb4147814f019605d406f801304ae1bb40e581cd009a081c07e83e100ce006c13c4175a40612ac16886ed0396073418084c302ea16442148e22819701340e586ed039a12e40658929040e00241f381011c450a3e065892884af013437681cb039a032c4948953040d089607181e1237a0afa107c29f1efd07c678e8f3b1e86361c787417f8036000c092806b007e07c478e403f87ca5b5a00dc01b0e120894038401b803614fc0bf8c2680371c242e382672c06241416b803f0fba006c16983bb057a0be40d681f71462286a01fc905007e1b3a00dc2d70e12075400d88990fb905fe00d87092daa580c0ea87510ade0b5c3ee88990cc64d8c364931707cd006eb01870902fe006c12b82b882ff1c242e382672daa0cc43ee83bb001e0b0414782d3184e10540bf81ad0e7224aa00dc7090b8e0be4247859b0e1203e459883450036305426d833a803718141079393003618745fa434581f22cc438485c70b36123c61f82f91826083c26d8cd0867703e459886e50f1e4e4c47e88fb0c0a22e446f86c30c8e18745f4920317e50cc616b8260853302cc14c417b8b4e05ea145c1192af904160fa8104819f07b406740f18f2e03c2079c6a101e5023e225828a808b01140474153894e054a06cc02101b10a761a88494852b18f414e41a1867e0a52082c1a10209033e0fe80ce865b1c744c4431980f21902175c051009a19da113c579044d0b761d283d485b708640b442c18dfa5a8a146c25b10110476198845b124e04720d3c7930f1e304a0b4c78d121649ea00cc929005e03f41c2873b07a9003647280dd019a0ecc1dd80df0cfa0ad437682f900320bbc16b82d3051a0f9c2e3846902d20b04006848f2b6612dc5888385005e2c4c0d390610a09003615a80df05f2006416b85c705de11a416d9291128e1054356800d1c8e2f6439c90d485b74184ad842c187aa07dc0fe80fd0cde2c4c16d82c1191e2e5458e42db8d561e842cc41698eee0f440b48949058212dcabf892928be2b4a160d2911b860cb215dc7692af10a363d5930d054207ac0f681ef051a11f44818656851b0a343dd85890b16163464f95cb2b590ad606b826985f60f8c1f282f905de00842e389c51746406c7a2826906f5026e04d8bd312f62f6204dc07901350a6609e81bf294505761dc812d877602ea095c60902ba04b40958668818f031c503428d8ade098a044c06501110a2e37e81b90c1e3582142c58b04c5096e35a870f0cfe1e1c0519148849f0c641f3421f8956451a03dc04500f507a6021804125b507562a0853904c505ae411838e824b0ee41dd82a724660eec3ee40f38f36245a078c7930f1a34c205dc2a70fb9012e0108f9b00d63e947c583b91f4e01cc133827100963e4c24793c51f523e8c05d8f950cbe03cc7c1809d089a3ddc078936e81e7501450340bb9f4e3e2c16082d11f06281c4058817049e204446c87b3008235f420289c90c7a18ec36b91bb02d6353c41b81e91f46196c8a5404b9f363e8405d83b91f4e0ebc02540bb84e23e4c133806b1f4a16047c58f9501763e0c09b8fa9277637d420a80ed1f3d02ee7ca933f1f523e8c36e842d06b5012e7c5804b05a23e0a025cf9d1f4609f47cb40278772009c18383db23420dbc1dc802107c6024408382670516012c1469018804f0244145802104ce01ac50f8f8b075e3e747d180271f0638a4405880f10d223441cf881d09761ccc7cf8df51f51009e1838027004202ecaa2821f024a075205dc30707c611341428fa08097024420a8107004209c4133806b051a406c7fd85590b06012c01d8fb908a2111c1d789d880970084133810701220a34079802700ca012c05d87cd0fa621a446b829920120a8c98d93ed0e5a407c22881cf04b61b1214cc065015602bc80983db0cd2173c1c5848127164052146c4912bf90a2e18381070042099c035901d1f4e03ac75742858b8600c2140c2dd0331007e00f922084fb0104a1841cf843e073a131c5c5000616fa008c2250776098c00882a684c70ee4130c751001d05163e887e3037e051212fc047054d05ce80f9461217503de07b825f000618ac376817284bf03dc3288009054d091eb6b8f3881ef18ac1f287a301ed06ee2b2853680174f34409800b0f9106e63038003252d05ce17987a30b6e16c4140894d04fa17a40b94141893a05020d1c21904262b220a8c06b1e8104de36e8041140e4c2c408852d11b24fc2088c0211e8903862b4865d2d3212ec47388f1110a205426983f681b703540a840698a7e30ca031c47909610026031800900d1018e00483e10f460ef432b85d305fa1e8c1de92bf0e16123c931854707ca02cc046806319364182031c1bb17622f4c5ec80e7043604448aa89bc801303843d186ed0c9e002403191c105021bcc1ae8d4a80c70ef42d8800305021dbc03182f304c500261de87a307ca1bb42db85b101c2000c32786ff07c20eec004870905021bcc1ae8965026e036c06587550372170c64d81a28373114c20e82b48347000c20582b1179a0e5cae541378dda1d2499688bb04c20bec175802b1a21038607086ff01c2193c2db8003077a151c06680df07c21e8c376874905f6) (ReplayFast.packedGroup 6 0x150c035964f002e01c400389cf054e099c06e808f2b2e20e42fe893d0aea07dc08f813b0f3e4b8c9f2841513563f3c1248e471c2207a40c0800b029a408a047c6ff03aa15bc131800700e2223415389cf0166099c1508057001a0b5c169806b002e0a6c0d793171ac20eec20a95ad15f60b240c0896a80af023c02b80712b120f9a047c00d0dfe000c180856f2c9e1cac0fa801707ca08ac02b82d304c616240388175054e223406e86ae801b1bfc0389203001a0a9a02bc6ff00e2015c04783dd054e0034038808f111a1bfc2b7964f00ae000c15383bb05ae01ac376872b0d22359a047c03f00af015c1eb89cf05f21bfc5774057939e0f5c13386ff0ade098c2c5858900e2001c153888d01ba0eec02ac9492b5900ae16b80710175005e37f856f05ae1bb4b27801700064c3c180872b02e205b469d80c90395005e37f856f04c6161c2c5806b0dda0b5c07c820301b628c40eb963305060414b5383e6800f001c1eb86fd0056000c04782e3002e166c6668cf5153a52bc6564017800e005c1eb8056802f001c0dc80170dfa0154062822326c2147c0b58f7f0766079a02bc08f05c6123c33e859b00ae02946688ca080af023c015800305c6123c33e859b014a1b9466888fb1956237c02b408f85f200aa02bc61b0581001e015800305c6001c1e183e6800f001c059802b0006023c02b4007800e005c01580030c221bf417186ed0ade546c0ea83e707aa07f451b84b6800f06e401580030c221bf425c844f082a1634047800707663e9c7cc8c851f263e6c206836880af042c0bf40258c36236c95940178ade1bf4761866d088205fc015872d00061844003826705c606e40ea951b0af616340ec961f2abe44746d5845f12f2005c08f8025286a01acaba810b05420c5ca0882a90476015c126425983d23ef2126d0031f6e40147fe85e11ffd015e11d80571036206443888d1237640f481f8e13205d015ea0a824d00ae3c8a11dc0450476202c407881711a20c6c12c94151eca3da47098f5a84b3011412c8f32863708ec405881728fa08ec409886504b241dc83883631f99096638285cf20e64fdc7e58a2720dd076612c83e707460764836402b811e01ac37e856f0b36171c92282d700550c5e393831187ae0eb20e6c07103990b8e038958902fd015622780551ac10b063c78646857f46ac8d742b98c9e1bb433c42b7891e27c2158c7db23bd051e3f5889511ee082495c8059028d0a9610d8710853f01c415242858e3a1f5a0a3c78d065e5904a46819d0d6e156ca1e85810cfe232c3db87b3101212cc480861f028d09a6ad08b3081274cb4abe401f88ea007a038c07115c2024a0abcd1d1a21024e03883e502ae0ad41f283bd050a024c13480850bde48bc0cc8bd515722e845c08b9a81270ee48c685c713d6024a142c021253a0f8c1ed965f00ba397a11ac571050902e65ff8c8c812701c44668321053e0ec41de8107010a0f8c0109209253a58d4158819908363eec0ad95b9205208d4215809301720e5c56f81b308e21aa4301862e85630adc02e95ca853f23345d1428f8de2007485a40078b36001a102c5d50409002e2b28181001654ea141c3b307a909d60b18274848f1e1c10587f909461eb2104c2151f66511a0f8c1f1153e0ad46798465195d07c667984a303e208a465741f185f233cc2518bd900f2041c0468f40839b0a8401f40f78caa19440ba80f70c5600fc00182a105060734a06964f1e0a0b6401f865105420a0c07b86550c560734001930f069609ec15383bb016605d42fe815107ca166c09e83b305d60f64b2a820904ae091c75b8af7191e2c5468d84711c8207c458087911912460a12bc4152ade0ac2123c02107ca3adc02795b1191e2c5468d84711c82261c03c8a9f064e2a3a104c13d03d6082424784b709723d2c71b848d082a135c359824704ae0a3c6378659169e3b1c63f428f851e23f437387910f0e31f2147c8b9267631da12bc1ef0412058c3f782e2848f2ac472081f10bce2c020f8cab315ca0c9c58b41cd8ca200fc15380df007e054432882a705420eec188417585a615bc31585fd01ee000cb278b1b22e607bc986830082a300fc305859b054e155c1dd8174807f1bb4001817f07c2073432786791bca00fc0a841cd87c2072c0bf81cd07ca000c0e9c021048d0736506800307ca193c0e696d71bca05420e6c6ed0de614f20e5c17f01f2000c1f2865100d6072c37f96d71e8e3ce47a48735184d072e035800307ca5b5c7a083171bc900ae0ba82d3000e00ac0d686ff0006074c20a82c9065607040e58b2b2de61caa0e5d30f164905d60ba83e5000615bc37f800701f21e743a7964f0e3e0b4c16b802103e2072c901800d2dad072e0158bc9035900ae18d802b1aea39fc0f88fc702421b2c6c38563203905d600382d70175001e003865102e9001e1dc80070ae6072c37787010dfe1becacf868883970ee400381cb02eb0b4c1dc82d702e9072e0ea83ff132105d686e90b7214e425c7ee841b0f490226043808907cd04a61038133082104561f18de4803f0e241c58543003d03d638a834281ab4d7c9c740cf8d5a212a065d21500264d82061c0132d51027e5e98bcf02a62f42034c51703ca25d2033c1e50a2d006e37681148027037c00980f9077a0eec16b815913de01a2009c067003612d40e5926101be)) (q (ReplayFast.packedGroup 6 0xcfc05b96c7135502de038800304ce18e485490a7201a1564594409181220be405b8b5b07ca2a446578071181a0f841ec8ca9194219d49bd40b7ad8e0be460640b18166564204bc21315d9024603886f88097024406b804b15fe02c404b8cf7012203145b980710e4e33a466b84e70286554435e80b9184502c604b8cf7012203145b980710e4e33a40ca804b19ae139c57f814305f61a8cb1c8cab0e3e0d041918c8c8123025c67b80712c162bfc67782170096335c24f809719ee01c467a84b914ae02dc65580b10bb23cc44fc84df10a62dcc670875119d216ec6c892df18f2101c04840b7809612e466b8aff19de127c13782f917aa171cadc409795fe012c66b809719de127c10b94d709d622d407787eb056a0bec17c82ef153633d45ea8c7900f255a204bcaff012e123c0678cab042a1e341a488530fd602dc67a82fd05e60f8c5ea8c79153601e418240b795fe025c24780cf195608543c6834910a223b406182230196323419287150096335c341876b016e139400996a919d1033e57f804b19ae0bec15a82f905de33d454d8bd518f21e1c341821300f20f4a061c04b19ae2dcc6ff80d6812f2bfc0258cd7018633a427280cf012e035e9018caa819f012c66b8223228e032c67a86f7191a1a0c07a8caa81872bfc0258cd70dee32ac0678cf52a862dcc0618dde819f1bdc655878d07ae332c57f82fd07c62f5418c8a9a816f012c66b8ddf018a33a467b84e502d1012e0678b73009602dc677807105f60bbcb078cf515fe31e41238cf6819f0a24611404b8276012cac880ce8097012c05981071481033e05b8cef009633a467b84e11956408499e40b7816e04ec67b40b7a40632ac05b804b19d2025c57f40b7826602dc67a920319562bfc10a944710ae1f6406791df0235033e05b8cf5240632ac57f8215288e215c1119551065e033c0be83d7199603a4383815901ad033e1eb8aff00f22f5405b8cf5240632ac10a944710ae088caa8832f199603a438381190182058c1788c78816f12b46ca804b19d21bdc57f8cab016e33dc04bc097023e332a05bc6a101b5012e09b804b19ee052481080b68097012c38e80ce816f04cc09b814919561e34b1188570fb20cbc5b9820d00960f5c66580e902a6338420a8a1714321bb457f814702ca047436a8ed703c658f48ef80b5016e07ac0c98191036e2f5403a87b10802323442e88cb254e246c2d683af074e16d488c4149a406012a09bc1370095051e67a878715fe084c50b8a191956588c4ca885310b201e40a341379bbe041e06f8c22809704cc08383e7009633dc6778a17143205549548b7304fe3232025c04b065a32aa025c13319de0cfc3cc8137009633dc8108325191a308c6a3959118ba02cc0fc404b99de1c74457804b19e904ee5578c22826f33bc94d8137027633dc1d1948307f6338424c8afe827704dc0998cef04361e641a38857117237540aa8b72826f04cc08383e68267009c54d409796e6082c27481950f1a0ca46f4802710ae2a6c3ec80e91dc6477c0bc8096823f08543c6872d067e40841a3885716e622e46ea83d719dd04763c6872d067e40840138a9b258e04740748cca823b08543c6872d067e40841a388570ff62dcc52083d719de13bc0e492a91919046e1eb8cca823304f40bc80d6822f0ccc13a41158be20a32082c21b266e477a06bc0b3021207440c781e2818f15a4063406d96b629c42ca8b72804f035c082800b056a01b435186ad15c20f8c01395b3163a052a082c06d01b701c43a8406d81ae0ad46138c0d00da2cc41f18de910ae22e46ea8c20819306640bf95ca816333bc24f80ee815f27d405840aba03a439c87181371fbd027e3cb81a718290246a1b82d31a4d022e55684b8810b173c2c083510ab2202402c835110d21ec41f78197073d020e2b8964e81031ecc97840638aca46ba018c1f119e6123c11440278232009c14f802105fa0454018404b88ca2bfa018c11900e2009c15182b50b25009e1f18021004e55d408c80af0236045c010808307b6009c064804b00c601ac04f80850e4a0ebc1338107082a0dac55685131412558c0f94027815e0ebc01082370102018c04f83e3010a099c08c811702361c0c7be8457023a009c055803111420bdc27c40638042027c05783af07c6021411b80810106099c08c8117023601ac09989270d9a018c381808b22b62c7429d83cb04a9022e08c802104ce021405783af07c6046c11b81170266249c36680630e06009c02580910102020c22381cf0b86041c58a95e3141212f40454063887e018a057c09f004202040418119022e046c03580ae819328bc2b640af87b6021411b83c1019202bca5e8721099a135431b857908d903261ed83c1015e52f4017813309b1027e01080810106046408d82fd05ae0c545228b31013e1ab4a8a81490af9027e038802105fa046418a82b507c6027c58e8e5e813f027c08c844f0175027e1aa8119062a0ad435483e31c2e00c4851408f813e3b6202bc045235d005e7dc92d31fa10036109932e8017002c37f80170cfa00fc4e782f105f200343568b310d3a54545658c2517f209a40d39528801b002c01f89cf05f2099c00682d7002e385c0d6400d80160b5c37f856f04c6162c00383bb0c1e100c37592e3090a20c2005c05707c2015c00682d705a61bfc2b782630b0e) (ReplayFast.packedGroup 6 0x439c36e842d0a7e459a021d33f007d00ce0198177217100ce001803f246643642b880510b3601cc730804b267e2bacb4890e7082a434486f865d07763e9c1d786432192238c04a84bb0066051c1e1839b008621ec67380d51116086c08483f107ee118c09381e28087065c0d484d7035605c408081f512e100ce2b8803f2d22434486f923321b20ebc86484bb07ae00cc0028ac5218212140f5846109ae3372019c0030b36012c01f923321b215c41dd864311ba20dc7d380332d22434457584150b8e020c11a826720c64304242820501da11842d7948f19c500fe096803f21c6002c584808c807f04b485c901d0012414429840099fbe008400490d900d6438c01f81af2182099c325901d20c601040278043048252042498696809f008400490d900d6099c16980aa80873f7c80e80410c96418c010800921b201ac871803f035e43041339099048252041ef8081101500fe010826703190026035802104ce3f7c871901d0082502c0968008805314c485c4009a1723f7c021918721ce001c8718c9d06c9000e001803f00520c04001800904de014c014803f07c205b46f28f41009e049409780c880a700fc1f0800300120294137816d1bca014a052c003007e083a029cf3b1e3a3d047029460809f000c5d1403f85f61e8c01f867b007e000c1f086270c4a05d42478d3f007e1dc4315820b033100fe01f8009866e000c01080a500a60eec004804f1d6d02961f080090972014e05286550c9e0eec004800b00065b240ea81d701ee0734a08805305b2534c18983091a2a129c533405381ee0294004800b03aa0734a08830303ae1054029804d00263d2c168840907c212dc22f8471185503de07b80a483af02940eb80f787c203da0ebc3e1014a00240ea81cd2822000c02983d9082a0eec00581d71d0238ec22e84712b620b44691921b1cfd07c608d8caf195a32948128aec82ef4fbc80e40a58776089c10b87ab03e208840bb8003174605fc0524227a61a085e0048003041f00a4180420b80061e8c1798dce8407542c25b41d787664a9a00dc01b03ad0806399843b021907f6a55948b03f31d7c55540db8d46036a0f9d33517a90276247809c813f18e404f400583e600120fbc0132a25025e10c809683e7119c11a40d98b8e03620a2c03b02890276039809c81c31084070412b809204aa086c56524e6043495641978746065a0f0d18303c20a920f8c07108f905de03882a7111a0a8495f87ab2d5a0bbc31382bb2aba0b4c16582cd0af205da0f4d5d9243506d699d88b511ee20dc251879102c6523c1ab85530369047e08f80f902450566772815905b901ee5818bd900f2041a022c07b008a0962048d06b25a602420c6c2d52171024679d905b106a063200cc6ed0031009e013809083b3009c7c741d7804e0d9a094c6ed0251074e01381d283a31bb41074089804e02220e7c6ed044d072e013824e8393009c1764061804e01820dcc0271f5506de013936e835f009c18340d9804e03620d6c02705cd069e01388be832f1bb46dd40ff804e03fa0c9c0271d1103f637680fc8323009c796417f804e4cb20bec027040105e60138eec82eb1bb456841718dda2852016c027005905b601396d682d71bb434a41698dda256a0acc6ed0c59055601394d882a3009c908414d804e343a0a5c6ed26b905263768928828f009c1f34087804e021a017c6ed005d04ee0138a72826f009c53a4133804e29a2091c02714d5047e0138a8c823b009c550411b804e2a42083c027153d03be0138a7681af009c54040d5804e2a5a067c0271515032e0138a788187009c53d40bf804e2a72046c071203a518485c406d857e259a01ac2f118f500ae038960e802f00ac1f082d70166009c01a808700be019404680170dee170c13392110dda01cc05f83bb051e06b4164902d038201b205fd27104465aa43b3875507760a3c3388c71209500d6023802a802f009c00382d701864f14038869f011a099c0568017065606b401a81c1024653fc16740938186148401380ff242203e405f809305160ecc5ff8a61067902fe0138071278a484428f8727263a02fa061c02701fe110488e80710e4e009c04682d701fe110488e85210a3e4f1413382d3069606bcb5489ab035902fe1e085e30621006600c83a5146d02e6001804a816f0d3c9078e82814b01c4b088280812341ac05f405380e21d443ce86ed12a2054433d402987c200a2018c22305bd00a60148003004e0bbc5e18a911952025c576807900a600c203eccf903e22c0a029d33b116e454c06a403185e632b2014c003004e0cfc0188053014a0f845e98a9915fa01e4014915310aa0d24179807c80a700c4001802707c22f4c54c8afd00f20f6466480e92b9203e46794029a3be00a2018c229091e00c402982290062143403880908063009c3cc80310a1a000c1798803045213842478c8f163a0f649a88cc7152e026c320403180622a7a048d60f1639014e03886ed057225a2018c00317b20f6466780e92c7a2c0a001c00305fa309404883e515020864a23885711722b2c99d83e11841000e03880530cea01c437c82fd19f202441f28a9f0432511c42b87d900064afcb088e0d18c2224c0188b0280a70f84048878d00e2099c1f28337016602dcacb805301720eec74640b990061ce427583bb125502de04880710df2))) (q (q (ReplayFast.packedGroup 6 0x225c4278797065e187407388410002070c13d82930e1a063c18f8c9081330bc403dc107009601f4657889710ae1f64109807b23be333c01783d719e501f601a848f005e1bdc6794035806a01f402582fb01a2041c109804b05f20bec1778bd919f231ec2d3917680fb00d4083804b195e1e5c078403580f600d417c8cae806b00d40838075144628840258797112e214c44a88f7015e33e403e80c119ca0674104816501320c3cb20865d22c20d32060c07d19b602bc67c804b006a041c44b884f10a623dc41b879701ce0cd403b807b042600bc679815305e233b463d83c902c6523c3f380c10386156c0ca830a80fb02bc67c804b006a18740838897109e4784487885311ee20dc420879701ce01ec1098a2305e231ec1e48163291e092c000868501820a4c2eb8832806b01ec01a82fd19f100d6025807d195e00bc6798fe7006a03ac5bb40358096168c083807d195e225c42988f7106e1fac03a807b00f200d435f82f118f61ae41e482e10a2a539c3e28b78806b058c01a407d85f201ea017c07d05f600ba057c2fd00f500be03e8caf05fa08a4669848f160601f403d802e814f0e8c01e407d8a1a02bc03e80a6815f31ec67c850d015e31840a28245260a2c0a057ccf90a1a02bc03ec48f00f902be025861d0d720ccc3ca81070436288c51094f503fa314445a88b10b3a168c47b80a30dc6173432d919e814f041c0258cf929ea22f442c821b0bb207f465785a705ea2f62017c15b02de012c3ca850d020e084c03888030bb216547c3810510a602cc0f280e7199e1fac6308183027a06fc5bb8d3b2c6a029c4db8385005e11741e083a502d500be1b5836d1dca05a401783a5052202ba0adc04b0f2a0e5467282290eb632bc17f807a803b007416b89ee81d703e40ad8cf9240603e465783d701d503c610a834910a61fac4be8f8681d703e40ad80f102ee088c0258107042a0d2442a88df109e478442b88830fb2214c41b8895065e06cc5118a2101d6333c13380e923be1c5c2a292990c8a1c1c03b807506e2168c2ce85cf097e046404a82af02ea4ed4672829d0a2a058463d94f1004505de07c8b0282eb126c0b2819d061e1efc011415b85fa056a0b8c0710051056e07c920305e6012c6578bd9020e31ec58182b7228d053e11182eb029e07fc3b48522828f3d2478791871e75000e00181f28097000c02540af800602ba0a2c00303b104be0018cd68257000c5ea408980060222093c003184503c600180f0824b000c0e5411d80063072069c00301a504360018d2a8217000c17240d980060362080c00314c903de00182c281db000c4e240eb8006064a070c00307d5035600181a08193000c5b240ab800605e2052c003112102760018b56811b000c626408b800632ca042c0030239020e0018c6c8103000c634407380062d22036c7050a62173c8574005800a08d2012d01b004a435c03683bb1f4a4394038802924e6204446c82d121ba1c8c84b406d804a435c1dd901b1f4a43947ee806f11f210d4409814521b9009680d83bb1f4a43940388029004a3f7410090dc80a717747a440518cba173c25d938b10f6236444588a90d0e0fc424b9678809f000c8c6403f8006407c035864907760ebc3dc803f1f51010e00185c6807b000c0a340338ac6464c1b4401f80e200f401980250776007a019c003006603e4027807100860b5c29f810b184d00ce038803d006604aa027c071007a00cc009812a807b0b5c01e806b298e439483280431fee42ea021c2d700e2113407f853f0ea207dc1538c26807b01c416b8c39005200947a48037235e204c407886511a200f41db90cb0a7e207201ec909217500960128029007a0b5c82f923313aa0ebc01fd0cb03b6438201ec50b005215947808fa9000e056c11f881310ca53344848f98804b00a42b0850b235e203c468801f24660144019813d15820ebc29d80250e664fdc2fd8f9d0a5e04347f684210daa430c04592311bbe3d2a012c5610a1646bc40788d1101621a41168f43205243748638fa303761f3c2c285cf150651ec04a916b041a4ab40ca81c70fea220444f80850e61007e01493ef1e7600dc85a8733003e4fdc857401f872600a49f790b50e663cec01b80330ac219f4036907f07663e6493992ad021a202c407852b0a5e09443d988d11fda249436a878f22ca52f42679443096a007c290845f08f242b49e7820700b20e0407180248067105422684430066518401485611e7642d485880370e66197434788f1102a018a019c443089a105401485610042099c96990b521621ccc32e868f11e2205411e4029807e00cc7a3901d008600841338029082a113401e4029a03a00cc7a3803f008600841338029027a0274095404380663d1c86c804f2172010c0d790c0808700cc7a390d9009e42e403590e30086439c36e803f21be10b402990d1088e170c66c4053a1b211840198f4700d6438c02190e70dba407407583b50a65010e86c804f008642e2027c04f21ce0b5c01f404f886240740198f47076a4b4a019c03300e64c1c0c6804f075e4322027d01d0066438c69988130fa2013c7d3803721be0f1c854404f806601cc983901d007e0134027818d089a0edc86f90c905ae004cab790e721a20384854404f806601cc983818d21b200cc86f901d00e64c1c8718d331022203446c87b70086) (ReplayFast.packedGroup 6 0x13ac8e5401580061054067807d122a00545a0407d8006033c119850d007a01c448a880309c6318462c80f30746317c95a954e80eb08742d3849d02822454798811e80d3186c43e403f968615fa002c071000a04b2008c9a7006900162b8800504e60382002c3bb267e0044033803f0ae25a44575923300d604e400280711c16572c1d7870280cf01c41dd82a6807f08d417e811c800b15c4b4883d7000a0bf41dc83bb075e1b5457584150ae25a44919933f00d60434014853505a200fc32982e90a164f0a029c2ab055e0ab4073861d0109014601a804b00a2169c0694051a50a326436f401f85ae01c4014801f24d200be3a88034805b23d4399902c80570774399832a80371ccc0038034802b00540978289024d005600a814d0512035a00ac003002a006c247802b01621652015c0031006143403e80f90135006e28680150512382a00ac50d00e2008471781b9033e340c00a960d1e720b5c51240159006000e00a80032b6e028a00ac01b023600540288bc30042014c5e28f428037000c247809700a21aa41ba86c72736346c108811d0795000e0018015981a269c04b400380ce012c08d80a3014a01440168af5002a26d428c88b722a622c444f8bc323a600ac0018371005e2d6c624801b194100be0748a4d15d9000e01680a3002a26d408d800317862bb401080791ecd000e5e180a300a200b457a811b014a00544da85191162220439891d30006025c0178a3319424d8c624402f9786028c028802d15ea046c0528015136a146445888810e6200ac8e9889f19422d6c624959b07d2321c9b1402b805e028a001c11b01460294028802d15ea00544da8519116e454c5e1802b16ce32dc0018af2805700ac033c015194d00ae0168b5b01460294028802d15ea00544da85191162227c2658353023622dc8a988b50fd6025c36a8bc300ce04bc57b8a0100f229341f681e5030a06f401580a080cf028c0528051005a2bd400a89b50a32046c45b915317862bb4001c07900d2019c001402d8672303200acbc300ea00545ad8051005a06940a2803d024a4aec2a5818a805b028c08d821b014a147445b91530226039c6244015823600d4028802d012e028c052851d116e454c08980e7021e2f0c04580a7007a0294016851d116220f40d9804b181a31242d2859f0c6a04940578ca32552005464089ab269e1c5411240af989227f40d98d471902179442180af13b5022e05184ef012e0294028802d0a3a22dc8a9811301ce1f040458ca1005a147445b91530226079407188b5112a0e8c0c48371009653f43af8473194a02dc00a8ca2816f012c277806915d902be340882481171864a56808b0c6a0232051c0511951025e0258cad00a232a4028826d035a2afc07b851d03f253f2028c051178601d608d805380f22bb2028c05300a2012c0038bc3023600d44fd8097181a1e240578b5b1b2a451c10f80df081e0f5c0108075194a3c246408ca11ad21c5430d91df25060ac43ea83730ac617c405186bb016d02be0258007006a1e2408d809713f6014c028834f015e158c2f880c109d213c46538ca306c20f5c0a9885d1942329430d91df25060dcc3ea880911021aec94c826b07264a9c64040c180a6014401093ef1e4902be00380350f12046c04b82b107ae3282029c04b17860f5c08d8097195a28fc65040518182014406680c50776088c7818b5a80a3034406080af178603341dd8aeb075e0ee4086933f082a111c0148f432b963c047a48f3d00a63cfc2b0805081a3031411181eb018202bc0038bc3019a4cfc1e582d11a3a0c744d540cd81823cea062c0af158903061da8bc2815f0084025800717863d0c03a84a7015d01d608d8097000e00d465184e509e2329c5ad83d719422bb48ef8cbf0faa32b444084ab181a4a6406f8074815f12b407b81f0815b313c56b817b036a2ebc1788c42801b2aec5e5800d01dd02a617d8042813318d4081828280eb0e4c03a40939baa22cc47687f7116220f42778715064e0c340728553240901f60d292fb03da4b5c0a5407583a2079a02cc6d70145008e10c834910a623dc44a87eb0936059495c9641033a0824187802300b201dc2ce837d0fbe461201dc0e90c361e5c10c832f10ae213c42a87d91106237c8ef83cd0c8a01d42c085f30be24d4c2d5870f1196028c3d986bb06fd00ae2f885f3239622cc47687f71162227c4408511098e1c4cacd84cb007604fc05a92050a1e19744738869110a20243d8839d07ea0ddc398401d8e6e1b7a00dcf17099500561fd823103ea135a003c01b01b600ac25a80152c26001c290879f0c2a1d3c38c871b263a1c9c5ff83d70c1e480c0628093054215241e09411019a03740a4801d033209e45e48156803b1a2cb2f82b30252123200dc79f0a4607bc00a86150e9e1c6438d931d2a4a1c9c5ff961307ae183c06d802b003615241e09411057a005cb2f94b318e256b400595b88037005430a82a0802b036c015860f002a545460d801d21a90056038879f0e9e183c1eb802b018a148400a80710f3e183c393802b018a05fc0c8801b136202b460d40158ea209741e0801501521b4c3ee40278016009a03dc2870c4100d6581807b05fa01ec1338107009601f4657889710a620dc01a821319f2126c04c8c7b02c6523c28a8245015e31849da93630e2e333a057c1070096)) (q (ReplayFast.packedGroup 6 0xbf417c807104ce006c00a401d8012099c00b80452a76204c4329455002e427400e8023002e42d413e83b3215d008eb3e80170cee3e647e882992169007600b8fd08033002479d8017877601c40ae82d7066e0982008c0050049003e00783bb00e20b4405d400f80120044133807105a20b4c52f80571022236400e906b002e003c03880290b36010c0b681d30daa1304040400f8032003c16982d1003a01c4acb93e108b2005c00882d1003a002413380268033005c008826705e6010a008c00d05a20b4c00c80710021006600c848f05f20bc417e801480330bc400780712b2e4f8416982d1238a006200ac127013e035c5fc8c0d184a2b2c0d1899d112d003e038800905a60b4452f800f003a41ac00a81e928c235d40484015a0d6005200ec00f009e005e00782d105a6571400ac00928c23eec0064011a0d60062007c07105a60b4413395c50031002600b8071002a001c0088009267e003a00bc3b5002a002400f8011002e01c42e18eb700372c3c00c4015802200241da800d002a06bc030805d00fd00560088009003e06dc030806500ba0ed4ad6401180120ed400681b702a2004400b80151eee105403882a70776006696980292176016c7204015803e037c207814f2851004600481b700ca017c0a8801f076a012403892011eee105401e85c3054e0eec14187771292412a004c3b5001a01c42e182f9002204b40048aef000e005c61395c5005500460338015076a01c40088017066e0ecc0048167005a01b2008c1510b86004419b8047076602243bb8054802b054407f83b5001a0be413885c300e201ac90081c90022005400b8579003212d400d808700be0cf400e9597146a01ec0d886332bce54340e7401d8292209c00e813105b1007603882a0803701c412f4019876a00340358011002a005c038841525a6105400481dd003642d200ac07104e2170c25c84b7007a517c318825f007a054407f8149003203f41018158802301c48c482a6801b00349018ba31576055400e800d002204ac5e980ef006a2c944c5898f1baa024c00a8bba803b03bc011800d002202a400e90a70f4e034a00ec00d00461e9c00680a9002204ac5eb95b117a600d4069801d00a1008eb16800d957604ac00182150046003436a80ef00b200ec951885511be00c201dc00300b20c94011803b1746103c5dd4059804603ac01dc03b00222caa01dcabb0022000c011800d01de2f6409582152546215446f86d500630f5c4c5898f00762f2a006c0ef00620364011822317ae2aec001812b0e86215446f885711061f6442987eb109e08543cb832f0022262c5ec840f17760f5c0068bcb0c364a6439891df00d209ac04a807702321b6435b829d02c2061a018cb25002200d40118003025600c4a5783d7179500c60958abb0006008c5eb874310ae00c42f985f1131e262c44187d90a1a1e5c197863b00b2023c1eb80f104b600345e58109016a4c0a02cc85111da213c197871300b2188a018c00306520f5c055402380222ee469f8e0105122e8a008c0f901b600440018007157604ac5eb830100462c9c0998aa31229008e001812b0062128c48a8023027500c6001800700e204ac5d48743155e214c42b8bdb0fd61fec0a186bf03be00c41638bbf0ea20b5c7e74031800e2ea403894f70cea0712008cabb000e055403882852c1e0bec177899f02162f5c592801101862f845ed8bb7032a050c5ee86c1022e091433e80e70ba628ac000401185f6042c17d8bd705de06d45da8137002202cc19b8b9c80472abc79880ca802b4bb414b8001802a0004624401189da050c0f0400195b20004008800718c1004604180848003020c0398c5b00fa1e5c0678023006237a419484e9032a246442b82db1dc602cc4268011000201d2008c4e90e260654264813d065200440638e4e806300c45a0828917d50006389807d0c3600040468c44804700c403e80cf0f2e0cbc04580970e86214c427885511ee237c04d80790d6e06740119641052a191204dcbf105122d1a045cc59019e01f46f480310116214c47b884f06521e5c19783d700f21adc0ce9641052a08e4629408b8106317a018c07d019e020c0088c55006237a4aa188551396273446f83d70076318a018cc55011631645a0803117d5025e0418bf5169600c4633408b8106022c62f408d80220bc45d8408b89ca08540088bb109421a0c07a944b188e1ae404582f1167d022e2078bea810b01cc62d407982a6315a039c07900e5020e00882fd176100ee01d806880f301e40678015015a023203cc0710452583c4d04073806a033c0088bb105f2020c4d0807900e60a245fa408380f2313c48a808280f300445d880b9002a02b4039807908ca31541448ac280fb004405c8bb080e701cc5a04079893a08a2039c0151c0e312200ac01105f22ec2008c26700222b645d88079019d004600a8beb00fa008400883371e3a01cc78782d7003e0eec93e95da80e73ce40e08f42802300445d8807302462a9c0bd82fb169502067a2800b1e9101f600882fb0022480c0408bb118d6169c02181108023033c5d8801100f22b62008c01118b6001c6308003043200545a08de910ae1f648ef807587ae314a00ac33917d5004602580031762005462a807500fa033c7038beb0022317a03ec003002a31545a080f90bb2215c0678c611172) (q (ReplayFast.packedGroup 5 0x1600185c3000a0042000c00101b1001e00080ec800b00040b6400385fa0004038802915de001c61380170e72004a000c0210002010c011800305ae004c000802100320cdc06f81010382005a001c0710a7e00ba000c00105ae584c000803505ae0092000c00100160004002800d008a01c400e800f0052571400b80030011003613b80008013265c2978032800300641338071005200041698337002600541dd8121003a17848164001804601c4014804b0c7a0be400c82670042003c004801b0dba02fc5808cad030219040088f87199a09c407380008013003c01180710052019c00e801f001a192c00b80090021007e2c1822f091e003c038804b005218ec2ac8019003e00740b3834f230e4a2442e8115005d008601382d705fa00ac00d8019004200440c08071004e1a8c01a82fb240225fc009402b8e02009e4d38035004b01c429f4003800649a2000d3630001008e001901a803f000c6eb401d8006403a00dc003202d00660018fb8802f000c80c40158006402a009c003201900460018f1c801f000c80f400d80063fea004c039132e1ccc2978e92800701c400780090006049c014800d003e0b5c0098011000a3adc9f7908d1e7642ec01b82431022236439190b480230b5c007800903f6275c32f8d1d002e1cd41dd80110a16169c7f6400d805215940078009001a0014005805710261f8c4328015028d00360068009025a057a009c00300262e8a001c00305ae007c15380df001a004c1dd8eb7002e006400d80a9001e04d4004801d01b64fbc74681a71e7500760098043002d006e2c680131936010a00cc0091aea57cc3dc40178012057a001c00d001e0b64005819905420a9c009800324060bbc4108265007a026415d828280070034007800905b2002c0fd8199048a4c1c33e82a104f6004c00180170606565c000937f01f601040908063101620b4162852f0cc219942fb879704a5005e00980030012003400782d9001634740cc867d054209ec15380df111a274c00b817d013a086444b87971082214c42b8855000223dc3ec88df256200fc04c882105e626a4064861700de277200bc0130006003400782d900160664150827b054e037c00386a30d561a6c57a80d5109e478400b819b0601005e122800126fe0aac02980e30505005600a8e6b20d6518416481732792423200ac013009d0036006801382e2005c00e801f002a099c004801305ae49f496940158032004e0098267006e515a009c267006e54ec40888d9003a0b5c00b8071003e005402680130766095c00d805b2236442405e93f68037003c87490f714a626fa00ac017003a19dc16b801705e2) (ReplayFast.packedGroup 0 0x60be417d80008007000c00380050085001e0018023000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31951 : (runProg 6 (evenMask 217) (s31951,get4 s31951 0) p31951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h88 h90 h92 h94 h100 h102 h104 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R Z7182 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z4525,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2115,(R Z5351 u22 22),Z2115,Z2115⟩,⟨(R u102 Z2782 102),(R Z6232 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z173,Z3680,(R (R Z7403 u24 24) u88 88),Z173⟩,⟨(R Z1048 u22 22),(R (R (R Z4789 u22 22) u36 36) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2230,(R (R Z5653 u36 36) u100 100),Z2230,Z2230⟩,⟨Z2971,(R Z6496 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R Z7724 u94 94),(R u79 Z344 79)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5824,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u92 Z3113 92),(R (R Z6717 u24 24) u88 88),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z580,Z4186,Z580,Z580⟩,⟨Z1791,Z5174,Z1791,Z1791⟩,⟨(R u49 Z2597 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3262 127),(R Z6884 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3521,(R (R Z7216 u82 82) u94 94),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R (R Z4585 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2142,(R (R (R Z5378 u22 22) u36 36) u100 100),Z2142,Z2142⟩,⟨(R u63 Z2824 63),Z6287,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u65 Z225 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4880,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2258,(R (R Z5709 u36 36) u100 100),Z2258,Z2258⟩,⟨Z3003,Z6551,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z414 1),Z3980,Z7768,(R u1 Z414 1)⟩,⟨Z1499,Z5061,Z1499,Z1499⟩,⟨(R u104 Z2498 104),Z5858,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3162 127),(R Z6754 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4262 u22 22),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1897,(R Z5197 u22 22),Z1897,Z1897⟩,⟨Z2656,Z6112,Z2656,Z2656⟩,⟨(R u127 Z3294 127),(R (R Z6954 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R (R Z7279 u82 82) u110 110),(R u1 Z43 1)⟩,⟨(R Z888 u26 26),Z4676,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2165,(R Z5417 u22 22),Z2165,Z2165⟩,⟨(R Z2881 u24 24),(R (R Z6364 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3767,(R (R Z7537 u24 24) u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1235,(R Z4935 u76 76),Z1235,Z1235⟩,⟨Z2312,Z5752,Z2312,Z2312⟩,⟨(R u63 Z3037 63),Z6596,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z470,(R Z4064 u76 76),Z470,Z470⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5092 u36 36) u100 100),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2530 113),Z5954,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3201,(R (R Z6801 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z690,(R (R Z4332 u36 36) u100 100),Z690,Z690⟩,⟨(R (R u102 Z1975 102) u110 110),Z5257,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2695,Z6151,Z2695,Z2695⟩,⟨Z3326,(R Z7048 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R (R Z7317 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z966,(R Z4733 u76 76),Z966,Z966⟩,⟨Z2191,(R (R Z5472 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u49 Z2927 49),(R (R Z6393 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z294,Z3830,(R (R (R Z7563 u24 24) u88 88) u110 110),Z294⟩,⟨(R Z1364 u28 28),(R Z4991 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2351,(R (R Z5776 u36 36) u100 100),Z2351,Z2351⟩,⟨(R Z3093 u28 28),Z6667,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z513 15),Z4132,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5144,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),Z5996,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3245 63),Z6845,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4468,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5303,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2733 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3417,(R (R Z7094 u24 24) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z8 1)⟩,⟨Z758,(R (R Z4562 u36 36) u100 100),Z758,Z758⟩,⟨Z2125,(R Z5361 u22 22),Z2125,Z2125⟩,⟨(R u102 Z2793 102),Z6255,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z190 u100 100),Z3701,(R Z7485 u110 110),(R Z190 u100 100)⟩,⟨Z1057,(R Z4798 u22 22),Z1057,Z1057⟩,⟨Z2238,(R (R Z5667 u36 36) u100 100),Z2238,Z2238⟩,⟨(R Z2987 u26 26),(R Z6516 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z354,Z3875,Z7747,Z354⟩,⟨Z1465,(R Z5043 u76 76),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5832,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u92 Z3117 92),(R Z6727 u110 110),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R Z589 u28 28),Z4208,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1812 u100 100),Z5178,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2622 113),Z6071,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3266 63),Z6899,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R (R Z7245 u82 82) u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4626,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2146,(R Z5393 u22 22),Z2146,Z2146⟩,⟨(R u127 Z2840 127),(R (R Z6296 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3746,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z233 65)⟩,⟨Z1129,(R Z4909 u76 76),Z1129,Z1129⟩,⟨Z2271,(R (R Z5713 u36 36) u100 100),Z2271,Z2271⟩,⟨(R u90 Z3007 90),Z6559,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4000,(R Z7833 u110 110),(R u1 Z426 1)⟩,⟨Z1516,Z5071,Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z5868,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3166 127),(R Z6762 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4286 u22 22),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1906 102),(R Z5204 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2670 u36 36),Z6119,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3298 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R Z7286 u82 82),(R u65 Z63 65)⟩,⟨Z934,Z4690,Z934,Z934⟩,⟨Z2172,(R (R Z5454 u36 36) u100 100),Z2172,Z2172⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6370 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z281,Z3774,(R (R Z7544 u24 24) u88 88),Z281⟩,⟨(R u90 Z1265 90),(R (R Z4941 u22 22) u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R (R Z5764 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3056 127),Z6611,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5099,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2534 113),(R Z5963 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3224 u110 110),(R (R Z6805 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z695,Z4360,Z695,Z695⟩,⟨Z1996,Z5267,Z1996,Z1996⟩,⟨(R Z2699 u100 100),Z6159,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3357,(R Z7057 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R Z7348 u94 94),(R u65 Z127 65)⟩,⟨Z973,Z4751,Z973,Z973⟩,⟨Z2203,Z5503,Z2203,Z2203⟩,⟨(R u113 Z2940 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3843,(R Z7578 u94 94),(R u15 Z309 15)⟩,⟨(R u92 Z1375 92),(R Z5000 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2358,(R (R Z5780 u36 36) u100 100),Z2358,Z2358⟩,⟨(R Z3097 u28 28),(R Z6676 u110 110),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z525 15),Z4144,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1737 u38 38),(R (R Z5149 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2550 49),(R Z6013 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3250 127),Z6854,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4486,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2083,(R Z5316 u22 22),Z2083,Z2083⟩,⟨(R u113 Z2744 113),(R Z6200 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3433,(R Z7122 u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R (R Z4572 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2134,(R Z5369 u22 22),Z2134,Z2134⟩,⟨Z2797,Z6264,Z2797,Z2797⟩⟩,⟨⟨Z194,Z3716,(R (R Z7495 u24 24) u88 88),Z194⟩,⟨Z1065,(R (R Z4849 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2243,(R (R Z5671 u36 36) u100 100),Z2243,Z2243⟩,⟨(R Z2991 u26 26),(R Z6528 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3882,(R Z7759 u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨Z1490,(R Z5049 u76 76),Z1490,Z1490⟩,⟨Z2467,Z5839,Z2467,Z2467⟩,⟨(R u63 Z3126 63),(R Z6737 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4216 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1817,Z5187,Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6084,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3270 63),(R Z6915 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3560,(R Z7251 u82 82),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4640,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2150,(R Z5401 u22 22),Z2150,Z2150⟩,⟨(R u127 Z2849 127),Z6332,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3758,(R (R Z7525 u24 24) u88 88),Z244⟩,⟨(R Z1154 u24 24),(R Z4916 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5728,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3012,Z6571,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),Z4024,(R Z7845 u110 110),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2520 49),Z5872,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3191,(R Z6775 u110 110),Z3191,Z3191⟩⟩,⟨⟨Z669,(R Z4296 u22 22),Z669,Z669⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5212 u36 36) u100 100),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2678,Z6131,Z2678,Z2678⟩,⟨Z3317,Z7025,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z7290 u82 82),(R u65 Z70 65)⟩,⟨Z948,Z4704,Z948,Z948⟩,⟨Z2182,Z5463,Z2182,Z2182⟩,⟨(R u104 Z2897 104),(R (R Z6382 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z286 102),Z3813,(R (R Z7555 u24 24) u88 88),(R u102 Z286 102)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z4949 u22 22) u76 76),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2340,(R (R Z5768 u36 36) u100 100),Z2340,Z2340⟩,⟨(R u127 Z3063 127),Z6619,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z492,(R Z4098 u76 76),Z492,Z492⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5128 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6829 u94 94),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R Z719 u110 110),Z4422,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z2009 104),(R (R Z5272 u36 36) u100 100),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2707 49),(R Z6171 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3378,(R (R Z7085 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3649,Z7360,Z139⟩,⟨(R u92 Z1004 92),(R (R Z4758 u36 36) u100 100),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2212,Z5605,Z2212,Z2212⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R (R Z7693 u94 94) u110 110),(R u15 Z320 15)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5010 u76 76),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2367,(R (R Z5784 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3105,(R Z6691 u110 110),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z555 79),Z4162,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R (R Z5153 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2570 113),Z6023,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),Z6871,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4500,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2104,(R Z5322 u22 22),Z2104,Z2104⟩,⟨Z2755,(R Z6212 u82 82),Z2755,Z2755⟩,⟨Z3439,(R Z7133 u110 110),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R (R Z4579 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2138,(R (R (R Z5374 u22 22) u36 36) u100 100),Z2138,Z2138⟩,⟨Z2806,(R Z6279 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3724,(R (R Z7499 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1074,(R (R Z4864 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2249,Z5700,Z2249,Z2249⟩,⟨Z2997,Z6539,Z2997,Z2997⟩⟩,⟨⟨(R u104 Z392 104),Z3906,(R Z7763 u110 110),(R u104 Z392 104)⟩,⟨(R Z1494 u94 94),(R Z5054 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2477,Z5846,Z2477,Z2477⟩,⟨(R u127 Z3151 127),Z6746,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4244,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1892 u38 38),Z5192,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2645,Z6095,Z2645,Z2645⟩,⟨(R u63 Z3274 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R Z7255 u82 82),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4656,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2154,(R Z5411 u22 22),Z2154,Z2154⟩,⟨Z2859,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),Z3762,(R (R Z7529 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z4921 u22 22) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5746,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3025 63),(R Z6587 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4044,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5085 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z5914,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3197,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3197,Z3197⟩⟩,⟨⟨Z684,(R Z4310 u22 22),Z684,Z684⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5247,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2686,Z6139,Z2686,Z2686⟩,⟨Z3321,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u1 Z92 1)⟩,⟨Z960,Z4720,Z960,Z960⟩,⟨Z2186,(R (R Z5468 u36 36) u100 100),Z2186,Z2186⟩,⟨Z2912,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2912,Z2912⟩⟩,⟨⟨Z290,Z3823,(R (R Z7559 u24 24) u88 88),Z290⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R Z2344 u110 110),(R (R Z5772 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3079,Z6656,Z3079,Z3079⟩⟩,⟨⟨(R u90 Z504 90),(R Z4112 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5136,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z5988 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3235 63),(R Z6837 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4444,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5276 u36 36) u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2719 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3397,(R (R Z7090 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3665,(R Z7394 u110 110),Z158⟩,⟨(R (R Z1019 u82 82) u88 88),Z4777,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2219,(R (R Z5614 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u113 Z2958 113),(R Z6435 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3861,(R Z7700 u94 94),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2373 u38 38),(R (R Z5788 u36 36) u100 100),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3109,Z6703,Z3109,Z3109⟩⟩,⟨⟨Z567,Z4172,Z567,Z567⟩,⟨(R Z1786 u36 36),Z5166,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2593 u82 82),(R Z6035 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3258 127),(R Z6878 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4510,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2109,(R (R (R Z5342 u22 22) u36 36) u100 100),Z2109,Z2109⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6220 u82 82) u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3455,(R Z7169 u110 110),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R (R Z7184 u82 82) u110 110),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4527,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2116,(R Z5352 u22 22),Z2116,Z2116⟩,⟨(R u102 Z2787 102),(R (R Z6238 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z179,Z3686,(R (R Z7406 u24 24) u88 88),Z179⟩,⟨Z1051,(R Z4791 u22 22),Z1051,Z1051⟩,⟨Z2231,Z5656,Z2231,Z2231⟩,⟨Z2977,(R Z6500 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R Z7726 u94 94),(R u79 Z346 79)⟩,⟨Z1447,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5826,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3114,(R Z6720 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R Z586 u28 28),Z4188,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1808,Z5175,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3263 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R (R Z7238 u82 82) u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z788 79),(R (R Z4587 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2143,(R (R (R Z5379 u22 22) u36 36) u100 100),Z2143,Z2143⟩,⟨(R u63 Z2826 63),Z6288,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R (R (R Z7517 u24 24) u88 88) u94 94),(R u65 Z226 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4904 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2261,(R (R Z5710 u36 36) u100 100),Z2261,Z2261⟩,⟨(R u90 Z3004 90),Z6552,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z415 1),Z3984,(R Z7787 u110 110),(R u1 Z415 1)⟩,⟨Z1503,Z5062,Z1503,Z1503⟩,⟨(R Z2503 u110 110),Z5859,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3163 127),(R Z6755 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4264 u22 22),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1899 102),(R (R (R Z5198 u22 22) u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2658,(R (R Z6114 u24 24) u88 88),Z2658,Z2658⟩,⟨(R u127 Z3295 127),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7282 u82 82),(R u1 Z44 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4680,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2166,Z5432,Z2166,Z2166⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6366 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3769,(R (R Z7540 u24 24) u88 88),Z275⟩,⟨(R Z1259 u26 26),(R (R Z4937 u22 22) u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2313,(R (R Z5761 u36 36) u100 100),Z2313,Z2313⟩,⟨(R u127 Z3045 127),Z6600,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,(R Z4072 u76 76),Z472,Z472⟩,⟨(R (R Z1628 u24 24) u28 28),Z5094,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2531 113),Z5955,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3203,(R (R (R Z6802 u24 24) u88 88) u110 110),Z3203,Z3203⟩⟩,⟨⟨Z691,Z4340,Z691,Z691⟩,⟨Z1977,(R (R Z5258 u36 36) u100 100),Z1977,Z1977⟩,⟨(R Z2696 u100 100),Z6152,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3327,(R (R Z7049 u82 82) u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R (R Z7318 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z967,(R Z4740 u76 76),Z967,Z967⟩,⟨Z2193,Z5486,Z2193,Z2193⟩,⟨(R u49 Z2929 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z300,Z3831,(R (R Z7564 u24 24) u88 88),Z300⟩,⟨(R Z1366 u28 28),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2352,(R (R Z5777 u36 36) u100 100),Z2352,Z2352⟩,⟨(R Z3094 u28 28),Z6668,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u15 Z518 15),Z4138,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5145,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),Z5999,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3247 63),Z6847,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4474 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5307,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2738 113),(R Z6195 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3418,(R Z7118 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3488,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z4564 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2130,(R Z5362 u22 22),Z2130,Z2130⟩,⟨Z2794,Z6256,Z2794,Z2794⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3703,(R (R (R Z7490 u24 24) u88 88) u94 94),(R (R Z191 u76 76) u100 100)⟩,⟨Z1058,(R (R Z4803 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2240,(R (R Z5668 u36 36) u100 100),Z2240,Z2240⟩,⟨(R Z2988 u26 26),(R (R Z6519 u94 94) u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z364,Z3879,Z7754,Z364⟩,⟨Z1467,(R Z5045 u76 76),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5833,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3118,Z6729,Z3118,Z3118⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4213 u36 36) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R Z1813 u100 100),Z5183,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2623 113),Z6072,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,(R (R Z7246 u82 82) u94 94),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),Z4628,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2147,(R Z5398 u22 22),Z2147,Z2147⟩,⟨(R u127 Z2841 127),Z6311,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3747,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),(R Z4910 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2274,(R (R Z5714 u36 36) u100 100),Z2274,Z2274⟩,⟨(R u90 Z3009 90),Z6563,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4010 u36 36) u100 100),Z7836,(R u65 Z434 65)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5072,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2514 49),Z5869,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3175,(R Z6763 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R Z4290 u22 22),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1911,(R Z5206 u22 22),Z1911,Z1911⟩,⟨(R Z2671 u36 36),Z6120,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3299 127),(R Z6982 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3604,(R (R Z7287 u82 82) u110 110),(R u65 Z65 65)⟩,⟨Z935,Z4692,Z935,Z935⟩,⟨Z2176,Z5457,Z2176,Z2176⟩,⟨Z2886,(R (R Z6378 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z282 102),Z3793,(R (R Z7545 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R u90 Z1267 90),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R (R Z5765 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3057 127),Z6612,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5100,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2535 113),(R Z5964 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3225 u94 94),Z6812,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z702,Z4361,Z702,Z702⟩,⟨(R Z2001 u40 40),(R (R Z5269 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2700,Z6163,Z2700,Z2700⟩,⟨Z3359,Z7060,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R Z7350 u94 94),(R u65 Z128 65)⟩,⟨Z974,Z4753,Z974,Z974⟩,⟨Z2204,Z5504,Z2204,Z2204⟩,⟨(R u113 Z2943 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3845,(R Z7629 u110 110),(R u15 Z314 15)⟩,⟨(R u92 Z1376 92),(R Z5001 u76 76),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2360,(R (R Z5781 u36 36) u100 100),Z2360,Z2360⟩,⟨Z3099,Z6679,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4150 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1755 102),(R (R Z5150 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2551 49),(R Z6015 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3251 127),(R Z6859 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4490,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2084,(R (R (R Z5317 u22 22) u36 36) u100 100),Z2084,Z2084⟩,⟨(R u113 Z2745 113),(R Z6203 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3434,(R (R Z7124 u94 94) u110 110),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R (R Z4574 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2135,(R Z5370 u22 22),Z2135,Z2135⟩,⟨(R u102 Z2798 102),Z6272,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3718,(R (R Z7496 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1070,Z4855,Z1070,Z1070⟩,⟨Z2245,Z5683,Z2245,Z2245⟩,⟨Z2992,(R Z6532 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3883,Z7760,(R (R Z378 u24 24) u40 40)⟩,⟨Z1491,(R Z5050 u76 76),Z1491,Z1491⟩,⟨Z2470,Z5841,Z2470,Z2470⟩,⟨(R u63 Z3127 63),Z6738,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4232,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,Z5188,Z1871,Z1871⟩,⟨(R u113 Z2634 113),(R Z6087 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3271 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,(R Z7252 u82 82),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4644,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2151,(R Z5402 u22 22),Z2151,Z2151⟩,⟨(R u127 Z2850 127),Z6348,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3759,(R (R Z7526 u24 24) u88 88),Z247⟩,⟨Z1167,(R Z4917 u76 76),Z1167,Z1167⟩,⟨(R Z2291 u76 76),Z5729,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4028,Z7847,(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5081 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2522 49),Z5882,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3194,Z6777,Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4304 u22 22),Z671,Z671⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5237 u36 36) u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2680,Z6132,Z2680,Z2680⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3616,(R Z7291 u82 82),(R Z87 u82 82)⟩,⟨Z949,Z4708,Z949,Z949⟩,⟨(R Z2183 u110 110),(R (R Z5465 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u104 Z2899 104),(R (R Z6383 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z287,Z3814,(R (R Z7556 u24 24) u88 88),Z287⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z4950 u22 22) u76 76),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2341,(R (R Z5769 u36 36) u100 100),Z2341,Z2341⟩,⟨Z3068,Z6623,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z495 90),(R Z4100 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2539 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z6834 u94 94),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4424,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u104 Z2010 104),(R (R Z5273 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2712 49),(R Z6172 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3380,(R (R Z7086 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7373 u110 110),Z141⟩,⟨(R u92 Z1005 92),(R Z4768 u22 22),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2214,(R (R Z5610 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u113 Z2953 113),Z6420,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R Z7694 u94 94),(R u79 Z328 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5011 u76 76),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2369 u38 38),(R (R Z5785 u36 36) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u92 Z3106 92),(R Z6695 u110 110),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z556 79),Z4166,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1782,(R (R Z5154 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u113 Z2572 113),Z6024,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3255 127),Z6872,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4502,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2105,(R Z5323 u22 22),Z2105,Z2105⟩,⟨Z2764,(R Z6215 u82 82),Z2764,Z2764⟩,⟨Z3445,Z7158,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R (R Z4580 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2139,(R (R (R Z5375 u22 22) u36 36) u100 100),Z2139,Z2139⟩,⟨(R u63 Z2814 63),(R Z6280 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3726,(R (R Z7500 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1075,(R (R Z4865 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2252,Z5703,Z2252,Z2252⟩,⟨(R u90 Z2998 90),Z6540,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u104 Z397 104),Z3914,(R Z7765 u110 110),(R u104 Z397 104)⟩,⟨(R Z1495 u94 94),(R Z5055 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2478 u40 40),Z5848,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3152 127),Z6747,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4248,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1893 u38 38),(R Z5193 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2647,(R Z6103 u82 82),Z2647,Z2647⟩,⟨(R u127 Z3291 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7256 u82 82),(R u1 Z40 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4660,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2155,(R Z5413 u22 22),Z2155,Z2155⟩,⟨Z2860,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2860,Z2860⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3763,(R (R Z7530 u24 24) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,Z5747,Z2300,Z2300⟩,⟨(R u63 Z3030 63),(R Z6588 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z455,(R Z4051 u76 76),Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5086 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z5918,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3198,(R (R Z6796 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z686,Z4320,Z686,Z686⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5248 u36 36) u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2688,Z6140,Z2688,Z2688⟩,⟨Z3323,(R (R Z7042 u82 82) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R (R Z7310 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z961,Z4724,Z961,Z961⟩,⟨(R Z2187 u110 110),(R (R Z5469 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u49 Z2917 49),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3826,(R (R Z7560 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1341,(R Z4959 u76 76),Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R (R Z5773 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3082,(R Z6659 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z505 90),(R Z4116 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5138 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z5990,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3237 63),Z6839,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4448,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5294,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2727 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3399,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3666,Z7395,(R Z163 u36 36)⟩,⟨Z1023,Z4780,Z1023,Z1023⟩,⟨Z2223,(R (R Z5616 u36 36) u100 100),Z2223,Z2223⟩,⟨Z2961,(R Z6436 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z3862,(R (R Z7708 u94 94) u110 110),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨(R u92 Z3110 92),Z6712,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z569,Z4176,Z569,Z569⟩,⟨(R Z1787 u36 36),Z5168,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6040,Z2594,Z2594⟩,⟨(R u127 Z3259 127),(R Z6879 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4513 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2110,(R Z5345 u22 22),Z2110,Z2110⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6223 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3456,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R Z7186 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4530,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2121,(R (R (R Z5353 u22 22) u36 36) u100 100),Z2121,Z2121⟩,⟨(R u102 Z2789 102),(R (R Z6240 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z188 u76 76),Z3697,(R (R (R Z7407 u24 24) u88 88) u110 110),(R Z188 u76 76)⟩,⟨Z1052,(R Z4792 u22 22),Z1052,Z1052⟩,⟨Z2236,Z5660,Z2236,Z2236⟩,⟨Z2979,(R Z6503 u94 94),Z2979,Z2979⟩⟩,⟨⟨Z349,Z3873,(R (R Z7727 u94 94) u110 110),Z349⟩,⟨Z1452,(R Z5032 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5827,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u92 Z3115 92),Z6721,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z587,Z4196,Z587,Z587⟩,⟨Z1809,Z5176,Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z6063,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3264,Z6891,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R (R Z7243 u82 82) u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R (R Z4588 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2144,(R (R (R Z5380 u22 22) u36 36) u100 100),Z2144,Z2144⟩,⟨(R u127 Z2834 127),Z6292,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3742,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R u65 Z227 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z4905 u22 22) u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2264 u36 36),(R (R Z5711 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3005,(R Z6555 u110 110),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z423 1),(R Z3988 u22 22),(R Z7793 u110 110),(R u1 Z423 1)⟩,⟨Z1504,(R (R Z5063 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z5864,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3164 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4274 u22 22) u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1900 102),(R Z5201 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2660,(R (R Z6115 u24 24) u88 88),Z2660,Z2660⟩,⟨(R u127 Z3296 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3598,(R (R Z7283 u82 82) u110 110),(R u1 Z45 1)⟩,⟨Z917,Z4682,Z917,Z917⟩,⟨Z2170,(R (R Z5433 u36 36) u100 100),Z2170,Z2170⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6367 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z276,Z3771,(R (R Z7541 u24 24) u88 88),Z276⟩,⟨(R Z1260 u26 26),(R (R Z4939 u22 22) u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2314,(R (R Z5762 u36 36) u100 100),Z2314,Z2314⟩,⟨(R u127 Z3049 127),Z6607,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z481,(R Z4076 u76 76),Z481,Z481⟩,⟨(R Z1629 u28 28),Z5095,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2532 113),Z5959,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3208,(R (R Z6803 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z693,Z4344,Z693,Z693⟩,⟨Z1989,Z5261,Z1989,Z1989⟩,⟨(R Z2697 u100 100),(R Z6155 u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3328,(R Z7051 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R (R Z7319 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z969,(R (R (R Z4741 u36 36) u76 76) u100 100),Z969,Z969⟩,⟨Z2197,Z5492,Z2197,Z2197⟩,⟨(R u49 Z2930 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R (R Z7565 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R u92 Z1369 92),(R Z4998 u76 76),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2354,(R (R Z5778 u36 36) u100 100),Z2354,Z2354⟩,⟨(R Z3095 u28 28),Z6672,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u15 Z519 15),Z4140,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5146,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2548 49),Z6011,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3248 127),Z6848,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4476 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5308,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2739 113),(R Z6196 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3420,(R Z7119 u94 94),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z4568 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2131,(R (R (R Z5363 u22 22) u36 36) u100 100),Z2131,Z2131⟩,⟨(R u102 Z2795 102),Z6260,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3704,(R (R Z7491 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1059,Z4812,Z1059,Z1059⟩,⟨Z2241,(R (R Z5669 u36 36) u100 100),Z2241,Z2241⟩,⟨(R Z2989 u26 26),(R (R Z6520 u94 94) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z374 u24 24),Z3880,(R Z7755 u110 110),(R Z374 u24 24)⟩,⟨Z1470,(R Z5046 u76 76),Z1470,Z1470⟩,⟨Z2454,Z5834,Z2454,Z2454⟩,⟨Z3124,(R Z6731 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4214 u36 36) u100 100),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R Z1814 u100 100),Z5185,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2624 113),Z6079,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3268 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R (R Z7247 u82 82) u94 94),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4632,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2148,(R Z5399 u22 22),Z2148,Z2148⟩,⟨(R u127 Z2846 127),Z6312,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3749,(R (R Z7522 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2280,(R (R Z5715 u36 36) u100 100),Z2280,Z2280⟩,⟨(R u90 Z3010 90),Z6564,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4012 u36 36) u100 100),(R Z7839 u110 110),(R u65 Z437 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5075 u22 22),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),Z5870,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3177,(R (R Z6765 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4292 u22 22),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1923,(R Z5207 u22 22),Z1923,Z1923⟩,⟨(R Z2672 u36 36),(R Z6125 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u127 Z3300 127),(R Z6997 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R (R Z7288 u82 82) u110 110),(R u65 Z66 65)⟩,⟨Z940,Z4696,Z940,Z940⟩,⟨Z2177,Z5461,Z2177,Z2177⟩,⟨(R u104 Z2888 104),(R (R Z6379 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u102 Z283 102),Z3794,(R (R Z7552 u24 24) u88 88),(R u102 Z283 102)⟩,⟨(R u90 Z1268 90),(R (R Z4945 u22 22) u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2338,(R (R Z5766 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u127 Z3061 127),(R Z6615 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4092 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1659,(R (R Z5117 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2536 113),Z5967,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6815,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z708,Z4363,Z708,Z708⟩,⟨(R Z2002 u40 40),(R (R Z5270 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2705 49),Z6164,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3372,Z7066,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R Z7351 u94 94),(R u65 Z129 65)⟩,⟨Z980,Z4756,Z980,Z980⟩,⟨Z2210,Z5506,Z2210,Z2210⟩,⟨(R u113 Z2946 113),Z6411,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R Z7691 u94 94),(R u15 Z315 15)⟩,⟨Z1393,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1393,Z1393⟩,⟨Z2361,(R (R Z5782 u36 36) u100 100),Z2361,Z2361⟩,⟨Z3100,Z6684,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4152 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1756 102),(R (R Z5151 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2568 113),(R Z6016 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3252 127),Z6860,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4492,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2096,(R Z5319 u22 22),Z2096,Z2096⟩,⟨Z2750,(R Z6204 u82 82),Z2750,Z2750⟩,⟨Z3436,Z7131,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R (R Z4576 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2136,(R Z5371 u22 22),Z2136,Z2136⟩,⟨(R u102 Z2799 102),Z6275,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u1 Z201 1)⟩,⟨Z1071,(R (R Z4861 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2246,Z5686,Z2246,Z2246⟩,⟨Z2994,Z6535,Z2994,Z2994⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3885,Z7761,(R (R Z379 u24 24) u40 40)⟩,⟨Z1492,(R Z5052 u76 76),Z1492,Z1492⟩,⟨(R Z2475 u40 40),Z5843,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3128 63),Z6742,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4236,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1885,Z5189,Z1885,Z1885⟩,⟨(R u113 Z2635 113),(R Z6088 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3272 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R (R Z7253 u82 82) u110 110),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2152,(R Z5404 u22 22),Z2152,Z2152⟩,⟨(R u127 Z2852 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z249,Z3760,(R (R (R Z7527 u24 24) u88 88) u110 110),Z249⟩,⟨Z1168,(R Z4919 u76 76),Z1168,Z1168⟩,⟨(R (R Z2292 u76 76) u100 100),Z5735,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3019 63),Z6580,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4036,(R Z7850 u110 110),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5083 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z5890,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,(R (R Z6779 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z677,(R Z4306 u22 22),Z677,Z677⟩,⟨(R u102 Z1956 102),Z5240,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2682,Z6135,Z2682,Z2682⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z7292 u82 82),Z88⟩,⟨Z950,Z4712,Z950,Z950⟩,⟨(R Z2184 u110 110),(R (R Z5466 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u104 Z2902 104),(R (R Z6384 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u102 Z288 102),Z3816,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u102 Z288 102)⟩,⟨(R u90 Z1324 90),(R (R Z4951 u22 22) u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2342 u110 110),(R (R Z5770 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3071,Z6624,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z502 90),(R Z4104 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5131,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3233 63),(R (R Z6835 u94 94) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z4430 u36 36) u100 100),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z2029,(R (R Z5274 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u49 Z2717 49),(R Z6176 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3392,(R (R Z7087 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3661,(R Z7392 u110 110),Z146⟩,⟨Z1006,Z4771,Z1006,Z1006⟩,⟨Z2217,(R (R Z5611 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u113 Z2955 113),Z6428,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,(R Z7695 u94 94),(R u79 Z331 79)⟩,⟨(R u92 Z1425 92),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R Z2370 u38 38),(R (R Z5786 u36 36) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u92 Z3107 92),(R Z6697 u110 110),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1783,(R (R Z5155 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2573 113),Z6028,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3256 127),Z6873,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4504,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,(R Z5325 u22 22),Z2107,Z2107⟩,⟨(R Z2774 u38 38),(R Z6216 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3451,(R Z7159 u110 110),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R (R Z4582 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2140,(R (R (R Z5376 u22 22) u36 36) u100 100),Z2140,Z2140⟩,⟨(R u63 Z2815 63),Z6283,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3732,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u1 Z213 1)⟩,⟨Z1112,(R (R Z4866 u36 36) u100 100),Z1112,Z1112⟩,⟨Z2254,Z5706,Z2254,Z2254⟩,⟨(R u90 Z3001 90),Z6547,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z400 u88 88),Z3962,Z7766,(R Z400 u88 88)⟩,⟨(R Z1496 u94 94),(R Z5056 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2479 u40 40),Z5849,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3153 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z643,Z4252,Z643,Z643⟩,⟨(R Z1894 u38 38),(R Z5195 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2652,Z6107,Z2652,Z2652⟩,⟨(R u127 Z3292 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7257 u82 82),(R u1 Z41 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4668,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2156,(R Z5414 u22 22),Z2156,Z2156⟩,⟨Z2870,(R (R Z6362 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3764,(R (R Z7534 u24 24) u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z4930 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2303,Z5748,Z2303,Z2303⟩,⟨(R u63 Z3031 63),Z6591,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,(R Z4052 u76 76),Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5087 u22 22),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z5930,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3199,(R (R Z6798 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z688,Z4324,Z688,Z688⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5251,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2691,Z6147,Z2691,Z2691⟩,⟨Z3324,(R Z7043 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R (R Z7315 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z964,Z4728,Z964,Z964⟩,⟨(R Z2188 u110 110),(R (R Z5470 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u49 Z2920 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3828,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u102 Z292 102)⟩,⟨Z1355,(R Z4964 u76 76),Z1355,Z1355⟩,⟨Z2347,(R (R Z5774 u36 36) u100 100),Z2347,Z2347⟩,⟨Z3085,(R Z6660 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R Z507 u76 76),(R Z4120 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5141,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z5991,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3239 63),Z6842,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4452,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2064 104),Z5296,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2731 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3412,(R (R Z7092 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3668,(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z164 u36 36)⟩,⟨Z1038,(R Z4787 u22 22),Z1038,Z1038⟩,⟨Z2224,Z5649,Z2224,Z2224⟩,⟨Z2965,Z6448,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R (R Z7719 u94 94) u110 110),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5819,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3111,Z6713,Z3111,Z3111⟩⟩,⟨⟨Z574,Z4180,Z574,Z574⟩,⟨(R Z1788 u36 36),Z5171,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),(R (R Z6045 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3260 127),(R Z6880 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4515 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2112,(R Z5348 u22 22),Z2112,Z2112⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6227 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3458,(R (R Z7177 u82 82) u94 94),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R Z7187 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R (R Z4560 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2122,(R Z5359 u22 22),Z2122,Z2122⟩,⟨(R u102 Z2791 102),Z6244,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3699,(R (R Z7410 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1053,(R Z4797 u22 22),Z1053,Z1053⟩,⟨Z2237,Z5661,Z2237,Z2237⟩,⟨Z2986,(R Z6512 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z353,Z3874,(R (R Z7729 u94 94) u110 110),Z353⟩,⟨Z1464,(R Z5034 u76 76),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5828,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u92 Z3116 92),Z6725,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R Z588 u28 28),Z4204,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1811,Z5177,Z1811,Z1811⟩,⟨(R u113 Z2621 113),Z6068,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3265 63),Z6896,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R (R (R Z7244 u82 82) u94 94) u110 110),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4624,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2145,(R (R (R Z5381 u22 22) u36 36) u100 100),Z2145,Z2145⟩,⟨(R u127 Z2837 127),(R (R Z6294 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3745,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u65 Z232 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4906 u76 76),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2269,(R (R Z5712 u36 36) u100 100),Z2269,Z2269⟩,⟨(R u90 Z3006 90),(R Z6556 u110 110),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z424 1),Z3992,(R Z7814 u110 110),(R u1 Z424 1)⟩,⟨Z1510,Z5069,Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z5865,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3165 127),(R Z6761 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4276 u22 22) u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1905 102),(R Z5202 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2665,(R (R Z6116 u24 24) u88 88),Z2665,Z2665⟩,⟨(R u127 Z3297 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R Z7285 u82 82),(R u65 Z62 65)⟩,⟨Z922,Z4688,Z922,Z922⟩,⟨Z2171,(R (R Z5444 u36 36) u100 100),Z2171,Z2171⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6368 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z277 102),Z3773,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u102 Z277 102)⟩,⟨(R u90 Z1262 90),(R (R Z4940 u22 22) u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2317,(R (R Z5763 u36 36) u100 100),Z2317,Z2317⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1630 u24 24),Z5097,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),Z5960,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3214,(R (R Z6804 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z694,Z4356,Z694,Z694⟩,⟨Z1990,Z5264,Z1990,Z1990⟩,⟨(R Z2698 u100 100),(R Z6156 u110 110),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3352,(R (R Z7054 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R Z7343 u94 94),(R u65 Z126 65)⟩,⟨Z970,(R Z4747 u76 76),Z970,Z970⟩,⟨Z2198,Z5501,Z2198,Z2198⟩,⟨(R u49 Z2932 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R (R Z7566 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R u92 Z1370 92),(R Z4999 u76 76),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2355,(R (R Z5779 u36 36) u100 100),Z2355,Z2355⟩,⟨(R Z3096 u28 28),(R Z6675 u110 110),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z524 15),Z4142,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1736 u36 36),Z5147,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2549 49),Z6012,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),(R Z6852 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4484,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5310,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2743 113),(R Z6199 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3432,(R Z7120 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u1 Z15 1)⟩,⟨(R u15 Z761 15),(R (R Z4570 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2133,(R Z5366 u22 22),Z2133,Z2133⟩,⟨(R u102 Z2796 102),Z6263,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3706,(R (R Z7493 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1063,(R (R Z4839 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2242,(R (R Z5670 u36 36) u100 100),Z2242,Z2242⟩,⟨(R Z2990 u26 26),(R Z6527 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3881,Z7758,(R (R Z376 u24 24) u40 40)⟩,⟨Z1471,(R Z5047 u76 76),Z1471,Z1471⟩,⟨Z2466,Z5838,Z2466,Z2466⟩,⟨(R u63 Z3125 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,(R (R Z4215 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1815 u100 100),Z5186,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2632 113),Z6083,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3269 63),(R Z6914 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R Z7248 u82 82),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4636,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2149,(R Z5400 u22 22),Z2149,Z2149⟩,⟨(R u127 Z2847 127),Z6316,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R (R Z7523 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z4914 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2289 u100 100),(R (R Z5716 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u90 Z3011 90),Z6568,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4020,(R Z7843 u110 110),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5077 u22 22),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z5871,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3182,(R Z6768 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),(R Z4294 u22 22),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5211,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2673 u36 36),(R Z6127 u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3316,Z7015,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R (R Z7289 u82 82) u110 110),(R u65 Z68 65)⟩,⟨Z941,Z4700,Z941,Z941⟩,⟨Z2178,Z5462,Z2178,Z2178⟩,⟨(R u104 Z2891 104),(R (R Z6380 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z284,Z3810,(R (R (R Z7553 u24 24) u88 88) u110 110),Z284⟩,⟨Z1287,(R (R Z4948 u22 22) u76 76),Z1287,Z1287⟩,⟨Z2339,(R (R Z5767 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u127 Z3062 127),(R Z6616 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4096 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5125,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z5968,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R (R Z3227 u94 94) u110 110),Z6817,(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R Z718 u94 94),Z4364,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 Z2004 104),(R (R Z5271 u36 36) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2706 49),Z6168,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3375,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,Z7354,(R u65 Z130 65)⟩,⟨Z986,Z4757,Z986,Z986⟩,⟨Z2211,Z5596,Z2211,Z2211⟩,⟨(R u113 Z2947 113),Z6412,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7692 u94 94),(R u15 Z318 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5008 u76 76),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2364,(R (R Z5783 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u92 Z3101 92),Z6688,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z551 79),Z4160,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1762 u100 100),(R (R Z5152 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2569 113),Z6019,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),(R Z6870 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4494,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2099,(R Z5320 u22 22),Z2099,Z2099⟩,⟨Z2753,(R Z6211 u82 82),Z2753,Z2753⟩,⟨Z3437,Z7132,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R (R Z4577 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2137,(R Z5372 u22 22),Z2137,Z2137⟩,⟨Z2801,Z6276,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z207 1),Z3722,(R (R Z7498 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z1072,(R (R Z4863 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2248,Z5692,Z2248,Z2248⟩,⟨(R u90 Z2995 90),Z6536,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u104 Z386 104),Z3886,Z7762,(R u104 Z386 104)⟩,⟨Z1493,(R Z5053 u76 76),Z1493,Z1493⟩,⟨(R Z2476 u40 40),Z5845,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3140 63),(R Z6744 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4240,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1886,Z5191,Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z6091,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7254 u82 82),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4652,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2153,(R Z5408 u22 22),Z2153,Z2153⟩,⟨Z2855,(R (R Z6352 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z258,Z3761,(R (R Z7528 u24 24) u88 88),Z258⟩,⟨(R Z1176 u88 88),(R Z4920 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5737,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3024 63),Z6584,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4040,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5084 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z5899 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3196,(R (R Z6793 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z680,(R Z4308 u22 22),Z680,Z680⟩,⟨(R u102 Z1957 102),Z5243,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2684,Z6136,Z2684,Z2684⟩,⟨Z3320,(R Z7037 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R (R Z7307 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z953,Z4716,Z953,Z953⟩,⟨(R Z2185 u110 110),(R (R Z5467 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2907 u88 88),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z289 102),Z3817,(R (R Z7558 u24 24) u88 88),(R u102 Z289 102)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4955 u76 76),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2343 u110 110),(R (R Z5771 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3073,Z6628,Z3073,Z3073⟩⟩,⟨⟨Z503,(R Z4108 u76 76),Z503,Z503⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5135,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R Z5987 u94 94),Z2541,Z2541⟩,⟨(R u63 Z3234 63),(R Z6836 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R Z4432 u36 36) u100 100),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5275 u36 36) u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2718 49),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3395,(R (R Z7089 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z152,Z3663,(R Z7393 u110 110),Z152⟩,⟨(R u92 Z1016 92),(R (R Z4774 u36 36) u100 100),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2218,(R (R Z5613 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u113 Z2956 113),Z6432,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3860,(R Z7696 u94 94),(R u79 Z334 79)⟩,⟨(R u92 Z1429 92),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2372 u38 38),(R (R Z5787 u36 36) u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3108,(R Z6700 u110 110),Z3108,Z3108⟩⟩,⟨⟨(R Z562 u76 76),Z4170,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1785,(R (R Z5156 u36 36) u100 100),Z1785,Z1785⟩,⟨(R u113 Z2575 113),Z6031,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3257 127),(R Z6874 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4508,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,(R Z5341 u22 22),Z2108,Z2108⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6219 u82 82) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3452,(R Z7163 u110 110),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R (R Z4584 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2141,(R (R (R Z5377 u22 22) u36 36) u100 100),Z2141,Z2141⟩,⟨(R u63 Z2820 63),Z6284,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u65 Z221 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R Z4867 u36 36) u100 100),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2255,Z5707,Z2255,Z2255⟩,⟨Z3002,Z6548,Z3002,Z3002⟩⟩,⟨⟨Z406,(R Z3976 u76 76),Z7767,Z406⟩,⟨(R Z1497 u94 94),(R Z5057 u22 22),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u104 Z2497 104),Z5855,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3154 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4256 u22 22),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1896 u38 38),(R Z5196 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2654,Z6108,Z2654,Z2654⟩,⟨(R u127 Z3293 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7263 u82 82),(R u1 Z42 1)⟩,⟨(R Z887 u22 22),Z4672,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2164,(R Z5415 u22 22),Z2164,Z2164⟩,⟨(R Z2880 u40 40),(R (R Z6363 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3765,(R (R (R Z7535 u24 24) u88 88) u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R Z4933 u76 76),Z1181,Z1181⟩,⟨Z2304,Z5751,Z2304,Z2304⟩,⟨(R u63 Z3036 63),Z6595,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z460,(R Z4056 u76 76),Z460,Z460⟩,⟨Z1606,Z5089,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z5934,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3200,(R (R Z6800 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z689,(R (R Z4330 u36 36) u100 100),Z689,Z689⟩,⟨(R u102 Z1969 102),Z5254,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2694 u100 100),Z6148,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3325,(R Z7047 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u65 Z115 65)⟩,⟨Z965,Z4732,Z965,Z965⟩,⟨Z2189,(R (R Z5471 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u49 Z2921 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3829,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u102 Z293 102)⟩,⟨Z1356,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1356,Z1356⟩,⟨Z2349,(R (R Z5775 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3092,Z6663,Z3092,Z3092⟩⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,⟨Z1712,Z5143,Z1712,Z1712⟩,⟨(R u49 Z2545 49),Z5992,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3241 63),(R Z6844 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4464,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2066 104),Z5297,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2732 113),(R Z6184 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3413,(R (R Z7093 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3670,(R (R Z7401 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R Z1046 u22 22),(R Z4788 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,Z5652,Z2229,Z2229⟩,⟨Z2966,(R Z6495 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R (R Z7723 u94 94) u110 110),(R u79 Z343 79)⟩,⟨(R u92 Z1438 92),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5822,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u92 Z3112 92),(R Z6714 u82 82),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z576,Z4184,Z576,Z576⟩,⟨(R Z1789 u36 36),Z5173,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3261 127),Z6881,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4516 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2113,(R Z5349 u22 22),Z2113,Z2113⟩,⟨Z2781,(R Z6228 u82 82),Z2781,Z2781⟩,⟨Z3460,(R Z7178 u82 82),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31951 ok31951)
