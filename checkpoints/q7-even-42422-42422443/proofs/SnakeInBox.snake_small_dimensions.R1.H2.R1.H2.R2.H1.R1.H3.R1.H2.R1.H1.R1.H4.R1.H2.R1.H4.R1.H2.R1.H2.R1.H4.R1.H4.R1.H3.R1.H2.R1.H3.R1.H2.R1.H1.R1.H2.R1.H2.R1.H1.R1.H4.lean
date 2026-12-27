import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s17272 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9297969746852769595420) (lf 155659) (lf 155659)) (node (lf 11678351504) (lf 882810542673657912) (lf 11678351504) (lf 11678351504)) (node (lf 138003542139035) (lf 9002902928456405270596) (lf 138003542139035) (lf 138003542139035)) (lf 3408145)) (node (node (lf 95118293082253) (lf 95665028431918) (lf 95118293082253) (lf 95118293082253)) (node (lf 66524279136309) (lf 9002812823478508863496) (lf 66524279136309) (lf 66524279136309)) (lf 1990851) (lf 3506545)) (node (node (lf 84626873552489231146975240) (lf 138546787188800) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1630403) (lf 81367887282196) (lf 1630403) (lf 1630403)) (lf 16040911023) (lf 123156241842248)) (node (node (lf 303139) (lf 1044940126038065160) (lf 303139) (lf 303139)) (node (lf 15034073232) (lf 1099005860212703268) (lf 15034073232) (lf 15034073232)) (lf 8389615707) (lf 1135002771930857496))) (node (node (node (lf 4630585349) (lf 963856087936204828) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273685835922) (lf 1044942872669577284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 51133398229021) (lf 3309867)) (node (node (lf 11745222791) (lf 981883680853655604) (lf 11745222791) (lf 11745222791)) (node (lf 8120639513) (lf 8117450172732132589576) (lf 8120639513) (lf 8120639513)) (lf 7047274567) (lf 10939269144)) (node (node (lf 51131384569877) (lf 117653516157000) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 7748515297854340235284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577880243) (lf 963849490866044944)) (node (node (lf 1035927981531652258) (lf 945860934504169484) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241804309) (lf 8560280133385698639910) (lf 6241804309) (lf 6241804309)) (lf 114852675792889672658288700) (lf 981884780365135896))) (node (node (node (lf 13355835527) (lf 9298275991627431346204) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 6124949611188743929864) (lf 64325255864357) (lf 64325255864357)) (lf 139103322218653) (lf 3178821)) (node (node (lf 5570453523) (lf 837769590544482358) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026805) (lf 990868890009763852) (lf 35738222026805) (lf 35738222026805)) (lf 8121032777) (lf 837765199141748782)) (node (node (lf 270351) (lf 1135026961187029064) (lf 270351) (lf 270351)) (node (lf 7047028745) (lf 990885382684229668) (lf 7047028745) (lf 7047028745)) (lf 1135043461982863540) (lf 1008885487811166224)) (node (node (lf 1400875) (lf 105014500835364) (lf 1400875) (lf 1400875)) (node (lf 135804116164807) (lf 9003056040948131495986) (lf 135804116164807) (lf 135804116164807)) (lf 2105595) (lf 5100863512))) (node (node (node (lf 11476770955) (lf 9150593961442522431532) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669491) (lf 74770817515528) (lf 135802102669491) (lf 135802102669491)) (lf 15101304993) (lf 3490139)) (node (node (lf 99516339626131) (lf 102259682246714) (lf 99516339626131) (lf 99516339626131)) (node (lf 532543) (lf 8560117989505461846028) (lf 532543) (lf 532543)) (lf 16846250155) (lf 100066497495094)) (node (node (lf 8191210140627507527822) (lf 1117015860944175200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 111055640952868) (lf 51132458688525) (lf 51132458688525)) (lf 66528306077753) (lf 85766739034136)) (node (node (lf 33538124898317) (lf 860285396503117862) (lf 33538124898317) (lf 33538124898317)) (node (lf 991329) (lf 9003056044246666379320) (lf 991329) (lf 991329)) (lf 8658034785) (lf 1117010363385823256)))) (node (node (node (node (lf 1204357) (lf 837755300114546716) (lf 1204357) (lf 1204357)) (node (lf 32439284441139) (lf 1098979471933562936) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675162) (lf 9002956971651933814852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293461)) (node (node (lf 774704907479523466) (lf 819754093060210740) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825655833) (lf 7453313342881852227592) (lf 3825655833) (lf 3825655833)) (lf 7047258181) (lf 3187075)) (node (node (lf 10537361555) (lf 123151745384512) (lf 10537361555) (lf 10537361555)) (node (lf 5167980613) (lf 6789167512429386874900) (lf 5167980613) (lf 5167980613)) (lf 202317723713640) (lf 1117010368419266646)) (node (node (lf 1400995) (lf 666609717040283660) (lf 1400995) (lf 1400995)) (node (lf 133605361377491) (lf 7231925408891845099558) (lf 133605361377491) (lf 133605361377491)) (lf 16980599019) (lf 98960878764056))) (node (node (node (lf 4630814725) (lf 1116978477548503068) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579221) (lf 1098987168514957382) (lf 31339638579221) (lf 31339638579221)) (lf 6510321693) (lf 3162419)) (node (node (lf 1224988445433233416) (lf 1135006070465953844) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 136351858475188) (lf 9002902895471056437256) (lf 136351858475188) (lf 136351858475188)) (lf 16577798375) (lf 113260637044760)) (node (node (lf 86322065875085) (lf 136347495530568) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583311200390) (lf 9002956945263654748180) (lf 963883583311200390) (lf 963883583311200390)) (lf 9224480056519836713138) (lf 1116971880478343184)) (node (node (lf 3825524773) (lf 1044912086343999500) (lf 3825524773) (lf 3825524773)) (node (lf 761925) (lf 1044928579018129450) (lf 761925) (lf 761925)) (lf 16980599005) (lf 102258876825624))) (node (node (node (lf 7305658333200028598407) (lf 8264979109117012951084) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299797) (lf 7305541231908302716936) (lf 64325524299797) (lf 64325524299797)) (lf 138553499295900) (lf 3227975)) (node (node (lf 14161191059) (lf 1135007169977516086) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504365) (lf 7231871351402665394188) (lf 33539064504365) (lf 33539064504365)) (lf 136355080093924) (lf 981880387217866798)) (node (node (lf 188431) (lf 136347495825480) (lf 188431) (lf 188431)) (node (lf 99739700883462732043010058) (lf 97860561813540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986667575) (lf 927820693310603280)) (node (node (lf 90068884532266470469812234) (lf 12818284580) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1108007568553951382) (lf 7453367412465659838520) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056439) (lf 123151745351704))) (node (node (node (lf 13624369291) (lf 9150395804158429397038) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 990866690986508296) (lf 100617327796375) (lf 100617327796375)) (lf 1892581) (lf 3408225)) (node (node (lf 98966046916740) (lf 1135009369000837178) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564855) (lf 1044912086343712780) (lf 1564855) (lf 1564855)) (lf 16913350884) (lf 927843788759089210)) (node (node (lf 6509830173) (lf 666607518017028104) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 891820483057057828) (lf 1695823) (lf 1695823)) (lf 136905775554745) (lf 85769423388696)) (node (node (lf 1417357) (lf 882796792805621798) (lf 1417357) (lf 1417357)) (node (lf 991257) (lf 990899676335603772) (lf 991257) (lf 991257)) (lf 8657838145) (lf 136347495825432)))) (node (node (node (node (lf 1335431) (lf 85767007764508) (lf 1335431) (lf 1335431)) (node (lf 102816619602099) (lf 120952655151164) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510321755) (lf 9003056051943247773766) (lf 6510321755) (lf 6510321755)) (lf 3522845)) (node (node (lf 5301739535) (lf 8264979113515059462196) (lf 5301739535) (lf 5301739535)) (node (lf 35737953542169) (lf 9002839845076273135624) (lf 35737953542169) (lf 35737953542169)) (lf 6778560549) (lf 3506557)) (node (node (lf 12550627475) (lf 1008923970718318656) (lf 12550627475) (lf 12550627475)) (node (lf 125357547602052) (lf 828743699323617300) (lf 125357547602052) (lf 125357547602052)) (lf 7986913395) (lf 774698303697911824)) (node (node (lf 88255274414894044026257412) (lf 747674510333100044) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1089990970752647314) (lf 8560118003799113007142) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16846315707) (lf 98963563118616))) (node (node (node (lf 13221601413) (lf 1008892084881031196) (lf 13221601413) (lf 13221601413)) (node (lf 64325524299827) (lf 1044946171204460618) (lf 64325524299827) (lf 64325524299827)) (lf 8389369933) (lf 3350935)) (node (node (lf 9731956877) (lf 9150512901047276126260) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487979) (lf 9003001974662858768392) (lf 33539064487979) (lf 33539064487979)) (lf 16040911015) (lf 10939662360)) (node (node (lf 121506572181645) (lf 1008919572671742024) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 91263491948580) (lf 57729259987013) (lf 57729259987013)) (lf 139104933028083) (lf 702640711539064848)) (node (node (lf 7046897703) (lf 882810540257738772) (lf 7046897703) (lf 7046897703)) (node (lf 565269) (lf 828760191998033970) (lf 565269) (lf 565269)) (lf 16980549853) (lf 1135009369000722456))) (node (node (node (lf 79174032212100) (lf 927836086473392172) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702591025331) (lf 666607515668217864) (lf 134702591025331) (lf 134702591025331)) (lf 778319) (lf 3293515)) (node (node (lf 14161240211) (lf 1135007169977581622) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977645) (lf 7453250294686092181516) (lf 35738221977645) (lf 35738221977645)) (lf 7181262891) (lf 1135002774548742190)) (node (node (lf 1319055) (lf 113257214492748) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 101159096746020) (lf 129207314800843) (lf 129207314800843)) (lf 16712130743) (lf 79172353982480)) (node (node (lf 129204227498123) (lf 108864469516324) (lf 129204227498123) (lf 129204227498123)) (node (lf 712777) (lf 9002893914660080746552) (lf 712777) (lf 712777)) (lf 2023615) (lf 113254932774936))) (node (node (node (lf 24740957921293) (lf 963865983540789294) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925158) (lf 747672308961034248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876131) (lf 3539297)) (node (node (lf 14429642899) (lf 9298276008120105762874) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 8560172032700990390284) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16913301676) (lf 10939334720)) (node (node (lf 4362346513) (lf 860285394489851912) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 1044942872669356068) (lf 16040714443) (lf 16040714443)) (lf 136905641238713) (lf 94563100622872)) (node (node (lf 11142328850567594819598) (lf 1098983323579875366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120770585) (lf 990902974870536252) (lf 8120770585) (lf 8120770585)) (lf 141304157634784) (lf 783712101364776988)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116978477548437532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6863008549520194945170) (lf 945863686705791044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241869901) (lf 9003056058540317540434) (lf 6241869901) (lf 6241869901)) (lf 3326245)) (node (node (lf 11745239183) (lf 1008905279020466228) (lf 11745239183) (lf 11745239183)) (node (lf 66524279119897) (lf 1044909887320457224) (lf 66524279119897) (lf 66524279119897)) (lf 2007269) (lf 837759150552727568)) (node (node (lf 8043618171440365453450) (lf 136347495825472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 8560117993903508357140) (lf 47834058006599) (lf 47834058006599)) (lf 16846332147) (lf 79169132363792)) (node (node (lf 100617059360903) (lf 882810539720867852) (lf 100617059360903) (lf 100617059360903)) (node (lf 958547) (lf 1098969576328626214) (lf 958547) (lf 958547)) (lf 9298289549712696230074) (lf 100059853537304))) (node (node (node (lf 4765048839) (lf 9298140883638609985564) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286629) (lf 1099005865245966440) (lf 33538930286629) (lf 33538930286629)) (lf 105181121531399715726917660) (lf 3473729)) (node (node (lf 1187977) (lf 9150593965840568942644) (lf 1187977) (lf 1187977)) (node (lf 1126004372998078634) (lf 828739301008506892) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9076870068535266164902) (lf 89620667236380)) (node (node (lf 990879889489084556) (lf 117655261069384) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259986953) (lf 1098969576328445988) (lf 57729259986953) (lf 57729259986953)) (lf 139104933028021) (lf 9297969740255699828752)) (node (node (lf 7046733833) (lf 990873288258060308) (lf 7046733833) (lf 7046733833)) (node (lf 7852498965) (lf 990889780730888242) (lf 7852498965) (lf 7852498965)) (lf 1007727) (lf 123151745286168))) (node (node (node (lf 9664798852) (lf 1008900880974053420) (lf 9664798852) (lf 9664798852)) (node (lf 134152566751380) (lf 8559955857719852957704) (lf 134152566751380) (lf 134152566751380)) (lf 1827023) (lf 3359055)) (node (node (lf 1946361877) (lf 981886979388473402) (lf 1946361877) (lf 1946361877)) (node (lf 68723839311917) (lf 828739301277106188) (lf 68723839311917) (lf 68723839311917)) (lf 1925291) (lf 98966986162228)) (node (node (lf 1564827) (lf 1117015860944044108) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 990893079265738788) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577781943) (lf 783712100156669976)) (node (node (lf 8633913991695749628042) (lf 127556167467044) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510272537) (lf 9002920936257845018680) (lf 6510272537) (lf 6510272537)) (lf 8658067569) (lf 7516815384))) (node (node (node (lf 80999653353768227677749252) (lf 963865983540854830) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515577) (lf 7231889363602151653384) (lf 1515577) (lf 1515577)) (lf 1892515) (lf 3408241)) (node (node (lf 963870385950048390) (lf 119852807815232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 9002956940865608237068) (lf 581699) (lf 581699)) (lf 7449731119) (lf 10939662400)) (node (node (lf 15100813469) (lf 882810539452432392) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 990907372917112868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1153058410315284664) (lf 1116987273641295896)) (node (node (lf 16040452263) (lf 1044940128319766570) (lf 16040452263) (lf 16040452263)) (node (lf 121510733439179) (lf 1099005860212703292) (lf 121510733439179) (lf 121510733439179)) (lf 3318163) (lf 810733699934355484))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837755296893321244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11678351504) (lf 882806688410271800) (lf 11678351504) (lf 11678351504)) (node (lf 138003407855819) (lf 8560199085085080240196) (lf 138003407855819) (lf 138003407855819)) (lf 3457297)) (node (node (lf 95118293049477) (lf 9298167915131978907694) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362543159) (lf 828737102253850632) (lf 4362543159) (lf 4362543159)) (lf 1990819) (lf 3539313)) (node (node (lf 3959660571) (lf 113254932774976) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 1098959680723779604) (lf 1663171) (lf 1663171)) (lf 16040714415) (lf 136352529055816)) (node (node (lf 352291) (lf 1098983321566609416) (lf 352291) (lf 352291)) (node (lf 1835152) (lf 765703200144965670) (lf 1835152) (lf 1835152)) (lf 8389615675) (lf 819754091852234776))) (node (node (node (lf 2483134469) (lf 981870486714122268) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 1098986074036666436) (lf 1482805) (lf 1482805)) (lf 68725718605853) (lf 3326251)) (node (node (lf 13892706439) (lf 1008905279020531764) (lf 13892706439) (lf 13892706439)) (node (lf 136901614297269) (lf 8560172030501967134728) (lf 136901614297269) (lf 136901614297269)) (lf 7986798631) (lf 13086818328)) (node (node (lf 51131384569869) (lf 119852807848008) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 8117450179329202356244) (lf 127008023109831) (lf 127008023109831)) (lf 16846315731) (lf 981863889643962384)) (node (node (lf 1035923583015338118) (lf 945832893937762316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7852417093) (lf 828755793951522858) (lf 7852417093) (lf 7852417093)) (lf 14020102025499227422780) (lf 1008906378532012056))) (node (node (node (lf 11208417415) (lf 6715425585324827770924) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 6789032397843495747592) (lf 64325255864341) (lf 64325255864341)) (lf 138553499295962) (lf 3342661)) (node (node (lf 10134659219) (lf 100060390490166) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026797) (lf 1044912086343516172) (lf 35738222026797) (lf 35738222026797)) (lf 136355080093924) (lf 95668450885678)) (node (node (lf 778273) (lf 123152819290184) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 1044928579017981988) (lf 1663051) (lf 1663051)) (lf 1117027414004498612) (lf 1116971880478670864)) (node (node (lf 32438747504683) (lf 105014769303588) (lf 32438747504683) (lf 32438747504683)) (node (lf 118211661586583) (lf 1044936275599523896) (lf 118211661586583) (lf 118211661586583)) (lf 2105591) (lf 113254932742168))) (node (node (node (lf 13624254603) (lf 1116987273641852972) (lf 13624254603) (lf 13624254603)) (node (lf 101717107859607) (lf 882780298319003656) (lf 101717107859607) (lf 101717107859607)) (lf 1153045214564941984) (lf 3178845)) (node (node (lf 99516339626117) (lf 963872580610621498) (lf 99516339626117) (lf 99516339626117)) (node (lf 516155) (lf 882782497342455820) (lf 516155) (lf 516155)) (lf 15772246187) (lf 100066497790006)) (node (node (lf 2214830105) (lf 9298276029010826690656) (lf 2214830105) (lf 2214830105)) (node (lf 51132458639373) (lf 120952453562404) (lf 51132458639373) (lf 51132458639373)) (lf 8121131065) (lf 85767007469592)) (node (node (lf 33538124849165) (lf 860288695038050342) (lf 33538124849165) (lf 33538124849165)) (node (lf 794649) (lf 891820483057057852) (lf 794649) (lf 794649)) (lf 8658034753) (lf 123152819290136)))) (node (node (node (node (lf 1335429) (lf 9150422815860589019164) (lf 1335429) (lf 1335429)) (node (lf 92487031319406406334308386) (lf 107764957872188) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029609626) (lf 8560280149878373056580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424537)) (node (node (lf 774704907479523460) (lf 8264961099116549947444) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120639543) (lf 7748461248061741924360) (lf 8120639543) (lf 8120639543)) (lf 7047258149) (lf 3375485)) (node (node (lf 10537361547) (lf 7516815424) (lf 10537361547) (lf 10537361547)) (node (lf 97926681079912863791333380) (lf 6789203541226405904404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 202318730371182) (lf 119857707090010)) (node (node (lf 1466531) (lf 105012755988492) (lf 1466531) (lf 1466531)) (node (lf 1089990970954113218) (lf 828753594928267302) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16980599003) (lf 98961147199512))) (node (node (node (lf 10000343173) (lf 1134992876326420508) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864371) (lf 990902981514461258) (lf 64325255864371) (lf 64325255864371)) (lf 68725987057741) (lf 3227955)) (node (node (lf 1224996691971784716) (lf 981883680853688372) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16644513974) (lf 8117513223126915891208) (lf 16644513974) (lf 16644513974)) (lf 15638257863) (lf 117658683621400)) (node (node (lf 121506572230805) (lf 138546787221576) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035941177349128326) (lf 9003001981259928535060) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007157) (lf 1134986279256260624)) (node (node (lf 2617548809) (lf 1098955282677751820) (lf 2617548809) (lf 2617548809)) (node (lf 958557) (lf 7305793452179133595690) (lf 958557) (lf 958557)) (lf 17249050869) (lf 102259413696536))) (node (node (node (lf 1677860873) (lf 94562832351276) (lf 1677860873) (lf 1677860873)) (node (lf 64324987297813) (lf 8117197971152999383048) (lf 64324987297813) (lf 64324987297813)) (lf 794719) (lf 3162443)) (node (node (lf 12013723795) (lf 100060658991158) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504349) (lf 8560036924712169029644) (lf 33539064504349) (lf 33539064504349)) (lf 16644907238) (lf 1008901984982138926)) (node (node (lf 778255) (lf 138546787516488) (lf 778255) (lf 778255)) (node (lf 99740291179273090748661770) (lf 882803388063301668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130803) (lf 963849490866438160)) (node (node (lf 102816082665643) (lf 6375833636) (lf 102816082665643) (lf 102816082665643)) (node (lf 1108007568553853078) (lf 7748515317645549535288) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056431) (lf 7516782616))) (node (node (node (lf 13624500363) (lf 819750793988456494) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 1044909887320260616) (lf 135801968418983) (lf 135801968418983)) (lf 1925349) (lf 3473761)) (node (node (lf 98966516703364) (lf 1008908577555447866) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564847) (lf 1098955282677465100) (lf 1564847) (lf 1564847)) (lf 138554170441900) (lf 981886984287633466)) (node (node (lf 2214797329) (lf 105012487553032) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339945998) (lf 909834881834975268) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905775456441) (lf 1116978477548142616)) (node (node (lf 1433647) (lf 945860936248999974) (lf 1433647) (lf 1433647)) (node (lf 8120967241) (lf 1044942872669356092) (lf 8120967241) (lf 8120967241)) (lf 17249050873) (lf 138546787516440)))) (node (node (node (node (lf 1204363) (lf 981870486714056732) (lf 1204363) (lf 1204363)) (node (lf 133602945179827) (lf 127556167467068) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332555817037) (lf 8560280153176907939914) (lf 53332555817037) (lf 53332555817037)) (lf 3178789)) (node (node (lf 5301985295) (lf 9150422829054728552500) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023605) (lf 882780298319200264) (lf 66524816023605) (lf 66524816023605)) (lf 1908965) (lf 3539325)) (node (node (lf 12550627467) (lf 1135026961187029056) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 7231952420594004721684) (lf 125357547602052) (lf 125357547602052)) (lf 7852679219) (lf 783705503086870544)) (node (node (lf 1368103) (lf 765688908842614796) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 882796790993616934) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846250203) (lf 1116991671687872536))) (node (node (node (lf 13221666949) (lf 1116978477548535836) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 1098989367538212938) (lf 29140480991253) (lf 29140480991253)) (lf 6241755165) (lf 3375425)) (node (node (lf 1187983) (lf 8265123228703135580212) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550665754) (lf 9003056017858387312648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577781959) (lf 136352529055768)) (node (node (lf 720662262378037388) (lf 1117005965339246664) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 882796790993436708) (lf 40136939708425) (lf 40136939708425)) (lf 136905641320629) (lf 9297861653864642740240)) (node (node (lf 7046750217) (lf 882786897200971796) (lf 7046750217) (lf 7046750217)) (node (lf 958485) (lf 9002839868166017318962) (lf 958485) (lf 958485)) (lf 1153060609606975708) (lf 4832362520))) (node (node (node (lf 79174032212100) (lf 1008900880974020652) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702322573461) (lf 7231790284410349322248) (lf 134702322573461) (lf 134702322573461)) (lf 1843423) (lf 3342667)) (node (node (lf 14161436819) (lf 100063074943030) (lf 14161436819) (lf 14161436819)) (node (lf 35738221977629) (lf 8117333081340843999244) (lf 35738221977629) (lf 35738221977629)) (lf 1958123) (lf 837768497676632116)) (node (node (lf 1564833) (lf 1008923970718318668) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 882806686598234148) (lf 120410416439435) (lf 120410416439435)) (lf 16577880279) (lf 1116971880478736400)) (node (node (lf 8633913991695816810658) (lf 111063492804644) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 991319) (lf 8560181064089500958776) (lf 991319) (lf 991319)) (lf 1958079) (lf 117653516156952))) (node (node (node (lf 42333143965709) (lf 1116988373153087534) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 8117315064743311228936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1925351) (lf 3162467)) (node (node (lf 12282159239) (lf 5100863552) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601568) (lf 9002893890470824935436) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1957999) (lf 10939367488)) (node (node (lf 6509830161) (lf 860288693024784392) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 1098986069003108388) (lf 13893197967) (lf 13893197967)) (lf 141303956185273) (lf 963864884028997656)) (node (node (lf 11745452199) (lf 882810541734133802) (lf 11745452199) (lf 11745452199)) (node (lf 51133398278219) (lf 1098989367538040892) (lf 51133398278219) (lf 51133398278219)) (lf 3162371) (lf 6862999529118679597084)))) (node (node (node (node (lf 1089541) (lf 1134992876326354972) (lf 1089541) (lf 1089541)) (node (lf 8929061901273753084066) (lf 945863680263340100) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8389369947) (lf 9003056064037875679324) (lf 8389369947) (lf 8389369947)) (lf 3424553)) (node (node (lf 13892722831) (lf 1116991671687970868) (lf 13892722831) (lf 13892722831)) (node (lf 4362543129) (lf 1098953083654209544) (lf 4362543129) (lf 4362543129)) (lf 1876165) (lf 89620666875928)) (node (node (lf 1286173) (lf 138546787516480) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 9002839851673342902292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16443662547) (lf 79169669234704)) (node (node (lf 127005875364007) (lf 882782499154460684) (lf 127005875364007) (lf 127005875364007)) (node (lf 679957) (lf 7748515307749944885286) (lf 679957) (lf 679957)) (lf 2072701) (lf 100060390408216))) (node (node (node (lf 11208302727) (lf 9150593952646429409308) (lf 11208302727) (lf 11208302727)) (node (lf 33538930286613) (lf 1099005860212703327) (lf 33538930286613) (lf 33538930286613)) (lf 139103322218715) (lf 3506497)) (node (node (lf 1319057) (lf 9298167918430513791028) (lf 1319057) (lf 1319057)) (node (lf 1126004372998078618) (lf 76969840771084) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1908841) (lf 89620667564060)) (node (node (lf 990878240020267148) (lf 1117010363385823304) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047028805) (lf 828755793682972708) (lf 7047028805) (lf 7047028805)) (lf 136905641205941) (lf 837748700360425488)) (node (node (lf 7046897673) (lf 1044940126843371540) (lf 7046897673) (lf 7046897673)) (node (lf 7852302357) (lf 1044932977064640562) (lf 7852302357) (lf 7852302357)) (lf 1007711) (lf 7516717080))) (node (node (node (lf 2885787659) (lf 94565516804140) (lf 2885787659) (lf 2885787659)) (node (lf 134152768102548) (lf 9002677715489687502856) (lf 134152768102548) (lf 134152768102548)) (lf 1843297) (lf 3490127)) (node (node (lf 3556974613) (lf 1008908577555349562) (lf 3556974613) (lf 3556974613)) (node (lf 68723839311901) (lf 7231952416195958210572) (lf 68723839311901) (lf 68723839311901)) (lf 16040943819) (lf 1116991671687872547)) (node (node (lf 1826971) (lf 136347495825484) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 1044936275599491108) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577650871) (lf 819740897712504856)) (node (node (lf 1417261) (lf 134153237332004) (lf 1417261) (lf 1417261)) (node (lf 5839069209) (lf 8117513249515194957880) (lf 5839069209) (lf 5839069209)) (lf 8658067553) (lf 136347495530520))) (node (node (node (lf 81000834017453136196747268) (lf 1008901980485648430) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737953558581) (lf 7305676339897124077576) (lf 35737953558581) (lf 35737953558581)) (lf 1990891) (lf 3441009)) (node (node (lf 1677893641) (lf 123151745351744) (lf 1677893641) (lf 1677893641)) (node (lf 614467) (lf 8560280119092047478796) (lf 614467) (lf 614467)) (lf 16040943823) (lf 136350381572160)) (node (node (lf 15100813457) (lf 882780300131205128) (lf 15100813457) (lf 15100813457)) (node (lf 15101190289) (lf 1098993765584617508) (lf 15101190289) (lf 15101190289)) (lf 1121531563521933496) (lf 95661806960664)) (node (node (lf 8781505959233624260750) (lf 882810542271004722) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139091) (lf 7748524331441874059332) (lf 138003542139091) (lf 138003542139091)) (lf 3178765) (lf 8264952078723155656732))))) (node (node (node (node (node (lf 1106053) (lf 837755297430192156) (lf 1106053) (lf 1106053)) (node (lf 1425552) (lf 1044940129259290680) (lf 1425552) (lf 1425552)) (node (lf 120410684874907) (lf 8117513256112264724548) (lf 120410684874907) (lf 120410684874907)) (lf 3490065)) (node (node (lf 702640716170477700) (lf 6863008549512073887796) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953558553) (lf 7231952413996934955016) (lf 35737953558553) (lf 35737953558553)) (lf 8929278100447367282850) (lf 3252619)) (node (node (lf 6107144219) (lf 117653516156992) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 6789149498030877360148) (lf 1728707) (lf 1728707)) (lf 1076488969238724782) (lf 123156241842252)) (node (node (lf 417827) (lf 1098953083654496264) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 7231889380094826070054) (lf 1728595) (lf 1728595)) (lf 8255135803) (lf 837768490630152216))) (node (node (node (lf 4630618117) (lf 1008892084880998428) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286643) (lf 1098986069003329604) (lf 33538930286643) (lf 33538930286643)) (lf 6510321741) (lf 3359023)) (node (node (lf 13892968591) (lf 98963563282484) (lf 13892968591) (lf 13892968591)) (node (lf 12416630964) (lf 9002893888271801679880) (lf 12416630964) (lf 12416630964)) (lf 6912794663) (lf 10939367448)) (node (node (lf 85837127663781805736280084) (lf 123151745384520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 9002893894868871446548) (lf 118211393151111) (lf 118211393151111)) (lf 16846315699) (lf 1008885487810838544)) (node (node (lf 1035927981061849222) (lf 990896930777956364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5570600981) (lf 8560118005998136262698) (lf 5570600981) (lf 5570600981)) (lf 16980599029) (lf 1116992771199516696))) (node (node (node (lf 13355901063) (lf 9150395803058917769260) (lf 13355901063) (lf 13355901063)) (node (lf 33538661720085) (lf 630578718649188360) (lf 33538661720085) (lf 33538661720085)) (lf 123160135155868) (lf 3162439)) (node (node (lf 10403094675) (lf 100060658925622) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026781) (lf 6789149493632830849036) (lf 35738222026781) (lf 35738222026781)) (lf 136355080093924) (lf 95668450951214)) (node (node (lf 221199) (lf 1117015860944044104) (lf 221199) (lf 221199)) (node (lf 50033081294923) (lf 1098971775351734308) (lf 50033081294923) (lf 50033081294923)) (lf 1135041812513980596) (lf 1134986279256588304)) (node (node (lf 32438747488267) (lf 105015306240036) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108007568553951430) (lf 1098979471933276216) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105583) (lf 117653516124184))) (node (node (node (lf 13624270987) (lf 6715425586424339398702) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 891787497707962376) (lf 135802102669479) (lf 135802102669479)) (lf 942187) (lf 3318163)) (node (node (lf 85771907383428) (lf 102262098165818) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 909804095509331980) (lf 516143) (lf 516143)) (lf 16980467885) (lf 102265520652346)) (node (node (lf 2214830097) (lf 630578720997998600) (lf 2214830097) (lf 2214830097)) (node (lf 1495245658989871172) (lf 127550328635428) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 8121032761) (lf 963856087935844376)) (node (node (lf 11611234445) (lf 105014501015590) (lf 11611234445) (lf 11611234445)) (node (lf 991305) (lf 909834881834975292) (lf 991305) (lf 991305)) (lf 8657969249) (lf 1117015860944044056)))) (node (node (node (node (lf 1138823) (lf 9297996768450533867548) (lf 1138823) (lf 1138823)) (node (lf 92487031301390908245950482) (lf 107758515421244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 9003002007648207601732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391773)) (node (node (lf 1171471) (lf 9150404814656219037748) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 8117396129536604045320) (lf 66524279136281) (lf 66524279136281)) (lf 7852564549) (lf 3391869)) (node (node (lf 12550643867) (lf 136347495530560) (lf 12550643867) (lf 12550643867)) (node (lf 15302435010) (lf 801722101559345172) (lf 15302435010) (lf 15302435010)) (lf 1657395039200723048) (lf 123156241973344)) (node (node (lf 3557138469) (lf 76972189581324) (lf 3557138469) (lf 3557138469)) (node (lf 981902380672499858) (lf 7231952430489609371686) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980598971) (lf 963869282075574296))) (node (node (node (lf 13221568645) (lf 963856087936237596) (lf 13221568645) (lf 13221568645)) (node (lf 33538661834789) (lf 990902975072010314) (lf 33538661834789) (lf 33538661834789)) (lf 53332555702301) (lf 3424565)) (node (node (lf 1224996691971784712) (lf 1008905279020564532) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16644513972) (lf 9002956938666584981512) (lf 16644513972) (lf 16644513972)) (lf 15638257831) (lf 117660831105048)) (node (node (lf 88521223348365) (lf 963883575726948424) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 9003056024455457079316) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389566565) (lf 6641530507245635469328)) (node (node (lf 7046750245) (lf 105013292859412) (lf 7046750245) (lf 7046750245)) (node (lf 761877) (lf 8560172049193664806954) (lf 761877) (lf 761877)) (lf 141304224719069) (lf 102259682131992))) (node (node (node (lf 4899086345) (lf 981879282807078956) (lf 4899086345) (lf 4899086345)) (node (lf 93091568025198314593222676) (lf 8559919828922833928200) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 778331) (lf 3195211)) (node (node (lf 14161207443) (lf 100063074910262) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 6789167508031340363788) (lf 68723570860085) (lf 68723570860085)) (lf 16644907236) (lf 95668451278894)) (node (node (lf 1319067) (lf 1135043453861691464) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 990889780730806308) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16712130791) (lf 981863889644355600)) (node (node (lf 102815948431499) (lf 107764957872164) (lf 102815948431499) (lf 102815948431499)) (node (lf 9076798001593970114710) (lf 8117450199120411656248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056383) (lf 136347495497752))) (node (node (node (lf 7453250302387237781643) (lf 837765192497971246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968418967) (lf 1098953083654012936) (lf 135801968418967) (lf 135801968418967)) (lf 1990885) (lf 3490145)) (node (node (lf 3691192343) (lf 9298167921729048674362) (lf 3691192343) (lf 3691192343)) (node (lf 35738222010401) (lf 7305793435686459179020) (lf 35738222010401) (lf 35738222010401)) (lf 15705342124) (lf 1008908582051905594)) (node (node (lf 4362346521) (lf 860278797419986952) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339913230) (lf 945863679390810148) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 141303956283625) (lf 1134992876326060056)) (node (node (lf 11142328850567594852390) (lf 990896932522786854) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510157849) (lf 1098986069003108412) (lf 6510157849) (lf 6510157849)) (lf 17249050849) (lf 1135043453861691416)))) (node (node (node (node (lf 1335435) (lf 1008892084880932892) (lf 1335435) (lf 1335435)) (node (lf 102816485367955) (lf 891820484734795844) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725987057755) (lf 8560280157574954451026) (lf 68725987057755) (lf 68725987057755)) (lf 3227941)) (node (node (lf 9731956875) (lf 98960878862388) (lf 9731956875) (lf 9731956875)) (node (lf 3825639449) (lf 891787497708158984) (lf 3825639449) (lf 3825639449)) (lf 16443580645) (lf 3359103)) (node (node (lf 14698111115) (lf 123152819290176) (lf 14698111115) (lf 14698111115)) (node (lf 125357547602052) (lf 7305739396888977145876) (lf 125357547602052) (lf 125357547602052)) (lf 7718199347) (lf 819734300642705424)) (node (node (lf 3691372583) (lf 860288693293219852) (lf 3691372583) (lf 3691372583)) (node (lf 761939) (lf 945847186716327974) (lf 761939) (lf 761939)) (lf 16846250171) (lf 1135006070465789976))) (node (node (node (lf 1105927) (lf 8265105201110486532124) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 1044950575089516626) (lf 64324987412517) (lf 64324987412517)) (lf 8389369885) (lf 3408193)) (node (node (lf 10805715085) (lf 9150566944242804670516) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 6789068428839538032652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577781927) (lf 783715955829489692)) (node (node (lf 8117288054694580748428) (lf 981902372551442504) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047028807) (lf 990883183660941348) (lf 7047028807) (lf 7047028807)) (lf 139104664576181) (lf 810727102059282448)) (node (node (lf 3825508361) (lf 909808494965243924) (lf 3825508361) (lf 3825508361)) (node (lf 7852499013) (lf 882803388063383602) (lf 7852499013) (lf 7852499013)) (lf 1056879) (lf 5100797976))) (node (node (node (lf 9195012228) (lf 94565516771372) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025301) (lf 7748299118475156291592) (lf 134702591025301) (lf 134702591025301)) (lf 1827035) (lf 3391821)) (node (node (lf 1220629) (lf 102259413745722) (lf 1220629) (lf 1220629)) (node (lf 68723839311925) (lf 8560054939110678544396) (lf 68723839311925) (lf 68723839311925)) (lf 2056427) (lf 98966985769012)) (node (node (lf 1269911) (lf 117655261069388) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 891813885987192868) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16577880247) (lf 1134986279256653840)) (node (node (lf 8633859947400709554314) (lf 115461539381284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 712729) (lf 8117477220718175928376) (lf 712729) (lf 712729)) (lf 9445859000902036996286) (lf 119852807847960))) (node (node (node (lf 42334217707533) (lf 1135002771931004974) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651826838) (lf 8560036922513145774088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990887) (lf 3342691)) (node (node (lf 14429642887) (lf 113254932742208) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705568800) (lf 8560181039900245147660) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7584211023) (lf 119857706909760)) (node (node (lf 6510092321) (lf 105012487749640) (lf 6510092321) (lf 6510092321)) (node (lf 16040714439) (lf 1044943972181000228) (lf 16040714439) (lf 16040714439)) (lf 1153058410315284712) (lf 1008900880973791256)) (node (node (lf 16040452267) (lf 882798991828877354) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961242) (lf 1044950569250865212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3187075) (lf 810733699129049116)))) (node (node (node (node (lf 872488965) (lf 85767007830044) (lf 872488965) (lf 872488965)) (node (lf 8929043885775664726162) (lf 990899676537126980) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6241869853) (lf 3162411)) (node (node (lf 11745222795) (lf 98961147363380) (lf 11745222795) (lf 11745222795)) (node (lf 8120705081) (lf 7305793433487435923464) (lf 8120705081) (lf 8120705081)) (lf 16443547845) (lf 95668450738200)) (node (node (lf 33537050976269) (lf 1135043453861691456) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 882786895388966932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443662515) (lf 79169937670160)) (node (node (lf 127005875298439) (lf 891789698409218060) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241804357) (lf 9002893904764476096550) (lf 6241804357) (lf 6241804357)) (lf 14020102025499227619420) (lf 100060658843672))) (node (node (node (lf 13355786375) (lf 9298167905236374257692) (lf 13355786375) (lf 13355786375)) (node (lf 64325524332597) (lf 5460866824533992112136) (lf 64325524332597) (lf 64325524332597)) (lf 123709890977949) (lf 3522881)) (node (node (lf 3422724115) (lf 1116991671688364084) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 882782497342259212) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 8121098345) (lf 810743601377476654)) (node (node (lf 990879889489035404) (lf 1008926169741606984) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4899512329) (lf 882798990016725028) (lf 4899512329) (lf 4899512329)) (lf 1135043461982863588) (lf 79169669562384)) (node (node (lf 1333122668064718856) (lf 1044916484390510612) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1761367) (lf 1098976173398392882) (lf 1761367) (lf 1761367)) (lf 909407) (lf 136347495432216))) (node (node (node (lf 5033271307) (lf 1116987273641558060) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957927) (lf 747672307484622856) (lf 101717107957927) (lf 101717107957927)) (lf 12987084341976450695200) (lf 3359067)) (node (node (lf 3557007381) (lf 102262098100282) (lf 3557007381) (lf 3557007381)) (node (lf 68723570810909) (lf 7453313345080875483148) (lf 68723570810909) (lf 68723570810909)) (lf 16040943787) (lf 1116991671687995444)) (node (node (lf 1237135) (lf 9150593984532266614870) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 1098979471933243428) (lf 51132458688581) (lf 51132458688581)) (lf 9150697582724241866934) (lf 837755296490422296)) (node (node (lf 33538124898341) (lf 134148203995172) (lf 33538124898341) (lf 33538124898341)) (node (lf 8120885273) (lf 9002956965054864048184) (lf 8120885273) (lf 8120885273)) (lf 8658067521) (lf 138546787221528))) (node (node (node (lf 95118293049483) (lf 1135002771931070510) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655861) (lf 8560054936911655288840) (lf 3825655861) (lf 3825655861)) (lf 1925315) (lf 3457393)) (node (node (lf 3825410069) (lf 7516782656) (lf 3825410069) (lf 3825410069)) (node (lf 680003) (lf 801722100888141844) (lf 680003) (lf 680003)) (lf 16040943791) (lf 10939367496)) (node (node (lf 123156108116112) (lf 891817738707189768) (lf 123156108116112) (lf 123156108116112)) (node (lf 1835214) (lf 1044956066809085988) (lf 1835214) (lf 1835214)) (lf 1153058410315186360) (lf 95662612267032)) (node (node (lf 11745468561) (lf 909824987639660594) (lf 11745468561) (lf 11745468561)) (node (lf 121510733439131) (lf 8117459212916736180292) (lf 121510733439131) (lf 121510733439131)) (lf 3244301) (lf 810733702350274588))))) (node (node (node (node (node (lf 1138821) (lf 8264979100320919928860) (lf 1138821) (lf 1138821)) (node (lf 1409168) (lf 1098983324787834936) (lf 1409168) (lf 1409168)) (node (lf 8191345281055680184474) (lf 8560235113882099269700) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522833)) (node (node (lf 774698310208405636) (lf 819754092523339828) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524816023607) (lf 7305739390291907379208) (lf 66524816023607) (lf 66524816023607)) (lf 1876069) (lf 3449251)) (node (node (lf 6107389979) (lf 119852807848000) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 747678906030800916) (lf 1613893) (lf 1613893)) (lf 1657395039200723048) (lf 10939662412)) (node (node (lf 1368227) (lf 860268902083624972) (lf 1368227) (lf 1368227)) (node (lf 6107619411) (lf 801731997163995174) (lf 6107619411) (lf 6107619411)) (lf 16980599027) (lf 98960341893144))) (node (node (node (lf 2483200005) (lf 85769423749148) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579237) (lf 1044943978019749958) (lf 31339638579237) (lf 31339638579237)) (lf 8389402717) (lf 3506479)) (node (node (lf 1187857) (lf 1116991671688036404) (lf 1187857) (lf 1187857)) (node (lf 136351858475188) (lf 8560181037701221892104) (lf 136351858475188) (lf 136351858475188)) (lf 16040927463) (lf 13086851096)) (node (node (lf 85837127663781805736280076) (lf 7516815432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575865442498) (lf 8117513229723985657876) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16309182643) (lf 79172353589264)) (node (node (lf 8486322024707295297670) (lf 990868890211549196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852417045) (lf 990885382684377130) (lf 7852417045) (lf 7852417045)) (lf 139105067245789) (lf 1135007169977434136))) (node (node (node (lf 13356032135) (lf 8043618180232095678508) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299813) (lf 7231754255613330292744) (lf 64325524299813) (lf 64325524299813)) (lf 138553297944732) (lf 3211591)) (node (node (lf 12013707411) (lf 1116992771199598646) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 747674507984289804) (lf 68723839311931) (lf 68723839311931)) (lf 15638249700) (lf 95668450983982)) (node (node (lf 778267) (lf 1135030259721961544) (lf 778267) (lf 778267)) (node (lf 58829979623499) (lf 828760191729549348) (lf 58829979623499) (lf 58829979623499)) (lf 1135043461982748852) (lf 79169938063376)) (node (node (lf 90067113590792198824411146) (lf 105015708942372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 999917328870719638) (lf 7305793459875714990136) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105535) (lf 119852807815192))) (node (node (node (lf 11476885643) (lf 6862999539014284247086) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669463) (lf 945830694041714696) (lf 135802102669463) (lf 135802102669463)) (lf 106994141370981130044981282) (lf 3375457)) (node (node (lf 98966516703378) (lf 1116994970222919738) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564859) (lf 990868890009960460) (lf 1564859) (lf 1564859)) (lf 16980418733) (lf 102265520750650)) (node (node (lf 4362346525) (lf 860268901815189512) (lf 4362346525) (lf 4362346525)) (node (lf 1495245658989871116) (lf 134148203708452) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 136905775554793) (lf 1008892084880637976)) (node (node (lf 1417387) (lf 882810541465698342) (lf 1417387) (lf 1417387)) (node (lf 598041) (lf 945863679390810172) (lf 598041) (lf 598041)) (lf 8657969217) (lf 1135030259721961496)))) (node (node (node (node (lf 1204359) (lf 85766739329052) (lf 1204359) (lf 1204359)) (node (lf 92487031319405306755432466) (lf 111057050353724) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 9003056050843736145988) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 3154255887) (lf 837768491569725492) (lf 3154255887) (lf 3154255887)) (node (lf 4362543157) (lf 8560117987306438590472) (lf 4362543157) (lf 4362543157)) (lf 7852564517) (lf 3416479)) (node (node (lf 14698127515) (lf 138546787221568) (lf 14698127515) (lf 14698127515)) (node (lf 13222035588) (lf 9002812830075578630164) (lf 13222035588) (lf 13222035588)) (lf 202318730371176) (lf 702640708586242064)) (node (node (lf 6778429477) (lf 860278797688422412) (lf 6778429477) (lf 6778429477)) (node (lf 1089988771729391762) (lf 8117396146029278461990) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16846315739) (lf 1008905279020367896))) (node (node (node (lf 10000375941) (lf 981870486714155036) (lf 10000375941) (lf 10000375941)) (node (lf 33538661834773) (lf 1044946177043005514) (lf 33538661834773) (lf 33538661834773)) (lf 68725987057693) (lf 3359035)) (node (node (lf 1224996691971768328) (lf 1116991671688069172) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1531963) (lf 8560280116893024223240) (lf 1531963) (lf 1531963)) (lf 16040911047) (lf 123156241842200)) (node (node (lf 121506840682645) (lf 981897974504865864) (lf 121506840682645) (lf 121506840682645)) (node (lf 4899528773) (lf 828753594659684388) (lf 4899528773) (lf 4899528773)) (lf 8389566517) (lf 702640711002193936)) (node (node (lf 3825524745) (lf 860278798225293332) (lf 3825524745) (lf 3825524745)) (node (lf 958533) (lf 8560181056392919564330) (lf 958533) (lf 958533)) (lf 17249050845) (lf 1116994970222805016))) (node (node (node (lf 4899151881) (lf 1008900880973955116) (lf 4899151881) (lf 4899151881)) (node (lf 101716973740181) (lf 6789068426640514777096) (lf 101716973740181) (lf 101716973740181)) (lf 778327) (lf 3244363)) (node (node (lf 12013756563) (lf 1116992771199664182) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860061) (lf 7231889365801174908940) (lf 68723570860061) (lf 68723570860061)) (lf 1925227) (lf 1116988376039227438)) (node (node (lf 1319063) (lf 1008919572671742028) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 1098976173398310948) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130775) (lf 1008885487811231760)) (node (node (lf 129205167038635) (lf 107758515421220) (lf 129205167038635) (lf 129205167038635)) (node (lf 794711) (lf 8560172056890246201400) (lf 794711) (lf 794711)) (lf 2023663) (lf 138546787188760))) (node (node (node (lf 1155085) (lf 95662343979054) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 6789149491433807593480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876163) (lf 3514795)) (node (node (lf 12282159251) (lf 1135009369001164858) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601592) (lf 7748515293456293724172) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16913350828) (lf 102265521045562)) (node (node (lf 6509830169) (lf 860280996443275272) (lf 6509830169) (lf 6509830169)) (node (lf 13893198023) (lf 990899676335603748) (lf 13893198023) (lf 13893198023)) (lf 141303956283577) (lf 94562832187416)) (node (node (lf 11142328850567594852366) (lf 1044940128051331110) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120967193) (lf 1044943972181000252) (lf 8120967193) (lf 8120967193)) (lf 17249018081) (lf 774704902646890524)))) (node (node (node (node (lf 1335443) (lf 85769423683612) (lf 1335443) (lf 1335443)) (node (lf 102816619585683) (lf 909834883244310596) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 9003002015344788996178) (lf 53332555816989) (lf 53332555816989)) (lf 3309861)) (node (node (lf 9731956871) (lf 98961147297844) (lf 9731956871) (lf 9731956871)) (node (lf 8120639541) (lf 990866690986704904) (lf 8120639541) (lf 8120639541)) (lf 15638241477) (lf 3383707)) (node (node (lf 14698373275) (lf 1135030259721961536) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 8117396136133673811988) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 837748699420622864)) (node (node (lf 3154436103) (lf 828739303625916428) (lf 3154436103) (lf 3154436103)) (node (lf 680005) (lf 1044926379994873894) (lf 680005) (lf 680005)) (lf 16846119099) (lf 837769590141796376))) (node (node (node (lf 4764803079) (lf 8265123215508996046876) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 1098993770618060882) (lf 64324987412501) (lf 64324987412501)) (lf 68725718491165) (lf 3440961)) (node (node (lf 1187981) (lf 1008905280094470196) (lf 1187981) (lf 1187981)) (node (lf 855786745484361882) (lf 747674506507878412) (lf 855786745484361882) (lf 855786745484361882)) (lf 15503777959) (lf 837759151358033948)) (node (node (lf 990879889489084564) (lf 1008923970718318664) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4899528713) (lf 1044926379994693668) (lf 4899528713) (lf 4899528713)) (lf 139104933028069) (lf 9150395787665754980368)) (node (node (lf 7046897701) (lf 945837291984273428) (lf 7046897701) (lf 7046897701)) (node (lf 6241689621) (lf 909824986230259762) (lf 6241689621) (lf 6241689621)) (lf 1056863) (lf 117653516058648))) (node (node (node (lf 9664798854) (lf 1116987273641525292) (lf 9664798854) (lf 9664798854)) (node (lf 134152768102578) (lf 8117233999950018412552) (lf 134152768102578) (lf 134152768102578)) (lf 1827031) (lf 3490125)) (node (node (lf 29139004497941) (lf 102259682181178) (lf 29139004497941) (lf 29139004497941)) (node (lf 35738221912093) (lf 801717703512834060) (lf 35738221912093) (lf 35738221912093)) (lf 1925323) (lf 98966985867316)) (node (node (lf 1269903) (lf 1008926169741606988) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 945857082320945188) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577781975) (lf 774704900767711256)) (node (node (lf 8633913990596238000266) (lf 120959097602084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6510272585) (lf 8560199078488010473528) (lf 6510272585) (lf 6510272585)) (lf 2105473) (lf 123151745384472))) (node (node (node (lf 42334217805837) (lf 95662612480046) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 6789167505832317108232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892547) (lf 3375473)) (node (node (lf 14429905047) (lf 117653516124224) (lf 14429905047) (lf 14429905047)) (node (lf 565315) (lf 8560199054298754662412) (lf 565315) (lf 565315)) (lf 7584210991) (lf 123156241842240)) (node (node (lf 10805813393) (lf 74773166522376) (lf 10805813393) (lf 10805813393)) (node (lf 13893165199) (lf 990902974870536228) (lf 13893165199) (lf 13893165199)) (lf 9445854497302812360888) (lf 94565516541976)) (node (node (lf 11745419407) (lf 909820589593149482) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357895706) (lf 1098999263142838332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3219847) (lf 810733699665920028)))) (node (node (node (node (lf 2483101701) (lf 927827290380369948) (lf 2483101701) (lf 2483101701)) (node (lf 8929061900174174208146) (lf 1044942878508122180) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 68725718605901) (lf 3244331)) (node (node (lf 13892706443) (lf 963869282075738164) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 7748515291257270468616) (lf 66524816023577) (lf 66524816023577)) (lf 1892455) (lf 98966985670680)) (node (node (lf 51129237020685) (lf 113254932774984) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 1098959680723976212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577880275) (lf 927820693310210064)) (node (node (lf 819750800901554310) (lf 909804096918732812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7852499027) (lf 9002956955159259398182) (lf 7852499027) (lf 7852499027)) (lf 14020102025499227619388) (lf 963870381587218456))) (node (node (node (lf 11208351879) (lf 1134992876326748188) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 630578717038575624) (lf 31339638464533) (lf 31339638464533)) (lf 139103053766813) (lf 3547567)) (node (node (lf 5570207763) (lf 9298276004821570879540) (lf 5570207763) (lf 5570207763)) (node (lf 9224227823600260169882) (lf 909804095509135372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7584161865) (lf 819750800632234030)) (node (node (lf 270363) (lf 119854284357704) (lf 270363) (lf 270363)) (node (lf 57729259970569) (lf 945849385739436068) (lf 57729259970569) (lf 57729259970569)) (lf 9298276040563618513076) (lf 79169937997840)) (node (node (lf 1333122668064702472) (lf 1098983322371915796) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 5839151175) (lf 9003001997752602951730) (lf 5839151175) (lf 5839151175)) (lf 115457138689183988937637950) (lf 138546787123224))) (node (node (node (lf 5033517067) (lf 8265105209906579554348) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 828737101985251336) (lf 101717107957911) (lf 101717107957911)) (lf 17248821469) (lf 3391835)) (node (node (lf 83417800140907063963435012) (lf 1116994970222854202) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570745373) (lf 8117396131735627300876) (lf 68723570745373) (lf 68723570745373)) (lf 16846250187) (lf 100066497396790)) (node (node (lf 1564823) (lf 9298167939321234718810) (lf 1564823) (lf 1564823)) (node (lf 42336231399437) (lf 107756703416356) (lf 42336231399437) (lf 42336231399437)) (lf 8121131113) (lf 85766202163224)) (node (node (lf 24741897609229) (lf 860280998456541222) (lf 24741897609229) (lf 24741897609229)) (node (lf 794697) (lf 8560280143281303289912) (lf 794697) (lf 794697)) (lf 8658034801) (lf 1008923970718318616))) (node (node (node (lf 86321394720901) (lf 927837185985052718) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772813337) (lf 8560090965708674318344) (lf 31339772813337) (lf 31339772813337)) (lf 1925283) (lf 3482023)) (node (node (lf 2214797321) (lf 136347495497792) (lf 2214797321) (lf 2214797321)) (node (lf 1614019) (lf 828743699055018004) (lf 1614019) (lf 1614019)) (lf 16040911055) (lf 117660831105096)) (node (node (lf 1335331) (lf 909832137216704520) (lf 1335331) (lf 1335331)) (node (lf 1687696) (lf 1098999263142838308) (lf 1687696) (lf 1687696)) (lf 1153058410180968632) (lf 1116988373152940056)) (node (node (lf 1425580) (lf 1044940128856637490) (lf 1425580) (lf 1425580)) (node (lf 121510733373595) (lf 8560181070686570725444) (lf 121510733373595) (lf 121510733373595)) (lf 3326221) (lf 9150395794262824747036))))))
set_option maxRecDepth 524288 in
private def p17272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29143d24661830e310230fc2e11879008617b802085f30be430f434f804e213217ac48f11b1072617082f48307060c0e442fb85f60d3a22ec44b08b90c7e17c831e83e30b940f8434b85f60d2a0f6c2e503d9071e0c181c6832306040c8420f830a083a105c185041518fe1708c1c85e30b8417842ef85c20bba185c2f706150c6e17c831a863b0be418e432185f20c821fbc44d07ed0dae228836a8c7b18fc31e46078c7e181a307c66f0c1d195e33786568cb719bc32d46318cde1982302c66f0c09186631886188bff18c42ff465f8cfe19f2316c6870c591976347868c8cab1a3c32f464f8d1e1952233c69708cd18be34b865c8bfb1a5c31745f38d0a193a2dfc6850bf91156344845480071a2400144678d2a16fa22ac67308cd0b8e33a8466800717cc00142b385c60aca15ac2e305690fd622683f486db11441b6434985f60d221a6c2fb0699045622a811486270b9c52542ff85fe0c4a073c45501cd313e1828c4e985317a4614466589a21992031c30300c50c4617f8310983f0bfc60f465185ce19420fdc2eb03f50de622c837883ab06240ea41d38312074a186c2ff06190d5e181835686ab0c0c1aa427185d209c213ac2e904e909de174827687170c141c542bf85ce0afa15cc2e705710ade17382b6834b061c0d241a1830e06820d3c187034d075e0c481d68433062c10c421d831608721c9c30507250e36182838c833f061c0cf432d86020cb21e6c45707990f2e22b83ca8793115c1e4426f85d209ba139c2e904e508860c582208437062c10d421f8316087a0ecc18903b10cae180832a864f0c04193432986020ca21acc30306b10d6e181835a87230c141c843c588ae0f121e3c457078d118e2298462881b1154206440988aa1022203c455080d102e22a840a984f0c0c613484988ae2122462c18b1189213e174884e862b00cc18a460b8d0e182a0d1c4b70345186e343861a98b7072c15b4c59821a04ca08ac11501cd0276050809d003131561cc83b3075e2c82623cc550536311a3adc29b05061d6a62bc58b087e16ca62ac7b30512230a1c7c305071d2a5e0b382c50206049252bc3a71809294624984c88c2318fc3084387820e16141c383f49497163415c4313805a0c4a3efc3e907c20f4c3ef4a4585420a2c14e8798947b020409d4121948a292c09081231479292e52b811d149529165288a45023e2a5a015c02b00a1314e592839b1811231e5958c0d074a305a1c7c527071d1e9646387a4871f034c1c74c518f9a012c3a9483398a220ec212883298a310a4219895885770b9c15d46238c62188a463c29b0512231a3d2c7a505061ef2627c0c90721313625a84b10ba908360c2820c98970c14064838e98930c141c74c478f360a0c3d94c4580560152315c187095a0682312c62b0c49310e04781f0857b0b9c15e488d85ce163415e44fd821a04e214fc50109fa1212146c18300b60722143c8bd116a30fc45f427f84fe0a1c1468887053e2232146c285051a226a143c27f0f261e0c1438786956317242e0857c803b0bec268801d0ccb060c02f81c88c1319943044aab95562ac41d18aa0853312dc14c4c41892612b404545cd8b9a172c2e4819b04ee05740fd41ef89ee0b9404781ee987f17642c0841f0b46142c346868f0cf130f62ee82f09877112c2f2845c8253020403e8129007e006261cc08b0bd617522b9c56b0ae61752314c6890c512e365c681b5035e2cca5c6cb8d03562d4a61bc4850a6213a2614c2e118510086010830a8347061c02381f90345196634b86248c1b1a3c30645898c561962045c5890b0e1212044c089000e022a61ac1870345018e03183588533061c14c4c33892a15c42624c31828a02aa617c4f70a1930b626b84ec9857112c0ba8c2908ba18ec336c66f0cd930a60ba82f49843115417385970ba90c460198310918b149c069821c827b145c242854d0a8504ee09d814d027915fe14d8289118915ee2bf85c30af523660c0824703ba0642427c55b01ee09ca029c00d000e014a325c64b0d12184a426c48f04960642424c55b01ee0f22271c64b0d1217ea075c5670ada1752073c58b08110166075800901cd015e02c800500ad01ae18184e300d60d62328c5950571191e06280c302c104b622c850306f104a6094812d00fa05840618187010a0064094812d1841191602280188c571a5c33b46218d12192a2fac5f50c891876344861c8c3f128418e45f9819203922fbc01301c9151e2fb8646861f0bfc187401d869617e4310401b8042007c00e801b0a8e2af4301c2ff06210c5617f849d062917e62fc86508a8f2af424b8ac28a8318ac342861e89e319fc30144ef81e203d400c42f389e211ac27740ef81e603bc00c4299808e0692149c2e105e50a062a3846d0a8109fe149827f05320a043cc427f8526231c13f87bc85270a4c13d82910f49211e1f183e1079e1f82164c2c905a20b04423841110910b2646c82c9109a104442748d991b6104446c4bd5829e055409c4bc997922f341af8bd497930d841b18bc8984f042c087835a984b05440ab8138984730946138c2295af2b5c55d823515d5309e6138b67044e2ef2612cc25047a089411c8b4e984f08ac1208b489847308c612cc250462091c5a34c2596ba08b45d94c2396a22ec411a8bc49843010c0b04c1f80620c5260ec17505e1) (ReplayFast.packedGroup 6 0x37c4f788a713ce0bfc01389af02be17441e58397075e27ac0f789f085ff037c4f784ab004e26bc45389e7075e27c424a84c681bf037c4f58027135e0e5c0e1c0bf13cd037e25d8027135e070c2e385d101be0c444f383af13e2095428d857d03a716c429e40df804e26bc05f89e7075e12644f840bf80660c3a013c027076627c205ec03d0659009e05e81c304460bfc4e0802703a6185c30480df0762279c36e80be85ff0ec407d89e7117a25b20e9c1d31382009c0c081c3044606441a78487092227c44f382ff12da270401382e9117e122c4f781b513c623262b882aa917f27040e1822303a6064245ec49d05fd074e0e989e49127146c29e40bf931e04744f240bd817e02f44f5889313c122e624b830c91270b9c174888981a6149c110486589ae13a20e9c9c103b607740e9484385d608120e9c9df05ce0bac0e9480191920a243df46158a3a086a2dfc5bf0c291fd628d85b10a891fce3fa87f3058e2002113c8890f120a1444a41c385ce0ba40e189e104362314278851d13d626bc1d389f083872704174822711720ba4175889310ca0b9c44288430386074c4ef48b99126279417482e7110a0ac40f389de854f226c153489385d20a9444948a7892e0c42449c893114e278a45ac49705fd22c617580b9040922be28d8c4e914f0a0c14487869137171c17485d1054a15da113c2271135224e44989e1138208b44f2489b854a278a449c2e705d2086c278851d135e27c412589c090d30ba4175803b033d211627b850a8fff1ffc44a82c7111d1ffe16682d511a91e4e2928c8e8e6f160c2d146dd893a307a36dc4d909d11a5e0bb81388c8b058406686448813045c2cb8408812f17bc2bc4095812a025c00c468f8bde19ea346cc5d03910ace0818583056519ee0bc8462824f10dc16781268cf313d4285467787c20f7c3e640d187da0fac3b540cd81a203340b046738ce610ac21787628ce71f74216876c8caf05b416a85dd05220bc2321c2e7021a0582308c10d05790fde2c283f6899b05942ec80730d19119e2338c948997132c23484cc8bb70594302860f0d1d175e0e582bc8b2b035c0b181248a8705a4646452d8b02168a288c5c90aaa156c625840889e3031c10c44a381ee0f2a20fc5db11b1049e081858318ea049a1b5c6110b410d9608283f4868f17fc32141cf8b2a073c15e4345805a0c3a172c10f087a04e2161c4950a850a1e1498127037f183c31d4075850e01d405b88bd1136179c45c837b116213d40bd81bf108a142c341863d18be0b5c16c82c30d2e1ffa0dfc8bd1136179c03a88b906f622c427a88a703fa21a404984bf188219ec33b86830c36196431e81f1039206bc0d481be850f226c0b68792811b0424085801880eb1cdc63888b900ea175c2788179117a176445f844108c501d645788bd0e6e023442280750156229a0f7c51b189502ae25f804d0a12181c057408d917a13c445c81790e6e226c04688a7097e013417285090d021a0c302863d015e317c0378c42811b07bc434889b05d613c445c817908a6103c21e8441116a22fc2c08c89058e224c086867503960af42e58591015602340b081fb019609a410e40ab917213c422088bf03de21a444d843d116a160420788af117a32241638893021a072c15e85910b9619d4175817908a61cdc055806f0266031c10e8287116202940b0826903f50a1e27a8345050d07be0ed889b03de07a445c84f102f222f4457889b09fa224c20f82e5917e0b8e2f68462850f142c2c4836a83df22f427b873705ca22bc45c84f10dba1b6c207843d088222d445f8287089a1604163868d0a16229c34086770cf20c2432b865908ce19741b281ef0ce6128c2ce8347051a14b428882e2992b19dc2854c7182d61e4a525c4bf009a292a446c10d111922e645c88bd0bca226c4578c71084a19f234bc893117e110427e441f8bce160c1638c89081e107c34b4c938aa61752648c34509f20daa647c5210ba931ce012807a988713f416388928d2f1a5c09c44f1917a1cdc3ff889b0bce059462184f10c7231c40e44c4382ca31cc62140ab815618143408509097e229a346c08f09ee1a32635c2db18d5323621785db08b9320616d8c8083a713640e94c8b8bba322614985a3190f197431a4c8582ea2132018c031061d31e62f38c7898fb051463e46198c32190a641c0ef04e90db6049836c9903059c217884c98ff02441b683390a1931f61498c5d015531ee27b8c7998c231de629850a98eb168c308c6110d2531ce02688a687ef041c1fb41bf837e31c614d879291b3236422e4c6f89360c32636cc5d052531ae2ee82928817043c2054c6989ea0daa633c4b7065931962c083f698c718c434845b5822e165c205450f81b20492284c50f0b6a1422630c16718bf179c1494c5d8c0a18ea426c5e91099316e32f850c98a718f43414c43815e01cc4574c4186f622f44588c3d897e13d42864c3788ba19b63368680986302e402b4c2b897e30ba60ec4f903e1292e05686070a1929162c083f491b3168c32e8668909b0a4c3d2c63b0c4719b422e42e38c460b8a34bc10f11691a562558a508d1f30c4093468d8156142c303c6070d051a2604880ac8d0f034c293821e825300bc0944685893230da33fcc5518a519f61708c2a8ceb0b9c62d4387889a0e1a00ec05f003919ce1728c428cdf)) (q (ReplayFast.packedGroup 6 0x30d23bcca390ef20f8c4304c6784220aea62dc187031609c2622c4a7098513fe26984ec89f713fc27d4c4387a21dca620cc4110ae0f9c3bc4c4187d20f943b74c1f858e0ad2017c02f01c92dd61e483c501ea0caa182c30506020f125b4c18b060a149c2424585842609ca1fac585020e0fd2554cb7506662dc251cc3e907c21dd231fc17505a618fa3d2c3cb0f4a0f1251ac92507e22562517c40d02aa0f32513c43f0815287e108884e940f03dc13b47fd81b2036c3fe4a058b8a173c2ba49ff87d20f9c4a449f982ee263a3d2c0f1072118fe21687a50c7d129619f833916d10c86252832093e3045c088839093df03dc13a49ed85b6187a32ac6550c6927ae066839093cf010c0d249e58d0e09da4f1c117057d27860238c3493bf010c4ef467795522acc1988aa48c5b0f8c33b4055800e003402a424d8c6e18b412649df84c606924ebc0c70439021e127813280c3018404349d582ee04ca031c37100c504a60c3812888ab145422a497980b625e24b7c02512dd26be2f38c7a8fbf129c4d7467d8fbe19f2426c09319210c2e0b9884c80531244185401f8052007a159c2cf0565274e0b38c6a85cb05e4172463f8bd218fa185c02906150086244802093a30fe41ad44a38ab6128a4e2c4a7095217524e1c1cb113527060228328937705540a78134935f134c2498484935b12bc19549a58ba6173c22b80f5079626860208160932b0f7c1f187ce8623009c0d6831081bf037c4cc498f88b2026c0b046ad830e0c0425b808a8d571aac3568484930f059c0b8816d0e1d257616082c50ff519f642387e5108e0f544ae409189ea024431d86390c0a196c32f8c7f015913ee27d848487ff17a433e406980d20ffc1ad497d8bd615d229fc51d0a7d25e60f0812300f5008619f802092eb13640eb49718a3a094c1de496f86be0cec185496d83e607fa1a3c347061519b6063821e8ac312442b0450d88ba19b428649678bce0bba46ccc5b0c7122fe64385a0807700ec62248a789ae0d5244fc5ed088219ea143c43700e605942ec82db18fa0a1a44dc597022e0af2442c2db059e1ea2434c5dd0b023222433c04718cd00d602e836100691856255832a805b00b418645f589b213b2019c4d706b100b60168033093a125c1cd85f50c2a0e6452d47f583722c0a36ec443021e112230bc10f081918560dc8399160518261bd832a8beb0e6c1cc8b2c8ac300a40c8401f8046007c52344c9839a044c15b4455818208b410784550321037e06f825507520e5c4d2834f1341037e06f802689430fe4627449f87e220ea22ac6290c250fce0b38286877b16c424c85448407080c4cc83b1130d0d3e24c87f4869b219c0ca8884863f178c0e4431d84f2095a188c1a914090bfe23a846d0991021600480130109070e17382e90a3a094410d41a785d607fa0c2c1a91401037e0d48994806b0fcc1a64027804e037c18880350303060424584891399060650f849113b100d61888027034e061401a886905fe289c50f8981066600dc01482e905d6067c0d088bf001a11cc24f89ff03fe0b9c17581d913f2076c0c88a130c260ac430e85f50cca0c74517836906b100d60138311030a070c01a818085ef11cc2744181836e06e44348972806b009c188803510d20c7c0dc898304aa0ec44b3403590d2236401482f703020b9c17482eb0372067c0d08869117e229c006847312e20764289896f069e184c2fa845509a200d21a7c2e705d607644b782f512e90c7e188896d004d0a9e12d82a704ad0aa624c853d08f613a2153c2e705d207be0638220830b070c0c289cc83a712640e9418585fe27444ec82e905d607bc434896b033e068445f8005001a003c2398475138a0b9c17581d91386061401b833109420bdc15386410bea0c7418f8369077a0d6462489d313aa13441a742a780420a9c4ed8255076226b2153c3b507460eec4eb89d5135a0e4407283f90262274c1af898a83df27644e381bb0c2d070e0e181a7139a18540f742258b8e17442be41ef93b20ba44ed889b00ea158415489c68387069c0f782e9054a171c2e88577038601d20f7c2250762069c17f8225054e182419981b91376057c2e883cb113e0efc0f78a348c130bfc0dc8a26854f0bfc30482a70db918264348980854f08944bc82e705d20bac198897d033e0684434800d08e607644b782b1111d08964b68a1e834f088c0d38225139a18244fd42258446069c4c789c5044a271c153898f04461852001c0030bf601e230ac4990c2a16c41d489d6844b08944e4498f844625e4116897c8c2b0ba417586150a8925fe002800f01d125f64348a13037225d24bcc1a713fe06e44348970854f0ba4153496d90d223660dc8978917f0b9c17482eb033e003c110861588ea06820d3c2e705d20bac10d821908ea003c0d342f985ce0ba4511861513f500d617f82e905d6067c0d08869006a0034239897d12fe0d64198836905f1229e17f82e905d6127c25081a7007625f236ec86912f9185e434896a8c1308b45054311804e0ba4175831108d206821a5c4d106950c461888026890f17a4209867c869f145422a431185d20bac3018005033d0bfe17482eb096e011c0d341c3838615942b18a38838728142af8a0681bf0ba4175862a804f009c4d780df0385080e17581e9016e080a06fc0df075227b206fc027135e) (ReplayFast.packedGroup 6 0x60c101800104aa144c10742f9939a009c17382e905d60be44f98a0b045a0d324f9c2f9034e282c15884f183ce27ca17cc2e705d227ec17c888909e228641d389b084330b9c17488890432094c50c83991445144e2898a2299ef05b40b8872499a7124c2754c778bba334c63b4cf5821e05e421e8136870f106c1c34365883a0d92679c54f0789140617585010ba933c60bb8081027133be255832699db12642744ceb822e165c15d4ce98d2618f4149436b85b60daa673c05712f5339623884830a790dae21a836b0a1d127624e830c8607125429e42fb8606126417d4ccf837e0bc22c9cccf09090f360ae83cc8b1f163c2c984848bef001c2fb4ce38952154c24244d183fa136a17dc4d70909017e228844d00be134417d4ce188e613b266fc54f0ae92eb600780e486931144226805d0691083628a820c975714c429b84fa95530ba42a885d494d7011c5354a6597562eb419c8a78894b29942528aa894d712dc1954a6594d6298c1988a6499bb155c1e54cdb80961d8228fc5230a3e175266cc39f16d92de61d18b7899af12b40d245198f82012c3a345178a32145c2ea4c1d81c2038c04e40938126307266ac54d0a961212669c5b90b3d17a627285e88d1b05c43464cd182e2012c346c68d0159333e00a835a999b14c44be4ccb85d20aac3378311138d33262a783ca998f0c9c6478cc589661752661c9c5098532f63ff8cbc98330e741da8c189983061c0fd432982e2317a020c041065132fe0b88292997b240416088e88c4b13dc285862503e132ee28d838a98db31b40574c9d88d211cc2754c7b82a2055c04089d51942038c04a44df89be0d524f2c0f70946212426d89e498ef179c63b82ee98ab12ac2634bb3892611cc26a8573098917d60f385f4944f1b744ea8448907f0b1c41f48f191e232724f7c4bf0a1125be244896e8e6705ac39945e18bbe17822c2c5550b090db627c836c93c3162c51346458ab627ba26dc4b713c1018e26d806286030c0432248cf8a0607fa145c8cf05160a7446148cf919e0a0c47f49ad86ea26b23b9cbb30ee624325d9c29d05421ed23b9c29b0fb5186e1e783e30ee506f60de861b0c6d2e8663d88488a0b32241be44a7894e141233fc67f18aa0ec41cb8b28967b2d9457481df17512b3e59e81dd03c62b3a5cccb2f15752b265fc8b99035a2d9a539cac9157a06b45784a3982ce2d12293ccbd197607f41bd8a39176617142e78c8918e210ec59385270f4a24ea475c2c511d518665398619037206ac5d044b189620682658ccb1195930de2f28c370a152d165a28cac98870f9c6214cbd8b9e32ec2e28c8909fe11b421d837b02f611a44d287a5196a2c9c49d4cbb8b9e32d4593862c997312bc1ba85049963314c2834c5f968a317a524ca4906622932608c33f066630425b0c4c1097e1fa25a2cc5319550d2e02f834a967f0ecc5294b3d967a078455e4b37801632c222ac2b108a92cd65a28b3d07462cfa597cb5f06be2d8208ac11500652ab61da839d155929ce5398a69035a2aba565cac303562b2a520ca41035a293255bcac303662ada30ccb7d03662cd22b0c39716f5097612e82aa891b12345c040298ac218640144a7584b6097612e825894bb2cbc5378a6b14ba06c452f4a6f94de06dc0d48a7494df29bc5474b2f965e06ec0d781b5166d2cbe5c88b2f03662d6a5c8c1b903562e425b8c4b103f230d2537c1ad14dd2cce5b88b330366298a65bccb7153229840d68a70996f32dc5b281b3166132de0d581b9172d32d62538cb38926131a658c0170316039412c4caf926e0f543e443f3858a0fca286c5e50a19328e479829b0f812c9e29c897c934b0c9c4d68b270a4e0ff44d24c99898212fc4ad4c95872e0ebc5564527935a2c9c007839081a7149c069493b8fc224ea646cca3191923662f388d918c10fce08183f290bb21741f78770991b32646464c7d819a0e3249dcc9507d20f5449d4b278b9e12bc5ba8c8e8d5f05d40b686ae8fcb2c9c1d18b228c5b18b463e87c907ca1f92656c5e7039132ae2f3850a95eb0ccc57a4ca998fa18b43dc45078bce141a653c5390af1329641283ef0ec1328e64c816d02ce1d9a478c8f1058e0b6c40348f191da0b1441e481383961842405c813058e0b6c405481390820b14478453f893214fa3a2c4db06e20d5239ac74505ba1cd2287c4350a1d1ce616582cd1035102e21e840a8e6705b40b1872e8c7f134c2744415882a204a2f4c4e709090c862f4863e81a7034c1c8403980720c82396c73305aa0b6c39647338e660b4c39c4c7d87d231f2650c0e1026528be2e585cf145d2bde1ae836315ed327e16588d4899308442644087821a021c15d41cd839a01b2482c3191209327640a88db059e245a64dc2c71009245628e821c8bc317842f18914993305d40b4816f0ebd325e64b833b06822a4a64bcbeb067a2a6264ac7c507a61f323f0c3e707ca0f443f04c91894619f2647c4af064d32260bd8462976711a46444bb1845e2eca46ec91b102e0b3c46e4913978a2c4411b8bb0882f206c20b8912946b28d43eb480d85820b4c16a880c991b1ee40b18814988b124c6224c8988d6141263fc4db06b1075626e81d498fb0f8c1f3894498f703dc5b4827698eb0364407476f87c60f7c3b74c71894e131a635c3890a5128e623a847b0a092186139827101e6))) (q (q (ReplayFast.packedGroup 6 0x1a72361c1870d811abe35786f702de1a82360c0b9196d1afe2388479098d1af606b86b583d6081234ec1eb03fd1a4e2ee87368caf062c0c48a7e8c6b09e40c582570a7219ba283c50718a6259a30fc16d053632c2048c1710bce02422d1c1711959167e0c384c5956e290451f448d89ea28e218ecac5157206ac52142bf872219fa028c011001601420c1c2c7197d035e06b847108fe060c0fe84ec8307035c0c1837e85670a6c6684183814a140c0c140d781ae0416238847f09d9035e08280d70d6a0acc44f86ca85671b0c24682bf05660ffa178cbf716c608d45dc42bf8316168a159c48d020a035c35a86c7084a106436586c90bda315a06bc105117e1b0424686c30d9a179c0c5816701ae0b1412c825701aa09e415940d78d7a035c08288bf0d821b0c35e82d302ce1b342f3859f05670bc431d860f152e103c082848d0d861b1c36784210d961b242f681bf8b1616ca082c48d0d861b4426286b505b60c7435e86570c7618cc30785fd020a1b2415f86c10566187c06a82370fe504163618105084606fc34e431d8da21b0c26286b505b6059c246818b063a27b431d860f04b2035430f86c1057e1b2421181248c3f1b0c21a8a96863b12340c5831c898b12340c584c50b4709e45ed859f8d860a4434e44c58da21b1436085830d860b1c36685e70d3a05b430f86350cba168c21886c6891b1b0c26286d1091a0b6c16386b50d8a1b02246c6cd098a1b4429586c30bce123435a86c50d82160c2cf86930c7a259c361818b030e09e434e8ce5050a09c435f448d898a1b4429586c3091a1b245f989ee891b1b0c36684c50da214ac2f382bf0d82160c21a848c97e71a4c31e89d293df108c2d046578d86195c34e46c5831606245e844c5898a1ad436686c30316062418986c10c4618e432f89ef0d891b3e2168c84898b0814367801708e2061c23c800b0b6228f405c8cb7098a14e407446cf8d86062c0c483130d820b0435e85390d9d2eee0c5847108f213145dd4a7f94fa0ac453f4bdb84ae1af2367c6cf07d21a72080c16b0096040206bc0d70d391fce0c587f316cd0afe08b82be917f062c0c48312874b0edc1d28bda85df177445f82ee97d710bc1ff4bdd875e0e646024baf87560ea41ca8c0892bf107421a842912bd2b960b4816702ca1d0215fc18b0312165c15f4407881a101c2c5844895c72b8c549833917d52b8e1998331153102460488cac89e313dc2788caa95bf172c2d94a07867e2eba384c55104e91c0e5e48ade8dff17242d946b398162bc41b08c028d572b8c1ae8ae48d4705b4656466582ba0de228acbd504ed123645f89d2890317bc231447d891a1a0223bc2db190911be50383af072e2f72107c515041d0f461be838301360de2182c3d108ee0c14237447788ee11f4384447787d211da18cc31906d90f461ea83d088fb0c1423e83e907ce1c0a23ec3050d6611de1f286a288df1204237847d08ee1994355459586be2fca0dfc2db0b2a06fc32b466587ce1bfa1e8c3d10d4504960b38105024916862c085dd0b41056e0ad85d48a83095407442718aa209c2107c0c10562083c2a0866497a3043415b4589842209c413785c90b112e862e485c10af12d3e2f58ca69647055407489d49007200c3f94acb84ca069255bcab703722b2a090c04b02410c162a78304825b029409640c78422031a58ec10901c204da587c52307152bf601880bf02692be624c84ec845f08bc12387f2845f08bc581823115f908be1178249169d2a062ea840313310fc62d785a90ba90fae54083f107d61e3a540c8a307de1e220e6c36f0065044e08981cc8e6f0b1c39b441f885e05a420f4a2b86c60d7c51548ef89a613542ea48dd8ab62e823fec7fd0ed203743c8485d8bd615f241fc97d0559202646e883f10120b6c477483f858a20fa42cc85d10b1288e2e785c50af9286629885370909282e5058b1d075e2c7a505c3b107662fb2503cbcb07322f42500cb2507562c8a4fdc54f079127ce2d88cec805b00b418749eb8ab6281a4e6c1fb040926c61b78a6a9333147c1c8435780ca0dcc1ab498b895a131a426c1b91501203628d83f90721200e11a824704962c323f9c7f3046609145de47f3963e08b4587473982e20b5c0388c6c8d4f31740544623858a318230ec2851689184e235847b0a8901ee3f9880d0e72200a02ec05d02460d8403d45bf892613a222bc457192508863c98220815f11b427440a981520504057458982aa0aea289c5d90e6d13c62c4884c891b17943114489814a147c4f544658a7215ea1a6c5510af90be614a82a100e90b9e35386a500310836060820c851b135c1ad40df81be262a10cc4890919082e1cb83af15f1064601181910b7e01e20c2c493030a13a20e3c47908e213120e1c47f08e213a20c2c47308d6130a0c1c1891981060625184db0c89031e2a882728003282c0d384f1139a009c00082b113f6031c51181c30309031e00082b113f60ba4173888914320e9c4d880c70431000617c82e705d200044fd88891432060412781c313620e9c5114181939a06140134001939a009c0c28001034e27340c0802303d226620c0c2f90446069c0ed89cd05d2064417a81811192288a000c2f90446069c0ed89cd004e184c30e8629035228040c18465041e082c0008195038d060e314861d05f2088c0d381db051a) (ReplayFast.packedGroup 6 0xeee36583bb118d155e26a8591032d115e22b8557032d1a7e34f83e307aa2442378c33f06722fec600839f17f91bbe0b787188ddb124463546eb8a3e15660668c4887672104213883a875b0ec41d983ad181907ae2ac8555032d035e2f581eb01ae15a428083048dcf15a42b785d48dc713640cb45658d8e13ac29386e28ac71b9c2b2856317f10cc65328331140e29ea198c331066629f2374c47f0aed1b8657186e117c51b9e5e2855f17851b9625a8aca8dc71b7c27546af8326009c357826b0d8e065a12ec25d05591b865f7833f1529092e5e2824b16211b7e23f820c8db316ac28b40b584862d9a058c0b5016205821f5c3eb00e9138e03680188697138c1a546d7838a0f1a36ac54f16e906f60de81c88da7226c0694237900608dc580452d8a5a318c52246d189263152367c5ed0876118a1fec3c107f60ff4366c5d5008a26b2028c05103f5010e021803f02c103a600980e88d971b2c3668b29076a2c82366c39d073e2c92365c7e516551b2610c85be88a7153c2be404588a60112257c453095d1b1e22988ee8d8b114c54046c388a626621f8c45307e1088622982208a03114c28046c188a631f235ec4531985147e229851e8a2f114c28b46bb88a6331a35bc45317651ad62298aa88d63114c4e246af88a61e4a180c4530601190e2298642819b114c06646a988a63132094c453025115ce2298572841b114c10640eb88a603aa323c4530c8d175622985d482c3114c0b046a182ce0b146678a968d3f1ee41e787b68d3b11fc2bc469b8bde337a34cc47508da131a22cccaf079e0f8c3e2445388a611641be4685852a0a3c3d946258c4a20aa002c005175919861e783e30fa5195e2148411105d18d623d846d09d901860f2806089130e4428d85870b650cae187830d000a11a419543118a061164175848882ff0c440bf4629804e284c0d689c88c4b326c407461b910a1d74163875e8c070f7c1f387d68bf714ec29981968bd3136c251447988f203c41e345db8bb221122cfc54f0af1164e27b8cb08a8b12542a2458f8c361dd41ea885e808b01144d0440980e6176a08bc1170b2e319a15dc1170b2e10241c782ba8a8310ac61d423796ce08dc5a4450f8146006203fc07f13a9141e041807d038911e61e284a30aa60872024c479095a12ac024801889f710ac61b44af895e3312182c305143113be18285e889230c142c74487860a338a046c305011912161828c7a88ff0c1466a4413860a3072194c30519050bf61828baa85cf0c1427d429f860a1f7a04ac305012908ce182829e82530c140944219860a1982106c3051871071e1828684827b0c1409e408b860a022a077c30501dd071618284ee80330c1400c4197860a12120c1c9eb055505fe01389d90362271a0adc15902b505062ee8182820b0eac5ee4011802229ba063c2a3018d03062488218813b05d467b40798a963332028c30503d6035c04e4017895e269200ac1630a1d00460da8b908017042465040038386014435e810505ce278404083290d3a029c00a80110236035c241818b002e061c0c4800b00062e0c5c38b31158e071401180790bf618a406089eb08fe0e4c0e38b95172e08340db8233046a2e2c58385411591030635e810500060ca406b86df0dc61b842f386250282104a001c0510d7a0414173808106520044238800b00062aec06086e10c062cba060c0110d7a04140288081030e11fc0e386c08007035c0cb810500a21af4040818903860b9c4f083290d3a029c00a80110236120c0c5801702fe061c0d481ad090e27ac23f8393038e2eec5fa8ba915d20bf406081c50046000a243c0d70dbe1b8c27b850688ff01440c58017030e002c2a8827104ee0a8c591432981ae07ac0ff801501ae0ca40e2869d0d7a029c00880510236062c2388187001602040ca8b8716622b1c104819109221b12194c01101ae061c0c48195170500560c5818903860c4c00a86990022035c37784f706521b9200ac0d7031606240e183130dde1b943738051002a11fc24386ed06f60d6437489e109e21baa243c0d7031606240e183130dde1b9427b801102ea317a008c1050d7a01440c5818903860c4c040801105ce27842c980b908261bbc37c870b05821b6431a859f090e1c322cfc1c300a20b9c4f0870b030e110435f84190c31104e02880810172070c17389e101ae11c40c3800b09ee195c34d841308821afc30c859f0de2180c1b08363097e300a32bc0d709ee2d1414d828f0c6a1a7a2c9c01100a21af404081c30312062c18980d70dce1bcc38382c109ee2d1431a86d688272d1437b86f5082630da173c30503860144241847108fe11e46138593087e33c2008c6bd031606240e1831300221b9437c82e70d7e02e432b86f085cf1a84008c0d702da1ac427b816d02821af400b8011002a002c65586810cb61abc17380510102070c0c384410d7e02e41bd859f0c320d8463486a88c6b01440e1818b030e09e412b85b10c6a2f54137469b8d4209e40c5818705120a8436f82710df5014635f869b0d861a6c0c38051196d1a6e35e818b0312070c18986b50d6e1aec05c869b0d72195e25f804f0cad1ad606b86b5016e062435f81c303160c4c36186c70d92061c05c859f02461862364c1c30b622cda363c6c70dca0b4c36946c7858a0b2c36a46c58c062e4a34ec0d703b6)) (q (ReplayFast.packedGroup 6 0x11f64658839117606e455c83c783c22cea1c9c207072607fa1dfc89b0c2211121c9c0b303f503fe07f862c852f02dc10340ff81fe0a5c2bd853905e50a5e14b8a3919a50be61f38942852f03fc5a782958a9a32ca0eac1f503a90a3e23e850884fb09f4147878705061e0a147c29b0512221a126cb050356293a112c56d0ace1512104c2f90f9a0a5c3c440ff81fe18b20c6c84905320f141e384b513cd03fe0d7829501fe063456040ff8f1e236c52e8295051e14ac07f87c90f9608242f587b30f9e30a4643890e84131e241128ab1144615f428b86b50dea1aa42a7879b03420a6400787c503e62d5448a83bf168e2d5c10483930df21eaa07fc8db051e297c14a852b01fe03ec1f18943114623ec16885e7049a07223c7cac711b50a5614a81ae8f1b0cf41978a86852b0a3c14a8ac5031a1e3425f8a8f009e0f7c3c7478d916e0fb43c84295852a063455d8a5e8a8b083428b85448d0b0f5c1f6878c851f1a141478294958f25cc24a856d0ace31c427585d4852b0f7c1f3878e851f0a3c14a83df0f7106060c0819f09b6068407a8cdc958b297c1a08b5a9583228c1f1878895770cf419b8b5316aa125c62a424b84962d4210fc0cb043d236e46d8a838af6258651c870c91b71de426583eb11960b4465448c38af618b245dca5f1506078c521419591860652404c809157612f440c45e1995a07242f089609007257c21388029123224416388ba9033206446f82cf12390b7646d890105ba203a422c2f7108908de1d483ab046d2afe49588f305b6207255ec8ff097a23f246dc2d505a620aa166c8db059a245a3ffc7ff197a22a255dc809097a202a55bc6c70b7d037606e80db0ec5295e2728a5692bb25745b949e387322bba4aec39916d908de5ce8c0f035a2dca117c22f046d1986330895307aa1f5a40cc80b10311b2e2d585a50b21171e0aa89e289db135c03443bb8ba2171c2ba40cb819625721dcc4ed05e50ede1dd86cb07720eda554c5a50d52071a1a6c5ef06992a0615682a50bde15442ba49ef8b1a1ac2381cbc90e062a041ae8adc90af215c25e885489d7126436385a509d5225e554878b0536225a3ccc075098212f44524689993227ba33cc6890c0e19e213ec295051e09f43cc45778bd615da554c295051e1ed24ccc1c70af520460bb8c588d0b1a1440888948c27184c67646f78dee0a922d3c5a714251bd635a86f4846701e411989989533182c0804a9785d2154436342f788d20bda54ac2f30bd613b42ba4a8197922b6a53fca7f179e0cbc5e946e989ce1ba253fc33506762f1a53eca390b7d246626084bf123129ee2dc8c8a94e317ac3744a6f8bde15d2532c5eb0b651646174859089c7023427147a785360a0c3d34a5789ce2662524c52707e1291e624867e94831adc3864a3988e611ac2634a198852109c4154a138b9217042ba459982ee04ec099815907e21662503c625059e280616d88d4933317ac4cc48458ade21124f7c929097a249a276c4990b561b1c27649ed885e1faa23dc46919c102be23d80ae93cb27944f68b6f06c22af24f6c35d06be2b024f2cabf16d60d8c5bb49e3829e04ca30ec16d0c391b2626a86c89393179c61e46a983261aa21b5c5dd06d5187627b861c921f0b6463b479d8ab6279235bc4d30d6d1d0e1508742848b09141238b1a875b0eb4500457f8afe1e72445c24704622d32408c29b0f111cde487842f102109ce1398c5b01dd09be39b818704dd0ede1d083b718111dfe14e829b0efd0ca662d83288f470cdc5e3451f8a3e0f22142c2850f1e09ec3d14285850a0a444454227844e09ec148879a92bb033c0b0479d8f6a0a0c3ce480780060252165c80712ba226416588da92bb25741698890900f20544ae8806938f085415b48c78ece0f6c41a48c38c4a0b6c0ecc2c511d105be0b787b4832b21bc0ca88c280cf019c0ec43bb918e0eec52b86ca938b1fdc44a82db1151269606686c2903710ac216881a8407000451582029343153c42e445788ae17524ccc47f0df616942ea476f808630d22ccc10f0b3106be3b781ae90a7059c0e442c38a2e0b0a3bac0e101c600622ccc15902b604342cc41af90a60f9c3ba41a9835206d40d78b30835329840d48a709197232c4cc8b65036a2a624ccc1b7037629824b9c02712e606bc0d4896a92e7009c4b981ab138d1aa601386a88bd317a44f547e58fca1ecc14e87cc92232b040f08b4091df078c0ee8ad2871f09641c7867e908b15a442248cb95062d440dc8bc2917f2b645a881df174522165d38ae703be2d8a06fc0df0405217e5468bdf03722d62422c6c70bf5039632380e490830654049483b8cae255c20e88308caf109432b47df8fbe21da41ccba515c2077c5ad482f85f220bc14782970f7920be03a82a1053a1e1a401c411107114f623484750a791fce150829b10311f96150829b11fd1f7e0ca88ca8f6f27ac53584a28f272494495881d085e249464288f282ff29740bf86a903411db607b855b042209da3aec61b0ed903e62a780f88e6f07ac13941d780ce075a386c49309d91c2e2e785c50af11c1e2558cdc8df711fc2ba4415885e105237cc59713c516663638598808b0114196459183d6175219fc59114920cfc57a46f78bd61ad237ac6a903491bce2ea86a903d606922c8caed15e20ce45234479918a11e21dbc3b70d95) (ReplayFast.packedGroup 6 0x118422f838105ee07e41c4c12b05ba05820fcc193004e00142238c3503f207dc2ea840102c10e060c9802708820fc40028b7086ab0e0c1be80bb131e292436e4183849e060a0d1c2990346164219cc38104090b762428413040909de5c48b93173611545c2415396be2ed411a8bec81830304247848b181d01ee480887d1296234430e87ce8093012403d889f02a62a04024807b0cf6170c34781e902f204e45ea813b0006093c071808d055609dc0cc82dc86270c4c1ce838c866306e4117422d845a0cfc25283390662016c247819085e32aac18981b90599054e0c285ef0ad6118c0a98ab685bb17a449d421986f604863c78204820b30641aa407b83ce086403d8121076a2ebc0824121849e1a1c108838f05460bc434a84a280f708640248c3103d20e2415685ef08c6322402c814d040a282c33a807b0c36048416e42f1873e0bc440483a90756303a1cfc7f91012306c1d78c0a8713096410c80490006079c1cf8baf07120bc21cfc003020a1fe41c4c2b903e617bc231814f02a61c1c2a783890aea1a6462743898a9e0e242ba86c7053e124c24341f38c360fa40f9438d99b22dca1aacc07073e303a0ecc1d912010c4e5bf8b7916dd0b3660d8c0b0746305210cc0490bda16cc2c5821901a60edc1278058843301242f685b309ce000c04581e704320a942e68c890409086602485ed0b66162c2c38259189e2ebc10c422f955a2a7c1cf8aa4843301242f685b30b0e162c12c8c4f020905f61b0836317c9032630c88ab082222b2024c0c90092079c15282ad02fa0ed45d7417d85e2079c0be821917a208bc212842707c61f72117c58d059a0b5416088ec84330164117852282fb15440f48a6512fa213410c851482331e7c65640498192012412783a90759012606481e704b2012408c80e101c605f4151831301921c1c5d7431383ce032408c81e917aa30c46648299103105f60f481e7019204646128003055617c433e82e91092156c25189eb008e068c00c808d0d8a01b208cc2f102fa200c214889b07c61d72024c25901920bc4024811885e30ea41d58bec8093139427382591862000c0f381e917aa309407080e305e217ac532847f0aea172c04586c903f60124102810b19e10bc6155800309ce13940f581e917aa09dc1aa84ef011614a461281e705e20c4a1aac003033a066c0468cf104090c4e1c6810f19e20e0a178c4e709ca07ac2518047096e006404684ef00da1bb41b7835482330464532858b0cae106208cc5f703ce0c4c155883302320bc42128429105a0f743b142f18cee10cc1e98834846f170c3cb40c983ce041415c87f9019208dc1da82f10b1a0f8c3c28795058e1e1a2c6c891113108de0f4858d01920414618862d054608dc0f4813b0e0f02bc625423797aa332414c823709261c1c26340c9820a16340f4813b01921e942f5862c8f4b315c244458d83ce041415c87f90b1a1e941f1861a8f4b041400181e709ce1e9415282ad076a2994045858b161e17342f4458d83ce041415c87f90b1a23c215cc89b01a60ae2082c105181a0e5c60b47f997ee0ebc5f4458d8f4a0ab402c8a650b1a282a3d2c1e70f4a096434382a30c591e9627284e70006093c3fc847f14ca25f42c3808b0b1612ac62787a508b21984082830918191fe62fb82ab0cfa04660f383130bd207f408c45238a46109421487f88a471fec21988ac85730ae415b852313e120f625e85089077302c57d835f182516362c682ca906f12f4617441990761064219883682fb23c444d895f107a106c41b411993d603dc00184e709ca07ac174820502fa066c0fb84ef0c8e05843768118909b16342c5865705950e063c7838090330ea41d58b73154a06ac5ce47978b92173c22b4687849e1b4c1db4619884a106445943b5876a034a11bc2370c310ed644d8686845b1b8411684a485e31e5c178424794da2e040d98b38845b08b4123884d17810e761da839d16f5202e03980a88f3f314c284479791162dfc1168bbe8f2717242e785d108ad1cd63c7829902591b4e36988888e5f2afc3c941bb947e06ec561472d853a1daa33bc90911d620c2206c1b503762df219cc6771822300419c8c0e84871244206422b801a25d2114c229048608ac5864229963e08a45de46859112165c069437386e6058226fc4df05360a2446044df8f520a0c3cb42dd8e5a1cd4397428585ba271213dc6111136137a118c23104922c2a113c227050a1a141f683d704f61e7a3d1ca3507c60f843ed451f979e2a140dc8b528653020c03e8328890f1c1c0cb84870a3d145e28b83028e871e8c14d87428f471c6414e872883df095c0f7825a8f1b1e343d18a849003038409447b1918e209230dc61b0eba1efc16287b083e7202c40c40ff81fe20040f94887893a15ea2afcbd70abe2f62431c4bf10c507ce62080ff03e620062f789610af6081c64485b105e51e9e3d388008fc3227c17941f3840e03fc1bd81f30cde1f94259c47d09461f8223eca6b096507ce0ff8297099611f40f98a5c9073191449d45fb86822a72112c18909ba17ec112479b94862b840dc8ab88f232d6c0148bce8967191419389c1096609d23c7c503014a07ea3c1c55115291be61e4867c8abb1754257855c8c572184315457d94ca0bca2b3c3af07622c6a270c7cb097a1f3226ec4dd09c203aa2a2c15703f5)))) (q (q (q (ReplayFast.packedGroup 6 0x114c0d7837b07ce1c44039816501561dda23cc7e1035d115627a8b4488a71d5c1f387ee868f135c57c417581d6145a012c025068e31ca0b7c16f121205b43eb416f82ea05ba221c4cb09ce131c25485eb0baa16942bc40cd819a2032220c43d0cf50f5e05b8382845f0cf4117432f8672081a117c32f154d082e10583d715e5041611786f10209010e02186e4886732944144425934a014220bc177027203840718416883b1de42c7854f12f910662658a390d7e124c65a8a7d08fe0fc220bc807025d0f5e10589e2848b0f5c0f1824516650f5e3f7885510961234428432d8bda3222116c4af0659065611683d705a6065220ac399153d104641d8af70d6510360db81b5154509ee2d8827a81af035c44e44018b4a16ac2ae423f800608fa1eccbcd074a2c5a1c4c38910bd0f5e64f880e87a7215c2608862878f219c0fd878f191d0cfe2e485c109d505ce252833f03c61b8204dc9191579012604d804906f1027604e8172876702741d9816b0e810ece04e81730f710eb620a84168747128c23c417382e61bba1d0c9870ebd0e7e1d08bca873b05742c2438f860a11fc28042cd8a7a224c1214105820a0b321c6c4e50dbd0e262068aaf036e29a2073c5f70bf2039c14643738276309407084e284f713942d786e88267000c09940a7830e029a035c06b04f50dae2f28c2a86bb17bc2294355810220420c4c1890dc5062e0c586ae8663000c277431382da0daa11ec23d122222120d9c15502ba06ca178c6d309b22da2046c08d02710af645f81e3078d092e18982f106620412124c1e3159e07741ae8ad0848b0ebc2b041bf8bda10ec0df423d91de221211dc4750aaa2182094c193004e04a211cc2bd10bd02d61228239047602d4580423b847a08ec5814245849609145ae824915fd0af628f83630f3509063bf8872847f155c15e4239847e08e41208b1e845f08bc555435382ae101a114c22912250ce6637801e86031fac3b482db0f750bbe20e86a08293179c0e482b30c6e052454c415382a61ec441083d90ec100fe14c812d007d0bae01e89ac85bb16942d586bc838b038c0e2812e8267104c09942cb876610a421a896285832fa41af8bf080cf05e409c84fd00cd09de22f86c709d1098e52485af0f25091e05782f709320bec31f8378846b01f40418018814f16942d58535014d08ce0c98027100108b64478895058a1fda0a8c81b0e6d04ce0ab81510265076631281d914020abc1678624833f23f44a582db104d054e46383ed07ae1d9201fc4db033e12c401f8378808b2e6456b815306be011411a8bb684431fb4217876a8433027c28742038d8e32e42ea4195858220120c1c5c515bd03a6065822081af23cc169881c80d3170c37f401f803e03a40c186130ad215bc2b88c31000607a427285b10b4a0c1406b86a900d2037e282837e80d3139418285b109320bf43658a570972009c00080df00d20dbc51587de8307007c07480030a72060c07482a3003e14e4299825504a215c4618800303ce07a40ca80691089065610285690ade15c424c820313e618fc36386510b32009c0ca8628840708142b4856f0276322424c8ced10ca1cbc10186c683070bac4224115822a229a074c2ad003e060c074420f8b620aa20c1c2a90006079c2d885a50a6a16ac2778c890d520862074c01f0552126400184e501d2149c36582aa81d3000c0f385a50a6a16ac19c80a78d5213ba034c001067a0cec4c0404980d20dca022c59515d5007e022801f0549011602281fd003e0124001818304660e0c2f78a81152e16fa022c049008a0ba41234045808a007c540404585d20124123820f1862325c174801f0092079c0f481db040a03a405380b30176098c08d82ad0aa2284c4be86110dba0bdc0578045043e08b2131c00303ce112422284e709ca16bc44d81eb0aea211c16542478926132c6388a390aa20fc4274420f803e079c0748458825f04bc09581608307007c15640e98f3a0ae442440c1800e03a203dc4a907e10146424893a803f012400181e703060a8c1c0807b01c2038c00f820505d608cc1318a7d05ee28144ef8050803f01240f3818305460e0403d812f00060b74071812b0236093c1118c3103d2076c05381fd041e29f417b8a13077628140d082770bde10f41bd88a7134a007c1cb83af192a091c0d58b9e803f2574060801e84ef046c001844306fa09dc1b783f906a608b436b845884ef185c036830106f101ee0f3818305460e040028049000601ec102823305ee11240d2821984320dfa119c2eb09ce13942d485eb046611fc28084c680f7060c0f382a3070200140248c31000607f40cf820f14fa111c44d807b04c3325c1f3861a80f701ec5038cb6841f139c27285a90bd6149c37d85730d32131c0af8001095633741cb83af189628da0d9c06d038906460d9896a803f32dc539820f0322007c13b805b035629e2107cb6b166a2db41078b4a84bf0b1c17741f98f7a1fb416d876a830701240fc82ab05d20e240c182590cfe097c13080d319ea0d520c1c18312750e2602481f905560e2417481e70892111c230845f04320e3412c867f071e097c13083fd07950e3612787b712750e26174800309ce13942d485af03d62924102850111ba24ea0fcc1f900910e0612c86d30cfd098e097838883f3064c0138003055629d4132826306aa) (ReplayFast.packedGroup 6 0x436c430580020ff2181c0010ac90ba600084ae85c7000436342dd80020fc2168c0010d810b1600086bc8587000435d42c180021ac2106c001041903ae00080ea857f000432342bb800217520b0c00102c109ce00086ea842f000437941a38d5a068a08dc2ff060500be000802e81bb046c06c80dd0f150026004821704e5061e24c81870a3a14fc0cb85a50b561aa211bc3af076208da084c0010b621254084429980020b0a124c001083106460218c2c821327cc0c2863f021105f64f2823d049205f4355402783fa0dfa000c001004d034621980d1093e1d9a000c8b90001058e0b18733074100060008027986206444c08027035627620c8cc31004e06b40c840018576000414c82e9055615c41d789da85330ba414c88c9057722c44b942a789ae27ca14cc299000222c41d78982853306ac0134297895a18aa13ac5e710a509b628c804d009e1c720bec17d0581099e66d873083e309e407f40c593fe1f2a032c4f703e10116032821906b100be022802e810b117c2d68448808b0314022808480c302dc0304069814a01a2088c111138d02761d9845b0139091e61485e08347061c0d1423b8386091a0d3c43d0575058e0b1816502ce1c620c7c1e701af010c2fa4077923610bc40b405b860a2942023c1a71481009619c804704ce23cc0ed81e903ce08ec03b892909960a745d2879116b62b845e7805b05a6063c01240778672011c37e84e709ca17ac1368a7100ee131c34c81af01ae0a9c4f7426d8672011c29c801b01ad08ee19c86fd09ce139425d80c10d11011e479801b103a059c4938c5f0476079c47989270bce006c40e8167052618e432f86fd09ce13944d7850910ee12ec3c780470d11099e273830c848b007c179423b89ea247a0f0cac31686078459e4237848a2c0c11b80b914b608ec00f81b5163508ee11b80b9137e08ec38686b701fd08ee11b80b90476296a130c1e9052d08de02b8a5b160606d402b8a5b1606091458d801f08f632cc11b4245917208ec1a28a5a84771fd4596423783722cb2118c4d707f227443a2801307221b0c23685af10c908ae517861706f217241e6407b89263114261807b05ed062e427818b0c890106433878f00820f1a113c2270d3d089624c82dc83eb1374112837503ea129a114c2650555084e109829b0542237a109c7af053a1ea20ebc4310a250756109823a835f060c0d782c502e506be3d6818302e60b141f388e0830720741f3876282e723cc1f387b482bf2ac451186f482b308dc1e2415383fa03fa084c4d501d503e62a8857681ef12b465940f181e22acc19d8aa481e30cf41a08c0e81d3115c11640e18d4e168a061c22904622ec458d40b186522f5413a40ab8792000c28385c6812b02e41c1408d913e18b200dcc310035011e2f58aa914e1006e44f838318de01dc00f8003113e025444f800302ee0204055801b01c60df46378077003e149c24284e519e202346138379008e297200dc081113e079c6378077003e1394273800303b602c46788c2706fa0da400d80c188fe217200dc82f0e061a245ef8bd715c22f0c5478ba500360d2c02e40b198de01dc00f8003113e0252055cc6f00ee007c001889f147a025613d862c810f07944e6407780ee227c1eb40778926132c45c801f00ee31c4421844280ef000c272847f1172007c2f581770af217ac00185b10b4a071c09c81590d6101a61e3812c8093125c4c54045818602c2021c207017203fc17980450926021c593854f0546069c05d80b70a4e02e4021849908d611a404a837d00ee277c14c804900d101de262858f0cc201dc0a9409585e601142498087164e153c1518499034e02ec05980b704f202e4021849b08da11a41bd83270ab202542628cb7048a05cc621409592da1b940028380810f0bcc0d380bb01660114293846b0556021c13283f105c618b2043c1a70a4e0e4c043867d0eda03dc0eb8160810f1b3c2f68424808b01142498079055a1e0c152404385e60a5c021813b052e010c1038499092611c42358087021a075c05c8c2700d2060c4be80ff03fe0ab4155839301c606641b94087852e010c34b820680f302e407f40458932124c1dd8cca8087081c05b820701660bcc21f82070156275402180c1051a124c24c889f08da313c04385a902ee126c0b0807907e225f40ea83bf0cda011203cc4930932227c21f846d189e021c32380c1051a25fc2d485af0936173c03c8095008b32a41f5841d0f460b44022409584da275a021c2f3040e02ac4ea80e108e2038c04a84930932227c21f846d189e021c05c8042810f17440af83bb0df1010e179852713aa03842d485af02ee292420b8043010e03fa021c0e904ae099c02182ab072608ac03c40e984da03a2055c2f3087e126c24c846d0256042415f40798d6a03e200bc0ab08f231040d785ef1886037c23082610ba603c466489fb07fa005c03c844681e3153c2f780df08c2174c2e581550d9a0f14078832b088e0e4403cc69900f10cae23086cf05e509866218c41035e11e405585ef01be11842a7845302ba057c2ea83c3078a0cac13043c387f62692130c0f50bde153c1e18615090e09842234453988631040d78479015617bc06f846119920cac2298cc913f6153c1fe83f1088d121e4fd86d502be12ac2d384ae84c33084618826088a70c2400040ab88f2)) (q (ReplayFast.packedGroup 6 0x248c01a8001006e16d41728059103a088c03881af0052272a015c45100560dec1f387d08057014c0008021067a025421e805904a633ac0154095806a16d4172802b800a06bc015897680bb0c4c0594053889a036201cc7d507ce248a01ac02109ae00ec24c80350072146c62588af08061014001832906e231fc27f863f000e006c07340398042135c01c803b893216ac27440398002008401a803b06e200e401184d7093208c42d2803d80060ca2011c44f0896008a01dc4d709320454274403989ae008424c837b19da0d1c00185ed0b4a0c340cb86a9024100d61538020804724dc227844b0612254a000c191006e008404a8a1d006a288424a898b13d200f450b83610262194c32685ff0a8e00e450a84ab0986273c0008023007500f60108003092a135c11288650ada071c2d282c0807727d44bc8a0c806b025450e803b006e0d0419a897b142a00d44e7802301ae00f402e8a16807b0dbc0e6837d00a60cb4122403580760cd450a834112f612ec04a803701fa198c31082eb007a2874010849901f616ac2d2800301be08b415d80e906de0f042678a17006a286a07ec03b068225ec19a8a150976025401b8a1d0042113422580fb0b3616ac50680df02460dbc11d843881f7008424c886505ee0aa450b80bd06ba0d8430140958076008424c85b10c7e0bdc12280fb14420d0419a897b142a02f4107835d012903ee2d8811a81b30f9c3ea403b807600dc228844d089e112c06c8935126e24b41bd89210e9601cc410843d021e05e409a40d9807606444d9803700421144226844f089603ec06c8a1d023e207c41288230d7220741bd8361142e0d4424c88650b56162c0d640d981f600ec0c889b3006e11440a5846108be03640e989b301fa207206cc37b103e03643e141d388a21134001823f00e6207c0e98822847f000c228844d0e9a1d240e9c39b03a60c1450d414b81f6112c0c8803b136600dc41280fd823a283207dc03b032226cc228844d0896052c07e80fb127a24c438081d380420e6c50d851b07f212640e982e70cca332207dc451089a10f449787c706f603ec67340fd88a2113407e846108be10f4497837506ee0e6c1958a1a81fb0084228844d089624f4498870106ea0c8c3e4862d093203f424883271405052e0c8803708a2112c50e814b047e24c41b78a1706c2249211fc191143a00ec01b8451089a05e409a810f125e0dbc491823b86c2285a0a5c03b00421144226814b113e05e409a8157021e08ec497414b807626ec228844d029616dc225893d1262043c1d987c90e9e0acc47d413186c20d2202ec3610692194c2ff805d1419035e0f18a0c807700ec09880d7186225ea06bc1310042273c0da81ab140627a42568c32807704c4510803b01ae25ea0d6c38306fe227c1b88329104100ee51089cf035a00ec4f44131862a008201bc0210262262401b8315133500de01083a9072e269c4d1851b077a00dc4ce81311312008412a8997131a06dc4d4805f892a315201bc1311312008401b86490be60ea41cb89a71346146c250899f00be264c24c85b10db500de0988989007200dc4c8803b12c908c6010849910c9089626b82250b7d04c601083b1133622f445c8130843f126431f811b823616fc0eac4d501d5064624e8020826326344d481b912c900be098802e80731144227803881af06e44e7402183aa00841308c6f03220ebc4cd80d7047e273a0c8c19103ab09840108c6f03aa0ebc4cd41d58042087c637824b0046079c1cc83af03aa08c450d424b875e273a11fc02303a9087e0108c6f07560ebc50e41d593ea285c50681d505e907c62f7859e8043008413089aa8287165c205402193ba30c44c280210926050a010c021146630c44c28c6f03e230b2010c02118de2892010cc31130a0d7c1a4864d0c42151c3208037004228a43688a3a83e3007c0da8a0883ab192c02f403788a2113c01b83330635050e0dc8a3a82570aac07f40b38b7a16dc48580b308a2240c225837b121102ce47981430296292c39f4019817200640f8801b03fa02cc17b81a0816707c400d8a7d07850066095882f0aa207c40fe801b003209e405981d502ee0e34430810d015e087a0eac1f100360bda095c23f003207c40fe801b05ee05dc1c6810f016e000c242827903aa002c26d8391025608ec154834d06f904ae53a80bf0256092a11fc1f1030b006c53e40198786124c13c81f100360f0c0bb8003016e061438480f302ba0554138818f0b7e0bdc057863f10ca08fc26a80eb00da006410f43c384f229721dfc7cf05362402031c5cb00c6102a117c3bf067608ba1dfc3bf066e0cd455143bf8bf62ffa065c52b0d3501fe27a8c78803305dc3ba807f04b2032c00c41278bb2049a1ddc4bd0c3d0ee62b884ca85df0b0465941f5841201d43fb88a1111e22543c485e301b20bba090c37f03ce0482000c00103e908c60008230876700044fc40e580020392112c001044901ee000807a81d300040744159800205620afc00102bd05d60008174845b000411640cd800203321d0c00108010e36000876e870300041c641c58002071213bc00104ed098e0008262825f000409742038002080a1b9c00114ad087e000821e81970004065433f80020cfa1b4c00115290d660008a48869700041dc432b80022692194c00108ad0c9e00086e6861b) (ReplayFast.packedGroup 6 0x3f40898681038a196c18c87d280af1f6403f804903fa1df427b87b500ae0dec3e84057897e272446c8683030618f400c896680931ed403f809100ae09b410288970afe046c0248a608237006c3ee82c705b61eb40c18115821a084433a409180fe1c743ec87b50b4618cc2fe80910fa205c400d87dd0bb209b410284bf0d1a06f40528503196205140c981fb0b7207040e58c1f0f590376434813f0a5901fe179801b8f82180c00d87710f6a1f6444f818305ae01fc3e8837b0fb2006c3b887b50306179c38e826d0e71006e3da87d901ba1dcc00d818304ea18e432f883d0fb5037608a889700360ce40c1805901b9045629c85eb0d4a139c27283390d3904262ef883681fb1f641bd87c113921f4206ec0dd005503ee45c888681f30ec401540eb882a2a92074c0730415039e29b838e81bf15ec558849d06fa08bc1ae85ef058503662eb81cb0a89035e5a784a906610346091818281870af45668ab903ba2b6205ec5dd19d21682059cb3d03c207740f18ad4812b16940594049835209e44658049092a262a024c1b5035209e44658049152602361d78a9a80f71424303880a808716bc2d485b100860bbc2bd4043804e16bc021847308d6134c49d818b0cdd010e03d8043004e000c2d785a9058a025401385b1011901ee01380030b5e16c427284e70d3a01ec046809583d619ba046c3590129009e04680d90036063c06b800304f6139c27280bd0b6203440df893b004e098c0ac83a300b20ae406140d1811a036400d80bd004a035c001827b09ce13942d88ca90cfa034413183eb05a6158c190894481b3023400d80bd004a035c001827b09ce13942d8840f070606fc637893b004e05640c780d90ac60ae40698257032903663a9894911fe20a42f3807307e611bc15c88e6811b063c04685b101ae15ec23d8635017a16bc63788c3127606fc02184ff031611bc17882b9189e0964061c0c303e902362d880d70af6023206bc5af0b520bba05ec5af0b52035c05e8493058902f605e80d7004e31bc53f40278b5216bc174833101b216bc2d482dd04060dd401340d98aa624ea05ec5af0b5216c4637804314fe13fc17482dd01fe29fc05e83c108dd035e06c85af0b52124c16080030b62035c385838081b316c42bd40d78b622a0a066c2f30aa20d2c07c40c98bde057a010c02105fe14c405740b587b20e941cf4095812a20ba051c6f70559027e2518849060a034c2f483110f6d00c65f081b916b900ae57f802b006222e458940318062027c0848566806300c458a86d1013f2bfc015cb19186200aa018c031156a028c04f8b1716260d8c0648b1315fe0ccc01481b903562c64582898b092a02d204fcaff013e125c4c588b50499028e0518afe819330c45274031962e00c41d48b12816716ac15d40a383be063c584409f868a00ac58c409581f209f2042c08507360ec454f408594a60e5c52a401790b6005c42a4071845e1162036c18114b9017624a82c1098d014e192837c806f006c2d88085093217d401b889f068e1e8c3bc826102f900de00185a50b6214c429b85390bd6227c0298037064e0aec4d0854d06e6062417d888d13c232ec036808500ba01c2042c031017e04ea038c58f016e08f2036c5eb0a721694029803700060dcc103405d81920b241d4839517cd014e29b801b09fd00ee152819b072500060008466806f03ac14c40359432251c21a8824805706e452740238ffe2f44142402180060a7c010847309520bdc01d85a50575008614f849514a207540cb400184c200841cb80008043008401a80370056118401c802300020ec44db403987f20d5c0664037804600dc00040358046000401a803787620ea44dc4035805600e421d845f0046000401b8021006a0d7c1a486210c8225bc1d8839700a626dc24a83fb0c7e05d201cc0370002113401a835f007100d60118001076226d2015c02b004200d402e844f089601b44a9809508a2253c1ba80a300e224942248085080e162c04f815a81470fec1e0808505750256228844b00da253c382805d006a008404a83fb0892021405182fd1469028e2258925089e254c15d809f8a9e028a04ac07108a2112c036894f089e254c01a8a2f06a60de2038c44b00da11444a7844f12a601741fc836f19e628d2036c37d00da01c401b800106be008c4da811d141d01c602e802106a227ca036c44b006a20c40008035089601b202ec0350002112c02e883100db0c24412405d8706008c01b844b00ba01b43eb892500e2047c05c804f12d101c602e8a1080db000401b8363142101760118037023a048c4dc4053804600041d889bc806b008c09d8021004616c4513838280570004226844b00b9008e015837d005600d404a8053004200042d886dd089201c40118003093201b41218323045501b62d8849900060b342a7851b07f60d3c173809f01d6071415d836900da074401d40a387ca256204fc15d0146027c1bb877519920a0204ac02b08961f5c1f3892480e31134225802b0002017649e830912ad014e000803706be0d8c516402b806a000401b802100560d7c1b18a2d0b62283c029833b043e28c2029c0210b6200d44b889fd0932113c67686db041e09dc32889f70a9e0ac4471402b804214ac2dd844d028e00ac49187c100a610f421d881d00ba24aa029c02b08a2247c1bd8747089a))) (q (q (ReplayFast.packedGroup 6 0x22400a813101ae119400ac2f303fa017c00f803300ee00d400a8c8d003a091c1ff86390cbe20f401982ca803b17940198c8d02a21174335865f003a01e41f7887309ee13ec486401d923a042443a4015806a017c00f806502a2007c02f8077006a0bcc0328033191a17940ed845d0cd6197c03c87f30542090448e8015003a084a03cc77b02121ef2032c29d053607e41108c84806b017c00f803500ca0a6c03c878119021d6203cc03500ca0a6c03b801f0066323402f84f7003219cc27d850d097e0efa032c035003e00cc646807700be01e427b8065012613ec46b8183002a0062049c7bf07da0efa032c079006a09e403b805f05e6076c00f8033017201943d38551022e08442c483ad052e11141c44065806632340a8801d89ee13ec15785e508ba143433381b10cb218bc032809303da05140e0801d113631944834079806a09e400f805f0fe221d43bd828910d600544368a1f079e21c200ac5430cd218341678103002900d600f803300be01e41ef803480f3017c03b85e5003e00cc646845d0cd6197c1ff8079120217940198c8d08ba19ac32f83ff00f221bc27b84fb0e5d01e61b583ed0ef501de02f801f00ee0f8c03c407780be007c04a807701460f8c3dd40a3990a0a6c180407780ee028c14d89ed0ed1028e1f68078812b252c41387cb11fa0a6c5f540798ed21fac5f587ba80bf007c01980b900be01e440a89170f72242447d8437097e013c53e8449155d01e617981fd006601e402f87e7003e323414d88830282251a03cc05f003e00cc64682f300f20a6c3b3801905b602d203cc033168a046427b84bf03fa21ea02fc03305f21f8a00fc01f00bd01c63d382c709bd01b61f18942803f061405c807903fa00cc00f8a5d00da13440384089806618b203cc03b017222e403c803301f619f40fe806c80bf02ec0ff40338066132c0bd82490901010e01d80e7099500ce021803300760dec05c805f045e11f406f866e80bf010c019803b06f6017c259866e80bf00ec4434043808602e405b803b0066017c1bd809506820cdc0448bd2812b2a3c19a8a87011329ac52e405f9172028a021c033007602ec1bd80b90032010c4858903009e12fc54784cb00be008454381f11209010e0b68043110225441ed89550112189c32c865b0c660db418f831712b603ec0594089812621040c9864511a5010e0b686a30c72197c0a089c910fd00ce05d803310ee0dec48f84f9124e23cc00c816d19462d12019c03b006605ec3f28c47090209241a6403398de02ec01d80b70172026422f804305ee32cc01984d50112039c0bf4089807602dc04c804308be00cc17182a905ee32cc0c7803b017602e452e88cb034209ac12b8022806700cc05d803b016e026402182f71966070c1bd80b913e6266404a808900da0d7c067855f0f9900ce01d80b706f600cc26b88a7000e0c3c04c89f307f211ba067c0f711fe2524067893281ef0f74496887911ee24e427c83ba81cf0d342a88021012d033e0b68454817702e401d815280bf33bc02f81f0816b10dc03540b398621e32051c249013330c411c80950926262c18e836316b22a340d58b8e812b2a145c680f70a3d0226093879a80bb0e6c1fa402b816a00aa02cc8b9099615b454283a901f20e5c5468a8b115e0fec02e405383fa039a023c0590ffa00aa01fc13d012900de1798037011100ee1978339031e07fc04c8149072600fc023803b13be014c0bd816105e618d416e85a90b62028c3728229019e31bc002854f148d00ee023818f02920e4c0ff803b096a0d6464e4053831e05241c989df008e063c0a4839303fe026405d816105e60df427682dd04ca1cd2023c18f02920e4c0ff804709960aac132819b0332014c30480b713620d2c12e80bf01fa051c05940fd89960f4c208885880a7011c15580fd1921011e0a480530afa0524029818f0726011c151803f08f617042e48003034a0c0c002849b04b21a141db4053867e0c9a023c18f03fe052401d8cb307260a941328369055900fe0bb818f02920e4c0ff809900060bcc23d8047006e227c4ef81610216043c14680b706fa0f4401f806900a6099416e813b0eea20fa0a4c149119e0df20a4ccb50b9e0bcc1a5852714de0ab20a3c17d0d11039e0738cb3095a0486090820681cf17ac00181470402039c26c82e309ae153c034837e81cf000c0a382010af61694073414789ca139c06040cf82ae053415f80cf04b1050625f8592827f1cb43af41358caa050204fc09f08c504c62a5848308da11d42bb8cb5041904ae0f7821a8187030c2c74127837606dc0da8a4c80eb15ec03a41238b06097a08fc4370811047601385b2823705940398126822718f431140fd85e605ec2f6832d017224ec04f812a81d7325407540e78bd6039a040c29b010100260098008810f021c1034091861a0e82040c16d029101fe218806b94f6317a024c4271909006e5b084e08033006c3ee80490fae1ed400c81830ce611da00cc0490fae006c3ee8427003201240b787b50fae006c3ee87d90e3a01ac1858c3707fe0b5416c84f70f161dc43be811b0afd01ae00d87dd0092109c3eb40198f6a01243eb801907fd015e16f8169085e30dc2dc841e80931f043da807f00361f74352804903fa1df402b82d5058e0b6c3c587ad030612140868355010233c41bd87d100d6) (ReplayFast.packedGroup 6 0x1c0618001016a02c416d89ae8047001c0618001016a040c00180c1022e00642168c3b0cd6197c0218109016d001e00c800701ae270c07b80b1000202d40018117018210b40818c3b022619c200fc0b1026e01aa003c019138603dc00080b5059e040c058813700fd000600780010182001c06b800b80860f8405b400780320004060842b0162007c334865d0d26001c07b400180f20064081800301ae008c2f7800b08620004003854f01ee11042c181d7012a1a443458025020e18c42fe8385056a0fdc4fd80ab03820d0c08e80e3024d008e05b83e50189002e05d800701ee00040bc8103003210c40eb86910c620e1c04a843d021e031457e8052800f01e400080b1000e270c04a841b00163214060400b8b3600ac00740078002040c06184f7000e00640058c3f0129002e08681cf087a008c44d4007800202c402480c0800302cc05882c701ee0b6407e800f0b36040c0bc80190056030c000800718b20b9400580e3012a048c27880de800f006408681cf0206020c0038123008a037c27881430129001e041800f00c20442000c1030b36003c16c80fd058e03dc01580c309ee05e417085d90c86001c041807d023a03bc05d81a70172152404a85810001001e0bc82c701ee190c08184f705b203f400782e10bb2166c17280950b0200bc07a80f30176001c05c402f82f2316409884c905ee0694044402b82f2043433a85d7022a072c10a85cb0056190c0fd82f713cd00ae050813d0265009608185d901ba02c200fc103018202742a04013956200845d040078a920002001c007000610ec230889f007600942d8800f017e010c01787730cde047c03b800d01d1001e01d8006801b034c42782d1073a0e2a003c00f04b616c4001c03300f2001c0df84e509ce024c281801f014e000a003c89f00f2024c28180a5003e010c2658c6f09ce139401d85ed034604b41ad8007001a004c02a813b091217242d2808b027e016c02e80e500550176082828a80b7053c1e5893a80a70c245f44051821e10f40bc813919ea08cc031810b010d00fe0ed8078806b1f3c1df8051120200d40668009007e0a8c45480db010100fe06680091202168c01f86370c1623440768053020101660ec808c80a703544ca89470bde033400485a30c7618c4070892b00de01cc415817908821a3c62c8941081e0174474405187d2253201ac0350051011e02780b0806f079c07f40299862009e0138c6f1509009e0238037001e297c1118027151e1264521805110ca2a241af833b005200440ed896d00bd014652180b3060e227c0128a8d013203440464047875e2a42021c03b00f2014c01940418842028a01ec171008d009e1dc8058804b00ec013402383ca019a00fc1e70f1d003e059800f003e00ec0118295012d008e265800f806630c401d80ff003e31bc01d857b001e079c0f48c2300ea1e6401e80230412009c11c8024807b15ec078822f0082213c13f83af179d007e03c8c6f0c26139424c803b00b6007c0598093001e16c42d58463029e09bc01e827f14fe009401b8098807b16942d5849906ea00f4048400f8166010c007821d122a149401d8521012e09fc01d8065015d003e044800f008606942398cd7118a02cc0c6803b00a203240c340518af624ea021c0b30076010c1a6807903ce0ed4028413f833600ca01bc1e9006d00fe3e780358096033200ac0150069000e001803e827b000c11a413b8006085a09bc01502c504c60018774808b000c0224129802a099a043c015010d027600a809c824f000c0d9412380060862090c01518a1047e00a8742823b000c2834117802a2b92085c0030825022e001808a81df000c0774103802a1c9a07ec0150e2103ee00a873a81ef005438b40df802a1c7a06bc0150e55033e00a873c819b00543aa40c5802a1c6a061c0150e25030600a87248177005439040b9802a1c5205bc0150e5102d600a870e8163005438c4095802a1c8a00bc01703e102360468094806f005401b408d8162008404640b191722a4a04ac03b119501b60bc810f087a01b4288813680db04e409b8b1d025202c2023c16b0f650026023800903b60bca004c8fd008e252c00488a50a5e1f2c03680c500760a4416a83d512722f1400bc02106b9002600b8047129600ec03688fd0f9603140018927086202540bc80b90a5614cc29d80b70246239408681cf032e11fc05a88cd0b120024264819d046a1dd462c40b58f9601b406280ed016902de05b87ca81731f2c01d806d01720312023c7cb00da031401d80470a7202e60f883d51271011e47e806d113e1f2c01d88a50522011a05bc29b11f902d644f894b0f9617bc33d840f016901b603687ca816b17bc0b685dd039218ec31886370c16110400a893f0ea20404159839b028a2912059c0150705028e0b382db10d10256413816d0bba166c0cf82930c7600543a8811f124d024e00a837e811300540904079802a081a03ac2570ac601d203bc7f3027d01962f6811c80b7000c2d285ab0582016a02fca4314ee077c52f40358e7a0a6c38d4033802a081200ec237167e2a9200ac035003a00ec00a80330c26230a01ac01d016e00ec044818f002a00cc01a80cd1342089c061403580761394273801f8006030200ec03b011229f42f5849300421afc51c869c802b005400e85390111007601d80b901fe)) (q (ReplayFast.packedGroup 5 0x5e40388011001a001401680190612001a007c01d05da0a6c14180430c3600f400f800f0f421e9c011875a801f0104007400d801a003a009c02b001d0046036800e8007000c5ad400b80062d42003c00314c5001653380038076001461880370066002c05980030932219401d82a90126005c0344005801e00ec00280bf000a127412d4005801e00140088021049e001a002c027006630c407f80110042096c26586990e16004c0958813004a001466b40278022132c07380b28023003c008824f04a2001a008c00f0022094c0178c3101f20ec40db81b514b10046008857b186219bc0178027075e00c2008c57b04b608440198c31005e004446581f704d20ea41c480b3000604bc0f9402f986200ba015c02b0065010610880c702aa0ada01fc135070d00f60e58032804b00cc06c80788047274c31d86310c1e0b6c21a8581017a04941d38364803712f40904001807230c41f2801d00020a6c0114001803a006c00087e902e2006403d876b004a046201cc04d009e0002017c40d0a3d009603c800f04f219bc3f28839004a213c42480d300da18b2012cc310996219c637822e803b0074059401f938600ca00ec01d003e033c02587b2803f0134023401d803e009425f8173000600d406785d9005e00f433c88f5007e212c25d8431003a203c039880b099a046c300860510de2354327865d0d02072c1b3850b068616e403480cb0b3900760b98003003e009425f80350862033c2ec802f007a19e447a803f109612ec00e83070bde05e461880390d021a442ed850b10de16e427980a50b3a14ac34d827301d500e6067803d000600d43028631015200e40564025803e05cc017801d000600fc01280cf006a00f4425807b0a12203c34086050c6202a4056843100730d7c0a2808f18ca21bc47c8051001d00be01788ff004b05cc1848024805f0fa41f287b2804b30c400e84cb013631bc551401d98de0094618801f006600bc55180410902021400e8039007600dc1a687350125010625f8a5302f231d43d9402f98620094010801c804b00940018a7c804b00940bc8461017e30c400f800315462a8425f8079006600d4407842311f2270c02c40258bde30c400f80bf154612fc01287b3013e0f5447b4025803e30c405f8aa3097e311c011c03b004d007e00483e70f75001e01d80068017095c007400784b6003a000c00101ae001c00580c0800f000c06b80018032001c04a8001016a010405840078046000c06b8001016a006421b800701fa0b7c00f81028047000405a81030182045c2148023051e010c25e80b68047000405a80c1000e03f4081805701ad001e081802301ae) (q (ReplayFast.packedGroup 2 0x1400087e50012132c014801b00050016021803b003a001401a80b3000e00a400582c705b604a400987ab009603ea003c03b0166005c0218005006a0074623801505361f14003801300221eac01f87c6800f007414d8015006a00243b0828719450016059801d007600e4014829b18620234021800f0026) (ReplayFast.packedGroup 0 0x790076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17272 : (runProg 6 (evenMask 217) (s17272,get4 s17272 0) p17272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s17272 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5114,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),Z6454,(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2331,Z7740,Z2331,Z2331⟩,Z3393⟩,⟨⟨Z287,(R (R Z5478 u102 102) u120 120),Z287,Z287⟩,⟨Z1398,Z6817,Z1398,Z1398⟩,(R u113 Z2537 113),Z3831⟩,⟨⟨Z586,(R (R Z5716 u96 96) u100 100),Z586,Z586⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7042 u82 82) u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2850 127),(R Z4574 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6018,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z7291 u82 82),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,(R u63 Z3127 63),(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5151 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1287,Z6559,Z1287,Z1287⟩,Z2357,Z3524⟩,⟨⟨(R u79 Z343 79),(R Z5546 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1414 20),Z6844,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u49 Z2597 49),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z690,(R (R Z5755 u100 100) u102 102),Z690,Z690⟩,⟨Z1791,Z7131,Z1791,Z1791⟩,(R u113 Z2953 113),(R Z4745 u76 76)⟩,⟨⟨(R Z965 u84 84),Z6078,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2143 42),Z7392,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3200,(R Z4986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5192,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1303,Z6715,Z1303,Z1303⟩,Z2390,Z3632⟩,⟨⟨(R u1 Z426 1),(R Z5587 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1501,(R Z6913 u82 82),Z1501,Z1501⟩,(R u20 Z2667 20),Z4322⟩,⟨⟨(R u15 Z728 15),(R Z5782 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1838 44),(R Z7198 u82 82),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z3014 u106 106),(R Z4855 u96 96)⟩,⟨⟨Z1023,(R Z6170 u82 82),Z1023,Z1023⟩,⟨Z2229,Z7631,Z2229,Z2229⟩,(R u127 Z3248 127),(R (R (R Z5012 u76 76) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5413,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1371,(R (R Z6753 u82 82) u94 94),Z1371,Z1371⟩,(R u104 Z2495 104),Z3739⟩,⟨⟨Z491,(R (R Z5663 u100 100) u102 102),Z491,Z491⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6979,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2744 113),(R Z4434 u102 102)⟩,⟨⟨(R u79 Z757 79),(R Z5869 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1933,(R (R Z7240 u82 82) u94 94),Z1933,Z1933⟩,Z3086,(R (R Z4911 u76 76) u100 100)⟩,⟨⟨Z1084,Z6242,Z1084,Z1084⟩,⟨(R u44 (R u42 Z2254 42) 44),Z7686,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,(R u63 Z3270 63),(R Z5045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5135 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1236,Z6491,Z1236,Z1236⟩,⟨Z2344,Z7758,Z2344,Z2344⟩,Z3418⟩,⟨⟨(R Z297 u102 102),(R Z5511 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u20 Z1402 20),Z6821,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u49 Z2544 49),Z3866⟩,⟨⟨(R u79 Z645 79),(R (R Z5721 u96 96) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u42 Z1723 42),Z7070,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R (R (R Z2882 u24 24) u40 40) u54 54),Z4688⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6031,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2121,Z7322,Z2121,Z2121⟩,(R u127 Z3152 127),(R (R Z4969 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5155 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1291,Z6599,Z1291,Z1291⟩,(R u42 Z2361 42),Z3553⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5550 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6855,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u113 Z2622 113),(R Z4090 u76 76)⟩,⟨⟨Z702,(R (R Z5759 u100 100) u102 102),Z702,Z702⟩,⟨(R Z1813 u100 100),Z7162,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2961,(R Z4749 u76 76)⟩,⟨⟨(R u20 Z972 20),Z6091,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z7441 u94 94),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,(R u118 Z3211 118),(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨Z139,Z5359,Z139,Z139⟩,⟨Z1307,Z6722,Z1307,Z1307⟩,(R (R Z2400 u102 102) u106 106),Z3645⟩,⟨⟨(R u65 Z441 65),(R Z5607 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1505,Z6922,Z1505,Z1505⟩,(R (R Z2697 u84 84) u100 100),Z4350⟩,⟨⟨(R u15 Z735 15),(R (R Z5786 u100 100) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1893,(R (R Z7216 u82 82) u94 94),Z1893,Z1893⟩,(R u63 Z3037 63),(R Z4860 u100 100)⟩,⟨⟨Z1048,(R (R Z6190 u82 82) u94 94),Z1048,Z1048⟩,⟨(R Z2238 u108 108),Z7644,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3253 127),(R (R Z5017 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5429,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,(R Z6760 u82 82),Z1381,Z1381⟩,(R u113 Z2525 113),Z3759⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5671 u100 100),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6989 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R u118 (R Z2800 u102 102) 118) u120 120),Z4482⟩,⟨⟨(R u15 Z762 15),Z5959,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z7248 u82 82),Z1977,Z1977⟩,Z3101,(R (R Z4918 u76 76) u120 120)⟩,⟨⟨(R u118 (R u88 Z1118 88) 118),Z6255,(R u118 (R u88 Z1118 88) 118),(R u118 (R u88 Z1118 88) 118)⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z7693 u94 94),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,(R u63 Z3274 63),(R (R Z5054 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5139 u96 96) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1262,(R Z6519 u94 94),Z1262,Z1262⟩,⟨(R u42 Z2349 42),Z7795,(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3458⟩,⟨⟨(R u15 Z309 15),Z5528,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1406,Z6828,Z1406,Z1406⟩,(R u49 Z2551 49),Z3878⟩,⟨⟨(R u79 Z656 79),(R Z5739 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7107 u94 94),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u49 Z2914 49),(R Z4735 u76 76)⟩,⟨⟨Z889,Z6039,Z889,Z889⟩,⟨(R Z2134 u106 106),Z7340,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3163 127),(R (R Z4976 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5161 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1295,Z6619,Z1295,Z1295⟩,(R u42 Z2365 42),Z3613⟩,⟨⟨(R u88 Z382 88),Z5564,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1452,Z6880,Z1452,Z1452⟩,(R u113 Z2633 113),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z715,(R Z5764 u100 100),Z715,Z715⟩,⟨Z1821,(R (R Z7177 u82 82) u94 94),Z1821,Z1821⟩,Z2992,(R Z4758 u100 100)⟩,⟨⟨(R u20 Z979 20),Z6130,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z7567 u94 94),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,(R u118 Z3220 118),(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5374 u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1318,(R Z6737 u94 94),Z1318,Z1318⟩,(R u63 (R u15 Z2421 15) 63),Z3668⟩,⟨⟨(R u65 Z450 65),(R Z5616 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1511,Z6938,Z1511,Z1511⟩,(R u49 Z2719 49),Z4366⟩,⟨⟨(R u79 Z744 79),(R (R Z5793 u102 102) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,(R (R Z7227 u82 82) u94 94),Z1911,Z1911⟩,(R u127 Z3051 127),(R (R Z4865 u100 100) u120 120)⟩,⟨⟨Z1059,(R Z6198 u82 82),Z1059,Z1059⟩,⟨(R u44 (R u42 Z2244 42) 44),Z7651,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,(R u127 Z3259 127),(R (R Z5021 u76 76) u102 102)⟩⟩,⟨⟨⟨Z261,(R Z5458 u96 96),Z261,Z261⟩,⟨Z1389,(R Z6768 u94 94),Z1389,Z1389⟩,(R u113 Z2529 113),Z3764⟩,⟨⟨(R u79 Z551 79),Z5707,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1629,Z6998,Z1629,Z1629⟩,(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R Z4514 u96 96) u100 100)⟩,⟨⟨(R u15 Z766 15),Z5978,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),(R Z7254 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3112,(R (R Z4943 u76 76) u102 102)⟩,⟨⟨(R Z1154 u24 24),Z6290,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2262 44),(R Z7708 u94 94),(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R (R Z3316 u96 96) u120 120),(R Z5091 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5146 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1282,Z6546,Z1282,Z1282⟩,⟨(R u42 Z2353 42),Z7841,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3496⟩,⟨⟨(R u79 Z334 79),(R Z5538 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1410,(R Z6836 u94 94),Z1410,Z1410⟩,(R u118 (R u113 Z2572 113) 118),Z4002⟩,⟨⟨Z669,(R (R Z5750 u96 96) u120 120),Z669,Z669⟩,⟨Z1770,Z7115,Z1770,Z1770⟩,(R u113 Z2943 113),(R (R Z4740 u76 76) u96 96)⟩,⟨⟨Z960,Z6062,Z960,Z960⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z7352 u94 94),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,Z3175,(R (R Z4980 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1299,Z6706,Z1299,Z1299⟩,Z2372,Z3617⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5582,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1495 u94 94),(R Z6905 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2645,(R Z4150 u100 100)⟩,⟨⟨(R Z721 u94 94),(R (R Z5776 u100 100) u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1828,(R Z7187 u82 82),Z1828,Z1828⟩,Z3004,Z4825⟩,⟨⟨(R u20 Z986 20),Z6155,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u42 Z2155 42),(R Z7584 u94 94),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u63 Z3238 63),(R (R Z5008 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z5386 u102 102),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6745,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u127 (R u79 Z2447 79) 127),Z3680⟩,⟨⟨(R u42 Z472 42),(R Z5658 u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1515,(R Z6971 u94 94),Z1515,Z1515⟩,(R u118 (R u113 Z2733 113) 118),(R Z4410 u120 120)⟩,⟨⟨(R u79 Z749 79),(R Z5812 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R Z7234 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3062 127),(R Z4906 u76 76)⟩,⟨⟨Z1075,(R Z6222 u82 82),Z1075,Z1075⟩,⟨(R u44 Z2249 44),Z7666,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3266 63),(R (R (R Z5026 u76 76) u102 102) u120 120)⟩⟩,⟨⟨⟨Z268,(R Z5467 u100 100),Z268,Z268⟩,⟨Z1394,Z6783,Z1394,Z1394⟩,(R u113 Z2533 113),Z3827⟩,⟨⟨(R Z562 u76 76),(R (R Z5712 u96 96) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7026,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2826 63),(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R u79 Z788 79),Z5990,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,(R Z7279 u82 82),Z2029,Z2029⟩,(R Z3120 u108 108),(R Z4950 u76 76)⟩,⟨⟨(R u88 Z1162 88),Z6338,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2326,(R Z7731 u94 94),Z2326,Z2326⟩,Z3326,(R Z5106 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5127 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u88 Z1232 88) u96 96) u120 120),Z6455,(R (R (R u88 Z1232 88) u96 96) u120 120),(R (R (R u88 Z1232 88) u96 96) u120 120)⟩,⟨Z2338,Z7745,Z2338,Z2338⟩,Z3395⟩,⟨⟨Z290,Z5505,Z290,Z290⟩,⟨(R u20 Z1399 20),(R Z6818 u94 94),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u113 Z2538 113),Z3832⟩,⟨⟨(R u15 Z621 15),(R (R Z5717 u96 96) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7052 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2852 127),(R Z4584 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6026,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R Z7296 u94 94),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120)⟩,(R u63 Z3128 63),(R Z4966 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5152 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,Z6566,Z1288,Z1288⟩,Z2358,Z3525⟩,⟨⟨(R u79 Z344 79),(R Z5547 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1424,Z6845,Z1424,Z1424⟩,(R u49 Z2609 49),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨Z691,(R (R Z5756 u100 100) u102 102),Z691,Z691⟩,⟨Z1808,Z7133,Z1808,Z1808⟩,(R u113 Z2955 113),(R Z4746 u76 76)⟩,⟨⟨(R Z966 u84 84),Z6079,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2144 42),(R Z7423 u94 94),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R Z3201 u54 54),(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5327,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z6719,Z1304,Z1304⟩,(R (R Z2395 u102 102) u106 106),Z3641⟩,⟨⟨(R u65 Z434 65),(R (R Z5598 u96 96) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1502,(R Z6914 u82 82),Z1502,Z1502⟩,(R (R Z2694 u100 100) u120 120),(R Z4326 u96 96)⟩,⟨⟨(R u15 Z730 15),(R (R Z5783 u100 100) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,(R Z7199 u82 82),Z1871,Z1871⟩,(R Z3015 u106 106),(R Z4857 u96 96)⟩,⟨⟨Z1025,(R Z6174 u82 82),Z1025,Z1025⟩,⟨Z2230,(R Z7640 u94 94),Z2230,Z2230⟩,(R u127 Z3249 127),(R (R Z5013 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5415 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1375,(R Z6754 u82 82),Z1375,Z1375⟩,(R Z2503 u108 108),Z3742⟩,⟨⟨Z502,(R Z5666 u100 100),Z502,Z502⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6982 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2745 113),(R Z4458 u120 120)⟩,⟨⟨(R u15 Z759 15),Z5871,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1942,(R (R Z7244 u82 82) u94 94),Z1942,Z1942⟩,(R u44 Z3087 44),(R (R Z4912 u76 76) u102 102)⟩,⟨⟨Z1093,Z6246,Z1093,Z1093⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z7688 u94 94),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,(R u63 Z3271 63),(R (R Z5051 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5136,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1257,(R Z6494 u94 94),Z1257,Z1257⟩,⟨Z2345,Z7763,Z2345,Z2345⟩,Z3434⟩,⟨⟨(R Z299 u102 102),Z5517,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u20 Z1403 20),Z6823,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u49 Z2545 49),Z3873⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1735,Z7095,Z1735,Z1735⟩,(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z4698 u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6034 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2130 u106 106),(R Z7332 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3153 127),(R (R Z4970 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5156 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1292,Z6614,Z1292,Z1292⟩,Z2362,Z3557⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5554 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6870,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u113 Z2623 113),(R Z4098 u76 76)⟩,⟨⟨Z704,(R (R Z5760 u100 100) u102 102),Z704,Z704⟩,⟨(R Z1814 u100 100),Z7169,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2965,(R Z4750 u76 76)⟩,⟨⟨(R u20 Z973 20),Z6099,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z7444,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,(R u118 Z3214 118),(R (R Z4992 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5363 u96 96) u100 100),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1308,Z6727,Z1308,Z1308⟩,(R u63 (R u15 Z2411 15) 63),Z3661⟩,⟨⟨(R u65 Z446 65),(R (R Z5608 u100 100) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1506,Z6929,Z1506,Z1506⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),Z4354⟩,⟨⟨(R u15 Z739 15),(R (R Z5787 u100 100) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1894,(R Z7217 u82 82),Z1894,Z1894⟩,(R u127 Z3045 127),(R Z4862 u100 100)⟩,⟨⟨Z1051,(R (R Z6191 u82 82) u94 94),Z1051,Z1051⟩,⟨(R Z2240 u108 108),Z7646,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3254 127),(R (R (R Z5018 u76 76) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5432 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,(R Z6761 u82 82),Z1382,Z1382⟩,(R u113 Z2526 113),Z3761⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5676 u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6991 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R u118 Z2801 118) u120 120),Z4494⟩,⟨⟨(R u15 Z763 15),(R Z5962 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2001 u40 40),(R Z7249 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3106,(R Z4919 u76 76)⟩,⟨⟨Z1129,Z6270,Z1129,Z1129⟩,⟨(R u44 Z2259 44),(R Z7694 u94 94),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u127 Z3291 127),(R (R Z5055 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5143 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1265,(R Z6522 u94 94),Z1265,Z1265⟩,⟨Z2350,Z7812,Z2350,Z2350⟩,Z3488⟩,⟨⟨(R u15 Z320 15),Z5530,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1407,(R Z6829 u94 94),Z1407,Z1407⟩,(R u118 (R u113 Z2568 113) 118),Z3879⟩,⟨⟨(R u79 Z658 79),(R Z5746 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7108,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u49 Z2921 49),(R Z4736 u76 76)⟩,⟨⟨Z917,Z6043,Z917,Z917⟩,⟨Z2135,(R Z7343 u94 94),Z2135,Z2135⟩,(R u127 Z3164 127),(R Z4977 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5163 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1296,Z6627,Z1296,Z1296⟩,(R u42 Z2366 42),Z3614⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5577,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1470,Z6882,Z1470,Z1470⟩,(R u113 Z2634 113),(R Z4116 u76 76)⟩,⟨⟨(R Z718 u94 94),(R Z5766 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1822,(R Z7178 u82 82),Z1822,Z1822⟩,Z2995,Z4767⟩,⟨⟨(R u20 Z980 20),Z6131,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u44 (R u42 Z2152 42) 44),Z7577,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,(R Z3226 u94 94),(R (R (R Z5002 u76 76) u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5378 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1324,Z6738,Z1324,Z1324⟩,(R u127 (R u79 Z2437 79) 127),Z3670⟩,⟨⟨(R u65 Z452 65),(R (R Z5622 u102 102) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1512,Z6942,Z1512,Z1512⟩,(R u118 (R u113 Z2727 113) 118),Z4374⟩,⟨⟨(R u79 Z745 79),(R Z5803 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,(R Z7228 u82 82),Z1912,Z1912⟩,(R u127 Z3056 127),(R Z4866 u100 100)⟩,⟨⟨Z1071,(R Z6202 u82 82),Z1071,Z1071⟩,⟨(R u44 (R u42 Z2245 42) 44),Z7657,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,(R u127 Z3261 127),(R (R Z5023 u76 76) u102 102)⟩⟩,⟨⟨⟨Z262,(R Z5462 u96 96),Z262,Z262⟩,⟨Z1390,Z6775,Z1390,Z1390⟩,(R u113 Z2530 113),Z3765⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5708 u96 96) u100 100) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1630 u24 24),Z7000,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2806,(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R u15 Z767 15),Z5982,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),(R Z7256 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3115,(R Z4946 u76 76)⟩,⟨⟨(R u88 Z1156 88),Z6310,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2300,(R Z7711 u94 94),Z2300,Z2300⟩,Z3317,Z5103⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5147 u96 96),Z35,Z35⟩,⟨Z1283,Z6547,Z1283,Z1283⟩,⟨(R u42 Z2354 42),Z7850,(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3510⟩,⟨⟨(R u79 Z335 79),(R Z5540 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 Z1411 20),(R Z6838 u94 94),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u118 (R u113 Z2573 113) 118),(R Z4050 u76 76)⟩,⟨⟨Z671,(R (R Z5751 u96 96) u120 120),Z671,Z671⟩,⟨Z1787,Z7117,Z1787,Z1787⟩,(R u113 Z2946 113),(R (R Z4741 u76 76) u100 100)⟩,⟨⟨Z961,Z6063,Z961,Z961⟩,⟨(R u44 (R u42 Z2140 42) 44),Z7356,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,Z3177,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5188,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1300,Z6707,Z1300,Z1300⟩,Z2377,Z3618⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z5583,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1496 u94 94),(R (R Z6906 u82 82) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2647,(R Z4178 u120 120)⟩,⟨⟨(R Z722 u94 94),(R Z5777 u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u44 Z1832 44),(R Z7190 u82 82),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3006,(R Z4839 u100 100)⟩,⟨⟨(R u20 Z990 20),Z6158,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u42 Z2156 42),(R Z7585 u94 94),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u63 Z3239 63),(R (R (R Z5009 u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5387 u102 102) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6747,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,Z2454,Z3686⟩,⟨⟨(R u42 Z475 42),(R Z5659 u96 96),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1516,Z6972,Z1516,Z1516⟩,(R u113 Z2738 113),Z4413⟩,⟨⟨(R u79 Z750 79),(R (R Z5814 u102 102) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R Z7235 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3063 127),(R Z4908 u76 76)⟩,⟨⟨Z1076,(R Z6230 u82 82),Z1076,Z1076⟩,⟨(R u44 Z2251 44),Z7674,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u63 Z3267 63),(R (R Z5027 u76 76) u102 102)⟩⟩,⟨⟨⟨Z272,(R Z5469 u100 100),Z272,Z272⟩,⟨Z1395,Z6784,Z1395,Z1395⟩,(R u113 Z2534 113),Z3828⟩,⟨⟨(R u44 Z580 44),(R (R Z5713 u96 96) u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7031,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2846 127),(R Z4546 u96 96)⟩,⟨⟨(R u79 Z793 79),Z5991,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2065 104),(R Z7282 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R Z3121 u108 108),(R (R Z4955 u76 76) u96 96)⟩,⟨⟨Z1181,Z6410,Z1181,Z1181⟩,⟨Z2327,Z7735,Z2327,Z2327⟩,Z3372,Z5111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5128 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),Z6482,(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1233 u84 84) 88) u96 96) u120 120)⟩,⟨Z2339,Z7755,Z2339,Z2339⟩,Z3397⟩,⟨⟨(R Z295 u102 102),Z5509,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1400,Z6819,Z1400,Z1400⟩,(R u113 Z2540 113),Z3854⟩,⟨⟨(R u15 Z622 15),(R (R Z5719 u96 96) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7056,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2855 u120 120),(R Z4606 u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6027,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,Z7297,Z2083,Z2083⟩,(R u63 Z3140 63),(R Z4967 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5153 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1289,Z6567,Z1289,Z1289⟩,(R u42 Z2359 42),Z3536⟩,⟨⟨(R u79 Z346 79),(R (R Z5548 u100 100) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6847,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R u49 Z2610 49),(R (R Z4086 u76 76) u102 102)⟩,⟨⟨Z694,(R (R Z5757 u100 100) u102 102),Z694,Z694⟩,⟨Z1809,Z7136,Z1809,Z1809⟩,(R u113 Z2956 113),(R Z4747 u76 76)⟩,⟨⟨(R Z967 u84 84),Z6086,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2145 42),Z7431,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u118 Z3208 118),(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5338,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1305,(R Z6720 u94 94),Z1305,Z1305⟩,(R (R Z2396 u102 102) u106 106),Z3642⟩,⟨⟨(R u65 Z437 65),(R (R Z5599 u96 96) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1503,Z6920,Z1503,Z1503⟩,(R (R Z2695 u84 84) u120 120),(R Z4330 u100 100)⟩,⟨⟨(R u15 Z732 15),(R Z5784 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1873,(R Z7201 u82 82),Z1873,Z1873⟩,(R Z3016 u106 106),(R Z4858 u96 96)⟩,⟨⟨Z1037,(R Z6182 u82 82),Z1037,Z1037⟩,⟨(R Z2236 u108 108),(R Z7642 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3250 127),(R (R Z5015 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5418,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1376,(R Z6755 u82 82),Z1376,Z1376⟩,(R u49 Z2518 49),Z3756⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5669 u100 100) u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6984 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u118 Z2788 118),(R Z4470 u96 96)⟩,⟨⟨(R u15 Z760 15),Z5955,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1945 u40 40) u54 54),(R (R Z7245 u82 82) u94 94),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,(R u44 Z3091 44),(R Z4915 u76 76)⟩,⟨⟨(R u88 Z1105 88),(R Z6250 u94 94),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z7689 u94 94),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,(R u63 Z3272 63),(R Z5052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5137,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1259,(R Z6495 u94 94),Z1259,Z1259⟩,⟨Z2347,Z7765,Z2347,Z2347⟩,Z3452⟩,⟨⟨Z300,Z5519,Z300,Z300⟩,⟨Z1404,Z6825,Z1404,Z1404⟩,(R u49 Z2549 49),Z3874⟩,⟨⟨(R u79 Z647 79),(R (R Z5723 u96 96) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z7096 u94 94),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R (R Z2884 u24 24) u40 40),(R Z4710 u120 120)⟩,⟨⟨(R u20 Z875 20),(R Z6035 u82 82),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z2131 u106 106),Z7333,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3154 127),(R Z4973 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5159 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1293,Z6615,Z1293,Z1293⟩,Z2363,Z3566⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5555 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6873,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u113 Z2624 113),(R Z4100 u76 76)⟩,⟨⟨Z708,(R Z5762 u100 100),Z708,Z708⟩,⟨(R Z1815 u100 100),Z7171,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u42 Z2982 42),Z4754⟩,⟨⟨(R u20 Z974 20),(R Z6102 u82 82),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z7450,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,Z3215,(R (R Z4993 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5368 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1314,Z6728,Z1314,Z1314⟩,(R u63 (R u15 Z2417 15) 63),Z3663⟩,⟨⟨(R u65 Z447 65),(R (R Z5614 u100 100) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,Z6934,Z1507,Z1507⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),(R Z4358 u120 120)⟩,⟨⟨(R u79 Z742 79),(R Z5788 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,(R Z7223 u82 82),Z1896,Z1896⟩,(R u127 Z3049 127),(R Z4863 u100 100)⟩,⟨⟨Z1057,(R Z6194 u82 82),Z1057,Z1057⟩,⟨Z2241,Z7648,Z2241,Z2241⟩,(R u127 Z3256 127),(R (R Z5019 u76 76) u100 100)⟩⟩,⟨⟨⟨Z244,(R Z5443 u96 96),Z244,Z244⟩,⟨Z1383,(R Z6763 u82 82),Z1383,Z1383⟩,(R u113 Z2527 113),Z3762⟩,⟨⟨(R u15 Z518 15),Z5704,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1618,Z6992,Z1618,Z1618⟩,(R (R u118 (R Z2802 u102 102) 118) u120 120),Z4498⟩,⟨⟨(R u15 Z764 15),Z5966,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2002 u40 40),(R Z7251 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3108,(R Z4920 u76 76)⟩,⟨⟨(R Z1151 u24 24),Z6278,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 Z2260 44),(R Z7696 u94 94),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u127 Z3293 127),(R Z5056 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5144 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1267,Z6535,Z1267,Z1267⟩,⟨Z2351,Z7837,Z2351,Z2351⟩,Z3491⟩,⟨⟨(R u79 Z328 79),(R (R Z5532 u96 96) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u20 Z1408 20),(R Z6830 u94 94),(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R u113 Z2569 113),Z3880⟩,⟨⟨(R u79 Z659 79),(R (R Z5747 u96 96) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z7109,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u49 Z2932 49),(R Z4738 u76 76)⟩,⟨⟨(R u20 Z922 20),Z6054,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z7347 u94 94),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,(R u127 Z3165 127),(R Z4978 u76 76)⟩⟩,⟨⟨⟨Z88,Z5179,Z88,Z88⟩,⟨Z1297,Z6662,Z1297,Z1297⟩,(R u42 Z2367 42),Z3615⟩,⟨⟨(R u88 Z393 88),Z5579,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1471,Z6889,Z1471,Z1471⟩,(R u113 Z2635 113),Z4130⟩,⟨⟨Z719,(R Z5774 u100 100),Z719,Z719⟩,⟨(R u44 Z1826 44),(R Z7184 u82 82),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2998,(R Z4815 u96 96)⟩,⟨⟨(R u20 Z984 20),Z6139,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u42 Z2153 42),(R Z7578 u94 94),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u63 Z3234 63),(R (R (R Z5003 u76 76) u96 96) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5379 u100 100) u120 120),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1330,Z6742,Z1330,Z1330⟩,(R u127 (R u79 Z2443 79) 127),Z3672⟩,⟨⟨Z459,(R (R Z5653 u96 96) u100 100),Z459,Z459⟩,⟨Z1513,Z6943,Z1513,Z1513⟩,(R u118 (R u113 Z2731 113) 118),(R Z4378 u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z5804 u102 102) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R Z7229 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3057 127),(R Z4867 u100 100)⟩,⟨⟨Z1072,(R Z6210 u82 82),Z1072,Z1072⟩,⟨(R u44 (R u42 Z2246 42) 44),Z7663,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,(R u127 Z3263 127),(R (R Z5024 u76 76) u102 102)⟩⟩,⟨⟨⟨Z263,(R Z5463 u96 96),Z263,Z263⟩,⟨Z1392,Z6776,Z1392,Z1392⟩,(R u113 Z2531 113),Z3774⟩,⟨⟨(R u79 Z556 79),(R (R Z5709 u96 96) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1631 u24 24),Z7006,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u63 Z2814 63),(R Z4534 u96 96)⟩,⟨⟨(R u15 Z768 15),(R Z5986 u94 94),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2009 104),(R Z7262 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3118 u108 108),(R Z4948 u76 76)⟩,⟨⟨(R u88 Z1159 88),Z6311,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2318,(R Z7720 u94 94),Z2318,Z2318⟩,Z3318,(R Z5104 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5148 u100 100) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1285,Z6555,Z1285,Z1285⟩,(R u42 Z2355 42),Z3517⟩,⟨⟨(R u79 Z340 79),(R (R Z5542 u100 100) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1412 20),Z6839,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u113 Z2575 113),(R Z4062 u76 76)⟩,⟨⟨Z688,(R Z5752 u96 96),Z688,Z688⟩,⟨Z1788,(R Z7118 u94 94),Z1788,Z1788⟩,(R u113 Z2947 113),(R (R Z4742 u76 76) u102 102)⟩,⟨⟨Z963,Z6067,Z963,Z963⟩,⟨(R u42 Z2141 42),Z7361,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R Z3198 u54 54),(R (R Z4982 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5189,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1301,Z6713,Z1301,Z1301⟩,Z2378,Z3619⟩,⟨⟨(R u1 Z414 1),(R Z5584 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1497 u94 94),(R Z6907 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u20 Z2665 20),Z4314⟩,⟨⟨(R Z723 u94 94),(R Z5779 u100 100),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u44 Z1833 44),(R Z7192 u82 82),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z3012 u106 106),(R (R Z4849 u96 96) u100 100)⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z6159,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2189,(R Z7587 u94 94),Z2189,Z2189⟩,(R u63 Z3244 63),(R (R Z5010 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5388 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,(R Z6748 u82 82),Z1369,Z1369⟩,(R Z2478 u40 40),Z3733⟩,⟨⟨(R u42 Z478 42),(R (R Z5660 u96 96) u120 120),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1519,Z6974,Z1519,Z1519⟩,(R u113 Z2739 113),Z4415⟩,⟨⟨(R u79 Z751 79),Z5858,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,(R Z7237 u82 82),Z1929,Z1929⟩,Z3068,(R Z4909 u76 76)⟩,⟨⟨Z1081,(R Z6231 u82 82),Z1081,Z1081⟩,⟨(R u44 Z2252 44),Z7677,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3268 63),(R (R Z5028 u76 76) u102 102)⟩⟩,⟨⟨⟨Z281,(R Z5472 u100 100),Z281,Z281⟩,⟨(R u20 Z1396 20),Z6790,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u113 Z2535 113),Z3829⟩,⟨⟨(R u44 Z581 44),(R (R (R Z5714 u96 96) u100 100) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7040 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2847 127),(R (R Z4554 u100 100) u102 102)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5994,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R Z7287 u82 82),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120)⟩,(R Z3122 u108 108),(R (R Z4957 u76 76) u102 102)⟩,⟨⟨(R u88 Z1211 88),Z6419,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2328,Z7737,Z2328,Z2328⟩,Z3375,(R Z5112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5134,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),Z6490,(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1234 u84 84) 88) u96 96) u120 120)⟩,⟨Z2343,Z7756,Z2343,Z2343⟩,Z3399⟩,⟨⟨(R Z296 u102 102),(R Z5510 u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1401,Z6820,Z1401,Z1401⟩,Z2541,Z3861⟩,⟨⟨(R u15 Z634 15),(R (R Z5720 u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z7057 u94 94),Z1712,Z1712⟩,(R (R Z2881 u24 24) u54 54),(R (R Z4610 u102 102) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6030,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u42 Z2084 42),(R Z7321 u94 94),(R u42 Z2084 42),(R u42 Z2084 42)⟩,(R u127 Z3151 127),(R (R Z4968 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5154 u100 100) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1290,Z6590,Z1290,Z1290⟩,(R u42 Z2360 42),Z3542⟩,⟨⟨Z353,(R Z5549 u100 100),Z353,Z353⟩,⟨(R (R Z1442 u84 84) u96 96),Z6853,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,(R u113 Z2621 113),(R (R Z4088 u76 76) u102 102)⟩,⟨⟨Z695,(R (R (R Z5758 u100 100) u102 102) u120 120),Z695,Z695⟩,⟨(R Z1812 u100 100),Z7159,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2958 113),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨Z969,Z6087,Z969,Z969⟩,⟨(R u42 Z2146 42),(R Z7440 u94 94),(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3209,(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1306,Z6721,Z1306,Z1306⟩,(R (R Z2399 u102 102) u106 106),Z3644⟩,⟨⟨(R u65 Z440 65),(R Z5606 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1504,(R Z6921 u94 94),Z1504,Z1504⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),(R Z4334 u102 102)⟩,⟨⟨(R u15 Z734 15),(R Z5785 u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1879,(R Z7215 u82 82),Z1879,Z1879⟩,(R Z3017 u106 106),(R (R Z4859 u100 100) u102 102)⟩,⟨⟨Z1044,(R Z6186 u82 82),Z1044,Z1044⟩,⟨(R Z2237 u108 108),Z7643,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3252 127),(R (R Z5016 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5419,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1377,(R Z6758 u82 82),Z1377,Z1377⟩,(R u49 Z2524 49),Z3758⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5670 u100 100),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6988 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u118 Z2797 118),(R Z4478 u102 102)⟩,⟨⟨(R u15 Z761 15),Z5958,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z7247 u82 82) u94 94),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,Z3099,(R Z4917 u76 76)⟩,⟨⟨(R u118 (R u88 Z1106 88) 118),Z6254,(R u118 (R u88 Z1106 88) 118),(R u118 (R u88 Z1106 88) 118)⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z7691 u94 94),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,(R u63 Z3273 63),(R Z5053 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5138 u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1260,(R Z6503 u94 94),Z1260,Z1260⟩,⟨Z2348,Z7767,Z2348,Z2348⟩,Z3456⟩,⟨⟨(R u15 Z308 15),(R Z5522 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u20 Z1405 20),Z6826,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u49 Z2550 49),Z3875⟩,⟨⟨(R u79 Z648 79),(R (R Z5724 u96 96) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z7106,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R (R (R Z2885 u24 24) u40 40) u54 54),(R Z4733 u76 76)⟩,⟨⟨(R u20 Z879 20),Z6038,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2133 u106 106),Z7339,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3162 127),(R Z4975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5160 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1294,Z6618,Z1294,Z1294⟩,Z2364,Z3589⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5557 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1447,Z6878,Z1447,Z1447⟩,(R u113 Z2632 113),(R Z4106 u76 76)⟩,⟨⟨Z710,(R Z5763 u100 100),Z710,Z710⟩,⟨(R u44 Z1820 44),(R Z7176 u82 82),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u42 Z2984 42),(R Z4757 u96 96)⟩,⟨⟨(R u20 Z978 20),Z6106,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z7458,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,(R u118 Z3217 118),(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5369 u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1317,Z6736,Z1317,Z1317⟩,(R u63 (R u15 Z2420 15) 63),Z3665⟩,⟨⟨(R u65 Z449 65),(R Z5615 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1510,Z6936,Z1510,Z1510⟩,Z2700,Z4362⟩,⟨⟨(R u79 Z743 79),(R Z5792 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R Z7226 u82 82),Z1897,Z1897⟩,(R u127 Z3050 127),(R Z4864 u100 100)⟩,⟨⟨Z1058,(R Z6195 u82 82),Z1058,Z1058⟩,⟨(R u44 (R u42 Z2243 42) 44),Z7649,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,(R u127 Z3257 127),(R (R Z5020 u76 76) u100 100)⟩⟩,⟨⟨⟨Z247,(R (R Z5454 u96 96) u100 100),Z247,Z247⟩,⟨Z1388,Z6767,Z1388,Z1388⟩,(R u113 Z2528 113),Z3763⟩,⟨⟨(R u79 Z550 79),(R Z5706 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1628 u24 24),Z6995,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R Z4502 u120 120)⟩,⟨⟨(R u15 Z765 15),Z5970,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2004 104),(R Z7253 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3110,(R (R Z4942 u76 76) u100 100)⟩,⟨⟨(R Z1153 u24 24),Z6282,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2261 44),(R Z7702 u94 94),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3296 127),(R Z5078 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5145 u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1273,Z6539,Z1273,Z1273⟩,⟨Z2352,Z7839,Z2352,Z2352⟩,Z3495⟩,⟨⟨(R u79 Z331 79),(R (R Z5533 u96 96) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1409 20),(R Z6835 u94 94),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u113 Z2570 113),Z3881⟩,⟨⟨(R u79 Z660 79),(R Z5749 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z7114,Z1765,Z1765⟩,(R u113 Z2940 113),(R Z4739 u76 76)⟩,⟨⟨(R u20 Z923 20),Z6055,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z7350 u94 94),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,(R u127 Z3166 127),(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5183,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1298,Z6670,Z1298,Z1298⟩,Z2368,Z3616⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5581 u120 120),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1494 u94 94),(R Z6901 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2636 113),Z4142⟩,⟨⟨(R Z720 u94 94),(R Z5775 u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u44 Z1827 44),(R Z7185 u82 82),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3002,Z4824⟩,⟨⟨(R u20 Z985 20),Z6147,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u42 Z2154 42),(R Z7580 u94 94),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u63 Z3235 63),(R (R Z5006 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5380 u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6744,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u127 (R u79 Z2446 79) 127),Z3677⟩,⟨⟨Z471,(R (R Z5654 u96 96) u102 102),Z471,Z471⟩,⟨Z1514,(R Z6960 u94 94),Z1514,Z1514⟩,(R u118 (R u113 Z2732 113) 118),(R Z4386 u102 102)⟩,⟨⟨(R u79 Z748 79),(R Z5807 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R Z7232 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3061 127),(R Z4905 u76 76)⟩,⟨⟨Z1074,(R Z6218 u82 82),Z1074,Z1074⟩,⟨(R u44 Z2247 44),Z7664,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3264,(R (R Z5025 u76 76) u102 102)⟩⟩,⟨⟨⟨Z267,(R (R Z5464 u100 100) u102 102),Z267,Z267⟩,⟨Z1393,Z6781,Z1393,Z1393⟩,(R u113 Z2532 113),Z3826⟩,⟨⟨(R u79 Z557 79),(R (R Z5711 u96 96) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7013,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2815 63),(R Z4538 u96 96)⟩,⟨⟨(R u79 Z786 79),(R Z5987 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2010 104),(R Z7268 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3119,(R (R Z4949 u76 76) u120 120)⟩,⟨⟨(R u88 Z1161 88),Z6319,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2319,(R Z7729 u94 94),Z2319,Z2319⟩,Z3320,(R Z5105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5149 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1286,Z6558,Z1286,Z1286⟩,Z2356,Z3521⟩,⟨⟨(R u79 Z341 79),(R Z5545 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,Z6842,Z1413,Z1413⟩,Z2594,(R Z4066 u76 76)⟩,⟨⟨Z689,(R (R Z5753 u100 100) u102 102),Z689,Z689⟩,⟨Z1789,(R Z7127 u94 94),Z1789,Z1789⟩,(R u113 Z2952 113),(R Z4743 u76 76)⟩,⟨⟨(R Z964 u84 84),Z6071,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2142 42),Z7387,(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R Z3199 u54 54),(R Z4985 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5191 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1302,(R Z6714 u82 82),Z1302,Z1302⟩,Z2384,Z3620⟩,⟨⟨(R u1 Z415 1),Z5586,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1499,(R Z6909 u82 82),Z1499,Z1499⟩,(R u20 Z2666 20),Z4318⟩,⟨⟨(R u15 Z726 15),(R (R Z5780 u100 100) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1834,(R Z7196 u82 82),Z1834,Z1834⟩,Z3013,(R (R Z4850 u96 96) u102 102)⟩,⟨⟨(R (R u20 Z996 20) u24 24),Z6166,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u44 Z2191 44),Z7629,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3247 63),(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5404,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,(R Z6752 u82 82),Z1370,Z1370⟩,(R u104 Z2494 104),Z3735⟩,⟨⟨Z480,(R Z5661 u96 96),Z480,Z480⟩,⟨Z1520,Z6978,Z1520,Z1520⟩,(R u113 Z2743 113),(R Z4426 u96 96)⟩,⟨⟨(R u79 Z752 79),Z5865,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1931,(R (R Z7238 u82 82) u94 94),Z1931,Z1931⟩,(R u44 Z3085 44),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z1082,Z6234,Z1082,Z1082⟩,⟨(R u44 (R u42 Z2253 42) 44),Z7682,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,(R u63 Z3269 63),(R Z5043 u76 76)⟩⟩,⟨⟨⟨Z284,(R Z5473 u102 102),Z284,Z284⟩,⟨Z1397,Z6815,Z1397,Z1397⟩,(R u113 Z2536 113),Z3830⟩,⟨⟨(R u44 Z583 44),(R (R Z5715 u96 96) u100 100),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7041 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2849 127),(R Z4568 u100 100)⟩,⟨⟨Z811,Z5998,Z811,Z811⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R Z7289 u82 82),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,(R Z3123 u108 108),(R Z4964 u76 76)⟩,⟨⟨(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),Z6438,(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1230 u84 84) 88) u96 96) u120 120)⟩,⟨Z2330,Z7738,Z2330,Z2330⟩,Z3380,Z5113⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17272 ok17272)
