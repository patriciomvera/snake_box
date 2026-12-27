import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s23510 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927848737299611694) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 9298239979323086733370) (lf 31338833158153) (lf 31338833158153)) (node (lf 7584096337) (lf 891789696731316236) (lf 7584096337) (lf 7584096337)) (node (lf 14020088513050675347516) (lf 7969939289228668715050) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1138699) (lf 95660598820880) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 1098955282677751820) (lf 35737416622097) (lf 35737416622097)) (node (lf 8120901657) (lf 1062930883167944724) (lf 8120901657) (lf 8120901657)) (node (lf 3211559) (lf 7969840214434912895026) (lf 3211559) (lf 3211559))) (node (node (lf 10537312389) (lf 864776894657298456) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 8117197971152999383048) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 846770192460890148) (lf 1990851) (lf 1990851)) (node (lf 3408225) (lf 7969903274725300846660) (lf 3408225) (lf 3408225))) (node (node (lf 778255) (lf 8043708243428550230044) (lf 778255) (lf 778255)) (node (lf 5436399685) (lf 7969876220142187741192) (lf 5436399685) (lf 5436399685)) (node (lf 7449731119) (lf 118753162035236) (lf 7449731119) (lf 7449731119)) (lf 119859854393360))) (node (node (node (lf 1335435) (lf 1116999922186387510) (lf 1335435) (lf 1335435)) (node (lf 7181033515) (lf 8265105228598277226574) (lf 7181033515) (lf 7181033515)) (node (lf 14832836819) (lf 972854491232010252) (lf 14832836819) (lf 14832836819)) (node (lf 2072817) (lf 127550328602672) (lf 2072817) (lf 2072817))) (node (node (lf 10537246853) (lf 1134992876326060048) (lf 10537246853) (lf 10537246853)) (node (lf 12550856883) (lf 6375997488) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057755) (lf 891794094777827348) (lf 68725987057755) (lf 68725987057755)) (node (lf 3506487) (lf 945864778902454328) (lf 3506487) (lf 3506487))) (node (node (lf 84628054144109948558278664) (lf 1116988373152940056) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8389140541) (lf 909801896485879816) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 118753161773092) (lf 15638241477) (lf 15638241477)) (node (lf 3309933) (lf 972886377069412422) (lf 3309933) (lf 3309933))) (node (node (lf 4362346513) (lf 7600923341861002149928) (lf 4362346513) (lf 4362346513)) (node (lf 7047159889) (lf 1098953083654373384) (lf 7047159889) (lf 7047159889)) (node (lf 7986896979) (lf 6936741474914936373286) (lf 7986896979) (lf 7986896979)) (lf 117660831105048))) (node (node (node (lf 10000375941) (lf 981891934036115520) (lf 10000375941) (lf 10000375941)) (node (lf 4093992973) (lf 9150566962934502342742) (lf 4093992973) (lf 4093992973)) (node (lf 16443482309) (lf 7453376395475658784780) (lf 16443482309) (lf 16443482309)) (node (lf 3326211) (lf 1044942872669356080) (lf 3326211) (lf 3326211))) (node (node (lf 44532435656717) (lf 1135002771930857488) (lf 44532435656717) (lf 44532435656717)) (node (lf 134153036513428) (lf 909835982755938374) (lf 134153036513428) (lf 134153036513428)) (node (lf 2072797) (lf 972858889278521364) (lf 2072797) (lf 2072797)) (node (lf 3547567) (lf 1062964968028782648) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 981897974504865816) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 7231889363602151653384) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 115454224302116) (lf 7584161833) (lf 7584161833)) (node (lf 3449251) (lf 1062960569982255178) (lf 3449251) (lf 3449251))) (node (node (lf 10773348921001831055364) (lf 9298167911833444024360) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 8707529812508821061644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007283) (lf 7969939287029645459494) (lf 2007283) (lf 2007283)) (lf 878307490923020316))) (node (node (node (lf 7305658333200028598407) (lf 1080981571400237142) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 882780300131205128) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 8707836057283482812428) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 129749620490288) (lf 3391773) (lf 3391773))) (node (node (lf 14161191059) (lf 1080977167783411728) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 1098993765584724050) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 945837291111841812) (lf 942181) (lf 942181)) (node (lf 3260753) (lf 7969903270327254335548) (lf 3260753) (lf 3260753))) (node (node (lf 103914386186389) (lf 1135039055815114776) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 1098953083654111240) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 972885277557686308) (lf 7181262891) (lf 7181262891)) (node (lf 92369916026920) (lf 9003074072938827055186) (lf 92369916026920) (lf 92369916026920))) (node (node (lf 8486322021408760414342) (lf 9298239972726016966702) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137633420) (lf 6936723446222775697420) (lf 129757137633420) (lf 129757137633420)) (node (lf 13872496542763149099064) (lf 7231970447087142141994) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 864783498371137576)))) (node (node (node (node (lf 286739) (lf 1008913530592428078) (lf 286739) (lf 286739)) (node (lf 57728186064937) (lf 8855365002464456196160) (lf 57728186064937) (lf 57728186064937)) (node (lf 12396716473473078771728) (lf 972854491231944716) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980549869) (lf 8707908131370195288106) (lf 16980549869) (lf 16980549869))) (node (node (lf 10403029131) (lf 123151744958480) (lf 10403029131) (lf 10403029131)) (node (lf 3288670225) (lf 1062930883168428052) (lf 3288670225) (lf 3288670225)) (node (lf 16711950553) (lf 747678907372978196) (lf 16711950553) (lf 16711950553)) (node (lf 3424553) (lf 7969939293626715226162) (lf 3424553) (lf 3424553))) (node (node (lf 1237015) (lf 1116978477548142616) (lf 1237015) (lf 1237015)) (node (lf 103366643826858) (lf 666607514862911496) (lf 103366643826858) (lf 103366643826858)) (node (lf 1876069) (lf 972870983906312228) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 7969939303522319876164) (lf 3514795) (lf 3514795))) (node (node (lf 1319055) (lf 8855446047466539712540) (lf 1319055) (lf 1319055)) (node (lf 5973352519) (lf 7969885227341442498568) (lf 5973352519) (lf 5973352519)) (node (lf 62129454063665) (lf 134148203872292) (lf 62129454063665) (lf 62129454063665)) (lf 138549404860432))) (node (node (node (lf 1409359877) (lf 878307492936286266) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 8265123242996786741326) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832787653) (lf 1098955282677432332) (lf 14832787653) (lf 14832787653)) (node (lf 2040033) (lf 891816085010481200) (lf 2040033) (lf 2040033))) (node (node (lf 5301739535) (lf 927833887449874448) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 120952655151160) (lf 16308986035) (lf 16308986035)) (node (lf 1567320846489067610) (lf 972858889278455828) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3277113) (lf 1098987168514752568) (lf 3277113) (lf 3277113))) (node (node (lf 84628054252200188107194376) (lf 1008906378532012056) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115557187741) (lf 990866690986508296) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 134148203610148) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 7969939304621831503942) (lf 3482023) (lf 3482023))) (node (node (lf 15100813469) (lf 9150449844055423057960) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 8707854069482969071624) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 972868784883105830) (lf 16443662515) (lf 16443662515)) (lf 131954482479128))) (node (node (node (lf 1006706695) (lf 1135012670153392192) (lf 1006706695) (lf 1006706695)) (node (lf 3288637453) (lf 8855446081551400173658) (lf 3288637453) (lf 3288637453)) (node (lf 1098999269854691524) (lf 8117459182130410602508) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3293453) (lf 972886377069330480) (lf 3293453) (lf 3293453))) (node (node (lf 82209907356971112272592904) (lf 864793387331960848) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 1044943972181205062) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 7969840197942238478356) (lf 778331) (lf 778331)) (node (lf 3342661) (lf 1098997064119550008) (lf 3342661) (lf 3342661))) (node (node (lf 8043618171440365453450) (lf 1008923970718318616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 8707628889501600137224) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915945) (lf 129749620293668) (lf 136904835915945) (lf 136904835915945)) (node (lf 3219847) (lf 972892974139195472) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 7084369475098456277038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611403) (lf 846753699786424332) (lf 15906611403) (lf 15906611403)) (node (lf 2072821) (lf 882798990016774186) (lf 2072821) (lf 2072821)) (lf 981891931620196380))) (node (node (node (lf 13745036271621) (lf 1008926176385433690) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218744414351) (lf 1044909887320743944) (lf 96218744414351) (lf 96218744414351)) (node (lf 118761685827734) (lf 9003074034455920082956) (lf 118761685827734) (lf 118761685827734)) (node (lf 3359007) (lf 1062964968028782640) (lf 3359007) (lf 3359007))) (node (node (lf 14161436819) (lf 1008923970718318608) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 1098997064119607384) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 8117513229723985657876) (lf 1892581) (lf 1892581)) (node (lf 3293523) (lf 7969939299124273365052) (lf 3293523) (lf 3293523))) (node (node (lf 103914386137229) (lf 9150341751067296202780) (lf 103914386137229) (lf 103914386137229)) (node (lf 1876165) (lf 990866690986672136) (lf 1876165) (lf 1876165)) (node (lf 129758144315562) (lf 909835981346619428) (lf 129758144315562) (lf 129758144315562)) (lf 107212852920336)) (node (node (lf 31338833174565) (lf 9150449851752004452406) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 6936741460621285212172) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712016089) (lf 8117414162626811232298) (lf 16712016089) (lf 16712016089)) (lf 981877088682983464)))) (node (node (node (node (lf 1204357) (lf 1135002774548742190) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 8265123235300205346880) (lf 128104447402121) (lf 128104447402121)) (node (lf 12470512453668770955282) (lf 1098955282677366796) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1139544861982818492) (lf 103358120001584) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 11476885643) (lf 756690501989793808) (lf 11476885643) (lf 11476885643)) (node (lf 7583703057) (lf 115455096930340) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825608357357961242) (lf 6936741465019331723284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3506479) (lf 945859281344233528) (lf 3506479) (lf 3506479))) (node (node (lf 14429642899) (lf 927833887449874456) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8707529810309797806088) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 97859890708516) (lf 7852630117) (lf 7852630117)) (node (lf 3228003) (lf 8707836088069808390212) (lf 3228003) (lf 3228003))) (node (node (lf 87971266216078) (lf 8855220874082240544808) (lf 87971266216078) (lf 87971266216078)) (node (lf 5973270537) (lf 909801896888844296) (lf 5973270537) (lf 5973270537)) (node (lf 13577312605488242360368) (lf 1044953867785797668) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 95668450738200))) (node (node (node (lf 2483134469) (lf 1008908582051905594) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 8855446074954330406990) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161584277) (lf 846753701128798220) (lf 14161584277) (lf 14161584277)) (node (lf 1843393) (lf 1044938474622779440) (lf 1843393) (lf 1843393))) (node (node (lf 11745222791) (lf 1116985074618007568) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 891820484734795844) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101305051) (lf 1098959680723877908) (lf 15101305051) (lf 15101305051)) (node (lf 3506491) (lf 1062960569982206008) (lf 3506491) (lf 3506491))) (node (node (lf 3959644179) (lf 927847081589604376) (lf 3959644179) (lf 3959644179)) (node (lf 12953559197) (lf 747672308155727880) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 97861903990820) (lf 6912794663) (lf 6912794663)) (node (lf 3228021) (lf 8560262136579375169606) (lf 3228021) (lf 3228021))) (node (node (lf 319523) (lf 9298086847040151207976) (lf 319523) (lf 319523)) (node (lf 12175328519691862294538) (lf 666609713886167052) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867123) (lf 972868784883171366) (lf 68727597867123) (lf 68727597867123)) (lf 756694358065217564))) (node (node (node (lf 10134560903) (lf 1008919577168183374) (lf 10134560903) (lf 10134560903)) (node (lf 7315267597) (lf 9298239996915272777818) (lf 7315267597) (lf 7315267597)) (node (lf 1098999269451923604) (lf 7969903243938975268876) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3522833) (lf 111056043720752) (lf 3522833) (lf 3522833))) (node (node (lf 1543675923) (lf 963875879145439248) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 972888576562495562) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555800657) (lf 8707745989688981749780) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162443) (lf 7305793462074738245692) (lf 3162443) (lf 3162443))) (node (node (lf 51131384569877) (lf 1008926169741606936) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953551008) (lf 891787497708060680) (lf 12953551008) (lf 12953551008)) (node (lf 1117024664621465828) (lf 103359462211620) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506557) (lf 1044953867785797712) (lf 3506557) (lf 3506557))) (node (node (lf 127005338443943) (lf 8265006131814288850990) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832672909) (lf 76971182948364) (lf 14832672909) (lf 14832672909)) (node (lf 66528306077785) (lf 990885382684278826) (lf 66528306077785) (lf 66528306077785)) (lf 1134996726765027356))) (node (node (node (lf 2751668233) (lf 1117015863829921888) (lf 2751668233) (lf 2751668233)) (node (lf 11745411214) (lf 765688908842614796) (lf 11745411214) (lf 11745411214)) (node (lf 66526963769431) (lf 81367618846740) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522847) (lf 1062968266563715120) (lf 3522847) (lf 3522847))) (node (node (lf 10182728842672787832836) (lf 1117012562409111568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 1099005860212703327) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876131) (lf 91262686642212) (lf 1876131) (lf 1876131)) (node (lf 3490139) (lf 8707836083671761879100) (lf 3490139) (lf 3490139))) (node (node (lf 8117414155484147122316) (lf 9150404801462079504412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023109831) (lf 7231970428395444469768) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 990900775847247908) (lf 16175177963) (lf 16175177963)) (lf 107214061027344)) (node (node (lf 26940786663433) (lf 9150593966940080570422) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893157006) (lf 7969759128750899150860) (lf 13893157006) (lf 13893157006)) (node (lf 8389615675) (lf 882798990822244394) (lf 8389615675) (lf 8389615675)) (lf 1134999476013858856)))) (node (node (node (node (lf 1204359) (lf 963877534855512118) (lf 1204359) (lf 1204359)) (node (lf 127554691580040) (lf 9150666030031676768320) (lf 127554691580040) (lf 127554691580040)) (node (lf 14698569875) (lf 891789696731381772) (lf 14698569875) (lf 14698569875)) (node (lf 974943) (lf 5369167920) (lf 974943) (lf 974943))) (node (node (lf 1155085) (lf 927827290380009488) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 1044928579018416170) (lf 62126769446929) (lf 62126769446929)) (node (lf 120960977617050) (lf 801722100888240148) (lf 120960977617050) (lf 120960977617050)) (node (lf 3309875) (lf 107757508788280) (lf 3309875) (lf 3309875))) (node (node (lf 31337759285257) (lf 1134999473395925016) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 74770549080072) (lf 4094124061) (lf 4094124061)) (node (lf 7852564517) (lf 108856349163556) (lf 7852564517) (lf 7852564517)) (node (lf 3211625) (lf 7748542346939895201862) (lf 3211625) (lf 3211625))) (node (node (lf 6509830173) (lf 8855256902879259574312) (lf 6509830173) (lf 6509830173)) (node (lf 5436383241) (lf 972852292208951304) (lf 5436383241) (lf 5436383241)) (node (lf 1990771) (lf 1062970465587003428) (lf 1990771) (lf 1990771)) (lf 107214866432024))) (node (node (node (lf 4630814725) (lf 1135014320964337722) (lf 4630814725) (lf 4630814725)) (node (lf 7315267627) (lf 9298239990318203011150) (lf 7315267627) (lf 7315267627)) (node (lf 14832836757) (lf 8560136003903971360780) (lf 14832836757) (lf 14832836757)) (node (lf 3219847) (lf 107757508788272) (lf 3219847) (lf 3219847))) (node (node (lf 9346855575561) (lf 864786790262095888) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443138197) (lf 990899676537126980) (lf 16443138197) (lf 16443138197)) (node (lf 14832853149) (lf 891794094777892884) (lf 14832853149) (lf 14832853149)) (node (lf 3440961) (lf 127550328799288) (lf 3440961) (lf 3440961))) (node (node (lf 10537361555) (lf 1080969471201902616) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 8707610875103090622472) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 107756703383588) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 8707908146763358076998) (lf 3252619) (lf 3252619))) (node (node (lf 1400995) (lf 8855419032465845207080) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 7305577262904345001996) (lf 13893197963) (lf 13893197963)) (node (lf 1675405039932162148) (lf 846767994779959334) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 878301993364799516))) (node (node (node (lf 13355835527) (lf 1135020368882270286) (lf 13355835527) (lf 13355835527)) (node (lf 7315365901) (lf 74773166325768) (lf 7315365901) (lf 7315365901)) (node (lf 65426915254355) (lf 1062926485121794060) (lf 65426915254355) (lf 65426915254355)) (node (lf 3293461) (lf 115454224498736) (lf 3293461) (lf 3293461))) (node (node (lf 5570453523) (lf 1135012667535654928) (lf 5570453523) (lf 5570453523)) (node (lf 12282380438) (lf 972892974609006674) (lf 12282380438) (lf 12282380438)) (node (lf 12986944728738332016672) (lf 8117459186528457113620) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342667) (lf 8707746011679214305340) (lf 3342667) (lf 3342667))) (node (node (lf 85837127663781805736280076) (lf 1080987063388209176) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 972852292208689160) (lf 614467) (lf 614467)) (node (lf 1117024664621465768) (lf 1062952873400696868) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408255) (lf 1098999263142838352) (lf 3408255) (lf 3408255))) (node (node (lf 127005875364007) (lf 8265105211006091182126) (lf 127005875364007) (lf 127005875364007)) (node (lf 120959836651660) (lf 1062926485121433612) (lf 120959836651660) (lf 120959836651660)) (node (lf 13872496543863466164312) (lf 6936777505910978658346) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 819747502097350696))) (node (node (node (lf 92368171745412) (lf 1135039060579942512) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288719377) (lf 76972189941772) (lf 3288719377) (lf 3288719377)) (node (lf 66526426882073) (lf 81369229459476) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260709) (lf 1062977062656868400) (lf 3260709) (lf 3260709))) (node (node (lf 1243008891927830532) (lf 1135030259721961488) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1531963) (lf 6272523563778688778248) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 1044926379994693668) (lf 1892515) (lf 1892515)) (node (lf 3277149) (lf 7748524331441874059332) (lf 3277149) (lf 3277149))) (node (node (lf 778273) (lf 7600923335263932383260) (lf 778273) (lf 778273)) (node (lf 963883583311200390) (lf 8560136001704948105224) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1135039063399416036) (lf 111056043720740) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 105564055535632)) (node (node (lf 57727112241161) (lf 8855301948771138011194) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 801717702841729036) (lf 5436465169) (lf 5436465169)) (node (lf 68727329366077) (lf 7969885246033140170794) (lf 68727329366077) (lf 68727329366077)) (lf 837765199141748782))))) (node (node (node (node (node (lf 155653) (lf 981880387217866798) (lf 155653) (lf 155653)) (node (lf 57728185999397) (lf 7896134310629814681664) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223377) (lf 909804095509233676) (lf 6510223377) (lf 6510223377)) (node (lf 14020088513050675216444) (lf 8560262121186212380714) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5033271307) (lf 100059182202896) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446959) (lf 909808494965243924) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101272279) (lf 1098959680723779604) (lf 15101272279) (lf 15101272279)) (node (lf 3260711) (lf 7748515314347014651954) (lf 3260711) (lf 3260711))) (node (node (lf 10537312389) (lf 963856087935844376) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648923) (lf 8707493781512778776584) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 882798990016725028) (lf 1990819) (lf 1990819)) (node (lf 3440993) (lf 972885277557784644) (lf 3440993) (lf 3440993))) (node (node (lf 86441664369572614215221262) (lf 8265105201110486532124) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5973270597) (lf 8560172030501967134728) (lf 5973270597) (lf 5973270597)) (node (lf 1974385) (lf 120952453726244) (lf 1974385) (lf 1974385)) (lf 123158389325840))) (node (node (node (lf 1597579) (lf 1135007172595253302) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 8855401038958056620110) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564352197) (lf 990868890009927692) (lf 14564352197) (lf 14564352197)) (node (lf 2072801) (lf 129749620293680) (lf 2072801) (lf 2072801))) (node (node (lf 85771370446980) (lf 783718697226534928) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282388627) (lf 118753631862832) (lf 12282388627) (lf 12282388627)) (node (lf 53332555816989) (lf 909808493555744788) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522871) (lf 972886377069330488) (lf 3522871) (lf 3522871))) (node (node (lf 84628054252200188107210772) (lf 837769590141796376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311901) (lf 74772159692808) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 120952453464100) (lf 16443613413) (lf 16443613413)) (node (lf 3342701) (lf 990900775847329862) (lf 3342701) (lf 3342701))) (node (node (lf 6509830161) (lf 7896071247040891846696) (lf 6509830161) (lf 6509830161)) (node (lf 5973352457) (lf 8560262102494514708488) (lf 5973352457) (lf 5973352457)) (node (lf 8255332403) (lf 7969759143044550311974) (lf 8255332403) (lf 8255332403)) (lf 119859854393368))) (node (node (node (lf 13221601413) (lf 1008913531800387648) (lf 13221601413) (lf 13221601413)) (node (lf 7315365931) (lf 9150593984532266614870) (lf 7315365931) (lf 7315365931)) (node (lf 14832672917) (lf 891789697402585100) (lf 14832672917) (lf 14832672917)) (node (lf 3350935) (lf 1062957271447273520) (lf 3350935) (lf 3350935))) (node (node (lf 44533509398541) (lf 864791188308672528) (lf 44533509398541) (lf 44533509398541)) (node (lf 16376021140) (lf 945864779774967878) (lf 16376021140) (lf 16376021140)) (node (lf 1810589) (lf 990873288056438804) (lf 1810589) (lf 1810589)) (node (lf 3178821) (lf 990910671452045368) (lf 3178821) (lf 3178821))) (node (node (lf 14698111123) (lf 1008919572671741976) (lf 14698111123) (lf 14698111123)) (node (lf 35738222010417) (lf 7305676339897124077576) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121032745) (lf 118753161838628) (lf 8121032745) (lf 8121032745)) (node (lf 3506553) (lf 1098989367538090058) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 9150666016837537234984) (lf 1368103) (lf 1368103)) (node (lf 14832722117) (lf 765688905285795852) (lf 14832722117) (lf 14832722117)) (node (lf 16980582645) (lf 9002983976757023670310) (lf 16980582645) (lf 16980582645)) (lf 927848736091652124))) (node (node (node (lf 1122313) (lf 1117010368419266646) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 945830694914506760) (lf 61026049777679) (lf 61026049777679)) (node (lf 118761685926086) (lf 9002983962463372509196) (lf 118761685926086) (lf 118761685926086)) (node (lf 3473693) (lf 134148203872304) (lf 3473693) (lf 3473693))) (node (node (lf 14161207443) (lf 1117005965339246608) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 990910671653404760) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 990873288056635412) (lf 942183) (lf 942183)) (node (lf 3162451) (lf 8117477222917199183932) (lf 3162451) (lf 3162451))) (node (node (lf 103914386186381) (lf 1135043453861691416) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 882780298319167496) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1044942872669356068) (lf 15906726091) (lf 15906726091)) (node (lf 107214597963811) (lf 8707854113463434182744) (lf 107214597963811) (lf 107214597963811))) (node (node (lf 8486322024707295297670) (lf 8043645207327418089526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 7969741114352389636108) (lf 1695823) (lf 1695823)) (node (lf 16712114409) (lf 7305757423382114566186) (lf 16712114409) (lf 16712114409)) (lf 927848736896958504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080959579020197934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 9298086860234290741312) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470512453668972421186) (lf 990868890009862156) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980484285) (lf 97860293378096) (lf 16980484285) (lf 16980484285))) (node (node (lf 11476770955) (lf 131948911722512) (lf 11476770955) (lf 11476770955)) (node (lf 7583703081) (lf 1098959680724262932) (lf 7583703081) (lf 7583703081)) (node (lf 136354476007638) (lf 7969741118750436147220) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162411) (lf 8117540267814424346674) (lf 3162411) (lf 3162411))) (node (node (lf 3691192343) (lf 1134992876326060056) (lf 3691192343) (lf 3691192343)) (node (lf 103366643826842) (lf 666607515399782408) (lf 103366643826842) (lf 103366643826842)) (node (lf 7852597349) (lf 990885382684229668) (lf 7852597349) (lf 7852597349)) (node (lf 3539297) (lf 8707809066472044118084) (lf 3539297) (lf 3539297))) (node (node (lf 1269911) (lf 9298239962830412316700) (lf 1269911) (lf 1269911)) (node (lf 7047094343) (lf 8117459179931387346952) (lf 7047094343) (lf 7047094343)) (node (lf 13577312605488510992464) (lf 972892974139195428) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 138551552344080))) (node (node (node (lf 2483101701) (lf 963877535123947578) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422562) (lf 8855419053356566134862) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443482323) (lf 7231970430594467725324) (lf 16443482323) (lf 16443482323)) (node (lf 2040001) (lf 103359462211632) (lf 2040001) (lf 2040001))) (node (node (lf 5301985295) (lf 963862685005709328) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 129749620613176) (lf 102816619585683) (lf 102816619585683)) (node (lf 1567305453124927516) (lf 990873288056373268) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3309881) (lf 111056043720760) (lf 3309881) (lf 3309881))) (node (node (lf 1269787) (lf 1080963973643681816) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 1044909887320260616) (lf 12685107357) (lf 12685107357)) (node (lf 7449944167) (lf 97860293378084) (lf 7449944167) (lf 7449944167)) (node (lf 3506545) (lf 8117513257211776352326) (lf 3506545) (lf 3506545))) (node (node (lf 123158188531868) (lf 9298023796645367906344) (lf 123158188531868) (lf 123158188531868)) (node (lf 12175328519692063694914) (lf 8707908112678497615880) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 1044926379994775590) (lf 16309182643) (lf 16309182643)) (lf 136350381572120))) (node (node (node (lf 2617319431) (lf 1135014321366990912) (lf 2617319431) (lf 2617319431)) (node (lf 7315267621) (lf 9150593986731289870426) (lf 7315267621) (lf 7315267621)) (node (lf 990910679371776148) (lf 8707754992490189996044) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3375377) (lf 1044943972181000240) (lf 3375377) (lf 3375377))) (node (node (lf 82209907429036952849072140) (lf 1080966172666970128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 1062958370959122502) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 8117414150532183326740) (lf 778327) (lf 778327)) (node (lf 3162439) (lf 1044956066809086008) (lf 3162439) (lf 3162439))) (node (node (lf 1286173) (lf 1080981565829988376) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779502624) (lf 74770549178376) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 132506789388457) (lf 134148203675684) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375485) (lf 990907372917112912) (lf 3375485) (lf 3375485))) (node (node (lf 88859811120682653817520134) (lf 8855256906177794457646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832722061) (lf 882782497342259212) (lf 14832722061) (lf 14832722061)) (node (lf 8121147479) (lf 891806189405732906) (lf 8121147479) (lf 8121147479)) (lf 1008913529384468508))) (node (node (node (lf 22541666230281) (lf 1117012567442522202) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218677297294) (lf 1062924286098661384) (lf 96218677297294) (lf 96218677297294)) (node (lf 118211594469526) (lf 747678904554389524) (lf 118211594469526) (lf 118211594469526)) (node (lf 3408159) (lf 1098993765584617520) (lf 3408159) (lf 3408159))) (node (node (lf 7748434236364146507923) (lf 1080981565829988368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 1044956066809110620) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925349) (lf 8707809040083765051412) (lf 1925349) (lf 1925349)) (node (lf 3342675) (lf 8117513251714218213436) (lf 3342675) (lf 3342675))) (node (node (lf 121508719730829) (lf 9297915703657241051164) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613957) (lf 1044909887320424456) (lf 1613957) (lf 1613957)) (node (lf 1941613) (lf 108857020432420) (lf 1941613) (lf 1941613)) (lf 92369915805712)) (node (node (lf 22542605918217) (lf 9298023804341949300790) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893189830) (lf 7231889365801174908940) (lf 13893189830) (lf 13893189830)) (node (lf 136905574121688) (lf 8560136020396645777450) (lf 136905574121688) (lf 136905574121688)) (lf 1008913530189774888)))) (node (node (node (node (lf 1335429) (lf 1135014320159031342) (lf 1335429) (lf 1335429)) (node (lf 11342758024) (lf 8855446067257749012544) (lf 11342758024) (lf 11342758024)) (node (lf 14698602707) (lf 7969795157547918180364) (lf 14698602707) (lf 14698602707)) (node (lf 1007735) (lf 107756703383600) (lf 1007735) (lf 1007735))) (node (node (lf 13624369291) (lf 783712100156669968) (lf 13624369291) (lf 13624369291)) (node (lf 35737416572945) (lf 118753631862820) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357895706) (lf 7969759133148945661972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162419) (lf 990895278289027128) (lf 3162419) (lf 3162419))) (node (node (lf 12282159239) (lf 1008898681950502936) (lf 12282159239) (lf 12282159239)) (node (lf 4362575931) (lf 747672307484622856) (lf 4362575931) (lf 4362575931)) (node (lf 7315693637) (lf 3758489636) (lf 7315693637) (lf 7315693637)) (node (lf 3260771) (lf 8707854102468317904964) (lf 3260771) (lf 3260771))) (node (node (lf 2214830105) (lf 7084369471799921393704) (lf 2214830105) (lf 2214830105)) (node (lf 7047012361) (lf 7748542312855034740744) (lf 7047012361) (lf 7047012361)) (node (lf 13577312604388730732592) (lf 1062968266563715108) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 107214061027352))) (node (node (node (lf 4630618117) (lf 1080971125435793466) (lf 4630618117) (lf 4630618117)) (node (lf 3288686629) (lf 9150593980134220103758) (lf 3288686629) (lf 3288686629)) (node (lf 16443400341) (lf 7748479264659274694668) (lf 16443400341) (lf 16443400341)) (node (lf 1135043461647171776) (lf 1062952873400696880) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 13892706439) (lf 1134999473395925008) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 909834883244310596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810651) (lf 7969795161945964691476) (lf 1810651) (lf 1810651)) (node (lf 3350935) (lf 115454224498744) (lf 3350935) (lf 3350935))) (node (node (lf 3959644171) (lf 963875879145439256) (lf 3959644171) (lf 3959644171)) (node (lf 16980123837) (lf 747672308692598792) (lf 16980123837) (lf 16980123837)) (node (lf 15638257863) (lf 972875381952888868) (lf 15638257863) (lf 15638257863)) (node (lf 3277173) (lf 8707836089169320017990) (lf 3277173) (lf 3277173))) (node (node (lf 352291) (lf 8265105207707556298792) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 666609714423037964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681444) (lf 990883183661088806) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878294296783290396))) (node (node (node (lf 11208302727) (lf 1008919579315667022) (lf 11208302727) (lf 11208302727)) (node (lf 4093943821) (lf 9298240000213807661152) (lf 4093943821) (lf 4093943821)) (node (lf 1098999269854576788) (lf 945832893065330700) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3178773) (lf 972888576092618800) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 1008911876090232848) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 990902975072010314) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600517712) (lf 891794095449096212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244363) (lf 882808886426894396) (lf 3244363) (lf 3244363))) (node (node (lf 51131384569869) (lf 1080983764853276696) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 909801896485978120) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063144) (lf 972880879511109668) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539325) (lf 1062968266563715152) (lf 3539325) (lf 3539325))) (node (node (lf 100616656707719) (lf 8855301942174068244526) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906414733) (lf 972854491231846412) (lf 15906414733) (lf 15906414733)) (node (lf 66528306077753) (lf 1044928579018031146) (lf 66528306077753) (lf 66528306077753)) (lf 1135014318951071772))) (node (node (node (lf 79790579942186610048679940) (lf 1117015865977405536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218677297294) (lf 882782499154460684) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332287348761) (lf 882786895388770324) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178789) (lf 1098997064119550000) (lf 3178789) (lf 3178789))) (node (node (lf 1243008891927830546) (lf 1135026961187029008) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11511308769138242404392) (lf 1099008059235991647) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1925351) (lf 91263223513124) (lf 1925351) (lf 1925351)) (node (lf 3178845) (lf 8707908141265799938108) (lf 3178845) (lf 3178845))) (node (node (lf 8117414157133615890572) (lf 7600896313666168111132) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 7305757404690416893960) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 1044943972181000228) (lf 16980484331) (lf 16980484331)) (lf 107214597963792)) (node (node (lf 57727649128487) (lf 9150666024534118629430) (lf 57727649128487) (lf 57727649128487)) (node (lf 113813011087502) (lf 8117333081340843999244) (lf 113813011087502) (lf 113813011087502)) (node (lf 8255135803) (lf 7969876238833885413418) (lf 8255135803) (lf 8255135803)) (lf 1135014319756378152)))) (node (node (node (node (lf 1335431) (lf 981891933365026870) (lf 1335431) (lf 1335431)) (node (lf 15570641032) (lf 9298239982621621616704) (lf 15570641032) (lf 15570641032)) (node (lf 133605361377491) (lf 909804095509299212) (lf 133605361377491) (lf 133605361377491)) (node (lf 909407) (lf 115454224302128) (lf 909407) (lf 909407))) (node (node (lf 1946296333) (lf 981870486713761808) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 4228317232) (lf 1466419) (lf 1466419)) (node (lf 120960977551514) (lf 81367618945044) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326259) (lf 972885277557686328) (lf 3326259) (lf 3326259))) (node (node (lf 48929945329673) (lf 864786790262095896) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107771) (lf 846751500763168776) (lf 8389107771) (lf 8389107771)) (node (lf 6778560549) (lf 111055640854564) (lf 6778560549) (lf 6778560549)) (node (lf 3178861) (lf 7969903275824812474438) (lf 3178861) (lf 3178861))) (node (node (lf 2214797329) (lf 9150404808059149271080) (lf 2214797329) (lf 2214797329)) (node (lf 7047159877) (lf 990866690986868744) (lf 7047159877) (lf 7047159877)) (node (lf 7986913395) (lf 1062977062656868388) (lf 7986913395) (lf 7986913395)) (lf 107215269134360))) (node (node (node (lf 9463472261) (lf 927848738507571264) (lf 9463472261) (lf 9463472261)) (node (lf 4093992997) (lf 9298276019115222040654) (lf 4093992997) (lf 4093992997)) (node (lf 16443449541) (lf 8707709956493916209164) (lf 16443449541) (lf 16443449541)) (node (lf 3285391) (lf 945863679390810160) (lf 3285391) (lf 3285391))) (node (node (lf 44531361898509) (lf 1008901980485435408) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443220117) (lf 1044942872669577284) (lf 16443220117) (lf 16443220117)) (node (lf 1843421) (lf 909808493555810324) (lf 1843421) (lf 1843421)) (node (lf 3473729) (lf 129749620490296) (lf 3473729) (lf 3473729))) (node (node (lf 10537361547) (lf 1116998268757737496) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 765686706665242632) (lf 516155) (lf 516155)) (node (lf 8121032805) (lf 108856349229092) (lf 8121032805) (lf 8121032805)) (node (lf 3375481) (lf 9003074066341757288518) (lf 3375481) (lf 3375481))) (node (node (lf 1466531) (lf 9150566937645734903848) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 666609716033650700) (lf 15772377291) (lf 15772377291)) (node (lf 1675407238955417700) (lf 7969840207837843128358) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 837759151358033948))) (node (node (node (lf 11208417415) (lf 981902379597906006) (lf 11208417415) (lf 11208417415)) (node (lf 11068532865974057385996) (lf 747672311309844488) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 103367511432038939215052822) (lf 1098955282677628940) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326229) (lf 118753162035248) (lf 3326229) (lf 3326229))) (node (node (lf 10134659219) (lf 963883575726948368) (lf 10134659219) (lf 10134659219)) (node (lf 12282282134) (lf 990907373118521426) (lf 12282282134) (lf 12282282134)) (node (lf 123709823844512) (lf 8707754996888236507156) (lf 123709823844512) (lf 123709823844512)) (node (lf 3359055) (lf 891816085681651772) (lf 3359055) (lf 3359055))) (node (node (lf 85837127663780156267462668) (lf 1117015860944044056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 990866690986606600) (lf 680003) (lf 680003)) (node (lf 1117024664621449384) (lf 891820483057057828) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506559) (lf 1099008059235991632) (lf 3506559) (lf 3506559))) (node (node (lf 6715398561535624495238) (lf 8265123225404600696878) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129755929673868) (lf 1098955282677268492) (lf 129755929673868) (lf 129755929673868)) (node (lf 13872496543863466164280) (lf 846770192461004842) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 878301994170105896))) (node (node (node (lf 92368171745412) (lf 1135043458626453624) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583703087) (lf 945832893937762316) (lf 7583703087) (lf 7583703087)) (node (lf 8120967257) (lf 945837291111481364) (lf 8120967257) (lf 8120967257)) (node (lf 3309861) (lf 1099005860212703280) (lf 3309861) (lf 3309861))) (node (node (lf 10537312403) (lf 1117024657037197328) (lf 10537312403) (lf 10537312403)) (node (lf 94902964506261946789871642) (lf 630578717843881992) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 1062940778772611108) (lf 1990891) (lf 1990891)) (node (lf 3293533) (lf 7969885260326791331908) (lf 3293533) (lf 3293533))) (node (node (lf 221207) (lf 8265006121918684200988) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 8707709954294892953608) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 972888576092618788) (lf 7584211023) (lf 7584211023)) (lf 107215269134352)) (node (node (lf 31339370061861) (lf 8265105217603160948794) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192783) (lf 76969572433932) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329235005) (lf 8560181056392919564330) (lf 68727329235005) (lf 68727329235005)) (lf 864786796906020910))))) (node (node (node (node (node (lf 155655) (lf 981891932828155950) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 8043708263219759530048) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 76971183046668) (lf 7583965201) (lf 7583965201)) (node (lf 14020088513050138345532) (lf 8707836073776157229098) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5033517067) (lf 105557411430416) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 945837291984273428) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711885015) (lf 747678905225494548) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 7969876243231931924530) (lf 3309863) (lf 3309863))) (node (node (lf 1286293) (lf 981870486713761816) (lf 1286293) (lf 1286293)) (node (lf 103916399583387) (lf 9002641686692668473352) (lf 103916399583387) (lf 103916399583387)) (node (lf 1597603) (lf 891806189405683748) (lf 1597603) (lf 1597603)) (node (lf 3473761) (lf 1044942872669454404) (lf 3473761) (lf 3473761))) (node (node (lf 1319067) (lf 8265123215508996046876) (lf 1319067) (lf 1319067)) (node (lf 7047012421) (lf 8707745983091911983112) (lf 7047012421) (lf 7047012421)) (node (lf 62129722695761) (lf 127550328799268) (lf 62129722695761) (lf 62129722695761)) (lf 131954482479120))) (node (node (node (lf 7158066364012550996100) (lf 1135014320695902262) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 9150548944137946316878) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443449555) (lf 1044912086343680012) (lf 16443449555) (lf 16443449555)) (node (lf 2072769) (lf 134148203675696) (lf 2072769) (lf 2072769))) (node (node (lf 1171471) (lf 819747494782369808) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 134148203995184) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605853) (lf 81369229557780) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178809) (lf 990900775847247928) (lf 3178809) (lf 3178809))) (node (node (lf 84628054252196339615170568) (lf 864791188308672536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389107741) (lf 945830694041714696) (lf 8389107741) (lf 8389107741)) (node (lf 15906676933) (lf 127550328537124) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1044943972181082182) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 8265006128515753967656) (lf 6510092321) (lf 6510092321)) (node (lf 7047094281) (lf 8707836055084459556872) (lf 7047094281) (lf 7047094281)) (node (lf 7718199347) (lf 91263223595046) (lf 7718199347) (lf 7718199347)) (lf 123156241842200))) (node (node (node (lf 13221666949) (lf 1080971125838446656) (lf 13221666949) (lf 13221666949)) (node (lf 7315218445) (lf 9298167937122211463254) (lf 7315218445) (lf 7315218445)) (node (lf 16443482261) (lf 7748524300655548481548) (lf 16443482261) (lf 16443482261)) (node (lf 3211529) (lf 1098986069003108400) (lf 3211529) (lf 3211529))) (node (node (lf 44533509398537) (lf 1080963973643681808) (lf 44533509398537) (lf 44533509398537)) (node (lf 134153036513428) (lf 972886377539240006) (lf 134153036513428) (lf 134153036513428)) (node (lf 16980353181) (lf 1062930883168108564) (lf 16980353181) (lf 16980353181)) (node (lf 3260741) (lf 1044953867785797688) (lf 3260741) (lf 3260741))) (node (node (lf 14698111115) (lf 1135020364117164056) (lf 14698111115) (lf 14698111115)) (node (lf 96716463925156082222497824) (lf 765686708812726280) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 108807751488355205487820840) (lf 120952453529636) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3539321) (lf 8707836091368343273546) (lf 3539321) (lf 3539321))) (node (node (lf 88858040197222780681601030) (lf 9298239969427482083368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906463941) (lf 76969035464716) (lf 15906463941) (lf 15906463941)) (node (lf 16712114405) (lf 93462246850602) (lf 16712114405) (lf 16712114405)) (lf 963877533110681628))) (node (node (node (lf 13745036271623) (lf 1135024766928781398) (lf 13745036271623) (lf 13745036271623)) (node (lf 91277957943850287122169870) (lf 972852292678778888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 972895731106496662) (lf 8707854071681992327180) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3490077) (lf 972892974139195440) (lf 3490077) (lf 3490077))) (node (node (lf 12013756563) (lf 1135020364117164048) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 1044953867785855064) (lf 31339772715033) (lf 31339772715033)) (node (lf 942187) (lf 1062930883168305172) (lf 942187) (lf 942187)) (node (lf 3227987) (lf 1044938474622943292) (lf 3227987) (lf 3227987))) (node (node (lf 88521223348365) (lf 7084306414808068325404) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 891787497708126216) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1062957271447273508) (lf 15906726059) (lf 15906726059)) (node (lf 13086425104) (lf 9003074076237361938520) (lf 13086425104) (lf 13086425104))) (node (node (lf 1384489) (lf 8265006136212335362102) (lf 1384489) (lf 1384489)) (node (lf 44535523139655) (lf 765688905688498188) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114393) (lf 846770193803214890) (lf 16712114393) (lf 16712114393)) (lf 963862690173468712)))) (node (node (node (node (lf 1106053) (lf 1080971124630487086) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 8043744292016778559552) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470404365078690807826) (lf 1044912086343614476) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104664527069) (lf 882803388063301680) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13624254603) (lf 136347495104528) (lf 13624254603) (lf 13624254603)) (node (lf 4362477585) (lf 107758515421220) (lf 4362477585) (lf 4362477585)) (node (lf 1794139) (lf 765693303735009300) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 882808885621522488) (lf 3391789) (lf 3391789))) (node (node (lf 5838675991) (lf 819747494782369816) (lf 5838675991) (lf 5838675991)) (node (lf 103366643761306) (lf 7453151213295266594824) (lf 103366643761306) (lf 103366643761306)) (node (lf 7047258181) (lf 1044928579017981988) (lf 7047258181) (lf 7047258181)) (node (lf 3162467) (lf 8117540277710028996676) (lf 3162467) (lf 3162467))) (node (node (lf 1269903) (lf 9298275991627431346204) (lf 1269903) (lf 1269903)) (node (lf 5436399625) (lf 8560181037701221892104) (lf 5436399625) (lf 5436399625)) (node (lf 13577312605488510992432) (lf 1062964968028782628) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 107212852920344))) (node (node (node (lf 4630585349) (lf 981886984287633466) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 9150566958536455831630) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832787605) (lf 7305757406889440149516) (lf 14832787605) (lf 14832787605)) (node (lf 1974497) (lf 972880879511109680) (lf 1974497) (lf 1974497))) (node (node (lf 11745222795) (lf 1008898681950502928) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 972880879981101116) (lf 133603213631667) (lf 133603213631667)) (node (lf 1567320846489067548) (lf 1044916484390125588) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3359035) (lf 972888576092618808) (lf 3359035) (lf 3359035))) (node (node (lf 3959660571) (lf 1116992771199516696) (lf 3959660571) (lf 3959660571)) (node (lf 16980091067) (lf 1062924286098178056) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 882803388063301668) (lf 7047274567) (lf 7047274567)) (node (lf 3539313) (lf 8707809067571555745862) (lf 3539313) (lf 3539313))) (node (node (lf 1335331) (lf 8265069178910537269288) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 666609713080860684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 134156727763122) (lf 1062940778772693030) (lf 134156727763122) (lf 134156727763122)) (lf 136352529055768))) (node (node (node (lf 4765048839) (lf 963883583041880142) (lf 4765048839) (lf 4765048839)) (node (lf 4094042125) (lf 9298167939321234718810) (lf 4094042125) (lf 4094042125)) (node (lf 1098999269854691476) (lf 9002902897670079692812) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3457297) (lf 1062958370958917680) (lf 3457297) (lf 3457297))) (node (node (lf 82209907429036952849072136) (lf 1135009369000722448) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855638) (lf 1098987168514957382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 8707709960891962720276) (lf 778319) (lf 778319)) (node (lf 3260743) (lf 1062970465587003448) (lf 3260743) (lf 3260743))) (node (node (lf 33537050976269) (lf 1117010363385823256) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238511067168) (lf 846751500763267080) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 136904835899561) (lf 882808885621522468) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391869) (lf 1062964968028782672) (lf 3391869) (lf 3391869))) (node (node (lf 100617059377319) (lf 8855274920576303972398) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463885) (lf 891789696731217932) (lf 15906463885) (lf 15906463885)) (node (lf 8121147447) (lf 93463857463338) (lf 8121147447) (lf 8121147447)) (lf 1080971123422527516))) (node (node (node (lf 1677860873) (lf 1135026965952036954) (lf 1677860873) (lf 1677860873)) (node (lf 11745444006) (lf 1098953083654496264) (lf 11745444006) (lf 11745444006)) (node (lf 1777753) (lf 765693303332306964) (lf 1777753) (lf 1777753)) (node (lf 3440927) (lf 990910671452045360) (lf 3440927) (lf 3440927))) (node (node (lf 1220629) (lf 1117010363385823248) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 1062970465587028060) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990885) (lf 8707836061681529323540) (lf 1990885) (lf 1990885)) (node (lf 3424599) (lf 8707809062073997606972) (lf 3424599) (lf 3424599))) (node (node (lf 8117288054694580748428) (lf 8855220867485170778140) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5839118407) (lf 1062924286098341896) (lf 5839118407) (lf 5839118407)) (node (lf 8389533805) (lf 945864778902454308) (lf 8389533805) (lf 8389533805)) (lf 107213658325008)) (node (node (lf 57727112241189) (lf 8265069186607118663734) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813011087502) (lf 7305676342096147333132) (lf 113813011087502) (lf 113813011087502)) (node (lf 8389615731) (lf 8707709972986590625834) (lf 8389615731) (lf 8389615731)) (lf 1080971124227833896)))) (node (node (node (node (lf 1597573) (lf 878307492667850806) (lf 1597573) (lf 1597573)) (node (lf 15570641062) (lf 9150593972437638709312) (lf 15570641062) (lf 15570641062)) (node (lf 16309215443) (lf 846753699786588172) (lf 16309215443) (lf 16309215443)) (node (lf 1007727) (lf 108856349229104) (lf 1007727) (lf 1007727))) (node (node (lf 13624500363) (lf 837755296490422288) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 129749620613156) (lf 62126769446953) (lf 62126769446953)) (node (lf 120960977617098) (lf 8117333085738890510356) (lf 120960977617098) (lf 120960977617098)) (node (lf 3195187) (lf 1062952873400696888) (lf 3195187) (lf 3195187))) (node (node (lf 14429642887) (lf 1080956277062172696) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 765686706262540296) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 103358119936036) (lf 7315693605) (lf 7315693605)) (node (lf 3309923) (lf 8707908145663846449220) (lf 3309923) (lf 3309923))) (node (node (lf 2214830097) (lf 7600878305864728363048) (lf 2214830097) (lf 2214830097)) (node (lf 5973352517) (lf 8117477194329896861704) (lf 5973352517) (lf 5973352517)) (node (lf 16175177961) (lf 1098997064119549988) (lf 16175177961) (lf 16175177961)) (lf 107214597963800))) (node (node (node (lf 2483200005) (lf 1116999922454822970) (lf 2483200005) (lf 2483200005)) (node (lf 4094042155) (lf 9298167932724164952142) (lf 4094042155) (lf 4094042155)) (node (lf 14832836805) (lf 7969840193544191967244) (lf 14832836805) (lf 14832836805)) (node (lf 3162371) (lf 1098981670956531760) (lf 3162371) (lf 3162371))) (node (node (lf 13892968591) (lf 819750793317302288) (lf 13892968591) (lf 13892968591)) (node (lf 12685041813) (lf 945863680263340100) (lf 12685041813) (lf 12685041813)) (node (lf 14832853149) (lf 8117369114535909539860) (lf 14832853149) (lf 14832853149)) (node (lf 3375425) (lf 118753162035256) (lf 3375425) (lf 3375425))) (node (node (lf 6107127819) (lf 981890277923356696) (lf 6107127819) (lf 6107127819)) (node (lf 16980091037) (lf 747672310303211528) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 1062947375842476068) (lf 15638257831) (lf 15638257831)) (node (lf 3309941) (lf 9002983994349209714758) (lf 3309941) (lf 3309941))) (node (node (lf 417827) (lf 8855401018067335692328) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 6936642381429482881036) (lf 14698537163) (lf 14698537163)) (node (lf 13724936103172250681444) (lf 1044926379994841126) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 783715955829489692))) (node (node (node (lf 13355786375) (lf 1080977173353726030) (lf 13355786375) (lf 13355786375)) (node (lf 7315365925) (lf 9298276037806919712880) (lf 7315365925) (lf 7315365925)) (node (lf 1761367) (lf 972854491232206860) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 1062960569982206000) (lf 3227925) (lf 3227925))) (node (node (lf 3422724115) (lf 1080969471201902608) (lf 3422724115) (lf 3422724115)) (node (lf 100617260679318) (lf 1062960569982378058) (lf 100617260679318) (lf 100617260679318)) (node (lf 12986944728738600517664) (lf 7748524305053594992660) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260747) (lf 8117450201319434911804) (lf 3260747) (lf 3260747))) (node (node (lf 85835946946058649289785356) (lf 1117012562409111576) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 565315) (lf 74772159791112) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 990895278289027108) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359103) (lf 1098997064119550032) (lf 3359103) (lf 3359103))) (node (node (lf 127005875314855) (lf 9150449847353957941294) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611341) (lf 990868890009763852) (lf 15906611341) (lf 15906611341)) (node (lf 66528305946681) (lf 1062942977795948586) (lf 66528305946681) (lf 66528305946681)) (lf 783718705078321192))) (node (node (node (lf 92368171745412) (lf 1135030264486920288) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288719401) (lf 891789698409218060) (lf 3288719401) (lf 3288719401)) (node (lf 8120901719) (lf 891794094777729044) (lf 8120901719) (lf 8120901719)) (node (lf 3195173) (lf 1062970465587003440) (lf 3195173) (lf 3195173))) (node (node (lf 1243006692703223812) (lf 1080987063388209168) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308765289750265880) (lf 5460866824533992112136) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990887) (lf 91264834125860) (lf 1990887) (lf 1990887)) (node (lf 3195229) (lf 9003074060844199149628) (lf 3195229) (lf 3195229))) (node (node (lf 270363) (lf 8264979100320919928860) (lf 270363) (lf 270363)) (node (lf 127007486173319) (lf 846751502105542664) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175177957) (lf 1062958370958917668) (lf 16175177957) (lf 16175177957)) (lf 102265520603152)) (node (node (lf 31338833174537) (lf 7600923351756606799930) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223439) (lf 8560054939110678544396) (lf 6510223439) (lf 6510223439)) (node (lf 2072701) (lf 8560172049193664806954) (lf 2072701) (lf 2072701)) (lf 819750800632234030)))) (node (node (node (node (lf 1597575) (lf 1008913531129298998) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 9298276011418640646208) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 76971183112204) (lf 133605092909203) (lf 133605092909203)) (node (lf 14093861976347205419070) (lf 118753161838640) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 9887580933094851559428) (lf 1008892084880637968) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920813158002606098) (lf 107758515421232) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410617757850) (lf 846758097833033748) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359031) (lf 909835981346619448) (lf 3359031) (lf 3359031))) (node (node (lf 48932092846101) (lf 1008901980485435416) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860061) (lf 882780298319003656) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 5369102372) (lf 15906709733) (lf 15906709733)) (node (lf 3244397) (lf 8707773038774536716358) (lf 3244397) (lf 3244397))) (node (node (lf 4362346521) (lf 9297978760649094119464) (lf 4362346521) (lf 4362346521)) (node (lf 5973254153) (lf 1044909887320621064) (lf 5973254153) (lf 5973254153)) (node (lf 7852679251) (lf 1099008059235991588) (lf 7852679251) (lf 7852679251)) (lf 113262784528408))) (node (node (node (lf 10000343173) (lf 963877535526600768) (lf 10000343173) (lf 10000343173)) (node (lf 2885984269) (lf 8265123247394833252438) (lf 2885984269) (lf 2885984269)) (node (lf 14564237461) (lf 7969876222341210996748) (lf 14564237461) (lf 14564237461)) (node (lf 3293443) (lf 972885277557686320) (lf 3293443) (lf 3293443))) (node (node (lf 26939175837705) (lf 1080959575597105168) (lf 26939175837705) (lf 26939175837705)) (node (lf 12617924756) (lf 1062957271447494724) (lf 12617924756) (lf 12617924756)) (node (lf 16980386013) (lf 81369229623316) (lf 16980386013) (lf 16980386013)) (node (lf 3506497) (lf 134148203872312) (lf 3506497) (lf 3506497))) (node (node (lf 12550643867) (lf 1135012667535654936) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 765686707202113544) (lf 516151) (lf 516151)) (node (lf 8121098345) (lf 111055640920100) (lf 8121098345) (lf 8121098345)) (node (lf 3408249) (lf 945866977925791818) (lf 3408249) (lf 3408249))) (node (node (lf 2751766533) (lf 8855446054063609479208) (lf 2751766533) (lf 2751766533)) (node (lf 14698504331) (lf 7748299120674179547148) (lf 14698504331) (lf 14698504331)) (node (lf 1675407239156768868) (lf 8707709970787567370278) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 878304192388087836))) (node (node (node (lf 13355901063) (lf 1008923975214694486) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 765686709819359240) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 7969939272735994298380) (lf 119311441748167) (lf 119311441748167)) (node (lf 3424537) (lf 120952453726256) (lf 3424537) (lf 3424537))) (node (node (lf 10403094675) (lf 981897974504865808) (lf 10403094675) (lf 10403094675)) (node (lf 100617260679318) (lf 1044950569250971730) (lf 100617260679318) (lf 100617260679318)) (node (lf 843877) (lf 9002902902068126203924) (lf 843877) (lf 843877)) (node (lf 3457359) (lf 8117459208518689669180) (lf 3457359) (lf 3457359))) (node (node (lf 85837127663781805736230924) (lf 1135030259721961496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1044909887320358920) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 107757508788260) (lf 1925227) (lf 1925227)) (node (lf 3539327) (lf 8560262143176444936274) (lf 3539327) (lf 3539327))) (node (node (lf 8486322024707362447522) (lf 8855446057362144362542) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129757137682572) (lf 747674507178983436) (lf 129757137682572) (lf 129757137682572)) (node (lf 13872496543863466033208) (lf 972870983906426922) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 837761900606865448))) (node (node (node (lf 11275411590) (lf 85763786211344) (lf 11275411590) (lf 11275411590)) (node (lf 35737416622121) (lf 972854491702034444) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510288921) (lf 972858889278357524) (lf 6510288921) (lf 6510288921)) (node (lf 3326245) (lf 1099008059235991600) (lf 3326245) (lf 3326245))) (node (node (lf 10537312403) (lf 1135039055815114768) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 630578718380752904) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 93461709930532) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 8855301932278463594524) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 7305793433487435923464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1062960569982205988) (lf 7584210991) (lf 7584210991)) (lf 113262784528400)) (node (node (lf 26940786647049) (lf 8265123232001670463546) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412305) (lf 846753699786522636) (lf 53331750412305) (lf 53331750412305)) (node (lf 68726792364093) (lf 8707755008982864412714) (lf 68726792364093) (lf 68726792364093)) (lf 878307492130979886))))) (node (node (node (node (node (lf 155659) (lf 1008901984982138926) (lf 155659) (lf 155659)) (node (lf 31339370061833) (lf 8265069192104676802624) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192721) (lf 945832893065068556) (lf 62128917192721) (lf 62128917192721)) (node (lf 14020088509751603462204) (lf 8707854088174666743850) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 9597722763) (lf 117653515730960) (lf 9597722763) (lf 9597722763)) (node (lf 4362477609) (lf 972858889748545556) (lf 4362477609) (lf 4362477609)) (node (lf 136904298930391) (lf 747678905762365460) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326247) (lf 8707746006181656166450) (lf 3326247) (lf 3326247))) (node (node (lf 1220741) (lf 1008892084880637976) (lf 1220741) (lf 1220741)) (node (lf 846779546229620890) (lf 666607514057605128) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8929278100447367282850) (lf 93463857414180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490145) (lf 1062957271447371844) (lf 3490145) (lf 3490145))) (node (node (lf 1319063) (lf 8855419025868775440412) (lf 1319063) (lf 1319063)) (node (lf 4765294601) (lf 891787498379329544) (lf 4765294601) (lf 4765294601)) (node (lf 62129722499121) (lf 129749620490276) (lf 62129722499121) (lf 62129722499121)) (lf 136352529055760))) (node (node (node (lf 1089541) (lf 864793393975787578) (lf 1089541) (lf 1089541)) (node (lf 129205167022219) (lf 9298122896727891165262) (lf 129205167022219) (lf 129205167022219)) (node (lf 14564352149) (lf 1062926485121597452) (lf 14564352149) (lf 14564352149)) (node (lf 2040049) (lf 882808885621522480) (lf 2040049) (lf 2040049))) (node (node (lf 3154255887) (lf 864783491727163408) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 1098976173398679602) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057693) (lf 945837291111579668) (lf 68725987057693) (lf 68725987057693)) (node (lf 3211577) (lf 1062958370958917688) (lf 3211577) (lf 3211577))) (node (node (lf 84628054252200188107210760) (lf 981884780365135896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559227) (lf 972852292208590856) (lf 12953559227) (lf 12953559227)) (node (lf 16443547845) (lf 129749620228132) (lf 16443547845) (lf 16443547845)) (node (lf 3457393) (lf 1062958370958999622) (lf 3457393) (lf 3457393))) (node (node (lf 12953329821) (lf 8855301938875533361192) (lf 12953329821) (lf 12953329821)) (node (lf 7047159817) (lf 8560280116893024223240) (lf 7047159817) (lf 7047159817)) (node (lf 16443662547) (lf 91264834207782) (lf 16443662547) (lf 16443662547)) (lf 123158389325848))) (node (node (node (lf 882786900221427845) (lf 1116999922857476160) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 4094042149) (lf 9298239994716249522262) (lf 4094042149) (lf 4094042149)) (node (lf 16443285653) (lf 7969885229540465754124) (lf 16443285653) (lf 16443285653)) (node (lf 3178765) (lf 108857020432432) (lf 3178765) (lf 3178765))) (node (node (lf 82208726765350394861289480) (lf 1116992771199516688) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16376103060) (lf 990900776048754758) (lf 16376103060) (lf 16376103060)) (node (lf 794719) (lf 1098959680723943444) (lf 794719) (lf 794719)) (node (lf 3293509) (lf 1062968266563715128) (lf 3293509) (lf 3293509))) (node (node (lf 14698373275) (lf 981902372551442456) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568176) (lf 8560054936911655288840) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 132506789404841) (lf 127550328602660) (lf 132506789404841) (lf 132506789404841)) (node (lf 3187075) (lf 9002983996548232970314) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120685952419553314) (lf 9298275998224501112872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13624713357) (lf 76969572335628) (lf 13624713357) (lf 13624713357)) (node (lf 2040053) (lf 846770192460939306) (lf 2040053) (lf 2040053)) (lf 981874339434151964))) (node (node (node (lf 1677795335) (lf 1008926174237950042) (lf 1677795335) (lf 1677795335)) (node (lf 91277957943850287122137102) (lf 990866691188293640) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118761685926038) (lf 8707908114877520871436) (lf 118761685926038) (lf 118761685926038)) (node (lf 3522845) (lf 990907372917112880) (lf 3522845) (lf 3522845))) (node (node (lf 14161240211) (lf 981902372551442448) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 1062968266563772504) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 1098959680724140052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277139) (lf 1062952873400860732) (lf 3277139) (lf 3277139))) (node (node (lf 103914654638221) (lf 8855193845887406506012) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221259480481796) (lf 74772159856648) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 1098986069003108388) (lf 15772246187) (lf 15772246187)) (lf 89620666875920)) (node (node (lf 26940786663461) (lf 8855301946572114755638) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 765688906225369100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905641238745) (lf 7969840210036866383914) (lf 136905641238745) (lf 136905641238745)) (lf 963877533915988008)))) (node (node (node (node (lf 1138821) (lf 1116988376039227438) (lf 1138821) (lf 1138821)) (node (lf 89464347826477860678565896) (lf 8265105220901695832128) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12470512451469747699730) (lf 1062926485121531916) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664527037) (lf 97861903990832) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11476787339) (lf 138546786795536) (lf 11476787339) (lf 11476787339)) (node (lf 7583834161) (lf 108858027065380) (lf 7583834161) (lf 7583834161)) (node (lf 51133398278219) (lf 765693304271880212) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359023) (lf 909830483788398648) (lf 3359023) (lf 3359023))) (node (node (lf 12282159251) (lf 864783491727163416) (lf 12282159251) (lf 12282159251)) (node (lf 102816283967642) (lf 666607517010395144) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047258149) (lf 1062942977795899428) (lf 7047258149) (lf 7047258149)) (node (lf 3195235) (lf 8560262135479863541828) (lf 3195235) (lf 3195235))) (node (node (lf 1237135) (lf 7084333443002902364200) (lf 1237135) (lf 1237135)) (node (lf 7047159879) (lf 8707754990291166740488) (lf 7047159879) (lf 7047159879)) (node (lf 13577312605488510795824) (lf 990910671452045348) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 92369915805720))) (node (node (node (lf 1409392645) (lf 981891933633462330) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 9298140911126400680014) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400389) (lf 7453331359479384997900) (lf 16443400389) (lf 16443400389)) (node (lf 1974465) (lf 990895278289027120) (lf 1974465) (lf 1974465))) (node (node (lf 13892706443) (lf 1080956277062172688) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 1098981670956818492) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101305051) (lf 1062930883168043028) (lf 15101305051) (lf 15101305051)) (node (lf 3391803) (lf 990902974870536248) (lf 3391803) (lf 3391803))) (node (node (lf 6107144219) (lf 864793387331960856) (lf 6107144219) (lf 6107144219)) (node (lf 139100906021021) (lf 1098953083654012936) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 891810587452260388) (lf 7047274535) (lf 7047274535)) (node (lf 3178869) (lf 9002956972751445442630) (lf 3178869) (lf 3178869))) (node (node (lf 303139) (lf 9150512894450206359592) (lf 303139) (lf 303139)) (node (lf 12175328513094792527882) (lf 6272559594774731063308) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 91264834273318) (lf 2007157) (lf 2007157)) (lf 138551552344088))) (node (node (node (lf 9597689991) (lf 981897981551394894) (lf 9597689991) (lf 9597689991)) (node (lf 7315365937) (lf 9150666044325327929434) (lf 7315365937) (lf 7315365937)) (node (lf 1098997070428668052) (lf 909804095912099852) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3490065) (lf 1098987168514752560) (lf 3490065) (lf 3490065))) (node (node (lf 82209907429036952849055752) (lf 927847081589604368) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730989123407757334) (lf 945866978798223434) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 7748515297854340235284) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 1099008059235991608) (lf 3342663) (lf 3342663))) (node (node (lf 51129237020685) (lf 1135024762163740696) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559201) (lf 882780298319101960) (lf 12953559201) (lf 12953559201)) (node (lf 136905372803241) (lf 891816085010481188) (lf 136905372803241) (lf 136905372803241)) (node (lf 3416479) (lf 990910671452045392) (lf 3416479) (lf 3416479))) (node (node (lf 96218610196615) (lf 7600923345159537033262) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611397) (lf 909804095509135372) (lf 15906611397) (lf 15906611397)) (node (lf 2039929) (lf 972870983906361386) (lf 2039929) (lf 2039929)) (lf 1116999920441557020))) (node (node (node (lf 2751602697) (lf 1080987068958376032) (lf 2751602697) (lf 2751602697)) (node (lf 11745443982) (lf 666609717040283660) (lf 11745443982) (lf 11745443982)) (node (lf 6510288983) (lf 81367081975828) (lf 6510288983) (lf 6510288983)) (node (lf 3490079) (lf 1044953867785797680) (lf 3490079) (lf 3490079))) (node (node (lf 15944596496403) (lf 1008926169741606928) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023577) (lf 1098999263142862940) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 8707908119275567382548) (lf 1876163) (lf 1876163)) (node (lf 3359067) (lf 8117540273311982485564) (lf 3359067) (lf 3359067))) (node (node (lf 8117414157133615939732) (lf 7084369465202851627036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 1098953083654176776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 972886377069330468) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 95668450738192)) (node (node (lf 31339370061863) (lf 8265123229802647207990) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893189774) (lf 765688907835981836) (lf 13893189774) (lf 13893189774)) (node (lf 8389615707) (lf 7305793452179133595690) (lf 8389615707) (lf 8389615707)) (lf 1116999921246863400)))) (node (node (node (node (lf 1138823) (lf 927848737836482614) (lf 1138823) (lf 1138823)) (node (lf 127554691580040) (lf 9298167925027583557696) (lf 127554691580040) (lf 127554691580040)) (node (lf 14430134419) (lf 882782497342423052) (lf 14430134419) (lf 14430134419)) (node (lf 1007711) (lf 111055640920112) (lf 1007711) (lf 1007711))) (node (node (lf 7453250302387237781643) (lf 864776894657298448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695639569) (lf 134148203995172) (lf 62125695639569) (lf 62125695639569)) (node (lf 990912328639266970) (lf 8707628896098669903892) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277107) (lf 891820483057057848) (lf 3277107) (lf 3277107))) (node (node (lf 14429905047) (lf 1116985074618007576) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 74770012209160) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 107756703318052) (lf 7852564549) (lf 7852564549)) (node (lf 3178857) (lf 9003074065242245660740) (lf 3178857) (lf 3178857))) (node (node (lf 4362346525) (lf 8264961092519480180776) (lf 4362346525) (lf 4362346525)) (node (lf 7047094341) (lf 945830694042075144) (lf 7047094341) (lf 7047094341)) (node (lf 16175169768) (lf 1044956066809085988) (lf 16175169768) (lf 16175169768)) (lf 102265520603160))) (node (node (node (lf 4630683653) (lf 1135009371618508858) (lf 4630683653) (lf 4630683653)) (node (lf 3288686605) (lf 9150666037728258162766) (lf 3288686605) (lf 3288686605)) (node (lf 16443482329) (lf 8117414146134136815628) (lf 16443482329) (lf 16443482329)) (node (lf 3187075) (lf 891820483057057840) (lf 3187075) (lf 3187075))) (node (node (lf 927837190347636870) (lf 837765192095219728) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16443220147) (lf 972885278027612228) (lf 16443220147) (lf 16443220147)) (node (lf 16980353243) (lf 846758097833099284) (lf 16980353243) (lf 16980353243)) (node (lf 3408193) (lf 120952453726264) (lf 3408193) (lf 3408193))) (node (node (lf 6107389979) (lf 1008911876090232856) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 8560036922513145774088) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 103358120001572) (lf 15503777959) (lf 15503777959)) (node (lf 3342709) (lf 8707854103567829532742) (lf 3342709) (lf 3342709))) (node (node (lf 1368227) (lf 8265123222106065813544) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 7231790286609372577804) (lf 15772278987) (lf 15772278987)) (node (lf 1675407239156768882) (lf 1062940778772758566) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 878297595318222876))) (node (node (node (lf 11208351879) (lf 1117005970372755534) (lf 11208351879) (lf 11208351879)) (node (lf 7315169293) (lf 666607518017028104) (lf 7315169293) (lf 7315169293)) (node (lf 48934106587207) (lf 990868890010124300) (lf 48934106587207) (lf 48934106587207)) (node (lf 3277077) (lf 1098989367538040880) (lf 3277077) (lf 3277077))) (node (node (lf 5570207763) (lf 1116998268757737488) (lf 5570207763) (lf 5570207763)) (node (lf 12282380454) (lf 1098989367538212938) (lf 12282380454) (lf 12282380454)) (node (lf 12986944728738600452128) (lf 7969885233938512265236) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293515) (lf 8560172059089269456956) (lf 3293515) (lf 3293515))) (node (node (lf 85837127663781805736280084) (lf 1135026961187029016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 945830694041813000) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 1044938474622779428) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3383707) (lf 1044956066809086032) (lf 3383707) (lf 3383707))) (node (node (lf 100617059360903) (lf 8265069182209072152622) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137682628) (lf 1044912086343516172) (lf 129757137682628) (lf 129757137682628)) (node (lf 66527500640313) (lf 1098971775351783466) (lf 66527500640313) (lf 66527500640313)) (lf 878297596123529256))) (node (node (node (lf 9195012228) (lf 1117024662070427760) (lf 9195012228) (lf 9195012228)) (node (lf 4362477615) (lf 909804096918732812) (lf 4362477615) (lf 4362477615)) (node (lf 5973401625) (lf 909808493555646484) (lf 5973401625) (lf 5973401625)) (node (lf 3227941) (lf 1098999263142838320) (lf 3227941) (lf 3227941))) (node (node (lf 1243008891726479364) (lf 1117015860944044048) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11511308769138242289688) (lf 630578717038575624) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1892547) (lf 972868784883023908) (lf 1892547) (lf 1892547)) (node (lf 3244381) (lf 891820483728162884) (lf 3244381) (lf 3244381))) (node (node (lf 270359) (lf 8855274910680699322396) (lf 270359) (lf 270359)) (node (lf 1035945575865442498) (lf 8117414143935113560072) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980517101) (lf 1098987168514752548) (lf 16980517101) (lf 16980517101)) (lf 107214866432016)) (node (node (lf 57728185999399) (lf 8265006138411358617658) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965263) (lf 8707628891700623392780) (lf 7583965263) (lf 7583965263)) (node (lf 68727329366109) (lf 891806190077001770) (lf 68727329366109) (lf 68727329366109)) (lf 878301994572759086)))) (node (node (node (node (lf 1204363) (lf 1080971125167358006) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 8043744299713359953998) (lf 3959808043) (lf 3959808043)) (node (lf 8929206034056095482002) (lf 945832893065134092) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072825) (lf 120952453529648) (lf 2072825) (lf 2072825))) (node (node (lf 10537246859) (lf 1080949679992307728) (lf 10537246859) (lf 10537246859)) (node (lf 11289920815357025861650) (lf 5369225264) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 882786895388868628) (lf 1810525) (lf 1810525)) (node (lf 3424567) (lf 108857020432440) (lf 3424567) (lf 3424567))) (node (node (lf 48932092846089) (lf 1080959575597105176) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 891787497707962376) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 115454224236580) (lf 16443580645) (lf 16443580645)) (node (lf 3260781) (lf 9002920943954426413126) (lf 3260781) (lf 3260781))) (node (node (lf 6509830169) (lf 8855274917277769089064) (lf 6509830169) (lf 6509830169)) (node (lf 7046995977) (lf 1062924286098538504) (lf 7046995977) (lf 7046995977)) (node (lf 7852679219) (lf 765703199339659302) (lf 7852679219) (lf 7852679219)) (lf 117658683621400))) (node (node (node (lf 13221568645) (lf 981890282822516800) (lf 13221568645) (lf 13221568645)) (node (lf 7315218469) (lf 8855419057754612645974) (lf 7315218469) (lf 7315218469)) (node (lf 16443449493) (lf 8707745985290935238668) (lf 16443449493) (lf 16443449493)) (node (lf 3318163) (lf 990899676335603760) (lf 3318163) (lf 3318163))) (node (node (lf 44531361882121) (lf 1116988373152940048) (lf 44531361882121) (lf 44531361882121)) (node (lf 16376103090) (lf 1098986069003329604) (lf 16376103090) (lf 16376103090)) (node (lf 15101304989) (lf 945837291111645204) (lf 15101304989) (lf 15101304989)) (node (lf 3522881) (lf 972892974139195448) (lf 3522881) (lf 3522881))) (node (node (lf 14698127515) (lf 963883575726948376) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 6936741458422261956616) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 5369167908) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424633) (lf 972888576092667978) (lf 3424633) (lf 3424633))) (node (node (lf 6778331173) (lf 9150593959243499175976) (lf 6778331173) (lf 6778331173)) (node (lf 129206509461643) (lf 7969660049559096819724) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712114419) (lf 7969876236634862157862) (lf 16712114419) (lf 16712114419)) (lf 864780749122306076))) (node (node (node (lf 13356032135) (lf 1008923977362178134) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 74773166424072) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748119) (lf 8117540246923703418892) (lf 119311441748119) (lf 119311441748119)) (node (lf 3490073) (lf 127550328799280) (lf 3490073) (lf 3490073))) (node (node (lf 12013707411) (lf 1008919572671741968) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 1062964968028889170) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 909808493958610964) (lf 876645) (lf 876645)) (node (lf 3211601) (lf 8707755018878469062716) (lf 3211601) (lf 3211601))) (node (node (lf 86322065875085) (lf 1117024657037197336) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1062924286098276360) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 945863679390810148) (lf 7315742795) (lf 7315742795)) (node (lf 107212852977692) (lf 8707836095766389784658) (lf 107212852977692) (lf 107212852977692))) (node (node (lf 8486285992611741450374) (lf 9150666020136072118318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970471896088716) (lf 747674507715854348) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13872496543862660726840) (lf 1062942977796014122) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 878304193193394216))) (node (node (node (lf 11275411588) (lf 92361661284368) (lf 11275411588) (lf 11275411588)) (node (lf 26941189333009) (lf 1062926485121916940) (lf 26941189333009) (lf 26941189333009)) (node (lf 66526963769369) (lf 990873288056274964) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162407) (lf 846774590507515954) (lf 3162407) (lf 3162407))) (node (node (lf 1220755) (lf 819740897712504856) (lf 1220755) (lf 1220755)) (node (lf 94905178124558541550600218) (lf 7748263089678137262088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 93462246801444) (lf 1925283) (lf 1925283)) (node (lf 3375457) (lf 8707755023276515573828) (lf 3375457) (lf 3375457))) (node (node (lf 778263) (lf 9150449837458353291292) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 882780299124572168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960495) (lf 115454224498724) (lf 7449960495) (lf 7449960495)) (lf 119857706909712)) (node (node (lf 57727649128485) (lf 8855419042361449857082) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 882782497342357516) (lf 62127843434513) (lf 62127843434513)) (node (lf 14020088513050675347548) (lf 1062942977796210730) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 927837191689322542))))))
set_option maxRecDepth 524288 in
private def p23510 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c35e4ff18e0e1caa328c65101993fa636d864a84cf16041334fdf8a4214cc2ab4fbd819a19442c84fb98dce1b127dac6e320013ec62f784909f5f18147d0c7330e013e66027805103213e2e31e866e9f0314742a94f6783061c4a328c6510e592c0e28e8fe88ebb02a4066475b9a2e145c6944759894e13523abc7270b1d1d5635682fc8e9f1ccc303474d80823ed23a4c4c71f411d1e00b8fb083b706dc0ed474188f23e6239cc2e916051ca62888fb88e1306547c046fd850e3fc2173c2551fbd0b7e17382de86cf0d541b346f1835e3ef21a6c03b1f5d099619c834c84470cfc13241b38366088a1d9c35907651b060d08f8a89af131c26b42cf867a0b3a0e5c1b10395071e0d881c6839306c40e441c583620712133c33f04cd0ebe1ac83ae85a30cf416841c1835e070214fc1b5053d103e19c8f6686930ce41a4434786720d1a1a2c33906890d6e1ad840e86df0d5c1b7440b86b6102a206c35b0819124e26484928cdb1b0433646bf8d821afa351c6c10d451946360865083071c240c146658e121992359c7090de1193e384864e8cbf1c2432f400b8d66002a33ec6b30cf91a6e359869a8c7b1bf431e46fb8dfa1bea324c6fd0c911ba637e86e88e4f1ca439346dd8e521b72376c7410dd91cce3a7874c8d5f1d3c357468d8e9e1a32388c7570e2119063ab86408ddf1d5c37746db8eae1b6a356c7570d591a763ab869c8e4b1c9439946f98e4a1be2354c7250d511bde39c86f68da71ce436946df8e921b7a353c7490d4d19c63a386708c6b1d1c31a46e38e8e1b8a30ec75d0c391c563ac861c8e271d6c30e47118eaa1872273c71309cd1c3e38884e68e1b1c3c27346718e1a139a337c71509cd060e33781828cdb19c40c146698cda060a320c6690305002e320800a8c7b18f400546358c6a002a17dc33b05f50bf619d82fc85ff0cec17f44918992124222dc4cb08b50f9e26683e6875b0d641d643b186b20ec21d5c359075510461ad841089a7131c2694fd7834a13524f4c1b913d13f262908fc89f97068c7e54fc78b563f1a7d3c3551f4d08a60dc8228845b06e4116422b837208aa1e0c361078107860db81e083c706dc0f1422f837208ba7bdc08f1ef5107e1b1841e86fb0d7c1be42b383760aca118c1b904610dee1af837a86ef0d7c1bb437986be0de21bfc35f06fd266e0dc8fd68a0b14144cd50018e5e16e27ffc7030cbb1d0432e4ffd843e33f20edc26f03b519ae33581828d131d04344469f8e821a7a7fdc5b91ff31b1c39a4ff78cb21cd21bfc05f0a6e0dfa7fac0b1015a00927f9c4f7003a077a26ac4c709a93fc6144828b11a93fbe0cb83151fdb04b40ab4feb8a3a155a333c6c10ccd3f960d28fe489b3131c26c49938a6a155a486c7030e7f1d0439f42e785ce264c48782e31219264e17782e913250b9e17882e705da24927f4c5350aa524b634986c285bf24b416f4fe786c60d742274fe5898e13547df8f8293d30d842b38506933713dc00e81e0925b24b417582e1133524b64d482e513d10b7e496891705be24ea7f1c015003a01d214ec1b505393f8614289d49fbf093c12c8bc49fbb1f8c3ce82eb10753f6e01e807a9fb30d7c299837a83bb06dc29a81dc9faf159c04a822e9fab069c1a84fd39fa62d2c05f8bfa9fa7030c0628afc991f326c5a5811b1c392cf659e8c8f023637727e8c03306cf144c1b346c78dfa1b1a32cc6fd0cb13f3e364865b8d66196a7c4c5371f113f362be833f050a029c132434b86720694190834a9f97131c20384d69f9314746b246938e8e1a4a7e3c0e9083d0b3619e82cc82e70ce40b942af804a043c15782d89f8b3e34012813903211a3e3ab868e9f871c04330c74f0cc1077e0db81de9f1306dc7c44fc1816a0fba7dfc6bd0e0f1c243834173834a0d3206dc04101b600920b8c171030a05ca7dec50f0381191633a87490c893eee2b784e50b753ee62fb85ba9f6f0d541b34fb58146057c0b281909f670e1474d4fb180a2013c0068faf060a064238ec7390e393ebe0b380a29f5b3b1c1258e1c8c7718ec39985ba9f57045c16c4fa9802e003c03b4fa78a2e00dc1b34fa581ae03da7d1c11708cd3e860cc818309aa19a43ab86fe9f3f0d6c2ce80d708213e7607b8f9b8cf2195e39286569f3304342e58f97824e3e562ef8f938cbe1c243a14b03867a042c2e682cf0bbe1a743ab873a81bb037412582491605037657b8251165901fe04580a280fb01fc006807c81b7037406d81908d0f090c68546438c861a1a368c72f0d971d1c36846378c6e1b2a38cc3d31b0d1a2e3a3868a8dcf18ec37346398c721c6234bc63b0d2d3e4636987390dc91a0634087490d291c6e36887470e351b5e3a486808c7f18fc36b467f8e8e19fa7c7c7050c9b1ca43264f8d82220454012410f8226043c0124f8b814e0a040664f8980be07827c3c3b507dd3e1635687570e953e0e19c834a9f03026c0634f7f97ee2f9412b8dd497ef092c124823317ed3df65e28d27048a33f27bdc1b704d208a27bccd931a4209445e94f779b3a34a41288bda9eeb095c1258c109ee706dc00e84f703c53dc60db84f5055a078a406c13d06150a0e14188450ef60a143fe428385062034140878485070a0c14c87709edf015c02d81909edb0a0c14c88be9ed70964127824317c93da6121824f04aa33f27b3c1a50691) (q (ReplayFast.packedGroup 6 0x45062e385eaa27b04bc89e513f8332055a89ec19902b144ee17182e112b505ce35f817292af00d44ab50f581ae43d289cc6e306b544de0b49060a26b014c03b4f9d806a3e740e0510b891e442c877513382d2417a887c693036a19c414f855d221d44c613781e2a25f43040e0512d8e3a15ba895c203038144a6045822ca133014c84c4a5194a2262a893c5f70b6544962ce85b894a329442518a52a247036414f466f8aca08ba004c48f06b243bc36a863f0dce19bc0048410a24315942bc511f891e43f24abc59d12ae3e9288ec59f0b751d0617887408003157c37286e70da61b141d8800106cd446e02586348c7718ec3625119812a159c1e05033802e028a7fbd0330c01255e7fb85ba83ab075428348ed91da44644a884a712ad446625184a512b9410e05590429fe3135c7f88590a017402c35d511781c2107a7e3c3631f8d445617480f4a22701541bc51118b96043417782650d721974376873f024e116e22d83930bbd42762f790348b47168c2f8829e920b0cb418548ed920a427448348e991d223b2887c2f9045d443602681c8a217139420851098602266a374d0fd0d331ba434c5107860208ba881c08322054416246840aa207157c1d751019f723eda879c6d70ce91a0633d86c70072146c7db44dd8d2619ca0e3d0f30ce6070427084dd053a1a040e350f38cfe1a4c87950ffa076190435a504f832e413a87ec0d90b4a104287dc6bf0e8943e6392871ea1ef03dc32b86c51f6d43d62478410a1e7071c271829ca19f00e486781c0a1e3174c2dc50cfa19e19ea877c083091e0ec24e9c279051a274a876c8d504ee22f2875c05320e143a608e80d701e9439e2f38550a1cb037c15950e3821a424c870cf930245437e364867d0de143762b38095046140fe81f86a0a1b714640e048e988f211fc47448ed91da223423988f69107220c1718884a1b31ba433d50d78a6e017c0f150d588ba434e02a837ca1a302142b083b0a19f1b1c7db45b58cf21c942da50cd81d216ac15950cb94320ba44f350c981ea3fdc2dc50c7811608a27cdc03501ea3e6c0e050c58b4a03641ad50c38b7243063928678a17f167c2dc50bd867617c438850bb8d3a1ad220ec4f506f6107285cc1b9036e09b220ec41d08d542de2f88604a16b169c16150b383120fba322c645038142c60a3849885fb04b42f882fca15f128426b504d83460ff482650ad8346100c26c5037864a087c81b50ab894e0562854cd5916f607f471950a78b5e0b12852c2011a49082e852820b1a8e07f4710420b8416081468950a596962dac0ff8b1881c7038c01246a38d461c2a151c10f004a0a8c16c40db811606e406d50a396da046c6625011833204bc251901109a9039e17480e6859f0ba408585cd059d4286850825704a23492850cc0d04962f5a7d9cfb317f6092c5e34fb384ae09446894c27984e09246a44f799b3639e41248c669293290c4ad84751291290e23b84811485253623e894c98c33de4630825704963022630ce7104923182762cec51f663a8a84fc11708d53ffe0cf8ffea13b1284485509b833e049a4a6c47b08de2532849c5cb0bb9039e085909281c7039c0718190a13300fc03d509784a2366284ac41308c5424e0cf847f1ffd27fe2f885ef13fd42465af83871c9928de09e819091c7238c1fc8405146d238e47d83f711c5423e09f83bb09353ef60368fbc8273130c081813900494146828822ca11b02d41f8508b9a2a2ff411e8dc6a03f0c4c10f901ea1131abc35b50878116411e2b2822c865f0cbc8235085834a3e0a841d07f210323dc1fc8a32a0ff100c1fa88e28ab70a2404d8bc48ab31564274855aa0fb3e3c065507b8162075c13850798076028a83bc41308cd41d60368126a0e717bc3025071807a01da36ec6dd0e0904e609c80fd02d941be08b84689f4313547d08602a0db01b45af506b9fea09c2834c36306c2125a833c0b504e14196209849708ce0ef47c650639f82266c82c45418af6192c32786db0e5615027d7c3b51f5d3fa67f480cc9f5f126c0c683ee8ccf199c0ac47578ada0a442038fcb1f5e1c1430a8756a0c3010403f505f8082028a82ec4131f45416e29b805f06f9416605a826ea0af018c0e185390431415601e8f990049031e32680c6a0a73e8426a50518ace0fba807c1a5201d413e7c181590cca1af2826c0a90195412e73082551a390bfe09682fea09304e409d802485ff0c7417f4fbd8216049a2a0c3e7071e1642037c54100de3ef2823c13d061941062be80a70dfe1c14347864d0e4e3f3482080caa08b087c6e350438b02088a820c2450b1d40fe38384d8a07b015403b503b86463e0a81cc4a709ad40de09682ff8be20bfa5f7c24917dd40d67c1860520671ccc35b5031839a0b6c0c78270a05f087c17f502d9f0e0ed405980af092e40ae20c8024a007400c2c74fff89b23ffc09341038142040c0b64faf9f5e3f2a814c06d08fa033c7c784d8a04f1a3c3255001869240040935025821e0b6a811c0ab07cd40865e88bef04663012809cf832026032a333c6670ea5407e09b85f305fd124e09b8492a03b14d40ef501ba0263e0a80cc53307d5405e0a3849aa02b065c7c150138c9e1af2808cfc302b1403e7c18fbf09ad403628f8556a0171c9c2c85009825a0562803c57b06da0f9a802c6bf0e59400e7f884d8a003) (ReplayFast.packedGroup 6 0x47ac45f828d13a947ae13c827711ad1d26251812f0e91471e25990b0a35b0d8c858886c98db31b411c8c809f87129c7e190aaa33b284c14688f49783092c1248bc09f6708e46804c279f66309a64bc24b0466325a486c2e9121945f63cd82e91029415e8ce91c68dbb0fd41b686dd09b1408e1b083d68dbb1b7481146ed83460ff426c445b821a172c240819d06460d2480086b90dda1cfc22d48b98216173445c4669a35a19a2486c19f22fa243423f9056a3d3105423351e786f6427a8f2c13d06560a8418551e3836e06ec16b51e188ce118c08a837aa3bf0d8c1af8462a3bb06ec1b185ab0a0d476e1b191d9882a141a82bd03f01ce415c8b551d7854a0b628e8c03b00f535ce6b983871ac546167c68468a2b34564103820a9bff37fc8c249d1a3a209e44e84fbd811e08b26ffc24b1bfd38167028fbc8e9f0c840ce874f23a919ae81b812d0cd537fe6ff82331b0d19ae357866aa3ab0c841778348a0a7414c85b4e058466092c70251d381ae3e725fbc23316912f665fb8bd8a3a3234c870c2771175263e4408277110922e687085dc91470c041154275931e228c14382751171228e4c788a304ee229a4c7c289051a09e44c751cf85423eaa16ec11705b947360c984a708fe472e8298606a3930a2447a519d851646727e1cfc309a9471e4e1828911f52f9e8e38bc704662f9a8e3c249046e33fa8e2c2371795470e02a83eca38309ec14888be916b09ec14888b4a37f0a8416251bd92720a3444549f385de0b844f9514d848e09345e9440f894e0c8c207458b87f6067c2c54d5da29a35728ddc10b059940260cc8319201140fe0cf82cf08fe40fa39cc53d09021ce28dcc39f0726356a8dbcb231aba0e7c6c246458a3a086a039c64500e546d601c8fb6a367173417485de8b17162c26c474f8e9e1ada8d8c41309153e4e22a848a824f049c7c985dca35f045c16d4af995f22fb41c98bf4a21b0e1c62550738072070279cc01900ed3c5619b8b7a9dff100c5a24df788fa42b25d5cbab1e2a0e1c79c4df1973e3c1c1c38f26968b068c23d84d901933e3c06446678a6244320bbcdf11bee0e1c5a2415d825e199c839415b82b62e945c783831709056e0ad8eff07223c420adc387073a3cca094c15b02ea0572092c12902ee04928d6c69f059946ae193822ea353122c210846aa34f0a3c14888d6a34b08e467f51a386020b0a8d0c20903de33e28cfc9df04f223ea8cec8b10522270a4e9c9d3051e0a4413d88b8a337016c0f04999922a269c1708998a30f081c0f78b1297b3461c5ec5001833a40028ccc25f18d9290e4a68a4312b1465e4f0827911f945ee044917aa32b450c194807ea2cf459c6b2519380a211aa8b3c2511795456e1288d7493232644148827b0516228a37ed1670dfa0a3c8ad51919b0e09445e8518f882e00928c6d18d231e0e8c1ca8b1ca31f35741ce8b22a31b2c9c6c083991ac1462e1c98bcc83bf017c0ef4fbd9b2608e46844f958b9a3e547de4bd99a1e08dc5ec426b815a09aa8c4c2391629461e1288239178542ee0ce90baa30b361c11c8d06a307460c1a45177964645dc6ae5183a1f6177a8b0d1610472343468383a5162946060c682709323264445782751179264613c82891321247e4458279123d43b602e846106f9274e4e990eca2cf459c37e88ae9ecf17340858f66a2ff067c8bec47f09b140ce0069032a2f7058c0515179a2f245ec58e8383163d45ee1c8839d1ab545866cd9161165945e65938d61070e35ba8bbc3871ad545d615a8faaa1770b3c85d8348a2e7108c84f5171860a08ba135c08b04d545be1c9839f1dfd103e7eb8fbf081d45b600f80a2a2d717342ef516980aa3f628b3c28d0512269a2c5c7050e4e162a8b2c05506f5458e4e28321134d45861c98d74a2bf457c127824d17b1457e5e482511ab125964d5832512c9456e14888a6a1c711e4871454187ee1502820c291208140a60cd9028a027068480942af8a020aba878c50b21e1449e2889126a22311d48884f79a1423de2855c19921553ef60cd8fbca28b09e48ad47a183321e8283ec1a320f944f6251913ca00f00d40e041038986040a0e9c3f7200d044e08981d2a11f0c7c8a242fd863a0bf281dc4b9211d40e60cb903a9fa3066481c435586aa3f426f5c247046637aa6f2c247046637928aec38b072e356a8adc2750ed5456610581fb04122caa895c50d007244aa166c5cd0599455e045808704dd455609f8498a2a706a426d5151a2a2100c1fc8a28a2a323bc1fa88dca29f00fc03b50a589ee13bc2a84f0580ba0de25c0cb8107320e3477d4b8197120e045c04a31827e106c25c8498883b0064088841c91c3238478283f9080a28c2782c8e111be0fdc47a48e1880610041fa88e09dfb01640c841d383a60b6a5cec207041a4292503c3f9140d2e361fc89ec97073c145c18efd07262e725c1cf05171a2dfc1c58b829e0b453c77e8f051739453e5c68b7c9e0b3bf41d28ef6973b2e747824efd87323bf28a6c385072e35aa792c52f03913bf61cf83871e492e761d2838d1df92e365c68b9d070a2e1a5c6c39707022e328a5d09f022e109423447a1894613523cfc79f0f42141a43ec1970342067443e509388e2424a8a4c6f70dc9451e2588faea0fb0a14053840720fa3f2a8a2c28f20290f9e05483ff0af60f9a8a1c08b045d))) (q (ReplayFast.packedGroup 6 0x42cc26d4def9ede078a5a0cdef1bea0e4c5a04d73a4f646e46b9527d8a6e0dea93dcb2b163a0e1458f4ff586c6105c7fa527584e249d4136527989e613ac2ab5277802e02b40f08270a4eb02b411752739fb214cc6fe805f04e105660ca832501360562938c69906b549be0d0926d86423e0a133c0ab04cd49ae28e8550a42f1ae432e8daaa0eb0a641324dab833641d226cc1a3080e13620fbc1f716b239bc1cf8e3c83ef485c1d3839b169d07b60f68dab040607dc6785269a4b21562933c5350425499682d8270a4c742e40128ff500a609c2930c9a911620a644e14db583ce07ec6da525f83423e0a92ec36106ba13f4277857907ad496e92883eaa4b3084c29a8550a4af0a3447d501ba34e2862067d01b019d495627484f30af101e603c804f00aa0fc20f6ce2103da344a929c37724a30df402c83eea49f015403c524d832a0c9404d815c9fdf03b47f7524b8a3603e606b8f9a81e703e400180f2a49314cc2aa4ff183323fc2741c0d701aa3a0a4c5c3171315491e5248a53094a2622922cc0d047a374a4abc51912ad3dae5ec8f6aa403066c90051bb85d246ea0efc53703bd4196834906480df1014037502da0d240b28c9c0552325490e6138e231a26095c5fd4dab9b5607a4692523f857a183c16141ed83da369291ece21072e384a888cdbf03d235827bfd20b0baa175c73d4f7d870239227b5cf7d1f163dfc11e8c0e9c133dac8884c679b363824633511193ee2f2411f8be893ef095c4fb5005829e03dc003809c99f70bb44ad458d8b1a099259ccb391a9233ec5964b39a00a33ec0f48b38a00b2db40f58db699f708040fa8cfa9f173df411f8f7e93ef091412c8d0092eb25d44fb458da00a16322c7c58f1f05379e0ce91108b1f40142c74cf9986a354c11e8de696d701347c54b3184022cc259bc5191cf92c4e67c8b3716562c4c0fb8b18966f2dac10181e9166d2dae91e8b6a99f348fc10681f5040233e2920c1f519e148fe91f8cf303f2351a91fc20503d636d291ec1ed16651d6e3ad85190a36391291dcdcf047e39c291ccb5d04062c5a918c59d0b7546468c88e3924622d3a8c8d19124620e045a85191a3222d5291bcb5f246b2c5c11f8b3aa467480c7215231871a0e6471b522f96622c5c0f48b4aa45b48b41d18395169d48b65aa839d1c7148ae730823f1b9948a684f848aa44b4894913cb551cbe0e7c71c5225a44a0e5c1d28b4ea44b2d741cc8e40a3f30c548fc4b35a44a489c59a8b22a44f07d41008cf4a44b36bc69f81eb16cd2cd60f48b34a4473a645b3839f1d713b5e76b847b08fa245a76bc913090226fa5bcced716f22dc41cb8b749daf3b5c1d2839f1da53b5e76b83991dc948469088e6e9c1308f470452219cb62d641d28e6ea43f396c5ac83991c79487663e81191a85300612b8c00a4372f2c1c38bcca43314540e049f793ee25ea8c8c3871c8d42468488e4298b346441258c590492464280acd1d04ae30126eacdd52029485e5ae839d1c8148366928dd3047e39e2901cdc9047e345a6e5cd19047e372a7b4ce611b9a08fc68e4e4b9ed2483472083811c953da671c8e47070a397a6eacf691baa08ec69351f5a40647d280acdc71c6608fc68a500ba01640524fbc31913ed47e6096904e92e30cb4186492b925625c28fad1f923e917862f0826493e30c7c189897692570bbc47f492985c60bbc49545918a7a16423cad13b13e20bbc49442fb8f2a0bea90ac35f1705484e6048d21047a373a908c3971c79483e2348948a2fb30342e98c108f2b1e54177917ca41b0e2c1cb8e36a417387473785d31ce548260d2920789b23efc8424975863e0c4c4ba51d78b1a40147c141d5a3c6045c8d791d703a9480e8fc819d032e241a4b8c97105c224224f8d13b13e12086236920285f720843d6417b82f60bea46cc89511b1178687d85e0824b120409248c9983a02f45b34897809a072a092c06d02491d6623f8758912b225444b831d11913e167c282fea40b1e0c40482811085480e8c28948912b0c5c1918894a40306740c98896a3ff069426c51fd8e6617fa89ac03b2269032606484d6a3f7059c0d551ed854247b4185512385520af285ac5cd05c6460a7f0d1dd21693db62d785d8918f00ec03b4883918e220c17782e91185231e46b888d05c2231a030c37300c1277e8918f6d14320a044ef4f6d9eda3f82891d12311f523961fa88e4940f281c46951239eda235a865cbe304be2fc2152c2a50b59414e2cf9122925f0d741f048ff92020b8c47f4923925e0b8c4914795a2fa0b8c3ca4821908e0b844104f5186c20d741ed4871894e414a3d5c87108fa1eaa798c92b05c624e24f9c9f321952e8e20b846697133d445d183a507162e225d1cba3071a3cc28fcc1a50332067c48042a382260a8a790c53100112e065c08b991e060e1c7904f5197323d441c98f20a3ef41bc4a4494d943625f418e89f8929325344a442af82260aba8c2d1df230947d649b819312f547ce04480870321458602180a2816f003400780b6915322b41fa88a89bfb01641bd4bf797ee2cb25a4d1610466092c7048dfd07262d228f8c24b1bd947be1fa883a920b0a8448291ed83160b626f2cde51aa208d468351eb8966125222dc2ef08b5263e253903723d61ac412886652011246e4c78279051a246a8f5c325206e3e167c290b6917f) (q (ReplayFast.packedGroup 6 0x11b404284cd09962894501893f05de1b5403688da883f14642fd923088131334265841f0e360ed40428409136e1bec51284c7144218c4501846d0dc218640bc8623144e24fc17786d523060e642fc8ab9078a2bb237dc4cb099a24fc46d840500da1bec51149b78996131c266871b076a107c51080850dc2122426584cd098e28843188a0308da18640bc8a250c4624fc51382ef0bf6460a20fc483083e1c6c1da84cd098e1214519441f81c61c6c2418085098e0ed42668361077611b44a1841f135a07544f682e91f2a237a38dc6f509061324263871b0dea11b404280e312a2131c2648a4b083e26dc1b084cd14520edc0ea89ef05d23e54477441f80e2107a520ca4911cf1014477471b890a1bd237dcaeb14ce153c03e46f5810a132426584c7147a18c450688e7128e1bd42448a408deb11b4177806d0da9107e17886d488130f0c20483c9157a0f2c20f8a728dbf154429983f08dab18640bc817f1f2d102621084390dc2145c1e5840909d21b9c3628fa71f6e00cc537440987920f2c53d8adf04ae2a421d5c39914d102161d58409072e02145398397074a29aa042c3ab010a0e5c20fc25715190eae20f84350755107e1d5841f0dc21b542118adb0b3a13a4371872f21e22aa236ac6e10a1602142c285f714b21be437d871f0e6a3eea20fc40907561b8404283970b0a142c55c8a630bee2ad438d8ab3074a107c530440988120eac3708085072e0e2c5588ac714c629b2204c3ab072e0e2c21a8ab087571b84042839707561b7c36a840914c60e8456c46df87422ada36ac3ab010a1b841d08ad907862b442748f91151510261d08ae287570e841cb8ab7075629f420483d115c510263708085072e2adc2c2850b0bee1c6c1e38ad087571b840428397156e161426684c708522b8c52c86f50dbe0eac2044085810a1b541cb838b074a2ac4535ca61143f00ec81e46d5872e021436a8a728def0e9453046d594d62a3220fc05508ba435488984f5076a107c00880768a1300f481e43ab81862a8a042c6e10992131c1d083ab07a60f3c1e2808514fa2b8c56885090daa1b9c37c84ab09d2053c56c8431150d021637084c9098e10f421180850dca13a453d8adb159e2a14284814f0daa1be42554085899a132426584c70da61bdc53b83ad010a020453890470cde3f0480b8a290906287a37bc6f70da61324263850915a649fc54143ab87421b8426484c715ce0eac53f8a750a122b541e18aed087a108c5448adf029e4a1c2744a7587422b9c53a86e087570e8457386e1075629d636a86e709d2108c56f43ab87a22bb41e38ad507422b9c37084cd09920eac272843d08462a2456f8a7521e92a3e2b184948767158c2834085899a132404285610765038e1b480e294eb1b8c39790f115551c6e2af8a8b0e3615ba536c423158529ae1248a9c81c7038c3704509899a132453644e98992132c2ce840a81c7142427484c90996038c5358399072e0e541c08a6915ca2b2402a90d308ba2a5456e4a6b81c613a426484cb15760e2c1d283a11562298455b805521a6117455a859d00fa01dc0f28027151a102c86c86f094c71324265859d14b245242054a598992131c55740e381c62a3428e8abd04962a7252bc08b004912a637d84a881c714241cc8395070229ac52b8a65158a2a4c8b48039151e2b647db80550d861b2c545825515a22ab41f484f109de095c53e803b011a0d340714a578992131c53a8a5900722a3c531842714ae3e9c36286f908422abc5334a8f8992132c5524a75954e29d45474aa58b3a2a941b34a7580722afc12b8a74957f132426383670d861b1436586f915162b041e58ac7155f17dc2544aa789d2434c22e8aa7152213a4869845d00aa231c12b8a7a954f015428484c909962a562ce840b0dce1b147db802700ed29ae28e850909d213242658acb152a29ac57390d30072117456f859d1f6e2a967dc840a952f021c04683ee95171334264855f07552a06101900694db020c1d646e1954a2a2c3708abf006e0e641cb8395070229b45788ae9159a14cc869845d15c22abc37386c51f6e146c54b46e1954a2a2c3708a6d07462ba426484c7154e108c21a8aef15011b865528a8b0dc22a049278ae9154f2a9c57984cd09920f1c2118ad715c2157c1d58f91155d493e3708a81154a2a2c01f8aa715e613342648389159a0f1c56b855f07561b6433e924f03ca2a5c940c515200d1b865528a8b25021b849414aef95de2b840a78aaf250f45242555283954a2a2c5538af3099a131c94352818992131c37386f9155e2b842148aef24ff053c2554aaf8992132c06b840c954f133426484c707a62a041e783c515de2b5c0a7808309560eb436586f2954b49fc55f8aa715e60f4c540928315492a9e93f8abf25022b5c26684c90abe0eac36a86e725121bcc263844308622bbc57084a9223e17f455382b5155d4a2626684c90d960eac1d6855f01062bcc1e98a80a50b0fc450f5281a4fe2afc9408af3078e4a145405287a5124a1c20452898b0e2a92943c0c315494a1612b8a96a50349fc1e28abea4ff4a0493f8a6ca507092454b5281807a0e0481e8acca4ff0e641d18abf087a2ba214ec5a505390ec62af83b08cd3034c06880d50cd149f686e83ee9f2b12047ca4741833601ac3a0526f851a49ba93dc481236546e602f927c9beb) (ReplayFast.packedGroup 6 0x186c49d828d1119186e44682910c5e257a209c413238d163e14c83ff0b1d186635684a7025a0bfc18e90b7048a42aa30bc2510c0910662ce80d72191050e0a18419092d0c0e18182b28bb727cc4af45c5867a042c33645bf825e129482743e783420a640548fe907cd163609781588a9b49547c0452786623f52274c1e903d62d2a258cb311b4912be26c840720810a7606c829c889f15242a6850681c30384233441b89e613ac2a9440989e613ac2a843ab897e454a0e3d06f03be46ba0e2c1c70ce6001433f81c486ef179c8064375833a0684444431783622daa0bfc211213105f628c912f246105e62ce8410824f129c0cc8fa081c717142df85068103038c3188080810b0adc7d54081810a11b4071817d010216bc30c84cd02f205fc2658483087612245128a03127e0bbc0938063095e0eac166c53306ed02160718081010a0b3425884db030a10bc24c42cd8102021422084cd02fa13240718631140a02042d7861702f2454c4a089810c5218b431188dd145a28ac517829905de0c8c13284e91fed038e07184cb098e13340be8a21010216bc30c817902fe46e4166808508da117421b8485128628cc18b83ab00c6049c17491af13d90c5e26684c9098e28a485891b922d2125493988df13ae43740368a5d14b6097c52f42cd898e05f42668851099628842648a29010210ec220836b089d038e26684c702fa132c51084c91452425423684c702fa13342658a21010216bc30c817902fe250c0718a330876452c257841b13d9038e263817d099a132c2428a20810b05f4071808522d20dd20bec17d030312cc7d7417d8102132438d85cf02fa0b343168631062e1b840c086fb010a038c8d782110ab10c5e24186e0859b131c264871b02fa25441778a110c5e29020bec17d0e3613242638317059a29343128621142213a452442cd862e1c6c29387450d7e1cec34e817d099205e40bf84c708122844166834888131324263862f0ada292218bc71b0a4e05f404085af0c2e13240bf84c7062e102452443178c4218bc52683171421149e04085af0c3217741d085da862f1cec39e869d0e661804166c31106460c5c4c289fd101a479414d82cd13dd102626484c711cd05f638d861b099205e4265862d0c6205f45068a3f09d214f4147858c82fb1024316871b0b9e02040be848303020dd404283710aa10606241842f08820604233417d810216bc30c84c902f205fc293851f02fa0eac2368063024e254a204c483081113a604085af0c3205e42c2858709d110268ef86f7099205f420284bb1bea136c1db818908121dfc283471b8e3613242638a4b0c4e290238dc4c90c5218b4527840511e11bee37d82ef05c6249a37dc93505d2278a37ac6f507e11bde2e080808dc313242658a0d05de251a331c53321a512be1cc838d15610eae25783ab157513a613290fb0bb512be1cb86f688370ba4093440986e20fc21d9c3610a460eca0bec0810a4e147c042c085156e0e8455d4085872e0e54572408188120204042817d077712bc83b8181830e136a0bec085099a132c0be862d1446101446d417d810a451c04040c782fa141c1dd8494810b102426384cd018e02142658a21212a02020bec41b23c1021626384cd018e21442658a21081202140be91e0810b020420480850a662b940c083a314d200fc259844fa0ee062c832417d88260202063c0c70102104c0be437586ea2adc1c08ac486eb0e241ca8ab082fb020420483b507d605f40c0853321a6038a0bec081076a0fac204808502fa2b94299925082fb02041da83a307d602041da84cb098e2174063808524a20d8c299837507de29a4057803f2055031e04083b5018d038e0718ab707322992071c3a3072a2982063d1eb0103038c26484c70102292c0638409099628f47d189ef010a23bc4a882e91f29020620480c70992131c26580e3147a119c43384cd145221a4040817d089e13a41e1844c89d301141dc8f8c889f132426384cb01c628f42668a29018e1024233818f07dd05f626380e309920e541d180c70812132c51e8467022a113c8388a608103038c26484c7018e10242658a3d08ce173c43384cd145221a43708ad90b3a13a437286e30da61cbc0408ab70a2e16e2040c4cd09920dac7c6808107720eb456840c7818e038e20480e3099a1324265817d0976136c314862d030e198c2a8853308d24a12331c409010a2b940c083a307120dac534903d15910606204808515ca0e5455d417d8812062425d84da818f0d8c07184cd099205f40bc81810996131c51e8a2910ce1bec1b98371136e06340c480af07d202d447789db080a29244ec89fb0e36141c2b8862102060f6c1eb8a4d130a026424f827902b22544331806d018d27ee26384c910ce132c51e8363231d276626384c910ce132c51e836306d6463a4dbc4cd0992131c51483ef099628f437d837110ce0d8c07183b723b11c6e26484c70996105451e46fb898e13242668a2907e2131c26484cb147a10240c784688deb063c23546d5828e1272204c6f508da021426484c70df6102424289511496131c26488ef080a01b452486d505de18bc508440988121bec20991ea8df7132c26386f5081213345108fc113b2132451e808507de0fac05780b306fa13cc29984b3202e27ec118821f15311bd624484bb09061bd47d786310906)))) (q (q (ReplayFast.packedGroup 6 0x1ff43bd80a7004613f40d181d320fa032c251864b0f821a3c7e6822d043e0cba248c47901321164422877b00de1ff424f849120fa210a23cc479097b210c0ba8623109512460ba84bd109511e623c877b00de116442281d303461ff424f90411f950cbe197882888f31dec0e981a300de1ff422c88450afa0a0c497856b0e56400a22cc17510960d741b0857707b605d442580150046116426280a288b305d44ed884a819315dc064433b8b9218420bac4cd02ea11e4421833b0f82127c2508a1083a70ff4203883a82eb11e4421806f0ffa1dec05381a309ae1c1432681750132074a0bac1750ad63d420e9c98b019505d623c884306761f043bb806f0ffa0cfc36d84cd0a82276442084a10be6074c4238a03107a18742ff87510e0e1acc26b84d302ea1164248461d8a820cec3e0835d06c628622f9c4c706ba0d8c38987110e0e1d2c26985ff08da16bc224454186762832266c4791086101c8f7447986761f042fa84bf13010cee3bb806f0ffa0cfc23c884703a61b6c3a088430676133438a86af206d133626484cd1082451c41d433b86761ddc1b1836110521b54420812f08f2211c0e9806f0ffa0cfc36d84c90c3a1504336877d0be620f23bec35f06c6427c40a810b0f351dde1b083630be227f23a0c6db08f2211c0e9806f0ffa0cfc1b08363098e0664253872b09aa1bfc3838713217a27f236dc06f0ffa0d7c1b0858107d620ea23cc54108f2210c29f88410e56280c41e806f0ffa0cfc3a485f3821a1e6a2a0c06f0ffa029c3bd453f86c20d8c8f54479891212ec42a440786be0d841f5433b83261e6a14bc2590e821f4a064c35d06c213041eb406f8192150429f82970c5e0cec4f784070a4e1f0c3e6847900de1eca23cc9ef0f860ffc31887cb121a18ac3e744078a4e1e3214bc53f0192150419d85f313de0d7c1b18619213e40c431782970fda2184315806b021a21dc318847905e221bc2038ffe852f27bc14b884d0fc618ac36d8856852f01bc29387b280df066c14b80a90af601ba30cc5270f7117ce29f878d0a4e032229fc0c90a7e18bc0a58023002a028c27784fd0af23d4229fc625019112de1af83630216043440e83fba13e217a19dc33b0c621e0a19dc33b0c5e1e1219dc33b0c561e1a19ec56d216d0cee19e87770676127c2938769033227bc3be83fb09ae1c0439986610e0e1bfc2bd84cd0a7e1db481887730c3217343c58713096e17cc3c0433d893e149c3b4819913de1df41fd84d70e0e15ec2668a250a7e1db4818833d0ee514fe29f828b1fe128961b183610daa1e042f786250f15288e00e835d002a0d7c03b8b8294431da44ec87808a8303242938540940712148ef49fb86ba0d8c082844a8e831d0443a485586ba0d8c2e38448880f0ff42038854936f1ee484f87c48e83128c43646db8a7e1d022e1c36106c6125226cc6250af1096612c84a5094e21a212cc7cb09421f220e9c35f06c617342e58815213e20f2064c1d30c5a210c1b0835d0db61dec4f7883b07fa280c1ef8023002a028c064884b013227bc41d80a906ba0d8c26c8eff108e170c308816908a103264ec88410e5602644f7883b07fa068c054835d06c627ec25085ef01921c14031864d144209644db8fa102d216bc2284a2186ba0d7c79b83871e25280e0d1835d06c615ac2bb884b13f61c043998a030f82276442084a10bde17fc50cc5af020a1142501c4a7140527ee7e890af13f528464ec88408db727bc41d877b03a618b442183fd093e1b6c2b585771096280c506c4c30f81280e0d184d70e0219841b0836302b24934095849d10811b6e26186da84b30964127904c8db7127c36d472b88fa1e6a36dc7c113de20ec3bd81d30c5a210c1fe81a30152008c1ae801506be0d841b180a30136189c4238b4509ae1c0438286610c9a402482688290daa210489e824f221a30fa2a0c02306ba00541b080a307b1074e422877b05221dec0e984d980da1e6a0e9c77b108a27bc41d83ff0152074c42181a3019a1934382854109b1074e4f7883b0af60ffc0548a03019a192c32786db0e56074c2c8883d108e121e24391de9407066c3cd4a01897227624fec8290bde1b5442049fb908227643e049ef86be0d844bb49ed8316061c0b749e386be0d841f949db8aee0d74811468793b61a1c6cc49db8476095470349d9827e41a24dbc35d06be3b5476e838716ed262e3bd82790ff92616826902720852606316925c92ef02d41f941a7834e0cc40b746a3833e1d6435191ba92bf45346a94953a3460b1a4a3c9471159254626084509287148c4a148db85420b62049c093078107ce46d91a103e5253623f810b05d2426a4a3c28d1349224620788909287141c2b2826e927f235c14388b09277354c1248c34926b253449a89770646280249ac31513150efe05783be91f734fc14ac24b1d750a4e9308293052e0a5446b429391f60a4c50c4927a036469c92b48f1837201541af803b14ad239e2608452811f159404748d191a611c446848df8b3e0a7a0f9c8db19e607cc6a348db83fe36d2047c66f0456023c13843bf877e0fba433cfcf01e521762b29142867b0cf42e6871285cf0c44173824722bd0b9e1738d2704a6303a428c4f509da1542406c03d0e7b014c38dc21100f5033e0d0831f0136033a0aec4a502b91bde1b983f08dc308a4057927c8c37) (q (ReplayFast.packedGroup 6 0xa5c06581a7027a1a942b686950c060c6c3178832852f0c848ea850510d5090e4ec87a30bde180c18d83210f32032c09e81a681b30a5c06c8105048627642d7802309fa11e4250886b0f46067c2a082ef00de032c4028331034e04f4417821f045a32422a0c4c506be0d8c87188b910b6427c40d4479898a008c27e8ccb06560cc41178c7f019632541198fe4848727642d784c5004613f418d832100de032c11681a7027a20bc3cc85ef0942067c64a84d5048611168fe8700852f131401184fd086e11140e28c7d19660adc6648321047601bc1168c9281b316bc267836308f210fc2a08311056e170c14b8ce9196a036409385ef0dd2168a093c4c5024e3e840cf878c8a83133c1b083630a82332c12cc49504b115062d784cf098a170c14b83250f1a1f240cf85ef09aa1c0439985ff049e32aa271c32506361ef223cc4cf098a0d841b1847909c60ae415d8e8b1d02129c12c831b0daa1ef2262c46d23be1312280c57b0b1d13162a0846d13f6150423685450c1a217c31880cb09fa13dc27785010f3e0d741b083630f8a1124225885510c6172415d82b905de21941918e8d1d1e39fc7498d37098a3a42306c54108da215423b84750f59151628084ef09fa13dc23785448a83150423785410c7218322a0c4bb0c72150442f46a58bfe1a562f885ef105d196e19c833f00de2022325c85313de202231cc46d23bd183628084ef09fa13dc2a245a5898613043e9454588fa1e7a2a0c4770f4d14b641586d510b514162f7860285fb422417e44d7851a026c82744d389a6094c11d8bf089a72f4c1208d088923381491d8d20838b11e4261835d092235842698d930a260d8c6c580d91a8611e40e2844518fa14b47db86c30d921a4c32d91150539134e1af84911ade0d846bd8479093e16bc14d856b0c1a111425d82bd1b02101c18883e510b2214c3e18199239512460e28479093e0a6c01184fd06ba0d8c22282bd062212441ea84bb080e1334116806f09a609241438c21187a2efc62e82ef2495134e1af83611c92394c72d8fe507ca214a266c4cd17e209246e744cd846608f4604449198c21164011907888f3135c266835d06c23c0478683631e1211e41af8efb038a007427b911f0dd6112c321869b09220a746df82c905c601bc0f144cd804613f41b08363099a35ec6c58d8f01b2169424784110dd61b9434d86d3053e434417c822f1a11133627182bb09a6091c73684cd06c63994262c0390a361312269c0390a360d841b18ee909a63b8226bc35d1a863a6c28d80390a0907162a081c506ba0d8c6a18e9b1d7e3b2428d85a50b721cdc33e84bd03ca135a2a0c5c706ba07141af8ec5038a0d8c75f85a501b2350c1ae8e9b0a360d7c751845900460d4c2a081e5042241cc6d88e1d0ce614c4119910f1bb914b61ae8037006a3582282c35d06c20d8c74d8ebf1d5a131476144e386ba0d8c22544d39dde1316880911e838b071426284d303f607bc67b44d39a4207a46d444c5838a07941af83611fe627bc037828705d6394c724879d07ca396a25ec51b20e507160e284c508b20d7c1b18d211cca392428d838520e639bc3398693053a0b241658da9042214120e2c02309fa0d8c25e81c500de0bcc11686a50d260a746c582331c01071625e84c508b2007400a828f04ee0714269852d0e36138a296c4c5097a09dc0e284d308b2007400a835f1ade0e1438d8d90838b0d7c1b181c51b16192c6b741c58a3600e40e2907289a70d8c67b8dc10a360a7426e9072897b0b2416584d300de0a3425e876c89a7008c27e8f73045a33dc1198da2897b0b2c26284bd08b20d8c170828f0686134c1088dc319ee37046dd924b0576322a269c35f09a6138e01184fd06c6146c11990730ce619d4349863909c63d7470180d90b4a14b2271c02309fa0d7c1b183850a8a3ca46fc84e301b214b611782f9053d131622c801d00460d4c1ae84f706be0d8c77d8f091ac203642d28479098a0b241658dbf0a0a078c1088e3d00de3c3c119828f0a5a143c6f98545221e1c5a262c35d08f235841b18f0906be3bec22c829d0d2a1b5c31c86a707fa0bcc6df84d704223c3c71e852d0a1e0a3c2a2447986ba11e46b044bd86ba12f426286db0a0a3fcc164806f050e1c543888e3c8e2b0d8c73247118a2e167c38846db898a167c1ae83632222145c36d82cb03d2362c388c29d0d361cdc2dc46db99ee07ec6d444c5897a167c2d7829b0fde17ac16186db098a145c3888cf7218641ca388c80d08b1131622c835d09891b6e14d81c305960b5c3ed44bd897a11641ae835f06c6079436d8efb1e123c3c1088dbf0596192e325829c8db7079425e859f08b2145c36d85b90e5e1cdc349867d053a0b2c8398cf70422364236dc1e508b20d7c1b18f291b163d7401c82110382370433982cb0cfe0ff225ec59f06be12f41c290f11ade1cdc33e912a8c971a5436b83fc8c3b02647a845f3827a0c1a2a0c4ef09ee155a25ec35d06be12f477d44d79fc61162269cd6f070a3642266c3611ca513164068dbe897b0e2c7814491809a14c40e582cb05723a1223cc1fb1c7911661ae835f17010ff62988896865f209484f8864819f0a3406741f3893e129c2508a2083db101c312878b07fa21620e9c56b1f1505d60f981ec819712f40ba884b0922170c4208479013201bc22c8283108a) (ReplayFast.packedGroup 6 0x1db2055c12b026a24140554135814a0d7c1b080a701520fcc40040ab80021e2c31380a506be0d8409a877107e60004055862910a504d60958341098a0a0c0f98fe5062247b2095c7f7014e1dca065c0cb0c560002093c36106c614b2091c9810f16100c43a40c980da1dca000c12301920002091d0a5144503665f380d881df3714689823f1c4503666e28d13047a2fea025d26f1f7e1bb2024c5810db90006000804901b21f2c0258a0110d1012e00080d90f4e21cc02487cb020a21d41ae83630986101c22888530b5e012c3c187a7003a00541b0836300ee01b41fc8b91091e2e5a025c5ef099212dc32d835d06c20f5c2b587830bfe012c0cd874f0ea619b4065812b034d036600e801500ee18b4852835d2429019e26584c910b50126000804910ea1ebc0c9887b0f5e18b443c878b038a131431880cb05de485c83a4049800201243d388730f0612dc262804b00ce101c4298581101201bc19182ef00da4002033c36106c6019c8f5886880cf064c25b865b06be0d8c26485ef025e060c7b38713103a172c1fd404b8152029c32540498296008c00a80a306ba0d8425d83d88003012c06c80490002019c077806f01961314253819909aa1bfc356853f10d6201409180ed024e40dc4174127864e049c40d86a305360b02093c327237d048e26284a7033213543808661024220bc193802309fa0d4411681850619048618e8fec81df1314253819909aa1c04330835d06c20d8c20782ef10d61b5425988351fde1142033c4c5094e066426a870b0d7e1c0439985ef025e019c06583232072185c7e1406780ce0c4425384c50332135438087330bde18142b5812f0c3a3f0a033c34100de04bc2f784c5094e066426a87010e66008c27e8325045a3f0c3028251048a371a025c4c501b20124253819909aa1c04330800100ce1e8c025876480cf0d741b083630daa12cc3cc8451063a04b407681568097129c262819909aa1c04330858c809300041ae8363009203bc3c6404980020d741b1804901de1f3a024c19f01b2000426784c506ba0d841b180490cba1c0c26a849f08a2041412c404981b200041ae835f06c6012484f804b01de133c26287c5021a426c031848b08b1012e0cf82ef00de032c29387690f6e131431784af0f99012602482e90c320bea024c19f098a0d741b1804b08a2127c26a87030e7e01244a684c30f71012e26280ed020a048c08587b88093067c26384c506a60d741b1869f0092019c090810b0b9a46ec8d982cf024617740da80d50a1607e4297804b01da00a47d284510ca6127c33f86930ce2135479281270dfe15fc85e412186ba0d8c3dc80ef820a130c22840678b4216c42ee40498d3e13140cf835d06be0d8c024812302161ee40828ccf070e3352024c4c5033e131c1a9835d06c603b40148451093e135437f870b0092034c07b86530d2604840778137026a049c3b180670c69049e2e691bb11be1772090c35306c20d8c36a84b50f7a1d7c3dc813322360b3a024c6ef093e00a4262836106c63ec407786d5096a1ef409387b9217a177c8dd85c5059e098c29580d5009207e40e480f70cb21a12077c4c506ba0d7c1b1881b23660e4c1cf8ef881b303642d2836106c603bc097812d10da1b5441c40ef898a1ebc0cf887b01b2127c26a87030e7e1a7c32e800106ba0d7c1b1812101da03bc7f381ed08aa427c41282e92376253493d853b02e2167c1c9839f0b763be489c872e83db133c2454121898a067c24f84d50e021984381865d038a048c090913f05d2018c188882508b210e416082a1063220e206cc7af038a21ec0cf8001099e13141ae835f06c6112422880ed01b21c0c32e812305d248a441241c586be0d8c086810b065d036626281ec800313142d780010f5e21ec06c81c503db1e2c20386ed10b10716381873f02e20bbc29380ca81b3000443d87af033e16bc26284ef004613f43e980d9093e10dc26a87030e7e05c4177806f019608b423c862f0af103660cf84c7098a0d7c1b180d900de032c409833f038a1d0c0b882e9104a427c432810d03da1bfc14b8749014e1e2a14bc33f10da41a4095878b014e19020f6c1ed22fd0716262836106c61c1c3d0849510d905c6262835f06c605c206cc19f098a0d7c1b182ef01b205c62ee90930b9a0cba06cc4c50e861d1438386bf0f420d248d683151071000606c8171038a0002121c35f06c61f9c84f87da824f0d7c1b185cb0b9a26da000c5af0002133c1b0836304b10006262802309fa0d841b1824300de032c1168001064a1a1c271878d0ad61b540cf87c909aa17bc222400186ba0d841b181270be217bc2f68495105e21ac3e487a3064e47340778ed51dc63bac0008410848713141b08363034a0c847eb8fa10e021c2c2f787330d7e125414b87a2838b16bc262849f086e071426981a50642090c8e58fe5056e092c69944d3898a127c01184fd00de032c116847907aa134c259812719f20c9c34a4479898a12420b8c0d90b5e130c0b84243834a0c846a991cb04963f920b8c0ed098a0d741b089d90486128443587a3033e05c419091d505de1ae435b873f0e660f5c2ee856b0c2618020b8c9d9094201bc06588050662069c0b8818d027a026441781f3043e09e44c289e3109d090e07684c5048613540d1819f0ec9090e4ec87010e161ccc35f8243033e))) (q (ReplayFast.packedGroup 6 0x4a413e8606850707ac03a8b3a850320dc250882c84fb03b4853426784fa065c81a4263802a06dc0dc821f06363682121c12b002a13c427f81b9228a18bc2bc8dd483f31eec04d8774838b028c0da412b836e04ac109414790920c6c4134121837606e418440a597be2f1c0f58afc802b42e4131880b014a0052067c56b1ed5029609084010c46201a00ac0150ff6051c3da880b038a090c052876f211e1aec39381b9019e0e9c7b5856b0b2507160a387b5048602943b7809b038a202c2028c04838b07143168806838b090c0fc81c5002a1fec90384030edd098e3108120828f048419a814684b3301411e8d1c8487048405280150ff606e41478bd90aee202a090c0150ff60484146876e8243048440380150ff607140fc8f830d7a1c1c3c88df70edd048640881211006090c3b741219022029427884ff09f206e409084a1100e18b4314880b0af2203c2a8856d0a7a319a090c811002a1fec0e281f91f061af43598121028e42742b5825906561fe212cc8110bde048405284930752130c1ee41219022051c00a87b5066e01bc00a87fb038a200c09784a509ae1dba052c0130042028c0a38335002a1fec3b7828d01320714408812124de1af43278243100e41343ff80a51f0d090e0fc81c5002a1fec316914710161ffc2b6850083f300543fd819d0f21048640881210ada202c40180150ff60714316876f100e0a342508403201d048600a87fb0242006c009876f051a1e4403b906c824300543fd812109e213fc2bc83cd01320714316876f100e0a3492f86bd0c9e41343ff83ef014b029420190128243051c09083350f69051e0e281b9028e37540fc823323e107e60dc8fb31ab106d60dc81b5039207ce5e482371a010726119824917d106d60dc908a828f071427884ff028e15e42fa81b4838b00543fd831306421fe40ab8810828f00543fd862d100e1dbc14684031c55048601080130296028a00ac7910c56203c0e28333066220443da8193039218ac40781c5066620440a387f90be20cc43da91e30fea1e441748121002a1abc39982ff0c0208fc11c8d12838b478c3fa87910c56203c1748121037613c427f81b9057e18bc69b8ddb0b9208fc2bc8e9482430c440a387f903760afc15e85c910220c7408287b4802b06ec2d7801506220afa00ac0150f6a16bc0dd8331020a0b1200ac5af037600544088333057d00560a581470ff206ec00d8021036e004c0f98791032607e407682d70fea071409086650ea20cf440580150faa1dbc051807505ca026c0358afc83f316bc0dd82c283e716bc3c881f3038b129c0e241f38326203c0a387f903760b0c07681210cc207263808759038b18c44034147837606e4193830880df051c03741b5902205c62e481bb057d055e0dd81b9065a0c2209ac287068d04ae009801b00ed049e45888ab08e222b2091c45d20b502a628d850d1a4901ee5c080a900f60e541c18b86821304241c883a31e4504265cd8389171502a603d8b7d07122dfa03dc39107460e7477b406f837606e41874023832e06543bc401d823204745ac40018152000200ac54f04290006037801d002a01ec000835d06be2d8c0118b6480df01bc000835d070e0e3474c40cd8d760d12037c00106ba0d7c74b83991d3d008e1c08b668003033400084ef09fa15e40378023003a0d7400a835f00ee1ebc3d4856d2121000630f800080df008c084806f0eca09e43c9410980460a343b240c98136087c5f2404989d212c2011c049003a13bc27b801500ee02a40648ff3004603342aa8b12819b189c0004023804613f4118801d002a01dc3ef876d0fae01b410f827916750326054801d002a01dc1af89ef00de0d0417082eb1fba090c3b683f906da01b45c340a9803a005403b80c90151032e87984bc8193131422c85e9000102ae29880d7062d02a600e801500ee086a033c6a70ce9012e1cf8dfa8093032c17080a900921dcc02587f702ae207406484031bee3e3c360404b800227bc40b804b0c4e207a025c773033a131414c83ff0096207437687050c9a0324066404b8ee60ffc0008487103203241b683e68093012c05480cb05d60ce41b183610daa0d7c46d82a10212062c0c782d70eda0734024815707e6048c262884f10a61d243e140498096000406582eb01521db431482a105ae07341af8363213e06741b086d505f21314033880510d201240934067920a0a8416b81cd11b6062c084836306c21b541af909f00ce0674055880910ea048c3e582770269048e01184fd025502ae48288db0212067419c84c50e9202ac8ff84d5093e128409140ab85420b5c0e688db03161c2c35f802309fa08b418383110656421413b87b68097000406582eb098a02ac0b882a1120a0b5c0e68fe30fe6116402584890fd5012e262804a82e302ac06582a105ae070c48284c502ae05c437686ff0d1e06d40258812836b0a041334171920a0a8416b81c306822024902887504ce1a3c35a926e82af18a400040ab8152032c17580ab06be0d8446d818f07e60a8446d818b021224141b183610daa0d7c84f8067033a008c27e8801109e216414081350f8604ae195812a826b0ce409790fe825708b418340ab93de04d2054c0cb05d60b8405589ef025602a440b81358fc6073415082d6825704ac06582e10ee504ae06582e105d602ac15082d7039a) (q (ReplayFast.packedGroup 6 0x167487a43599a52346c6938cf11a46347c0d881578a22157c1ac848f0b3a1c3c27386d30dce055a055c59d0a22020c017855f01550ef66bd8d79071235a21d8cbc71a8a053c638436d877a125a03cc03f00f10d1645483f9080626b219fc4db030e11a2165c51d249100862ce802085333eac86b428387de3f047de40018b82000213fc27f0506047c08d8c7085072c6408e8b0684ff4874593427d973a456491c42679a660b2c67b425b9f824142111c05d06f5087e18082a122610566291815883f3222444384711119074e36586e3221506e6015820102f906b6165829c834f14d42aa4171829601fa0acc5650c1e15e20abc3b10267001c0bc41319142226c250889c82571a0425e41298a2e3fec8da410d946a0fe447c40cd820a069a064c13f04fa0dac1b6406f8ae215d419c406b82ce01fa034c21500f9019608c841880473ed4862402181ae0d6a00dc5170bee18ec1b3401380d2019400a802304fe079400d80130042026411e8171017e04aa010c06b00de019400a802304fe048401081b70372004c3cb832b01462f145ee81e901b101ae0328015004609fc0f2801b036e004c0358075245d01be032802300de005413f81b9019207ac7fe40c9802a06dc0dc821f1b3d01be0328015004609fc0f2801b0372004c03a821f1675008e03480230f1201940f2829902420c4400a80210372004c10f877500de0cac193877f0ece028c3bc85ef094a074c133406980ca079414c801b036e06e40098158804701940f28299004601940f28121002a006c0db81b90026055c19a80c90f75008e03281e502420c4401081b70026052c19981570532028c0118069025a04a43ba81f9021a156c5ee864d03d20332034c06503ca005400d81b70372004c0ab829900d21dd4064c21f02b101a6090833302ae01a432780210296004c051806503ca0a6400a81b901920432095c075162d043600a80a70042052c00980a300ca079414c81b703f2156c38481eb17b901a6010814b0026028c03281e5053204841888015036e1af408680a70ab6026c0348bdd104e07a41a2410d8d7a01940f2829902420c447c1877880d3005410f812106221a4435882230c2a40ba032c12b00d201943f8406985321dac00a8121004206e40098157066a1f7405180c90f6101963b5878f0336043400d801300ea0a6400a80a70ec20484188833f035a06e414187b106620cac3f087dd052e49bc10f86bd0d6e2cec6e68cfd03061a3405f806500d204cc098825b0c7a19ec90c42838ed6066c0868299002a029c19f81210042004c0a5809b01460a0c20383270cd61f72203c14b0bea04843f08337060e01bc3f443ff8a3a15e202ec05d1df9025604a856704590fee059802487e73f048dc43e7974a3c441cc8f52876b25bc480897b121a25fa1c8d0b107961b521bac19b00da19442c8436d898604fc13e83b501420f62000c00112850d8e000906a86c3000422740e38002038a063c001018d0d7e000926286bb00048244353800240920eac00103a90a8e00082a28273000409c40db8002036a1a4c00120a90d1e0008fc4821f0004087433d80023e32012c00100490ce60008506865f47048cf4323864608cc5f743239a0e08dc5e8431b86363dda18ec249049630fa18dc249049631a218bc2df01b106660cc8870861306647e14135864204d2183c3230b7d0c0e0f384e8855f140c1574263882a098a17fc48517450bee05986f685bb039418142c58a1e2a02160c1a506e90a668a28014852f02045504283810229e2140c02f200909f6259902c84ef0d04495426389ea479a12cc57b0b15090e8ae8d5c83eb100c81441c585c242ea0dac04919e2344c0fa8b1682e306e412c8dcc82b333f41418d9e821b06ec0db810b021a1f6416e87e4828f2f9411d8bc48253209c09687be824305c40108013028e071400a8121043e06e40a382431b8e005413b82790ef104861608121028e13c427f81290af218b44188281027e06d424f83cd093504a600a82430582209c13b81b91ba904861608243002a06e40ac882704ee0b1400a82430582056441382770252051c0908e2f097e12e4418882d034a42720acc147002a06e410f8de902b20a5c6f641598372051c00a821f1a02092c16241298582051c1218015037204a43df87bb04ee4112094c2c10242090c00a8129104e04b481b86b10cca05643bc412984c6051c090801504ee40e435a86b70d5a1a3481b827d025208fc2598d548253005413b812120721ad435b868d0d5a40dc13e87330d7a199414c81470242355411e81288533005413b81b91baa051c14bc3d5036909f6160814704fa07e412d427d804206e400980a31c11098e16081470242090c00a81b904fa0bfc1218121028e0b0413e801503720bec413821f04c637a414b83d5053109f600a87bf0f8e1eec13b901f0d5a1ad413e42ff907e20b413b821f1f0a47e412b8d0085f704bc0a38121002a06e413b8197209e27dc84e42c58ad63752160c1bb03720c1c09e81470042004c0e24299828e06e414c8d011bda092c6ea4299802a06e412f8dd4852f06d40a3c121048606ec0dc8321064a051c2f987be8243090c0dd81b910920484189831f106e17cc3e84121802a0a5c10f8121106d0a5e0dd81b7037236846ec8ddb0596478c411427da4be40e43b341298376) (ReplayFast.packedGroup 6 0x9748658c13048e135449d417982f231141c48c5c82f314642ce85b90e5e1cdc371867d0382000c0bc848f18be0e2462440238012023c2188443087a088403e81e522d2008c28c83bd048a08c478d8f190baa16742dc87370cfa0704018824b18820f4c78e44658b7216f42ce8f2b0bee3cb21dec009011e10c4221822104620ef2205cf531e923d3c2fb84b6877b0ef41258f40877b0f4c1248c4e848b00240478431088610f4110824b046209141e9838904923142122c3891e8908c61e383c503973dac243899a8047023c223822122d2008c0e58f1e8047023c223843d0442008c7a381cb878e0f1418d40238012023c22382210712008c0a1c24b1eb5008e1e28f428013023c223843d22d2050c8b4808f087a110c0e59169011e10f400482310442008c5e68d69078a456a011c08f087a10c40119169011e10f40048231048a35ec1e28c60848b16748b4808f087a002411882210baa115c1c483bd08162f446c38245224e341c39791190dc64412205cbcf04a235f21dec3c51af108c61e383bc8013023c2188447088610f4110807d042245a4004814303960f4c1188d6f1aea35ac6b685d50b0e157c28885f70b3a449c87c856e84630f4c01182311b2633dc0d882678a62055a118c59d091e175422b840b0dc61cbc89383890e310026047843d22d200245e98bcd07122f42004c08f046210c4221843d044201f410891690012425c1338d6f1aea35b42ea855f0b3a449c36890ee84cf099c1288d8c84cf16741338d9319ee157c2888f2084cf167424785d508ae11d412fcfb50815002604782310862110c21e822100fa08440f291690012072e6c18d8f071235c2004c0091ade35b42ce85d503961b9437186d30e5e43bc26f85b88397447c697824d056a353a004c023001233d41c48cf680130134298800909be11d487784570db2190c0e5866704ce097412f8d0909aa257a011cd7f0712362a004c531009a020c247859d001215742b080231b0234241f283ad0db2190c0e5866704ce0974451895e804716742ea84570046102c37586e30c861cbc33385b304ba0e242fd8d071a62228c6a84231888e10f48b481439aee36541c48d88811f08842328423011e31ec1248bbd07a6092c675408fa2d201f40f282110442119421d84350846135c2748013007e023c63f8c7518d6320c63b83e5036214c4247815719020f4c5d680c3010623742698143092e405c547868506c6051411891990ccd023e03e82110442119421d843509d200fc27883d30492091c1198bb5175e468c04744f187ba092c1238c9700fe33340b1816709df3e6403b413382660eb2274c3c7078a139e5e08c8104a22eb2271c5f702f9135e232822100fa08448b48cd3191231e429884d719be0f1427744d78846338421d8ce7036210d4671815709ae3392232c22108ca13c226bc3d309ed11d624784df09c243bc7c8840a88cb0884232847509ae0e24273447584420f4c26b824907122efa232c4e3044201f48b4803f18ea13a466e844108ca0f4c1248bb888cb45a46698cd719b2134427f8cdb0b0e140423a848108ca0cfc316894a8a03238c316908089d301f48b48cd309fe335c27185af0baa113483f84bb2101138e009822100fa45a421784e319ae334c66e8c7509fe175447182c30a8e16ac03784e889c708842808c7d09c60f4c2734501844214041e98503071213ba280c5010a070e2463c4501844209241c48bba89ff153c27ec62911c113c663c84f109ef09245dd44f198f20f4c277c24b19c913a61258cda89cf092c67644e384922efa26bc38918f913562b288a289a70f9431f83ad0712123c63e842318f5132e6578c6f04ae2ec2264c6cf0d9a19f437384c8844301f40f291690442132a232c0771292014423244cb9a3a38647238ca5087a111c2188e5b1cc639642ea851908ae16742dc872f0e6e1b8c33e84c986b6112600181c0881f38546d28e23036214c4712840f1c3d0abe009821100ee00641b14221855e0884171c07d042200fc138804f00ed0abe03e84cf11c2153c00991690a4200fc03b8fa905c6112415785710c4220840868ca91ce2110c22384c79cda17dc73942af899e23842a7854700260ce48c282af1292387420188828893108c8c9848a85c7133c16ec62f11c1088611082e311c218bc8b4807d05c60b74470854f042200fc03b805105b6107e503913b171a220a171c07d22d200fc318862900ee18b4089829d05bb38741c48e14853b238c4418405125227cc49c422180fa08448b48521007e10ec21e8435084632c46428cab18de088431480771f520064316855109ea044c16182c705660b7419683011f320d3492a8f6a844310f46538c9b19420794470854f044218bc50342218b3a14641ab85310362112484082e307fa1a0c36b87250d2e1c3420f829d0aba327464c822111463232262c949092112fe11684f30c4e155225cc9e907b912de28c817d2462000c018872f18aa1b8c1e38179091e3cfa25acd3f1c32079c6d741ef83de07ec67a44b184e208a424983d3095f37fc7b44493a04202641918d1d047a3732243d0b12231116622c8a39080228d223ccc630712313222cc3f707ea294a227c477148911264eb83f911750436086844588062392207ce1702ae386a055c357015503de06b814f005e074c32980f6880f))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c0b2891b190204746c9833f00a6122c8d7888304f2100c4ea80e713910d3e114813d02423e6419fc2a70049089e15782e7011608a489484f3049e091c0bc812104262cb419f891b0232320482f804102be0c2c7b782271bdd0cfe173808b049e091c0c381890e9a320408c891a855f0b9c0458229225213cc7ea835100fe41e40c2800d04260c2c15081e2853b189c110c62b13a506b613a862f132105e60bc8247046a093c1268cff1a92421c5e3417fa29a24ea0bccd370466092c1248ddb1d2a421c60a41438bee17f471a40c1872a3472055c04f2385002603e80030a9e050c0bf803f1f5201dc02784ff001218ac0558e611a3a095491584b10e8e38aa055c01900260d8c4e9400980fa000c27f81430489000e0d6862d015605e41e8800301da0024226817f007e3ea403b80a301860b1c0278051069a28dc060400982f2050c0d6862d007e45a4217846304422524248808b001205fc061862f052b220c201841e844306b40a19169044210ec217862d08c6252413bcf531b02092c72d422182f2050c257808b000603b401f82c7069a0882113c2ab044e0092133c26704ed0a066948f751cf9099e12f826682f3050c0d69169002600fc7d4862d02f106c61968632835b06c40d68143001205fc01f80bb053a091213bcd1b1a46347c07b8bc484cf39d472a8c0f01ee39a212fc51504ae3e6c06b8c06848b316480a8e60836306b42908143001205fc01f855109f213cc05d88c7053a00642578363225106b6290855109f2050c8b4803f0c6206c47ea8fa9014606b2118cbd5212e348a0d8c34f007e06c4110d17b09dd06c631885210aa213e40a19169035b00fc7d48179904202ac6304143828618940bc803f02fe00240a18577017615cc1e9807d055e3ea414e822d092505e630f814387a601f4290859524aa15e42a8856509fe124a099c54700dd030e0098352818310bc86682c281770b6c0288076815700fc211848b232601da04ec2770769023e4f98f310bb502066e58e4c809b348c6e8823f1ce90026004802f83ca01f2004c009078e0f14921400b89060cfa004c0091a7e002c1e981791c31002e14a8e188013023c005817f000645a4004802f1a7a3abc70b80830cf61964324824b1d620f4c60d80c3050100be01783d3009a33cc6db824b1b49013601783d3036214c4040867301060e2402640838a32401a040c53103621b8c1c4804d0102108c7d640818b5e103c1258ec1080e3b32026cd491a8a350c0ab84231a8100be1f2835701da02046798bc70762344c0d8804d0a6200bc04180c3013a191c31b86cb0c6a0dbc1d680d701aa11542468d411f8e34aa040c3e50102146401a81c10ce619ec33c867f0d96196432487250156020c12483af1c3e369454d84e50502053c1fe85b9017603043348f9c81571b8c61183891842108c2038c1e801334ec70a800904920f4c60c408f801605fc0019169079e10a41e884350156023c69d8c1904ae3a9a047c1ad07ca050c099808e828735247608ec71b6e14642ce8457009a14c4264836e82670f9488186d90cfa4a0409940ab9b5e3aac60e8e9f1d7602ac759400b82fe002c1e383c3078a088421781ca8017000c8b4814304623af421d842f1c3236bc74f8d3f1d563adc75a8eb3036201341ab8035091e115c06b840d0dd6002c0418c1d07a60a52118c4411d7908866a58ecf04ae30a20a1d16902863854712843b071238720d6c3891d59050e8b48143035a10ec1108d3b04923062110c08f049204ca0d6cd4b049230a20a1d16907a600240a1843b1a96092c7674009801234ea0a1c38900473b1c1258d42800745a40018023028606b421e84471d920e2475441ad9972331c21d83891981050e65e84471d79008e001822100fa08448b4802302863aac65e8daf1d3e34fc2218431036214c475b8eb302ae3aec1e98179849230720a1c3c7078a3162011c003044245a401181790286110c1e18cba8287330c752843d028505e60bc8cbb18e20f1c1e28bc082f310f421881790712127c1188e9c82f3127c1188eac8047000c8b480231a7631c421e81338712350a011c003044245a41248023026610f42218ea502870e24761413397660f446614023800645a40118133028610c475083891d7d050e6608389197104ce21e8423197d008e03e8221049206bc001821122d2008c21e8c8719722ecc29883d302ae3312011c07d04420924001821122d2008c1e98c19011f0e246104023835e00241c48db104ce3b1a004c24b1d4d000e110807d03ca45a4047843d0886111c2188009004604cc00181430a32092c0bc81ad0b3a123c1228f330baa119439787370dc619f42248410848b123c1d483e509fe1254516894105de28143189150835b3d7c1c48f2c82f33cdc1c48f62828745a41258f3b07123d92001c1330012023c2238221028604cc004808f0862110c21e822100fa07948b481790a3206b40e08003049614642058f4d0baa115c2ce8fb506b506b628c86790e4a092c2058f4d0baa44920bcc24b1e4d04ce0118009011e10c42238443087a088403e821103ca45a41e9813302f206b41248c42835b14641248c5518a6315c2ea84570b3a123c12f41798492316a099c133049211e2099c24902f217546238c5f18ba0f9424781ad0db21bac09941ad97c6190c34d8667035a) (q (ReplayFast.packedGroup 6 0x2e3a025cb410616012c5a1430b870a0e1c5a341f387de07ca153ccc516da046c763429d913e232c47a88fd131e22f2127c089014505e60bc828f237908e608f811919d905e644282911271043e04782911105039e44182ef05d209e44e440cb83c20d7408781908007039c001817901960d4a115c03b118e036e00c835e8197039c0bc803b0e7a08ac00180e7053a032c06d824f1aae0e5c1c582a681b7366c1cb838b1aca036c6ba4179853a08e40bc800320ce238431882130df90a7611580cb1aa2093c6c34239847205e6115859701ce032c001829d049e2c6c6a88399071a35340bc8d4e853b165c5968d8707320e346b28d7502f30f1c0bc42398456000c07380cb04720a741278b1b1aa20e641c682a79a9a036c6a7429d8a6a2cb46c38399071a0e8c7e48d751b261544242905a847308ac065829d049e08e46ab429d965a361c1d28d9a8457039c001822b06a60a742ca82a68563281c1fa88ce854f0a7411580e70196000c136851d20ce0f4c89082710162188c7ec88e122ed0a7607383d30196091a126c18d031205ba115c22b00a6231c073422b8456165411585350a3a039c1e980cb0aa217a48c64247a36e091c58e83a51ac5091e1cb8399165508ae07383d300060f347e081f3a3722e0a093c127051a0a244d289a908e2268a093c93f024e0a1c468405b8116016c82f41c98b12031446a417f8116159c4cd8391078105064b2831f064225aa073c1c901ce0934065915f00062f440a08bcb05c62bdc1c6817f1799050606580e7049a2f440a0839915ed050606580e7049a2f440e4915f03e6000c2ca814120ce45a41c08bcc83cf00f416341c98196039c1268bd717a20e5c1c583a517962f341138af6838b148c304857881cf032c0e4800301ce419c6a881c522d200246a783811a9907260658d571aa208ac11c40e7819607cc8af80e70b2a05020e2cb1b0196457c0018d5107320e346a68d4f02ff0f140bccfc124e5050628e8565069d039e0658d570196354411c839700a6453c6a6407980f20022065c1410496091c11980cb1bda092461d800302f2419c6de81e702fe3b640048ee701ce2dea0bfd06702fe2dec1cc8ee682ff45a476f83811dcd05e60bf8b7b215205e20bfc03b0e79050612380cb0496092461d8ef31dce0e2c1d28edf143e2dea06dc3c707e5016e045874d02ca016c06d4121838a2312065c0cb0b2a000c0e4817f10ba0504138818d0616062404583d3048e0f545bc8121007641e414e83628283032c00181c902fe091c2ba83d316f2022c42e8565024200ec029802502820c2c158833903a201d20bfc0cb0b2a091c1248c39019630c4316824704920a9c00190670392159493a839718560f3c1e28c37202e30bc1d0915102fe123c2118c32854f032c2ca824704920a9c61c4343850646e2157c5350685032e0e48565048e000c06583d3055e0d4c5bc851d0af2084c1b743579db62dd41c38ed286a709c405888c6855f07242b28353019644d41e9824716f1032e0e485650492091c00182af20ce0d5c28e857906de032c61580090425032e123824917c2079c001906704ba084c8b48c2d0196199a1b7c6250df90d5e00182af20ce07242b28249048e0d5c61585250af230c431188e086af091c1248c39072e30c2157c1c90aca092412382af18720d4e28e834f8a6a15e41a1c61f0aa10abe1248247054f000c1538c2b078a30c47e091b9071630b2153c50f03fe433a14ec0df02dd0726123823303920f4c6f0800320b237941cb8deb07320e0459f91691bc508d6230837883e707cc11a824d178508e66a883a5163508ae1cb838b1a9a353c113c03f207905e677380e787460e647788ed9087a010c666807f0876108c0a58ef51dda14648e940038472039c00181ad0436084c115817922be2c6c6a88399071a35341138d4e845705e4125824918762dec0bc8ee707320e3476c8edf044f010c02f822682f314d409090470aca147400b809104560ce47b8830a800708e4153808b00760a744e9862d0686189c001809501ce05e46a880c3117e246c463888305d202ac2018b8c854f000c11c82ab22bd0a7600182391faa3ea4823907922bd000e0d68239012a039c1258249053a274c15790870116189c1149079027a0c2c1a1821504963b9c15383eb1dbe000c1c08ed8854f0a9c47843438076014c11342af81ce08e4125824918760aae7d49046853b3f547d4904720f230ea113d129011613cc113822884730a740738d01046e2f2411c8d5907a6353415782ab16350abe14e80e71a0208dc5e48239055e356219fcfa920f10abe1e98d4d1aa2287c1c08d4e853b039c11981c9049637b41e98de1053a2cfc155c3991bc90a7612580e7046637b40e483d31bc2379450f83811bc5039e1238235049e09340738d0f17860aac14e83d31a06341c1cc8381072a2c546828d09090a198a155c235048e039c1268bc3049e343c15585950a3a0f4c2a88d030a6634141c08d06855708d412380e7049a2f0c1278d0f053b343468383d3072e340a073c1ad053a039c82385951f52086a14ec0e70aca421c126824702f2274c312862b0af20cbc28e852317ae174c5ed40e781ce06b2113c121004a078c0a082ab0615039e173808b04520a74127824702f20d0c09082af13a6089c0319079007604f4185862d13a2) (ReplayFast.packedGroup 6 0x57600190c706020be404581c9012a47ec145891b033e06441f782230656000c89980990622028c02183d702b6103c21b848b08be100c1fa8445096611540e2889902ba237223cc60b0a990c264ee89e1061225b223ac04b01b911c629a8dee846745dc1198176854f49ac3059254847309fc1258239054d119615083368457003c1c981190455115e16184370b8217241eb833713d20c3a224ca51094e12844c3415ba2f2092c0ad441fa36212cc24c44118a420d32207cdf1049645da205cd351b3a0aac6c643f39d0e3c5c78590db09ba414a0e2c24b038a102c5838b2f07e62c92205c399005a34c46c48d7f06ce24b482941c598e6359c6af8d2d1d0607121f3c0ff00490d368c6824b067f0f9c19f8b85072a2e7a19fc39d07463c1a194c213239e435a155d0530d3243120e2c59f24e2414a025c225070e012c11283872436092c6254001838a0f94000422180760d320e8c8bf08f60a2a000c2210b2e071400082ab038a124c194833f072e01548a781d087e73e9c7dc8020867f0ca4071838b0925088619f800104410cfe00081c51f520fcc19f89d300062f641fec32704510fce0e283e58076000c1a6d17b1f520d321dac33d03210cfe000800313a60ccc000832f13a615ac00182590c620cc41938481033109264e98331067d038e071823304922fb21c9c3931bbe08cc6a4439384964692073c91b01ce22fa1bfc07f01160cac11441c584360714000862f04e907460e8823304922faa194c3b5046609245fa430b861e0cda148c3b907dd0a2e4e8828d21c109ee13d88cb04f2273213dc29104f622da123c8b5048d09768cb829104f6230212cc91f052209ec44041c580020712123c8c504f2272a0ccc0030622091c14e827913ba27844b681991399091e0018311052209ec44988c1116e066445d42378ada09620ecc05d06f9071610d899081b7122c262404b8492456a007cbf704964622000c00100fa003c13681c520b246e402583d301b6092411b83b501c60e4c58a41c5801e0ff2065c947050e0a24469407580ea0a2c8e4401586fe0a24145888a801b005c006400f800201f41f28015001e0004065862b07c9032e31790571ef203742a1853d06fe01ae03688ae802b0f9400180010c5e022c899801520ce2c4c1bf83290389005612383e5000641ec317808b2266000412e801504d207648ac837f0616010c03f806b01950c2e00183e5001e18bc0e2830b20c6416c1808faa848f0f9400182470653010c198807e848f0004194800316260f94317837f011644cc83381c587ca003c123824b0c6207144708b9f023223ea194c00307ca003c00082691f120ca4021830a865301fc035832902c6450c0c884f323350f961f2800f0b2d0f9600086fc86ff21fc148891484870b844ce41f388da47da03ac8ad052226f2007c00304860ccc193866f015a09c400b800f1336000431791210a4a01d40f942438002090c2bb86fc8487000403e8242869f473c2454243a2b2090c001856500021bf43168627069e0f147e0837f04e249d40c7830105aa0b7c1a283e486ff0d3c1e28fc10002090c37e86270c5a456476b91b9068a2e241f2848b22e60b7a1a7c00104861bf4313856500060dfc1389275031e0c0416a82df069d0dfe0008269170607cc7c4905b239e266a121c0010116090c00691d084870fcc313862d07a60f347e08243000621741808001058645645c1837f05ae0b7c1a2922286ff3e24042837e87e7090c001885d0602448429182c28487000c42e832b20c107468e28d0281c72f3411b8d0480030004136821b04de015c82c80772372231c01f824281b72be411983b523162bda006c00d01b50006000859701c5000610d8003042a073c12e801503a209a400083f286c727941b18a14875b067c442423984722c4408e8ba4838b33bc668839f162104860bc8927021e04840e283ac860b404437d42cf82d601fa0e4c30502c60cda0e2c2cf0d42197c147847f03922532071c1c501c6085410d81cf118e3de4315903100060c9c5ec899b184e3ea403b822f002200f401f84fb0566139c1ef82c3086e31842eb811d0c3507e6521829111d207e218ec8e118b108ae64b8c6c81c7071410d831d04562f6410a81d1039a073c8a080031f5201dc008803d0bca038c161822f09f60aca1d4c0b504d223846ff434d869a3e64463431d838a08ac10a8c27039a043a115c21b22ae08aa0e4c2cf0d3a1cec147916b039240fa085c1cd0386042a147d19d051e0ea2112c31d22cd038e12e80150602089407182c287fb41648dc8b48861735cc125830a869f0d3c1f241c5843608540e7914f042a073c10d8003038a41648dc88c70487124c121823304922fd41cb8bea8487090c1da41c58aca07141f9cfa900ee19bc01e91a287cb30741248d3e869f0f94124834f18490f9669c83971a8d042e4938179021e042a025d059237235cc119804a8217120409083ad0e720b3c08588d50d42197c6d54323a0b2238419143bd97a604745d643b59a1a08dc5eb43b1899a2f4c11b8d08875b230c14889e687530a44469412180060c44146828f02410e461828385812219ba1abc357070a2dcc1c08b70870b0e341cc8ed086df3eac245436385d224da1afc32512790d7621a83dc86a725f418c89f8869f30741cb8c1686172eac8b78b85070a))) (q (ReplayFast.packedGroup 6 0x4b668e8e2b04aa3982093ccfb126d04867088d1304aa388a02ec05d046a0642087c3010bc60b0a085ce31169a0e7c71340ef800248da040c0010102424405683872469039e58b83991a2d038e73882551a41037658b8d19070e345a06dc00101b60374129824119f90376000814681b7000484540cb80020b9c68a8bfd04ae38ca056c001240502767be8e3c81230004077407b8002484a03ac4551c7a3914706845d055638ea013c3a11c81003e28a8b368007344468f82ab1a51000603a80270006000400784790c561bf203ac00100ea01ec108826d000601d4000800f004e3ea428e9121065a19ba03dc0270122274a03ac001004e003c03d80748123009c000800f00f7000c31582a680eb00040018027001e274c153807520b2084c8dc807b012212241914091801e000c013800113a60a9c109807520b246e41e984ff046501ee007807b01c60ec41c4849280f70f4c03d4075804e0004007851d22420abc109404b8ac60fba013c00f0b2a0002011c013026500560489170801f000400785e90139003e013800f009618c403a8023002a11f4630409d801e00042ac804b8c5e009e011800f0002012c013809d001e11f431480ca804f00040568023001e012c03e80dd184e0464273843d004e0b7c83d800308ea14cc8ba837c815b008c6309243004e003c025802305be047c08e907b01ba3f6c273409d8bd23182011c0230c56009c0118001001e000c025807d22ae44cc04e40238006036c8ab91330046003c03e80ad045618bc00a40ad8002003c01180030c5e106c05640db801e2644317802380060004007802300fa09d48ab9133009608ac37e846d24f2450c18080db1f5618b424540db801e012c000853900060c4416f80e700da01c449f88a7114a067485a40ad864e450a025c04b051a0a24487404b910a0a1c43f40238002003c2ac862f001e01f400080230822264a011c00f00fa000493c8559004e455c009800304e2419c1369275031e49cc180815b05aa010c16f91850c5a049c0114027835a003e02580010bd2012c315800f18c2012c013817908fa18a4147400f809618ac000804b004e05e42f48003001e088411c91572265012e0258631015a2f6400780270002000c613810f039a084c1388fa9031e102488382d4815b012c31880270006003c110810b0425012e00780270002036c05680db17b2000c0258027001e40c4193899b0002084c29a80dd0812154411784ed0a3e148400f82b3044a0f7c161839d0872318206dc04b001e009c000800301b6084401d826d0812465206dc2130006012c193800f004e000420483a9228609ba056c21101b5012e0568027001e012c06dd067063902b600780270006012c11082128097070c0e68120801f009c4e98631004e274c3158001001e084401380ad184e0cbc4e9800304b20ba412391af066207e402540ad804e003c1248002801f009c4e9862b001d02762f48238801f003c01389d30006096406e8c27023e0cc4025c9d300060c9c199819904a209744e9800306220cc4193819904f615b414e8279061204b44b6400f804e0cbc007800304b2012c1c9822b05d20ad41b782468097274c0018327218d003e0138259000608e4899808b001e0e4c08f8e04804f18b404e80270002012c171854f0a8e08441f2906704e237f40c7826d2302107c88c91a907bd0276013800100960b8c2a78547042218bc1f28225184e419c1388dfd015a06248c0800d002631840f98139072a00340f28077013a220c06d803d013604ac1de404b8c5a18bc02540e79632092c5b6404b81ce012c013903102d6037421e819e82d7039c236804b004e00042a785470a72000c1888bd901ba309c10984e7043a220c0e181cf04d20464146861b06c6249485685cd0e061bfc34f873f0d5a17642d782c30536087c168817b1245039e02580010a9e318406d81c501b9036e30d847b126e0a34444404b800647ec000854f004e455c2a38013042607340e7804b0916039c06d8043078e108c1a3833d1f8237f423540db8006039c0b580010a9e009c10981cd0096122c23681cf22ae44cc0098539039209bc11583930c36220c1468363124a42b42e6870301421cfc7fa80da8393000c24591fb22ae004c13480a1068d039e000854f0a8e152c0138213039a012c236800322ae44cc04c831101ce09bc1158393031a186c44188ff083e0a34182836281cf455c05180432266188419b81c90602115a025d157002600041a68043078e3f04939882100460a5413b4027804e012c5ec81d10c5a039a0e8c0031f520ff2073c0270002012c5ec8c270a9e07446308fa901ce122c8e78228833f08941cc8c58809718b4025862f1235012e01380010a9e067c24580dd0006309c109811909ce10f415a82990095067e01380dd0002153c630862d0516067c23d888d04f22482145c48100da11f447b41c5823e309a0cfc88904f22472013c003044218bc013415d8ad20ce206dcf6d08a102de2388212804f00042a788bf0c5a0a2c23d86210a8e0794001891b23f6009c25780db08060fd405b8087226608aa05bc013016e058c050809f076902de04c8311066e104c19483f11132404446e40278006022c863809505f20c040ae832b000644cc0518027008602dc1eb834d07d610dc245845d08aa0714205812b07e5) (q (ReplayFast.packedGroup 6 0x31841d3810e814700040a081b5023e07ac02180a300b507ae0da81f6823f070c248827101de047c04840a381160b3c8a980a2839b188c292862d2241071e1e981f6837f46e40df414180b60eac02d862300b618c40e381c3000205047188e2d169a384408fc5d7023e245a0e3c1c70b2a15320e3c1c5036a016c31881c3000205047188c9d1c5a089470841c584c6418406541b58ab218b402d4137952e417a09ac26f2039007670e801d1951048668e8b5504023862024c1b503de01248c340c39fa6232470c405b826e450409a81210a72000402d8e1d026e04d473881c70a420c1469080e30922318412a808b00860a641e384bf0aaa450c30f8fc10a6a0c9c06181c505c5071e02d8001243d07164cc81c5039a08dc144413780b6000409a8b590002156409b41bfa35e3c1416d413580b606fc3138134837f000491041379cde0e9472d41358002016c09a8b591fbe3924000838d1cb501c643f88b105de229a02dc05b00e20bfa09ac00104a5016e09a805b0a3e01c44c9413580e200040da8ed680b701c44a4805b026e01c40008ed724f204d429a81c71fd6032c7b581bf239e07cc4cd8342837f0b7c93b91aa837b047c08741b1a35e18bc16f405b826e01c400089491dae49e409a8535038e06c48a1826900b6254a0d8c26f20b2063c6fe8228826f00045a583a31c3101c631381bd026e01c400081350a6a1554290825282f3047c08e8b08826b01240bc4129848e0e74087cb5f162e095c57d4071837a01c42e3855880e3043c03882c6824304d42ac410f837a01c412e81370002048409481b10b9e07bc5a58c9b1a2600a40df85e3021e0b0c7128f7b0832386c866861f0c560b4c0b1819e8363106c8a18327036105ce28f8552825305cc048412182e6490a038c1bd0ab204d409085cf00020aec15a80711c26389468981291c1501c613f8071026e14841e881a703d509fe09a924284bb11f40384173826a05ca0f5cb3509a207ac6a2420f89821724229407180e206f60e1813680e301c42ac417385e204da038d1410c3e01c44ae89590ada04dc09a833f0a42069c59c41358c3e0a641ff4071826e187c03882eb04ba01c41758173023e0a641ff856d014b00045af40718b8e0a641ff853900020294529807116de2db42fb862b16d2284c26184b3026a262452486b9060e1a2412b820e814b173c2e3829907fe06f405290a30ada01c45b78b631616077401b8308814b0a64290827f0aaa14d459c8257047e029459e826592a6450a0dec5cf0b8e0a641ff800104ca0ba42b680711a262dbc5b181bd03ba0c267fc836685d301c45b642658a4210c42aa85350a662ce4231856d089d09763158a1283bb16f427085b682e718ac50b41379dae45040b981dd026e14e412e84010c3e2464173862b0e5a0ba4487425d88fa077209bc91508e626d430f89c50c5626644d39163239e41747d5825d133e27fc4dc829b0d6a04dc3aa41dda28205cc489811d023e26f414c84771366187c4e083ff0c5615b458881c5134a04148e783211e290676000926c82e745040008539033a11f448a84010c3e2464173862b0e5a05cc487419d853214e40008913137a187c31589c107fe26942b68b6d033a09941d186bb0e4e0b9a083c10707cd071e0e381dc85e30bc47c0430596b208046904303894a23ba17fc1c31dad07ae5b481eb1b650bc629a81ee85d31afc12e42e7800215b42c942e580023872171c001123224544898911121e15b40d2857b23ad0486000812085c3035406b8e88850f13ec14342d589760f820b3c4c107c1058e0b3816303210ace4f8835281270f5c1f88092855f3dac18080ca804f009c9084209841207ec6c24027855e009c71c42af872a0aae1cd8e5e83ff07fc69f42a18c46153214ac039052908962eb811d122d073611281cc853b41644cd897684f700e413d429989e613ac2aa419f858e119416140338066067a14ac031006a2eda147c38b1c990a3619581aa851702547b542899222265417089a0850f13b42bc41298b3e04a2140cf7f241638842e88e2484fb0ecc1ec427b80662f1213cce1b17f6385c70f80f7193509de267844884eb0c6c140404d80020132138c0012419098e0008dd4828b05141b6406f802601ba088c11105fd0976000834a846708cc4104259800248ea129d22d243d09466378c8d047a2ec2124c2f111ad038e00080e31c59091e68b8e4304ae2ffa120c00109950576009815c824f049c120424396ce07f469f4127824e0bac1788a14848326944df82ef122507fe0ff8eb88473098c2454235893a10b424d42338f56120423d87a484571e541b1422988da483a0e6c1cd127908961218918843f24dc23b8a0e843b241c23b898283e30cf423341ef8092344c58c81f119e505ee6dc8d5103d62dd20bcd241162d0126024830303fa07ec599409d82f6056c04e4101896a07bc0bc40fb81f60404012420b871a356a0fccbd50482342a0e8c25304762fca0e7cde9186e08f46aa41cd93560b944f541c996d23b2c1028d44838b244c4d282e1132d070e13e820a835b0004912419f806e2eb20cccc111a5208f46eb417b9c8e38e41c18e5a82f334746d381e91c3105ae0008bff1a2e08f46e4415b872a0e2471b4073805601ca09cc1690271051e150830e82730ad4185406580520192099c0012465) (ReplayFast.packedGroup 6 0x27b4463848b00aa11aa1a6d193118d0d2e11083478b2a10dc21d83e081cf039c68e43438a2e3eda19fc08b20f10cd61db83ea829f053c6524297a0c61b8211dcc6f195e095411d4183852e060a199c2970c8104f62e4813c82d3038c0b48c60864b3dbc10943078002412a09ec105066a0b1a06dc15f027a036a182cf6f03c10c0e2bb88e085bf347465282df1cc50bfe04f80fa85ef1d34163419987be266c7b5413f80020662066c13f01990bc6190826e81f3046407c42e9829603ca158c5e324d507a60f4812a852f000414b42998de612aa13bc21301450896009822520660a241bd426f8562100c50342699c4e04ac68a426784d222b420289bc847318b40008595047210bc22084470a8e079429082411ed6170492189e9023a099a11cc43b085e11046308e5b1cca39b40098043078e1254729848f22a22a5c0f88238849b0bdc19b423d9c5638a41c08e268477000464e4239823e0faa105c07d244906ee1cc8132832719e439291248283064c9008140817b2ea473a80bd18c905462898150817f0bc405f80c5182106b60008b60834748941659190833706b463c8029164501ce1008f9a800b3e6c0028072803f478c15140118022007a0cac19b099e068a049c18d012503a60dd80e8823f14cc08f41038312040c1244193832606540cb888482a70004013414d82a60ba4611814d198506b60158035161d05ee261824c82ef01a410c41498586254c86641478bd2028a0a2c001196104d671c812b1a3901760c6818902d9008e02e862d020a10f421c905f011a0f5c02e81370082021c819807f1f5210f402d81350436008c2a7823903b504d602d91b9026a2e0a02ec105087a10e482f808d07ae0104819807f049e06b44b8817b00ba3ea40a284830c620de418382b304160fdc11d8176828b041482f843f087a10e404683d700ba3ea40d6842702f60104127807f12e209bc0a2827706220c6c0a3862509ea21440d5814917050176082905f087a10e404683d7035a05ec020824f04de021c81983051f5201720bdc08705fd0176470805d06660a640f2823d160605ea02ec1ab00ba0c0a182c3d709060fbc7d4837906072e0c1538356835b041421e843920be02341eb82c1020a417c7d4843d035909de245826f820a10f421c905f011a0f5c0439033090a3ea41f783790c3e0b045c141e384ee491a0edc26f03b60c940f141fb894e0c0a0a1c1fb02860c12118c0010462302c12b8e7482a30544198c03721ed0cbe463805380a601a2160c51d24aa17a42a84217842e028a10fc21f09020b02194c38907462d42192c54704350c8e299831f8a3e439a18ec15101e50a862ac899300b50a4628c802b0402070201ec009207a004c01e82a10521079e0f38076806700cc7db431b837e427a18cc03100562bea18bc5190b6a070214ac9530cdd0a1610d80a283f3419c93940a7814e15f414281f880670a5401942fd85fa40e218ac07d0145015e86b805703c503ae0c680ea840b2f1457d820518190c4e2008974861f0d741ed42c185822874192897e86171494890830e861317dc9184307860e25cc1898978860f0c6418f89f4828717ec0a18e7c860b39d42fc8e7681b7032c1c280da816f02dc10d42998532354217fc3cd07dd06de0db805f004908362f38558839308340e442f7856e0c3a11ecee5047a3542160c321063e2632121c14f0959068e16081a283370b04121819b11a503ae0c780eb0491090e16081a3126d02a60548d170a1e3902104d2451a49007e00f841703e1068e0d183ac8407395c73b848f1cd5050643e8900824304840a0824283ff080c10481fe8407397c68e82031c310bc65d08c5b017a398a176c0bd177508361068ba704062ca2128c00104a1091e00082468417082c8bb400b8906002a064c0130191097e000825e83f310141ba41d1a1660d420e7c1d103f2073a0a9c2e902a605445d942eb8ac60ffa174ccb71d26053c60a41d183a2073a171c935080a236444a88cd062a2282074c0e9059d0b7e4ab8e5885a73f040ef83ea859f09241f742cd9c9e0e345b0400b88c610a400542aba3723f0413842a180223ce2148c24907e10a2601282490521009e0138288853304ac76942899cb60aac71c41b183622ffa136c26d21ad02c693280b1016a0de213fc59f17f109c682d8fa321ad09b682c91b904d9087610e847d08de240a134c403080222ba12ec963094e2422124c0af07f5015e02b83f0847b08145ba420d840208346cb423789ca15ba115d03b14620ce2114d12d0ced0896008916c841708941058b1c844b0e041cc8b1e843f089410f8900844b0c7c1af41798ba6142c0324149883a088c1bd8017029101c60bc807080b718b402d421f8642242a0fdce351c6617dc7174061822a018202dc62700b507ce58b8b3b047a2bea0e6c06d11d906c6606839f15f5016e10981cd00b606c424541ef976202fc65241eb914e22b444888b280c302cc03041cd8002384c5a583991c31071e4418403045506d610f847d08de24ca0bcc17905d609220bcc88505da22320a3c2bf21ca0b1a0a0c1fb040e2c8a08fd2510599019e17b80670381028e02d86290145007664781790039028e0da80010282028c08f805b0c6207dc0e6831707560f3c31184db066e06140a3411f80b6071c31682a08147000405181b51ef2)))) (q (q (ReplayFast.packedGroup 6 0x105425c40118c5a02f404380c11a2d000e028854f0b2a000c2a3854b017a009400981e50c5a2524008813502b623c491640518b2a153c00185470a9602f4012862d129201641e5805080b3004c229844b07ae169c19c83b7013a45949164025878e0f443168949004a01460ae841523d2014423140258c5a252400980110c42010c04581f1046606dc012842f044e0164030804300262524045833d00fe058c0a1810d025902f605e80030b2a07946308e711a4232a42c18043078e0f447298e6d0abe02fc739842f1ce2348428a8ca904b2038c03f814b056e0b847ce40bf8a2a020c2fb8228817b000c2ca8c6100061654071822104a502ee19986b4816f04ac72140878a9e021c108803f1a2602ec68e862f038d021e0208c6f0b2a349c001854b0a9e151c0098b170052046c4a48621016e34a405e8d2308520f0c0438462817b252408385f708f6257205bc4550b0611042178d231a3e035c05b88ed029603c432986550dc61c74862835b1a22139427082b70ade17f468a40b780263ebc06340418082000c2ca804f0a9e2522020c0030b2a0104027c16918c101060208595009e10c421683d6809f013c2a380030082021e23380518316061c0c783ef0445013e0018087009e04548388212809f000c23440418006004c0278041011a4614027808d0026010419e800300a20dcc0704051809e0f1c8b4922c809f000c0438595009e07e4145404f8006152c2a3804f13d21054231404f8b2a3daa001c00303ca04ac0288001009e039a023c0011cfa08fc6eb40038006165402880011c85000e00081e50b2a01440018e3f1a2e013c5a7802b016e02f428a854b0a8e04cc12a8e27038244dc64f8d170a2a38fc00985830ce619dc34986e30e3a02fc2b78425056e38ec7068e8321fa129402340bf993e13942ae8339228616a42d382f91c1a3a0c14f40bd9a2e14542c18e450bee04cc12a8e27226e327c04186790cee1c9438e82370e5102de02880030b2a0f82010cf930041000e0008051009e000c8c840a58dea122a001c4c10a8e1654028862d009e152c2a780a50916130c00140759c7604ac68f40479f3a0cc468b4003884243b4316862f05f6115421b843908da079400981ab008e0fa4163833705f202dc001812b00e902de18082a902b9011e1f7819107960edc0238339051203942d640a580a2013c8dc805a813f04ac1234051816e010c02883c707d6151c04f822480a310d40528051087a165405b8423008607940008cab1a46399c28a80d71f3a05c402640b78b2a10d40288230814b01440278595014a02f421180b6817b10d405e40b78c5e01442a785950c5a122c21a8ecd0636220a052c0510b2a0f440008e7480a318b42ca8051014a02dc05f815f084604a406283c70c4204dc0a5806d01e600043298e691caa1b8c2034137893e0f1c24a81cc8253057c211849f078e125431080a500a218b40e6815f00860f1c04f40c58c5a02dc05f85f70c420434288842303ca160c062855d0ade1c8c38f867d0e4a020c9188d7e818b151c2a5815f016e02fc2fb80130c42043402880a500da108c1e380290b060ce42cc85110bee1ca439a87310cb21c7407a856f01ae157c79e40bf8846165405b8051087a160c05f83c7000232946538caf194617dc288855f091e15bc3908403095102fe0528051087a07bc06282ec816f013c02880a5087602fc05b80011a5102fe1e380be816f108c21d80a500a210f42ca81e5016e04a40628f5a816f165424f83dd0846125421d862106d610f4125823f1bae01fc04f80b6814b10f4027843b084606b405281e500022c2458b8057806a015a052c00116ad014621d8595009e04e40528051009e04e42fb81ac80a3000402784230272127c310862d16aa2d5c0868faf11e6123c0288b52826304dc0984051878e014205bc49f029618b405b4139893e04e421d862106d6108c21e862d02be0f1c0008495026e04c404f80b7816e17dc731820322a102de08682de813f027c027801307de3f040c68189054602da0afc423093e16541ee80510b2a127c0e54139884610f421d859503ca0004094ccaf1cd200a4094413783f623cc25188f8825332bc73e8d2700af020c33d86590ce61b8c0be8f9f094a3e92028c4230b2a013c2a585470876014482c8013086a0f741db8339054a015c10940518a96151c0288fc113d216b41549062822706ac0c840518b2a0254187404f8b2a08442a7804f235e044c24588c7229e0b52027c3471f5204a409b88c700a2013c17b4137825216540654129844204a411085950a9e490c317862d038d04a62ca8244822f384c0958d12821f219c1aa40898002043a043c0870a9e152c10885950a8e004c0008c6124860224223844304ea18b411886210baa25240de810792b6258c12e84a104562552044c0010251021e0af90330026041c10880870116076c044808b0a961654046854702ba17041524089811602340448117086604dc2d58621057e18bc09c4137846a445a08bc15f0422045c0c38189049e0bfc04581db20de04dc0df42ff8082004c070424f8082004c00b805f2309045e0af80410422093c02080131ede0bfc043808b23e6045c0ed42ff9ede0cf4070c0e10049057e0b2815f1ede004c17f416982d2418424843478bce10dc212843f06960d1c7d490790c5a) (q (ReplayFast.packedGroup 6 0x26ba080c62d137d03d609e89c680530a4c2028029062901ae035891481e70e8c5ae40e18116458206ac8e10009034e68b8b17073e3492068c0030435014e029914e81770c9c14640b99c5a38442eb8e30813b000400240738326020a033c347041900f628f8024800b02740398e5f00ce0014731803d194a3474287842f1cb2035c0ff8f9a813b027401e8ca50052396c08d811e813b34740f280731cbe143c01e8ca5006a00147318067085e396406b84411cba00a472d8f9b0de2474c33981290dc60f1c728848f08ee1032039c0051cc6019c01e8ca50052396c70c811d013a0794001807316aa00fc004842f1a3a004c72c80d71f3614540aa80e480e701cc72c80051cc610bc033407380c6027410985351c3200f468e8ca50052396c08e80051cc6035c03985151cc2178c09c409d80ce01e401480a280cf00f465280291cb6019c08e8e1880cf34740028e63029e147c09a803d194a38e401b80291cb63864033865701ea43a406a8e591c1e0adc715831d08563972033c679097a079408a8100800b00a40028253005e019a002c00500ce079403c81fe80cf00f46528d1d006a00a472d8e19023a14642ea84191cb216bc161829b153e020c0338f9b0ce619ec33c800701a6034434586590e4a1aa407981dd0b720bd417e8197207213942cd82c90d721af40a4869f0306373416882610365001601e8ca50052396c70c811d0baa347428c80350b5e2a7c5aa8121074e0014148807300ce397c33d867901a603440d0800b0cb21c9460280f303ba02e405d9038807b00a472d803d1cbe027407085d10285038604e80e107a602740a38e0f0572398c01e8d1d1cbe143c2188e59032634746028031007a07fc3788e5e828f0274070803d03fe347472f81430a1e42fc39b867d21b600c41e98c0481c334747308257180a0c1c25791371c5500f604e80e11cb234740148e5b088e398c01e859d16aa386428c85d521860a420a1c4471cc500f6022803c81c310c404ec02904a6142404e40298052108c0a140998a3e49a2014c0990052398c21d92270052398c21d80e1028d00a604c8b550052055c68e40299cb2167433986790dc6056c21e8435194a397406b90f506b6394422a83c7078a30140148e6082b719ec363809916aa38e4016834282af0a4470c4155878a39820a1c099026b048409a409982aa050c21d815700f2079421a8423013239720abc1430876398c68e851902aa329470c8e5f058a174c33c8725224a108c72c4155887a050a0a7c1ff0269051e0a19190828b14cc0124143805e04d209cc51d004904de18982b2826702ac8a7411580a2069a072c11501c903e607c926a825f14d40124129829e301208fc07d16a9042627984eb0049041e4a7846f12b903e69338558818f095c68d40999cb2398c68e80571949023e6718eb71e962e6c7ab81791eb100a62fb87250df2449c12185cf03d900962ab80030aa1002e005800f078e000c072804300260452007c3c700860fac1f7811f1fbe004c083400b801600a400780090a420094094406591061014047400f80160024290800f004b000c92c400f80160024007852107a60f1c1e88557132614a400080a30846031a005c009028e03e40048029001e0f4c29083c707a21524012862b001500962e78043058601948ee85690116007c0a4400b87a60f4430f8549000603e4314800b001200a41e380990a7203b421e8431020a12548f0811f23ea0c44012821d036a04bc0f18108825f0004805908f0af61af435d86650e4e0554173812f145d03e6314802909fe0d12032c19b01f2144409987370cfa48645918d3f18f201946bf41338a2207742dc85f70b3a3d2a07ccb9f0e323aec6728f4d0a3203e2094c129025b18b41a2412989fa1562063c3591cba394473080c71cb1002e00082c708620f441e98611001200a4007814300162d5470c8e5903723472005c5210016000c4d883f9116504561f583ef023e041e088824881cb148480c85508017116431886290aa214cc00580e507ee258450d8a551bce291a072c945141628ec6f38a268053079403c85210052264c024402983ca01e42f481e50145003e094800f005207f41008e248053352c1038d28801f003c0948115028a039429080290006041c2a8853307460e3479a8ea91aee108c28a80f91e5d041e0018115058603c407283c707a2010c27e83eb01d2113424280108053000407280290c52189c133402981ca03c47ef82cc801f0f4c76783d31b3a04540a281290052039408c800f01ea035c7b08423020d003e10080290cae19e40e08001001d03c61e380f0825304541e983c7008600040d68009058e34a47e0837f008d04561e380f1035a10f40728001074639ca083c3a31ec903c60218009015601da072c0011cc5038e001831481c314cc06040c7835e055a062c0011935030618f800306ed02fe31888e0817b0854875821a810f13f44714059913e23f446a888b08b623aa028c00300f9010600181768057165c001c62d0006000402040259ea636047a78b991e923d5401584e2800700040014011a0b6084a001c0030b2a490c2ca854f017a18b400181e5002204ac0128e43195e398408e80510baa08e473e405192b6100c446402583ca165400180110256153c05e862d1292152c2a38241023a3dac123825f0852) (ReplayFast.packedGroup 6 0x4d405082150c12182c02f81e70163001401f92248143187c00180010ab2001401f820a80f300fc002400980f20844004906701e202841e2828a8027004c07a40ab8026040a052c01301f5025e00982888127004c1a4408f89121562043c04100d501be473845d12a1019e0dd80ee807f000c01f406580ce0102028c051008101764cd835c80af419c06a40418006165a015c02b00071654020800307d60f1409a40418c5a027400080410b2a189c8418281060600e403280b9056e000c09a8447020101062ca8003026a165404e8003078a0fac02b862d0436070c1a24003808246e402e80490006000409680048007000c10c406585e2043202ec04100fa45a48dc81768083019402e807d0c5e0104316853721da416c02a90710aea15c403781d521ae09b405a906322460cac1c881128083010402ec0d10b2a15dc032846d0c5a021c0ef805b02ea0f4c1e7843d078a0004313862f07de00140c7805d05b6071c06181ea810f0194058906708c20dc47c482d920c60ab40374065862a1654043806505560f140a940878b2a0852032c06500be41c406840658a6e15d42b88fe100dd018e0018992807f004c031862306060f142b98065015600fc1b0836b01ca02fa032c0630c460c0c1e280650c3e021c11380630c460c0c1e2821b04ce0b4c58940878846056c1f6406580c6188c1e2830307d6089c292801300c6188c2b98303078a3f0410b853704e2476c82d40638a4a0f142bc806301be18a4084406380ca14941e78063012644841e9808f039e111c15b80a480cb0f3c1e283d300c618c43148087087a10ec2118001033e019413c40878c5218c4267836b079e1494890806307a60f14009831509b606140c4809700020fbc151808700ca0b9410f8281088e10bc12680c5029a3a447498c1502523a3a072c8e1002613d41678019803204441be40bf87d62382031c3d3078a004c1e7836b01ca238427e80bf075606a421e842302da0004074805780c601f40f2805681d304ec92a8139002609e403282a3028d03960aa83ee811f0f1429283cf011e0f4c2bc801311c20fbc1df80b301f60172047c3c5011e037e009836b01ca2382047c3c5079e03ac06f925506d62384049925b07d603a41b9914f0436023a06fc013008a037c16788e081db04fc2e9811481d704041e2843d00260f3c02280ed01d603fc08282cf024a188c31680f6824b0c441e2856b11c20c0c313810d210618bc000819504de0cdc7c190170d72454432e909d11da04c4177812482030b0c052c0a50876165402985950509029615e8159247e0f14217843b00260f3c1e980f706d60294470849281ef18c41d584db030a0512075c2bf088e0af2047c08f0392099a039c51900e5015e21d805681c7178c0b940c98a9217aa060c05f05560dec1dc81b6814f14840974029843600a2052c0eb07dd015e02b83c500a60286099800880af10f405280a1035a0f3c1e2842300ae00045ad8b0901ee2d5a02bcb95161a015c5c940a5887a02841e783c516422c1c59480f708462c92050c43d07a60f3c580842302ad024e0648100811b182492a406781c60166212843b00ce000c191811b0bce030408484370a6a016484683e107ae09ac1e0808d02fe09ca046c18d093101662f380670006147c0ae805913be10dc21d83230236023436f815f07c102362f380670006057402c89df11c6001202cc05902ba019c00189d280b3029424180a500ce000c00984370a3e179c084842508760c8c08d83e107ae023402c843f035202848aa8093078205bc36f82b701d50166052862300ce000c21b8425023610ec00283e107ae02342f3810902c60f04858815d018214d4191846d0b5e14e4171814100b2178403282d7056e08f202cc0a707ee0fe402c416380ce046c001843708760f842f383230a3e1b7c0afc0b3118e4642053c8cf139e2824053893082bb18c4052c001000a109403380030646179c05288e082b7063c235848a80cf019c28f85e708760a820abcaf515fe2c1402b8af682ab02cc02e80af01f5041e083847d089d053e08a849302930e5c0b541478002068c292912103e60e9408a414586160cda0a1c521028902ae16583ea807f047c1f540398c4a18bc18a80390292051c2bc85630156050c4638077007e0f620a4c63100020b740024143879e050a0a3c5250a3a054a01cc0390c56051c32284d8828f042414241438c5613040a1859502a5050e92a813902a5046e001860924aa0ac2008c663002101ae04e82670c4618c431489a70052245403589b50002379a035c9c500d6127c08d84831372454c252896680d712ec000807d00d62d6a09ac0011c9504a606b848f03a60a62090c121080610144ac4121911610044444095812a02aa08fc533027100e606880a2805b00b401c8b16808f011c694411b89060eea019c36500650456000820880d343ac08a842700d241c416085e92326188c2454115a1d60106020807c820304c420281e281eb0a1c92a827c819b45f45fd40c983022382014c0c9137e18c406689c3005222c2066c101019303244b488b1013600040fa8916819322c420188b1019a26a40d28001027a271c0ce83210d7a403c904864f094211b44dd80a301920452066c0cd0c5e270a066c0f51162046c24f84a1019a26ea08dc75706223f5208ac0630eba))) (q (ReplayFast.packedGroup 6 0x91c0048c6106aa1b1439292430a260aec13a85d5217e0ad4688401d802a0c540f2809e8033344412b8bf8802f00040638c02802b00040428002801713040008017001217d42e4833b065a002c00c8015003a007c056804d008e00b41b3801b0d8a167c39281dd010201bc01182b5009e1754705401f8002431c89b862300de0a74017401d802a005c0b34015803200042e480150a42187c0244019810a005c260833b065a08840cc400b802e130419d80190442007400c8623002e1724142800b041e187c4a4804e803b188c00e40198c46006400ec61f0915006600b8c610c46187c4a440178c46007a008c0010007000c9128043000a000c01e80f32441000e00182530a42004431480488023000c1298005003a110c223803f001200c40088b59098e0e340368e490286187c014840111f100460018253000a00742218431008a111c020803f00120ca41d18533028600d430f8019020e030403080968007014c8c88017090600440014053802e14842448048802f005c0299224808710ec00a4017800a007c00b801d00b6070c10d804280b700bc00f800900b20b1c00582c3019e0c0414b401d803a00c200bc005088e011400a8521002e10c4024804f014609dc064832900320302029c005005e007c1298067002e01644a982968007000c047405180060262024c00324d1010e00182668083000c47040398006222a014c00311f90056029803900520104710801500f2002200ace7b16ba0a4433d86590ad6095c6068043047e00546e98cad00fe046417440418006070c10d806b00820012014c5eb050200a2020c03f0b0a002201ec3a507422d6201cc0051a4a00fc004858500a601ea014c1c3005100de1f1802e806b2d842fb8b5a8063000c090402f80060352015c0d702a1005e011802b000210f400b80e68057000c00f862901f1005e0048257002e00ac13a843b036100ae00180170012095c10280cb063216bc06680bd00d615b418b82b504fd005e02c8275002b10f421c8427002a005c0168023001214447db86c504ae08c43928309180d005e00485af1c7e38ec2fb859d0072384a00ac427087210f4004807d03ca04ac71f8e3b0bee05f4018802317fd002600a801716be349c004807d03ca10f405b4009802e2d7c738802b1c8600241138e4c8013005c5af8e710056390c004838f1cf100ae711802b1b5a07a4693402b802e2d7c1cd807d042239e200bc015002e390c015843d1ce1005e1cc8004802b00545af80171ce200ae1d18004802f00545af80171cf20e940024017800600545af8e231a4e080400b8caf00b2148473e92690b9e01cc2118e68802f388c00a8b5f1c86349c100812a802b01f400a8e71002e39e40158227071e3932015c07d002a39c400b8e790736390a00bc1e5001202dc6934015802a002400b401580fa07946578e791a4e00d486f8e79000a0054113828e802f0054364867d195e390c693801700b239f40178082802f349c65780371cf200bc37840159c8632bc7d38e7d00b239e4007c3970009000e015862d0c4e014400a805b00923b5c032800f00063dac630843d12a6017200ac6270c5a003c015800301963dac02081090a6a00f400a81e1060a005c05d822e807b000c0078f6b0c4e042401e801703ae08b201ec003001e189c0538247021200ac02880a301123dac000862d069e266c1418fd901ba42441c38c00801f00ac03e862700c6003c02d80410a6a042401e802b00060244051802304c9018e015809d0c5e18b4093840300e1003e0158369013a0104031800f0c5a01241a2405580aa009402b814e80ab000403c4025800201e400f81530a3a01543148024810b0024029407b8436070c043405f82c2036a02bc003058100ce08d803280ab000c92a40138006004a025c001047500e63ad8d171c8a2d3c2dd90c1052100ce001808d01c5009e051811b0509007e001805724aa007c16083ff0a3a0bac158856500020354013809d0096494c1df818f08ce04840c68079000614742aa81e502720064055803307aa10b408b807b023a0942019c3d920be114a013c0570006007c1ff8001066a035200fc001016600cc02a9071003e000c02b80270a461794890803907aa001403d825101b204740904039816600cc02a800300ae009c03c88c7002500ce00f80270bca0a12013c0b1003e17ac02b80030166495424290d2803f02cc02b800324aa017c0c681891bfa02bc05a9047017e079410a8def0592009c3198341000201e40028039247a489417980690d5602a400f86c7007600cc0b54039800602cc02f805724aa37f405a83e9031206340ec80bf042a37bc31981d1010a00040028079015e411c00f923d043600ec076402780be000c02b9255016637f405a803913a6009a02fc05f0002009a02fc001016602e410a805f2372015c03c8005009613ac291864503ce030c21c83d507923f0416188a302920452025c003009615e2061c05700f202cc05c821520b6048c10d806908a2000c1a680128173000c000807d038602e2013c079004d02fe00080030166077c0ba80b984ce0012059c001000a028601f813480af187c050800301720a9c08f811b000203541f880b303ce000c30f80b9054e047c00080d507e2063409c853500ae15cc7de830d0c4a04f404e803f026e0d5a05cc00100f2) (q (ReplayFast.packedGroup 4 0x9402b80a0800f002c001800100f200cc003843700260cbc0084007800600cc00e832f004d000e00080070006098c0458015001e00241e3843b01c205ec00283ab04b60102004c0150002002400681f70bc60142006c0090006098c003803b067e0eac00640098006003c02580150002016421284370012006403e81e504d100260018001002e002200cc0030002002412a8018801b000403b802f001a025200ccd151a2e348c0158d1e802b000c163800f800e000c131808b038a008c02f80fd02ca029418a80930649000e00080030442001e00a82d52486006c36287250032006c36186e300020024003801100fa003c13a81e5002a00742fb823108721084120802100e9006e0008015048e09ec1b380088033003c13a81dd001e09d40088001001200541238513000e3dac2e98f79223a00647d48109055e08ba00bc10b04aa034a003c007001f0004004801d00b2428421d800f048d001e005862b04ea3dac065801b22120abc15a8337029600540008009002e157c1208511003a091c7d383310d86001c36583af091200da00dc2750002002400e80190586167c00a824704f6006c21c82308033000400c401d80160094065801500020024005824718c2490c00e8bc5003e090408e810f0136223c2b68038803f000400e8bc5002a) (ReplayFast.packedGroup 1 0x88003143e0002001c00b0006001c012801100d23ea414a80548003000400280030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23510 : (runProg 6 (evenMask 217) (s23510,get4 s23510 0) p23510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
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
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h72 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s23510 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4340,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z984,Z5706,Z984,Z984⟩,⟨(R u36 Z2047 36),(R Z6950 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z3199 u64 64),Z7474,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z194,(R (R Z4736 u72 72) u76 76),Z194,Z194⟩,⟨Z1190,Z6099,Z1190,Z1190⟩,⟨(R u36 Z2262 36),(R Z7051 u82 82),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3500,Z7583,Z3500,Z3500⟩⟩,⟨⟨(R u90 Z502 90),(R Z4910 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1478,Z6727,Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R Z7191 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3759,Z7743,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z739 15),Z5167,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1819 36),Z6843,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2826 63),(R (R Z7273 u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1027 22),Z5824,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u106 Z2163 106),(R Z6977 u92 92),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u128 (R u127 Z3292 127) 128),(R (R Z7509 u88 88) u92 92),(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4767 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1262 90),(R (R Z6375 u88 88) u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2351,(R Z7086 u88 88),Z2351,Z2351⟩,⟨Z3578,(R Z7654 u92 92),Z3578,Z3578⟩⟩,⟨⟨Z587,(R Z4964 u76 76),Z587,Z587⟩,⟨(R u22 Z1515 22),(R Z6756 u82 82),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2570 113),(R (R Z7210 u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3816,(R Z7777 u104 104),Z3816,Z3816⟩⟩,⟨⟨(R u15 Z766 15),Z5260,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1835 36),(R Z6868 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2926 49),Z7296,(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4536,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1084 22),Z5855,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u106 Z2179 106),Z7001,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3327,(R Z7528 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z368,(R Z4812 u72 72),Z368,Z368⟩,⟨(R (R u90 Z1337 90) u92 92),Z6571,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7113 u92 92),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3620,(R Z7676 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z656 79),(R Z5031 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z6783,Z1606,Z1606⟩,⟨(R u36 Z2666 36),(R (R Z7232 u82 82) u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3861,(R Z7801 u104 104),Z3861,Z3861⟩⟩,⟨⟨(R Z888 u26 26),Z5309,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,Z6899,Z1923,Z1923⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7383,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4148⟩⟩,⟨⟨⟨Z139,Z4684,Z139,Z139⟩,⟨Z1141,Z5991,Z1141,Z1141⟩,⟨Z2224,Z7029,Z2224,Z2224⟩,⟨Z3452,(R (R Z7550 u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z441 65),(R Z4880 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z6671,Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R Z7152 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3692,Z7707,Z3692,Z3692⟩⟩,⟨⟨Z703,(R Z5055 u76 76),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6805 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7252 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3907,Z7842,Z3907,Z3907⟩⟩,⟨⟨Z967,Z5507,Z967,Z967⟩,⟨(R (R u102 Z1976 102) u104 104),Z6921,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z3097 u64 64),Z7434,(R Z3097 u64 64),(R Z3097 u64 64)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4356,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z988,Z5729,Z988,Z988⟩,⟨(R Z2054 u38 38),(R Z6954 u88 88),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u128 Z3214 128),Z7486,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4747 u72 72) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1194 22),Z6163,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u106 Z2280 106),(R Z7061 u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3510,Z7618,Z3510,Z3510⟩⟩,⟨⟨Z512,(R Z4919 u76 76),Z512,Z512⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z6734 u88 88),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2541,(R Z7197 u82 82),Z2541,Z2541⟩,⟨Z3763,Z7754,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z744 79),Z5187,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1823 36),Z6851,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2878,(R (R Z7277 u82 82) u104 104),Z2878,Z2878⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4472,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z5828,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2167 106),(R Z6981 u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u128 (R u127 Z3296 127) 128),(R Z7513 u88 88),(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4776 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R Z6479 u92 92),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7090 u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3585,(R Z7659 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z591,(R Z4987 u76 76),Z591,Z591⟩,⟨Z1529,(R Z6760 u82 82),Z1529,Z1529⟩,⟨Z2594,(R (R Z7214 u82 82) u88 88),Z2594,Z2594⟩,⟨Z3830,Z7782,Z3830,Z3830⟩⟩,⟨⟨(R u79 Z788 79),Z5266,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z6879,Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R Z7315 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4550,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1088 22),Z5863,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u106 Z2183 106),Z7005,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3378,(R Z7534 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z375,(R Z4838 u72 72),Z375,Z375⟩,⟨Z1341,Z6591,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7123,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3641,(R Z7681 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z669,(R Z5043 u76 76),Z669,Z669⟩,⟨(R Z1629 u64 64),Z6791,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2682,(R (R Z7236 u82 82) u92 92),Z2682,Z2682⟩,⟨Z3868,(R Z7818 u104 104),Z3868,Z3868⟩⟩,⟨⟨Z940,Z5432,Z940,Z940⟩,⟨(R u102 Z1958 102),(R Z6906 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7401 u88 88),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z4172⟩⟩,⟨⟨⟨Z152,Z4696,Z152,Z152⟩,⟨Z1167,Z6019,Z1167,Z1167⟩,⟨(R (R Z2240 u111 111) u123 123),Z7036,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3460,(R Z7555 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z452 65),(R Z4890 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z6687,Z1404,Z1404⟩,⟨(R u113 Z2525 113),Z7159,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3704,Z7718,Z3704,Z3704⟩⟩,⟨⟨Z714,Z5071,Z714,Z714⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6825 u92 92),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2750 u119 119) u125 125),(R Z7257 u82 82),(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩,(R Z3980 u72 72)⟩,⟨⟨Z972,Z5606,Z972,Z972⟩,⟨Z2016,Z6935,Z2016,Z2016⟩,⟨(R u128 Z3114 128),Z7440,(R u128 Z3114 128),(R u128 Z3114 128)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4366,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z5743,Z1006,Z1006⟩,⟨(R Z2108 u42 42),(R Z6958 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3228 u125 125),(R (R Z7501 u88 88) u92 92),(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4751 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1198 22),(R Z6211 u82 82),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2318,Z7071,Z2318,Z2318⟩,⟨Z3542,(R Z7637 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z551 79),(R Z4929 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,Z6746,Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3769,Z7761,Z3769,Z3769⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5219,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u36 Z1827 36),(R Z6856 u104 104),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2884 u64 64),(R Z7284 u82 82),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z5832,Z1075,Z1075⟩,⟨(R u106 Z2171 106),(R Z6985 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u128 (R u127 Z3300 127) 128),(R Z7519 u88 88),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4782 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z6535,Z1280,Z1280⟩,⟨(R u102 Z2376 102),(R Z7094 u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3595,(R Z7665 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z630 15),(R Z5004 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1538 90),(R Z6765 u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2610 49),(R (R Z7220 u82 82) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3845,Z7788,Z3845,Z3845⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5291,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),(R Z6887 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2966,(R Z7338 u92 92),Z2966,Z2966⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4634,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1092 22),Z5867,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u106 Z2187 106),Z7011,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3399,(R (R Z7539 u88 88) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u1 Z408 1),(R Z4853 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1367,Z6611,Z1367,Z1367⟩,⟨Z2465,Z7135,Z2465,Z2465⟩,⟨Z3661,Z7688,Z3661,Z3661⟩⟩,⟨⟨Z690,(R Z5047 u76 76),Z690,Z690⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),(R Z6797 u88 88),(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩,⟨(R Z2694 u100 100),(R (R Z7241 u82 82) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3878,(R Z7824 u104 104),Z3878,Z3878⟩⟩,⟨⟨Z950,Z5460,Z950,Z950⟩,⟨(R u102 Z1968 102),(R (R Z6910 u82 82) u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3085,(R Z7407 u88 88),Z3085,Z3085⟩,Z4186⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4714,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6043,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2248,(R (R Z7041 u82 82) u92 92),Z2248,Z2248⟩,⟨Z3467,(R Z7559 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z481 u42 42),(R Z4896 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1414,Z6707,Z1414,Z1414⟩,⟨(R u113 Z2529 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3739,Z7725,Z3739,Z3739⟩⟩,⟨⟨Z722,Z5125,Z722,Z722⟩,⟨Z1808,Z6829,Z1808,Z1808⟩,⟨(R u102 Z2782 102),(R Z7261 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,(R Z3992 u72 72)⟩,⟨⟨Z976,Z5648,Z976,Z976⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z6941,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨(R u63 Z3128 63),(R Z7446 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4448,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5750,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2116 106),(R Z6973 u92 92),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3242 63),(R (R (R Z7505 u88 88) u92 92) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z247,(R Z4760 u72 72),Z247,Z247⟩,⟨Z1202,Z6339,Z1202,Z1202⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7082 u88 88),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3560,(R (R Z7645 u92 92) u104 104),Z3560,Z3560⟩⟩,⟨⟨Z579,(R Z4936 u76 76),Z579,Z579⟩,⟨(R u22 Z1508 22),(R (R Z6752 u82 82) u92 92),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2550 49),(R (R Z7206 u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3794,Z7770,Z3794,Z3794⟩⟩,⟨⟨(R u15 Z762 15),Z5244,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1831 36),(R Z6864 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2912,(R Z7288 u82 82),Z2912,Z2912⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4512,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1080 22),Z5836,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u106 Z2175 106),Z6989,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3320,(R (R Z7524 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z354,(R Z4802 u72 72),Z354,Z354⟩,⟨(R u90 Z1324 90),Z6555,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2383 102),(R Z7109 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3616,(R (R Z7670 u92 92) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z645 79),(R Z5009 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6777,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R (R Z7228 u82 82) u92 92),Z2647,Z2647⟩,⟨Z3854,Z7794,Z3854,Z3854⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5304,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z6892,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7346 u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4648,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1096 22),(R Z5963 u82 82),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2192,(R Z7020 u104 104),Z2192,Z2192⟩,⟨Z3418,(R (R Z7546 u88 88) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z426 1),(R Z4858 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z6655,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R Z2479 u64 64),Z7141,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3670,Z7695,Z3670,Z3670⟩⟩,⟨⟨Z695,(R Z5051 u76 76),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6801 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2698 u100 100),(R Z7246 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3882,(R Z7829 u104 104),Z3882,Z3882⟩⟩,⟨⟨Z961,Z5495,Z961,Z961⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6915 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z3092 u64 64),Z7412,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4202⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4728,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u22 Z1185 22),(R Z6075 u104 104),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2252,(R (R Z7046 u82 82) u104 104),Z2252,Z2252⟩,⟨Z3493,(R Z7564 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4900 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1447,Z6716,Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z7185 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3746,Z7735,Z3746,Z3746⟩⟩,⟨⟨(R u15 Z730 15),Z5140,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),Z6836,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2801 u86 86),(R (R Z7265 u82 82) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,(R Z4006 u72 72)⟩,⟨⟨Z980,Z5660,Z980,Z980⟩,⟨(R u36 Z2037 36),(R Z6946 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3195,Z7456,Z3195,Z3195⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4350,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z5726,Z985,Z985⟩,⟨(R u36 Z2048 36),(R Z6951 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3200 u64 64),Z7480,(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4738 u72 72) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1191,Z6139,Z1191,Z1191⟩,⟨(R u106 Z2269 106),(R Z7052 u82 82),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3503,Z7591,Z3503,Z3503⟩⟩,⟨⟨(R u106 Z503 106),(R Z4915 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1479,Z6729,Z1479,Z1479⟩,⟨(R u113 Z2538 113),(R Z7192 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3760,(R Z7749 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z741 15),Z5179,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1820 36),Z6845,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2859,(R (R Z7274 u82 82) u104 104),Z2859,Z2859⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4466,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,Z5825,Z1049,Z1049⟩,⟨(R u106 Z2164 106),(R Z6978 u92 92),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 (R u127 Z3293 127) 128),(R (R Z7510 u88 88) u92 92),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4769 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u90 Z1264 90),(R Z6383 u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2352,(R Z7087 u88 88),Z2352,Z2352⟩,⟨Z3579,(R Z7655 u92 92),Z3579,Z3579⟩⟩,⟨⟨Z588,(R Z4979 u76 76),Z588,Z588⟩,⟨Z1516,(R (R Z6757 u82 82) u104 104),Z1516,Z1516⟩,⟨(R u113 Z2572 113),(R (R Z7211 u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3817,(R Z7778 u104 104),Z3817,Z3817⟩⟩,⟨⟨(R u15 Z767 15),Z5262,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1836 36),Z6875,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2930 49),Z7302,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4540,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1085 22),Z5858,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2180 106),(R Z7002 u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3328,(R Z7529 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z369,(R Z4827 u72 72),Z369,Z369⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6579,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7114 u92 92),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3632,(R Z7678 u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z657 79),(R Z5032 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1617,Z6784,Z1617,Z1617⟩,⟨(R u36 Z2667 36),(R (R Z7233 u82 82) u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3863,(R Z7802 u104 104),Z3863,Z3863⟩⟩,⟨⟨Z917,Z5310,Z917,Z917⟩,⟨(R u102 Z1955 102),(R Z6902 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u106 Z3003 106),Z7391,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4160⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨Z1148,Z6007,Z1148,Z1148⟩,⟨(R (R Z2236 u111 111) u123 123),Z7030,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3455,(R (R Z7551 u88 88) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z447 65),(R Z4881 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z6675,Z1401,Z1401⟩,⟨(R u49 Z2515 49),(R Z7154 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3697,Z7708,Z3697,Z3697⟩⟩,⟨⟨Z705,(R Z5056 u76 76),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6819 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R Z7254 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3922,Z7844,Z3922,Z3922⟩⟩,⟨⟨Z969,Z5603,Z969,Z969⟩,⟨Z1977,Z6927,Z1977,Z1977⟩,⟨(R u128 Z3108 128),Z7435,(R u128 Z3108 128),(R u128 Z3108 128)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4358,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z5731,Z989,Z989⟩,⟨(R Z2104 u42 42),(R Z6955 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u128 Z3218 128),(R (R Z7489 u88 88) u92 92),(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4748 u72 72) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1195 22),Z6167,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7063,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3517,Z7623,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z518 15),(R Z4920 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z6736 u92 92),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u49 Z2543 49),(R Z7198 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3764,Z7757,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z747 79),Z5191,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1824 36),Z6852,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2880 u64 64),(R Z7278 u82 82),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4492,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),Z5829,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2168 106),Z6982,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u128 (R u127 Z3297 127) 128),(R (R Z7515 u88 88) u104 104),(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4778 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R Z6487 u92 92),Z1273,Z1273⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7091 u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3586,(R (R Z7660 u92 92) u104 104),Z3586,Z3586⟩⟩,⟨⟨Z618,(R Z4988 u76 76),Z618,Z618⟩,⟨(R u90 Z1532 90),(R Z6761 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2595 49),(R (R Z7215 u82 82) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3831,Z7783,Z3831,Z3831⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5267,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1892 u38 38),Z6881,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7317 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4552,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1089 22),Z5864,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u106 Z2184 106),Z7007,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3392,(R Z7536 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z377,(R Z4846 u72 72),Z377,Z377⟩,⟨Z1343,Z6595,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7124,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3642,(R Z7682 u92 92),Z3642,Z3642⟩⟩,⟨⟨Z671,(R Z5044 u76 76),Z671,Z671⟩,⟨(R Z1630 u64 64),(R (R Z6794 u88 88) u92 92),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2686,(R (R Z7237 u82 82) u92 92),Z2686,Z2686⟩,⟨Z3873,(R Z7819 u104 104),Z3873,Z3873⟩⟩,⟨⟨Z941,Z5440,Z941,Z941⟩,⟨(R u102 Z1959 102),(R Z6907 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z3024 63),(R Z7402 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4176⟩⟩,⟨⟨⟨Z158,Z4704,Z158,Z158⟩,⟨(R (R Z1176 u88 88) u95 95),Z6023,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7037 u82 82),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3462,(R Z7556 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z455,(R Z4891 u72 72),Z455,Z455⟩,⟨Z1411,Z6691,Z1411,Z1411⟩,⟨(R u113 Z2526 113),Z7161,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3706,Z7719,Z3706,Z3706⟩⟩,⟨⟨Z717,Z5072,Z717,Z717⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6826 u92 92),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2753,(R (R Z7258 u82 82) u104 104),Z2753,Z2753⟩,(R Z3982 u72 72)⟩,⟨⟨Z973,Z5607,Z973,Z973⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),Z6936,(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨(R (R Z3121 u92 92) u123 123),Z7441,(R (R Z3121 u92 92) u123 123),(R (R Z3121 u92 92) u123 123)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4368,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5747,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2110 106),Z6966,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3237 63),(R (R Z7502 u88 88) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4753 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1199,(R Z6215 u82 82),Z1199,Z1199⟩,⟨Z2319,Z7077,Z2319,Z2319⟩,⟨Z3553,(R Z7639 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z555 79),(R Z4933 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1502 22),(R Z6748 u82 82),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2547 49),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3771,Z7764,Z3771,Z3771⟩⟩,⟨⟨(R u15 Z759 15),Z5236,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1828 36),Z6857,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2885 u64 64),(R Z7285 u82 82),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4504,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1077 22),Z5833,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u106 Z2172 106),Z6986,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u128 Z3316 128),(R Z7520 u88 88),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4783 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,Z6539,Z1287,Z1287⟩,⟨(R u106 (R u102 Z2379 102) 106),Z7102,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3613,(R (R Z7667 u92 92) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z632 15),(R Z5006 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 Z1539 90),(R Z6767 u92 92),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2623 113),(R Z7222 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3847,Z7789,Z3847,Z3847⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5299,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R Z6889 u92 92),Z1897,Z1897⟩,⟨(R Z2986 u42 42),(R Z7339 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4636,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1093 22),Z5870,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2188 106),(R Z7016 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3412,(R Z7541 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z411 1),(R Z4855 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,Z6615,Z1381,Z1381⟩,⟨(R Z2475 u64 64),(R Z7138 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3665,(R Z7690 u104 104),Z3665,Z3665⟩⟩,⟨⟨Z691,(R Z5048 u76 76),Z691,Z691⟩,⟨Z1659,(R Z6798 u88 88),Z1659,Z1659⟩,⟨Z2695,(R Z7243 u82 82),Z2695,Z2695⟩,⟨Z3879,(R Z7825 u104 104),Z3879,Z3879⟩⟩,⟨⟨Z951,Z5461,Z951,Z951⟩,⟨(R u102 Z1969 102),(R Z6912 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3086,(R Z7408 u88 88),Z3086,Z3086⟩,Z4188⟩⟩,⟨⟨⟨Z162,Z4716,Z162,Z162⟩,⟨(R (R Z1181 u95 95) u119 119),Z6063,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2249,(R Z7043 u82 82),Z2249,Z2249⟩,⟨Z3488,(R Z7560 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4897 u72 72),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1416 u26 26),Z6711,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3742,Z7730,Z3742,Z3742⟩⟩,⟨⟨Z723,Z5130,Z723,Z723⟩,⟨Z1809,Z6830,Z1809,Z1809⟩,⟨(R u102 Z2787 102),(R Z7262 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,(R Z4000 u72 72)⟩,⟨⟨Z977,Z5650,Z977,Z977⟩,⟨(R (R Z2029 u111 111) u119 119),Z6942,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u63 Z3140 63),Z7448,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5751,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2121,(R Z6974 u92 92),Z2121,Z2121⟩,⟨(R u63 Z3244 63),(R (R Z7506 u88 88) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4763 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1235,(R (R Z6353 u88 88) u92 92),Z1235,Z1235⟩,⟨(R (R Z2345 u111 111) u125 125),(R (R Z7083 u88 88) u92 92),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3561,(R Z7647 u92 92),Z3561,Z3561⟩⟩,⟨⟨Z580,(R Z4955 u76 76),Z580,Z580⟩,⟨(R u22 Z1509 22),(R Z6753 u82 82),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2551 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3810,Z7771,Z3810,Z3810⟩⟩,⟨⟨(R u15 Z763 15),Z5245,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1832 36),(R Z6865 u104 104),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2914 49),(R Z7290 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1081 22),Z5837,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u106 Z2176 106),Z6990,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3324,(R Z7525 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z357,(R Z4809 u72 72),Z357,Z357⟩,⟨(R u90 Z1333 90),Z6559,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z7110 u92 92),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3617,(R (R Z7671 u92 92) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z646 79),(R Z5010 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6779 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2661 36),(R (R Z7229 u82 82) u92 92),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3858,Z7796,Z3858,Z3858⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5305,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),(R Z6894 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2990 u26 26) u42 42),Z7348,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4676,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1100 22),Z5967,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2214,(R Z7021 u104 104),Z2214,Z2214⟩,⟨Z3420,(R (R Z7547 u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z434 65),(R Z4877 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z6659,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R (R Z2502 u104 104) u111 111),Z7143,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3680,(R Z7698 u104 104),Z3680,Z3680⟩⟩,⟨⟨Z696,(R Z5052 u76 76),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6802 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2699 u100 100),(R Z7248 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3885,(R Z7832 u104 104),Z3885,Z3885⟩⟩,⟨⟨Z964,Z5499,Z964,Z964⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6916 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z3093 u64 64),(R Z7423 u92 92),(R Z3093 u64 64),(R Z3093 u64 64)⟩,Z4204⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4732,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1186 22),Z6079,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u36 Z2259 36),(R Z7047 u82 82),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3495,(R Z7565 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u90 Z491 90),(R Z4901 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1468,(R Z6717 u88 88),Z1468,Z1468⟩,⟨(R u113 Z2534 113),(R Z7186 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3747,Z7736,Z3747,Z3747⟩⟩,⟨⟨(R u15 Z731 15),Z5144,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),Z6837,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7267 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4008 u72 72)⟩,⟨⟨Z981,Z5694,Z981,Z981⟩,⟨Z2038,(R (R Z6947 u88 88) u92 92),Z2038,Z2038⟩,⟨Z3196,Z7458,Z3196,Z3196⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4352,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z5727,Z986,Z986⟩,⟨(R u36 Z2049 36),(R (R Z6952 u88 88) u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3201 u64 64),Z7481,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4740 u72 72) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,Z6147,Z1192,Z1192⟩,⟨(R u106 Z2271 106),(R Z7054 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3505,Z7592,Z3505,Z3505⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4916 u76 76),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1481,Z6730,Z1481,Z1481⟩,⟨(R u113 Z2539 113),(R Z7193 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3761,(R Z7751 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z742 79),Z5183,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1821 36),Z6846,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2871,(R (R Z7275 u82 82) u104 104),Z2871,Z2871⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4468,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,Z5826,Z1064,Z1064⟩,⟨(R u106 Z2165 106),(R Z6979 u92 92),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R (R Z7511 u88 88) u92 92),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨Z300,(R Z4771 u72 72),Z300,Z300⟩,⟨(R u90 Z1265 90),(R Z6399 u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2358,(R (R Z7088 u88 88) u104 104),Z2358,Z2358⟩,⟨Z3581,(R Z7656 u92 92),Z3581,Z3581⟩⟩,⟨⟨Z589,(R Z4980 u76 76),Z589,Z589⟩,⟨(R u22 Z1520 22),(R Z6758 u82 82),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2573 113),(R (R Z7212 u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3823,(R Z7779 u104 104),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z768 15),Z5264,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1837 36),Z6876,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2932 49),(R (R Z7308 u88 88) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4544,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1086 22),Z5859,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2181 106),Z7003,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3352,(R Z7530 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z372,(R Z4835 u72 72),Z372,Z372⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6583,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u102 Z2394 102),(R Z7116 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3637,(R Z7679 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z659 79),(R Z5035 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1627,(R Z6786 u104 104),Z1627,Z1627⟩,⟨Z2669,(R (R Z7234 u82 82) u92 92),Z2669,Z2669⟩,⟨Z3864,Z7810,Z3864,Z3864⟩⟩,⟨⟨Z938,Z5311,Z938,Z938⟩,⟨(R u102 Z1956 102),(R (R Z6903 u82 82) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u106 Z3005 106),(R (R Z7399 u88 88) u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4168⟩⟩,⟨⟨⟨Z146,Z4692,Z146,Z146⟩,⟨Z1153,Z6011,Z1153,Z1153⟩,⟨(R Z2237 u111 111),Z7032,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3456,(R Z7552 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z449 65),(R Z4882 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1402,Z6679,Z1402,Z1402⟩,⟨(R u49 Z2518 49),(R Z7156 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3701,(R Z7715 u104 104),Z3701,Z3701⟩⟩,⟨⟨Z708,Z5062,Z708,Z708⟩,⟨Z1712,(R Z6820 u92 92),Z1712,Z1712⟩,⟨(R u113 Z2733 113),(R Z7255 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨(R (R Z3976 u72 72) u76 76),Z7848,(R (R Z3976 u72 72) u76 76),(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨Z970,Z5604,Z970,Z970⟩,⟨Z1978,(R Z6932 u88 88),Z1978,Z1978⟩,⟨(R u128 Z3109 128),(R Z7437 u104 104),(R u128 Z3109 128),(R u128 Z3109 128)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4360,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,Z5738,Z990,Z990⟩,⟨(R Z2105 u42 42),(R Z6956 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3220,(R Z7491 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4749 u72 72) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1196 22),(R Z6195 u82 82),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2295,(R Z7068 u88 88),Z2295,Z2295⟩,⟨Z3528,(R Z7633 u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z519 15),(R Z4924 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6740,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u49 Z2544 49),(R Z7199 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3765,Z7759,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z748 79),Z5192,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1825 36),Z6853,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2881 u64 64),(R Z7281 u82 82),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4494,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z5830,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2169 106),Z6983,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u128 (R u127 Z3298 127) 128),(R Z7517 u88 88),(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4780 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z6515,Z1274,Z1274⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7092 u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3589,(R Z7662 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z621 15),(R Z4989 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1533 90),(R Z6762 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),(R Z7217 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3832,Z7785,Z3832,Z3832⟩⟩,⟨⟨Z811,Z5288,Z811,Z811⟩,⟨(R Z1893 u38 38),(R Z6884 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2961 u123 123) u125 125),(R Z7318 u88 88),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4628,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1090 22),Z5865,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u106 Z2185 106),Z7008,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3395,(R Z7537 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z378,(R Z4848 u72 72),Z378,Z378⟩,⟨Z1364,Z6599,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7126,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3647,(R Z7683 u92 92),Z3647,Z3647⟩⟩,⟨⟨Z688,(R Z5045 u76 76),Z688,Z688⟩,⟨(R Z1631 u64 64),(R Z6795 u88 88),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2688,(R Z7238 u82 82),Z2688,Z2688⟩,⟨Z3874,(R Z7821 u104 104),Z3874,Z3874⟩⟩,⟨⟨Z948,Z5451,Z948,Z948⟩,⟨(R u102 Z1960 102),(R Z6908 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3025 63),(R (R Z7404 u88 88) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4708,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z6027,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2242,(R Z7038 u82 82),Z2242,Z2242⟩,⟨Z3463,(R Z7557 u88 88),Z3463,Z3463⟩⟩,⟨⟨Z459,(R Z4892 u72 72),Z459,Z459⟩,⟨Z1412,Z6695,Z1412,Z1412⟩,⟨(R u113 Z2527 113),Z7165,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3719,Z7721,Z3719,Z3719⟩⟩,⟨⟨Z719,Z5099,Z719,Z719⟩,⟨(R u36 Z1770 36),(R Z6827 u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u22 Z2768 22),(R Z7259 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,(R Z3984 u72 72)⟩,⟨⟨Z974,Z5628,Z974,Z974⟩,⟨(R (R Z2025 u104 104) u111 111),Z6937,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3125 63),Z7442,(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4428,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5748,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2112 106),(R Z6971 u92 92),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3238 63),(R (R Z7503 u88 88) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4756 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,(R Z6227 u82 82),Z1200,Z1200⟩,⟨(R (R Z2342 u111 111) u125 125),Z7078,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3555,(R Z7641 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z556 79),(R Z4934 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R Z6749 u82 82),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R (R Z7204 u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3773,Z7766,Z3773,Z3773⟩⟩,⟨⟨(R u15 Z760 15),Z5239,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1829 36),Z6859,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u128 Z2896 128),(R Z7286 u82 82),(R u128 Z2896 128),(R u128 Z2896 128)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1078 22),Z5834,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u106 Z2173 106),Z6987,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3317,(R Z7521 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z346 79),(R Z4800 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1320 90),Z6547,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 Z2381 106),Z7103,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3614,(R (R Z7668 u92 92) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z633 15),(R Z5007 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u90 Z1545 90),(R Z6772 u104 104),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2624 113),(R Z7225 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3848,Z7790,Z3848,Z3848⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5300,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),Z6890,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2987 u26 26),(R Z7340 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4640,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1094 22),Z5872,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2189,(R Z7017 u104 104),Z2189,Z2189⟩,⟨Z3415,(R Z7544 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z414 1),(R Z4856 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6623,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2477 u64 64),Z7139,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3666,Z7693,Z3666,Z3666⟩⟩,⟨⟨Z692,(R Z5049 u76 76),Z692,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6799 u88 88) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u100 100),(R Z7244 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3880,(R Z7826 u104 104),Z3880,Z3880⟩⟩,⟨⟨Z952,Z5462,Z952,Z952⟩,⟨(R u102 Z1970 102),(R Z6913 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3087,(R Z7409 u88 88),Z3087,Z3087⟩,Z4194⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4720,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u22 Z1183 22),Z6067,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u36 Z2250 36),(R Z7044 u82 82),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3489,(R Z7562 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4898 u72 72),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1418 u26 26),Z6713,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2531 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3743,Z7732,Z3743,Z3743⟩⟩,⟨⟨(R u15 Z726 15),Z5134,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1810,(R Z6832 u104 104),Z1810,Z1810⟩,⟨(R u102 Z2791 102),(R Z7263 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,(R Z4002 u72 72)⟩,⟨⟨Z978,Z5655,Z978,Z978⟩,⟨(R u36 Z2035 36),Z6943,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3177,Z7450,Z3177,Z3177⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5752,Z1023,Z1023⟩,⟨Z2125,(R (R Z6975 u92 92) u104 104),Z2125,Z2125⟩,⟨(R (R u63 Z3247 63) u64 64),(R (R Z7507 u88 88) u92 92),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4764 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1259 u26 26),(R Z6363 u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7084 u88 88),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3572,(R Z7652 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z581,(R Z4962 u76 76),Z581,Z581⟩,⟨Z1510,(R Z6754 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2568 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3813,Z7774,Z3813,Z3813⟩⟩,⟨⟨(R u15 Z764 15),Z5246,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1833 36),(R Z6866 u104 104),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2920 49),(R Z7292 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4532,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1082 22),Z5853,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2177 106),Z6996,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3325,(R Z7526 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z365,(R Z4810 u72 72),Z365,Z365⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6563,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u102 Z2388 102),(R (R Z7111 u92 92) u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3618,(R (R Z7672 u92 92) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z647 79),(R Z5011 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6781 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2664 36),(R (R Z7230 u82 82) u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3859,(R Z7797 u104 104),Z3859,Z3859⟩⟩,⟨⟨(R u22 Z876 22),Z5307,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u102 Z1906 102),Z6895,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7351,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4678,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,Z5971,Z1129,Z1129⟩,⟨Z2217,Z7022,Z2217,Z2217⟩,⟨Z3434,(R (R Z7548 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z437 65),(R Z4878 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1393 u95 95) u123 123),Z6663,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u49 Z2509 49),Z7144,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3684,Z7701,Z3684,Z3684⟩⟩,⟨⟨Z697,(R Z5053 u76 76),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6803 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R (R Z7250 u82 82) u104 104),Z2700,Z2700⟩,⟨Z3886,Z7834,Z3886,Z3886⟩⟩,⟨⟨Z965,Z5503,Z965,Z965⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6918 u88 88),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z3094 u64 64),(R Z7429 u92 92),(R Z3094 u64 64),(R Z3094 u64 64)⟩,Z4206⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z4733 u72 72) u76 76),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1187,Z6083,Z1187,Z1187⟩,⟨(R u36 Z2260 36),(R Z7048 u82 82),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3496,(R Z7566 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u106 Z492 106),(R Z4902 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1470,(R Z6719 u92 92),Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3756,Z7738,Z3756,Z3756⟩⟩,⟨⟨(R u15 Z734 15),Z5145,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),Z6839,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7270 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4020 u72 72)⟩,⟨⟨Z982,Z5698,Z982,Z982⟩,⟨Z2039,(R Z6948 u88 88),Z2039,Z2039⟩,⟨Z3197,Z7459,Z3197,Z3197⟩,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4354,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z987,Z5728,Z987,Z987⟩,⟨Z2050,(R Z6953 u88 88),Z2050,Z2050⟩,⟨(R Z3203 u64 64),Z7484,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4745 u72 72) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1193 22),Z6151,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2274,(R Z7056 u92 92),Z2274,Z2274⟩,⟨Z3506,Z7595,Z3506,Z3506⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4917 u76 76),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R Z1494 u95 95),(R Z6731 u82 82),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3762,(R Z7752 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z743 79),Z5184,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1822 36),(R Z6849 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2875,(R (R Z7276 u82 82) u104 104),Z2875,Z2875⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨Z35,Z4470,Z35,Z35⟩,⟨Z1069,Z5827,Z1069,Z1069⟩,⟨(R u106 Z2166 106),(R Z6980 u92 92),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u128 (R u127 Z3295 127) 128),(R Z7512 u88 88),(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4773 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),Z6447,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2364,(R Z7089 u88 88),Z2364,Z2364⟩,⟨Z3582,(R Z7658 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z590,(R Z4986 u76 76),Z590,Z590⟩,⟨(R u90 Z1527 90),(R Z6759 u82 82),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2575 113),(R (R Z7213 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3829,(R Z7780 u104 104),Z3829,Z3829⟩⟩,⟨⟨(R u79 Z787 79),Z5265,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1838 36),Z6878,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2946 113),(R (R Z7313 u88 88) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4548,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1087 22),Z5861,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u106 Z2182 106),Z7004,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3372,(R (R Z7532 u88 88) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z374,(R Z4836 u72 72),Z374,Z374⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6587,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7117 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3639,(R Z7680 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z660 79),(R Z5042 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u64 64),Z6790,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2680,(R (R Z7235 u82 82) u92 92),Z2680,Z2680⟩,⟨Z3866,Z7811,Z3866,Z3866⟩⟩,⟨⟨Z939,Z5312,Z939,Z939⟩,⟨(R u102 Z1957 102),(R (R Z6905 u82 82) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7400 u88 88),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z4170⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4694,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1154,Z6015,Z1154,Z1154⟩,⟨(R (R Z2238 u111 111) u123 123),Z7034,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3458,(R Z7553 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z450 65),(R Z4889 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,Z6683,Z1403,Z1403⟩,⟨(R u49 Z2524 49),(R Z7157 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3703,(R Z7716 u104 104),Z3703,Z3703⟩⟩,⟨⟨Z711,Z5070,Z711,Z711⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6822 u92 92) u104 104),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R Z7256 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z3978 u72 72)⟩,⟨⟨Z971,Z5605,Z971,Z971⟩,⟨Z2002,(R Z6934 u92 92),Z2002,Z2002⟩,⟨Z3111,Z7439,Z3111,Z3111⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4362,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,Z5739,Z996,Z996⟩,⟨(R Z2107 u42 42),(R Z6957 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3221,(R (R Z7494 u88 88) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4750 u72 72) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1197 22),(R Z6199 u82 82),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2300,(R Z7070 u92 92),Z2300,Z2300⟩,⟨Z3536,(R Z7635 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z550 79),(R Z4926 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6741 u104 104),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u49 Z2545 49),(R Z7200 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3767,Z7760,Z3767,Z3767⟩⟩,⟨⟨(R u79 Z751 79),Z5211,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1826 36),Z6854,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2883 u64 64),(R Z7283 u82 82),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z5831,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2170 106),Z6984,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7518 u88 88),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4781 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,Z6531,Z1277,Z1277⟩,⟨(R u106 Z2375 106),(R Z7093 u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3591,(R Z7663 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z622 15),(R Z4991 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1536,(R Z6763 u82 82),Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R Z7218 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3842,Z7786,Z3842,Z3842⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5290,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),Z6886,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2965,(R (R Z7336 u92 92) u104 104),Z2965,Z2965⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1091 22),Z5866,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u106 Z2186 106),(R Z7009 u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3397,(R Z7538 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z379,(R Z4851 u72 72),Z379,Z379⟩,⟨Z1366,Z6607,Z1366,Z1366⟩,⟨Z2454,Z7131,Z2454,Z2454⟩,⟨Z3651,(R Z7687 u92 92),Z3651,Z3651⟩⟩,⟨⟨Z689,(R Z5046 u76 76),Z689,Z689⟩,⟨(R u128 Z1648 128),(R Z6796 u88 88),(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2691,(R Z7239 u82 82),Z2691,Z2691⟩,⟨Z3875,(R Z7823 u104 104),Z3875,Z3875⟩⟩,⟨⟨Z949,Z5456,Z949,Z949⟩,⟨(R u102 Z1967 102),(R Z6909 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3071,(R Z7406 u88 88),Z3071,Z3071⟩,Z4184⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4712,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z6031,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u36 Z2247 36),(R (R Z7039 u82 82) u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3465,(R Z7558 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z460,(R Z4894 u72 72),Z460,Z460⟩,⟨Z1413,Z6699,Z1413,Z1413⟩,⟨(R u113 Z2528 113),Z7170,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3733,Z7723,Z3733,Z3733⟩⟩,⟨⟨Z720,Z5116,Z720,Z720⟩,⟨Z1791,(R Z6828 u92 92),Z1791,Z1791⟩,⟨(R Z2774 u38 38),(R Z7260 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,(R Z3990 u72 72)⟩,⟨⟨Z975,Z5643,Z975,Z975⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R Z6939 u104 104),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨(R u63 Z3127 63),Z7444,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4440,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5749,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u106 Z2113 106),(R Z6972 u92 92),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3239 63),(R (R Z7504 u88 88) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z244,(R Z4757 u72 72),Z244,Z244⟩,⟨Z1201,(R Z6231 u82 82),Z1201,Z1201⟩,⟨(R Z2343 u111 111),Z7080,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3559,(R Z7643 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z557 79),(R Z4935 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R (R Z6750 u82 82) u88 88),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R (R Z7205 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3793,Z7768,Z3793,Z3793⟩⟩,⟨⟨(R u15 Z761 15),Z5243,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1830 36),(R Z6863 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u119 119),(R Z7287 u82 82),(R (R (R Z2908 u88 88) u104 104) u119 119),(R (R (R Z2908 u88 88) u104 104) u119 119)⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4510,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1079 22),Z5835,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u106 Z2174 106),Z6988,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3318,(R Z7522 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z349 u72 72),(R Z4801 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1321 90),Z6551,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u102 Z2382 102),(R Z7107 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3615,(R (R Z7669 u92 92) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z634 15),(R Z5008 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1550 u86 86),Z6776,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2636 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3849,Z7792,Z3849,Z3849⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5303,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z6891,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z7341 u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1095 22),Z5959,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2191,(R Z7018 u104 104),Z2191,Z2191⟩,⟨Z3417,(R Z7545 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z415 1),(R Z4857 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z6627,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R Z2478 u64 64),Z7140,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3668,Z7694,Z3668,Z3668⟩⟩,⟨⟨Z694,(R Z5050 u76 76),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6800 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),(R Z7245 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3881,(R Z7827 u104 104),Z3881,Z3881⟩⟩,⟨⟨Z960,Z5484,Z960,Z960⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6914 u82 82),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z3091,(R Z7410 u88 88),Z3091,Z3091⟩,Z4196⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4724,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u22 Z1184 22),Z6071,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u36 Z2251 36),(R Z7045 u82 82),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3491,(R Z7563 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4899 u72 72),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1420 u26 26),(R Z6714 u82 82),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2532 113),(R Z7183 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3745,(R Z7734 u104 104),Z3745,Z3745⟩⟩,⟨⟨(R u15 Z727 15),Z5135,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),Z6835,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2793 102),(R Z7264 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,(R Z4004 u72 72)⟩,⟨⟨Z979,Z5659,Z979,Z979⟩,⟨(R u36 Z2036 36),Z6944,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3194,(R Z7454 u104 104),Z3194,Z3194⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1025 22),Z5823,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2135,(R Z6976 u92 92),Z2135,Z2135⟩,⟨(R u128 (R u127 Z3291 127) 128),(R (R Z7508 u88 88) u92 92),(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4765 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1260 u26 26),(R (R Z6373 u88 88) u104 104),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R Z7085 u88 88),Z2348,Z2348⟩,⟨Z3575,(R (R Z7653 u92 92) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z585,(R Z4963 u76 76),Z585,Z585⟩,⟨(R u22 Z1514 22),(R Z6755 u82 82),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2569 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3814,Z7775,Z3814,Z3814⟩⟩,⟨⟨(R u15 Z765 15),Z5255,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1834 36),(R Z6867 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2921 49),(R Z7293 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4534,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1083 22),Z5854,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2178 106),Z6999,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3326,(R Z7527 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z366,(R Z4811 u72 72),Z366,Z366⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z6567,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u102 Z2389 102),(R Z7112 u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3619,(R Z7673 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z648 79),(R Z5030 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6782,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,(R (R (R Z7231 u82 82) u92 92) u104 104),Z2665,Z2665⟩,⟨Z3860,(R Z7798 u104 104),Z3860,Z3860⟩⟩,⟨⟨(R u22 Z877 22),Z5308,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1913,Z6896,Z1913,Z1913⟩,⟨(R u106 Z2994 106),Z7357,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,(R Z5975 u88 88),Z1130,Z1130⟩,⟨Z2219,Z7027,Z2219,Z2219⟩,⟨Z3437,(R (R Z7549 u88 88) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z440 65),(R Z4879 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z6667,Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R Z7145 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3690,Z7703,Z3690,Z3690⟩⟩,⟨⟨Z702,(R Z5054 u76 76),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6804 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7251 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3902,Z7835,Z3902,Z3902⟩⟩,⟨⟨Z966,Z5506,Z966,Z966⟩,⟨(R u102 Z1975 102),(R Z6920 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3096 u64 64),(R Z7432 u92 92),(R Z3096 u64 64),(R Z3096 u64 64)⟩,Z4208⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4734 u72 72) u76 76),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1188,Z6095,Z1188,Z1188⟩,⟨Z2261,(R Z7049 u82 82),Z2261,Z2261⟩,⟨Z3498,(R Z7567 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z4908 u76 76),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1471,Z6725,Z1471,Z1471⟩,⟨(R u113 Z2536 113),(R (R Z7190 u82 82) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3758,Z7739,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z737 15),Z5146,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R Z6841 u104 104),Z1817,Z1817⟩,⟨(R u63 Z2821 63),(R (R Z7272 u82 82) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,(R Z4030 u72 72)⟩,⟨⟨Z983,Z5699,Z983,Z983⟩,⟨Z2040,(R Z6949 u88 88),Z2040,Z2040⟩,⟨(R Z3198 u64 64),(R Z7472 u104 104),(R Z3198 u64 64),(R Z3198 u64 64)⟩,Z4338⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23510 ok23510)
