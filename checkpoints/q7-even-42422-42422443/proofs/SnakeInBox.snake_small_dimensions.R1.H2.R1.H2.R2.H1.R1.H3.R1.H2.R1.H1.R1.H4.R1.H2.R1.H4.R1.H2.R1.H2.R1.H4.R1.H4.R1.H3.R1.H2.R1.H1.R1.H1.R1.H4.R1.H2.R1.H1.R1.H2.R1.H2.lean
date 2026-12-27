import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s35116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952545) (lf 105015977803836) (lf 57349)) (node (lf 100616656707719) (lf 116553870213155) (lf 7674737337554715590692) (lf 100616656707719)) (node (lf 954873085387358340) (lf 7379481348182792060968) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1153045214564941984) (lf 1135026961187029056) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1812045835) (lf 3522881) (lf 120952655151192) (lf 1812045835)) (node (lf 103915460059301) (lf 1080983768276009050) (lf 7674674290458467172394) (lf 103915460059301)) (node (lf 61028197556295) (lf 9150404810258172526636) (lf 61028197556295) (lf 61028197556295)) (node (lf 108807456308923179341512744) (lf 8043744303011894837332) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10182981046450943836164) (lf 3228003) (lf 8560181039900245147660) (lf 10182981046450943836164)) (node (lf 417829) (lf 1008906378532012048) (lf 7674755362948341383224) (lf 417829)) (node (lf 8929188018558074372242) (lf 963865983540789294) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 909832138022010900) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8117288054694580748428) (lf 138549404860432) (lf 909808494495481876) (lf 8117288054694580748428)) (node (lf 138001260044443) (lf 1135043453861691408) (lf 1044949469739286608) (lf 138001260044443)) (node (lf 67626072694859) (lf 131953610063926) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266875) (lf 122606687453222) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1204359) (lf 3457297) (lf 1044942878508122180) (lf 1204359)) (node (lf 7046897705) (lf 13423370312) (lf 1044925280752042020) (lf 7046897705)) (node (lf 127008023060679) (lf 900812289283194920) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 8265069196502723313736) (lf 1876163) (lf 1876163))) (node (node (lf 15944059559941) (lf 3195211) (lf 6124985642184786214924) (lf 15944059559941)) (node (lf 131403384971407) (lf 963856087935844368) (lf 8560226092389193351210) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 7822320301741961707564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136904835670185) (lf 122607895044152) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1761431) (lf 3285391) (lf 7305649324896429572116) (lf 1761431)) (node (lf 93694038668630720082395158) (lf 113254932676624) (lf 7748515319844572790844) (lf 93694038668630720082395158)) (node (lf 5973385285) (lf 119858445107246) (lf 5973385285) (lf 5973385285)) (node (lf 16846315699) (lf 81371108990996) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269911) (lf 1008913530189774888) (lf 7674593222366639472676) (lf 1269911)) (node (lf 4362575917) (lf 9297942725255005323292) (lf 4362575917) (lf 4362575917)) (node (lf 53332555817045) (lf 116560715481146) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 105014769844266) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1155205) (lf 3260709) (lf 1044943972181205062) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 14631067738) (lf 8560118003799113007142) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 119858042454056) (lf 48933703852101) (lf 48933703852101)) (node (lf 893029) (lf 119860592590926) (lf 893029) (lf 893029))) (node (node (lf 5301723143) (lf 3195219) (lf 7231871351402665394188) (lf 5301723143)) (node (lf 4362444841) (lf 1116985074618007568) (lf 8560136024794692288562) (lf 4362444841)) (node (lf 12396716473473078722576) (lf 9150539918246993887276) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16846250155) (lf 882810539720867852) (lf 16846250155) (lf 16846250155))) (node (node (lf 6107389979) (lf 3383707) (lf 765693306419363860) (lf 6107389979)) (node (lf 1515577) (lf 13825064976) (lf 8560235109484052758588) (lf 1515577)) (node (lf 1761367) (lf 8265105211006091182126) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1004411579561197604) (lf 8121147479) (lf 8121147479))) (node (node (lf 6510092321) (lf 107214061174830) (lf 6789203550022498926628) (lf 6510092321)) (node (lf 1135011022429847708) (lf 109961632350236) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 139103053766813) (lf 981894675969933376) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 1044957721042681906) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1368199) (lf 3326257) (lf 1004418179583852624) (lf 1368199)) (node (lf 4094009387) (lf 981901280086278228) (lf 891803991590617126) (lf 4094009387)) (node (lf 58829979639883) (lf 9150593959243499175976) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 123159932829786) (lf 16577798375) (lf 16577798375))) (node (node (lf 5570256915) (lf 3490139) (lf 828739303156154380) (lf 5570256915)) (node (lf 102816619585683) (lf 95661806960656) (lf 7305757431078695960632) (lf 102816619585683)) (node (lf 102158438020456222141603906) (lf 9150404811357684154414) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 738671709124853780) (lf 16175194343) (lf 16175194343))) (node (node (lf 51131384569869) (lf 10939269136) (lf 7231970434992514236436) (lf 51131384569869)) (node (lf 1531963) (lf 1008922871206674448) (lf 990899676335767620) (lf 1531963)) (node (lf 66526426882133) (lf 12214337590) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121032793) (lf 90167202013220) (lf 8121032793) (lf 8121032793))) (node (node (lf 125905424130181) (lf 1008913531129298998) (lf 8560118002699601379364) (lf 125905424130181)) (node (lf 680003) (lf 8265105201110486532124) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 1008919572671742016) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 1044936275599810616) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 548869) (lf 3227907) (lf 1004411581708681284) (lf 548869)) (node (lf 8486322024707362447522) (lf 117658683621440) (lf 7748542328248197529636) (lf 8486322024707362447522)) (node (lf 47834058006599) (lf 8264925063722461151272) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 1117024657037197376) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3227973) (lf 127558314950744) (lf 9597722763)) (node (lf 846771849111306380) (lf 1117015865977405536) (lf 828755797172748330) (lf 846771849111306380)) (node (lf 100949364644899552838074382) (lf 900814488306450476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905372803303) (lf 9150593983432754987092) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295474325) (lf 3178857) (lf 936825695555420172) (lf 14295474325)) (node (lf 466981) (lf 102258876825616) (lf 7748569360841078079544) (lf 466981)) (node (lf 51133264076883) (lf 1116988373153087534) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507124957392) (lf 945860935041040404) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 270359) (lf 10469269532) (lf 8117513229723985657876) (lf 270359)) (node (lf 9224227824150619963546) (lf 8855193845887406506012) (lf 1044956066809086040) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 9150548930943806783542) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 882798990016897066) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335435) (lf 3375389) (lf 107759388057668) (lf 1335435)) (node (lf 128104447402149) (lf 1008916278633300040) (lf 765703202024013862) (lf 128104447402149)) (node (lf 8486466157489772093634) (lf 1008898681950699560) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892547) (lf 8265096218100487585864) (lf 1892547) (lf 1892547))) (node (node (lf 9887652997286160605188) (lf 3408207) (lf 6125057699778824273932) (lf 9887652997286160605188)) (node (lf 1071961176664227982) (lf 1134992876326060048) (lf 1044928579018358826) (lf 1071961176664227982)) (node (lf 44535523123217) (lf 9150485875051465343020) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150634525732254580904) (lf 12818677855) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429642887) (lf 3252619) (lf 8560027921910960783380) (lf 14429642887)) (node (lf 93696104730988573316399126) (lf 123151745286160) (lf 7453376421863937851452) (lf 93696104730988573316399126)) (node (lf 6241820693) (lf 138550143057966) (lf 6241820693) (lf 6241820693)) (node (lf 8121114709) (lf 860280998322323492) (lf 8121114709) (lf 8121114709))) (node (node (lf 1237135) (lf 900827139401121836) (lf 8560036937906308562980) (lf 1237135)) (node (lf 68723839311917) (lf 8855274910680699322396) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133398294557) (lf 136351925076026) (lf 51133398294557) (lf 51133398294557)) (node (lf 140754468946140) (lf 1004406082942500914) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 1004417079669555274) (lf 10000375941)) (node (lf 129204361732267) (lf 15033983072) (lf 7674692302657953431590) (lf 129204361732267)) (node (lf 12101532535098593321030) (lf 138549740404776) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 827429) (lf 138552290541646) (lf 827429) (lf 827429))) (node (node (lf 11745222791) (lf 3408215) (lf 747674511205515276) (lf 11745222791)) (node (lf 7583834157) (lf 94562295316496) (lf 882803389405626418) (lf 7583834157)) (node (lf 1080987069898670280) (lf 8855446056262632734764) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13429788193594314408036) (lf 1004413776973873164) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14698127515) (lf 3506559) (lf 6936777493816350752788) (lf 14698127515)) (node (lf 35737953558569) (lf 15033171984) (lf 1044938474891575356) (lf 35737953558569)) (node (lf 65426915254343) (lf 8265123225404600696878) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 945860936114782244) (lf 16712130791) (lf 16712130791))) (node (node (lf 303139) (lf 963877534318641198) (lf 7674647265562168016932) (lf 303139)) (node (lf 516151) (lf 9150485866255372320796) (lf 516151) (lf 516151)) (node (lf 139103053717661) (lf 1135017065582231616) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105535) (lf 1004406083345154104) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 1044957723055947856) (lf 11208417415)) (node (lf 59926403964965) (lf 1080980471888609364) (lf 936839987864404006) (lf 59926403964965)) (node (lf 12175328513094792527882) (lf 6715398563727063498796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911015) (lf 131956428636256) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3244381) (lf 7305757406889440149516) (lf 12013707411)) (node (lf 837769598262853778) (lf 954858784151683088) (lf 7305793459875714990136) (lf 837769598262853778)) (node (lf 120410953392339) (lf 102266258800686) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943791) (lf 860280997248581652) (lf 16040943791) (lf 16040943791))) (node (node (lf 103914386186381) (lf 113260637044752) (lf 7748479269057321205780) (lf 103914386186381)) (node (lf 67623924949019) (lf 1008923970718318608) (lf 909835982286176326) (lf 67623924949019)) (node (lf 53332287332425) (lf 981884780365217846) (lf 53332287332425) (lf 53332287332425)) (node (lf 66527500640313) (lf 1004400584578973734) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1026913085091496068) (lf 107214866481210) (lf 846766895805202468) (lf 1026913085091496068)) (node (lf 1728707) (lf 6862963506918730334248) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 963886874261880896) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 882810542942093372) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 945863686705791044) (lf 155659)) (node (lf 1384489) (lf 119859854393408) (lf 8560226089090658467876) (lf 1384489)) (node (lf 47834057990151) (lf 7379517376979811090472) (lf 47834057990151) (lf 47834057990151)) (node (lf 942187) (lf 116561655005256) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3162439) (lf 1044956066809110620) (lf 11476787339)) (node (lf 103365704188044) (lf 1135043453861691459) (lf 7453367404769078444074) (lf 103365704188044)) (node (lf 114912858267791) (lf 963864884029161516) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905372803301) (lf 9150566962934502342742) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3691175955) (lf 3309929) (lf 76973062422540) (lf 3691175955)) (node (lf 499733) (lf 954865381221548048) (lf 936849884811231288) (lf 499733)) (node (lf 51132995625029) (lf 7896107279136445759534) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 81370236518420) (lf 1990771) (lf 1990771))) (node (node (lf 188431) (lf 1008913529384468508) (lf 1044916484659019796) (lf 188431)) (node (lf 35738222026797) (lf 6715398554930970476572) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733373595) (lf 927843783054721082) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 909832139498405930) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 936857586962661446) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1117002671837872200) (lf 7674647266661679644710) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 109962437656616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 9298122893429356281928) (lf 1990851) (lf 1990851))) (node (node (lf 85771370446980) (lf 3539279) (lf 7231862344203410636812) (lf 85771370446980)) (node (lf 3154485265) (lf 92363272028176) (lf 7231952437086679138354) (lf 3154485265)) (node (lf 62128917192777) (lf 123156845821996) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742795) (lf 1004392886252634124) (lf 7315742795) (lf 7315742795))) (node (node (lf 1319061) (lf 3506553) (lf 7231871355800711905300) (lf 1319061)) (node (lf 135802102669479) (lf 13422362640) (lf 891816087560699964) (lf 135802102669479)) (node (lf 117112149942421) (lf 9298086850338686091310) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599317) (lf 860288694903832612) (lf 8389599317) (lf 8389599317))) (node (node (lf 1826959) (lf 981891932693938220) (lf 6936741473815424745508) (lf 1826959)) (node (lf 68723570745373) (lf 10469507100) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057693) (lf 9150566947541339553850) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104999932092) (lf 891817741525762098) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 122609103208522) (lf 13221666949)) (node (lf 129205167055019) (lf 16644595832) (lf 7305793449980110340134) (lf 129205167055019)) (node (lf 14027399367) (lf 8855392010868080934952) (lf 14027399367) (lf 14027399367)) (node (lf 15369543845) (lf 131955623329876) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140973581) (lf 3539287) (lf 6789203536828359393292) (lf 1140973581)) (node (lf 7583637521) (lf 954857684640038928) (lf 891810588660383794) (lf 7583637521)) (node (lf 1080987069898670280) (lf 6863008546213539004462) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13429788191944845590572) (lf 122604942458892) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14698111115) (lf 107212852920336) (lf 801722103438393364) (lf 14698111115)) (node (lf 8120705081) (lf 954876376337989648) (lf 891820485607211076) (lf 8120705081)) (node (lf 135804116164807) (lf 9150593962542034059310) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 90166329540644) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 1008913530592428078) (lf 8560090981101837107236) (lf 1351843)) (node (lf 1564847) (lf 119857237147676) (lf 1564847) (lf 1564847)) (node (lf 1135030266232520860) (lf 14630469696) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 1004411580903374904) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1646727) (lf 3440955) (lf 122609640079442) (lf 1646727)) (node (lf 3020201997) (lf 1008923975214694486) (lf 1044926379995103270) (lf 3020201997)) (node (lf 1053962173398212802) (lf 95669054717996) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 138554572243056) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 3408225) (lf 846753703007846412) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 1080959575597105168) (lf 8117450199120411656248) (lf 8929061901273685835922)) (node (lf 120410819158163) (lf 8264979110216524578862) (lf 120410819158163) (lf 120410819158163)) (node (lf 8855513644349823500462) (lf 860288693830090772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 103914654638221) (lf 117658683621392) (lf 846758101054357524) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 1008926169741606928) (lf 945864779305205830) (lf 94905178124558541550665754)) (node (lf 103972048137830297584173128) (lf 1135007169977516086) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 140754200477880) (lf 1004411579695415334) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 56628003266567) (lf 1008913531397734458) (lf 7305793448880598712356) (lf 56628003266567)) (node (lf 11953940559313576148996) (lf 7600833269868454576168) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 70925010280529) (lf 1135023662652096576) (lf 70925010280529) (lf 70925010280529)) (node (lf 8657969249) (lf 1004411581171810364) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 122608700555332) (lf 1204357)) (node (lf 7046766631) (lf 136350381572160) (lf 945846088949710884) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 9150404808059149271080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 131954818023496) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3293511) (lf 122610311331932) (lf 13624500363)) (node (lf 7449468967) (lf 85766202163216) (lf 882798992701292586) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1116987273641459756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 128108474212521) (lf 9298276023513268551766) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5838921751) (lf 3244397) (lf 6567779561946705330196) (lf 5838921751)) (node (lf 31339772698647) (lf 1116994970222805008) (lf 1044936275599753272) (lf 31339772698647)) (node (lf 5704933397) (lf 9298059828740921819182) (lf 5704933397) (lf 5704933397)) (node (lf 7718199347) (lf 1044940126843371540) (lf 7718199347) (lf 7718199347))) (node (node (lf 1319063) (lf 900827139132686376) (lf 6936723459416915230756) (lf 1319063)) (node (lf 4094124061) (lf 7895990175650529263644) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 1116994970222854202) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 122606955724842) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 108858027212870) (lf 4630618117)) (node (lf 1044936279962468516) (lf 14227767331) (lf 7305739406784581795878) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 9150485872852442087464) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 9298167929425630068808) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3260753) (lf 738667310608580620) (lf 1171471)) (node (lf 7583686697) (lf 954855485616750608) (lf 7305757427780161077298) (lf 7583686697)) (node (lf 12396716473473078771784) (lf 8265069181109560524844) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7181262891) (lf 860288693293219852) (lf 7181262891) (lf 7181262891))) (node (node (lf 1269787) (lf 3391869) (lf 8560036929110215540756) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1008916274136809488) (lf 936852082492309564) (lf 9076653869361651925158)) (node (lf 120960574963860) (lf 8855392014166615818286) (lf 120960574963860) (lf 120960574963860)) (node (lf 1024101) (lf 882810541331480612) (lf 1024101) (lf 1024101))) (node (node (lf 4362346525) (lf 837765199141748782) (lf 7748398213060121411620) (lf 4362346525)) (node (lf 139100905906333) (lf 981870486714056732) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218715) (lf 13422362688) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 990896933328093234) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 1044957722653294666) (lf 4764917767)) (node (lf 8633913990596238000266) (lf 1008919577168183374) (lf 882796792335859750) (lf 8633913990596238000266)) (node (lf 15638012101) (lf 8855401018067335692328) (lf 15638012101) (lf 15638012101)) (node (lf 7047274567) (lf 123159664394326) (lf 7047274567) (lf 7047274567))) (node (node (lf 10035389081661512728588) (lf 3277145) (lf 7231952416195958210572) (lf 10035389081661512728588)) (node (lf 11216124835160998084624) (lf 1116987273641295888) (lf 936846586276347954) (lf 11216124835160998084624)) (node (lf 63228026200147) (lf 7822239238048180518958) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584210991) (lf 1044957718492545036) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944730714125) (lf 95668450738192) (lf 7674674278363839266836) (lf 15944730714125)) (node (lf 136901614297257) (lf 1117005965339246608) (lf 8560226106682844512324) (lf 136901614297257)) (node (lf 1108007568553853078) (lf 9298276001523035996206) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 1044940127917113380) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1351717) (lf 107214598045750) (lf 7453313358275015016484) (lf 1351717)) (node (lf 1597507) (lf 138548935098396) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 16912449600) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 105015709204536) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1646761) (lf 3375425) (lf 1044957723190165586) (lf 1646761)) (node (lf 7315234829) (lf 1117010363385823267) (lf 8560090984400371990570) (lf 7315234829)) (node (lf 8634058124478159274122) (lf 9150368781461153497132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642281) (lf 9298122896727891165262) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1220629) (lf 3514795) (lf 8560172032700990390284) (lf 1220629)) (node (lf 4094058533) (lf 100059853537296) (lf 7674737348549831868472) (lf 4094058533)) (node (lf 133605092909203) (lf 900815587818078254) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722695761) (lf 882810540257738772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506572181645) (lf 123158389325840) (lf 8560172037099036901396) (lf 121506572181645)) (node (lf 103916399583387) (lf 1117015860944044048) (lf 1044943972449714246) (lf 103916399583387)) (node (lf 1794139) (lf 9150485880549023481910) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 122606687289382) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952352403462) (lf 1335360) (lf 882795692824231972) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 9297933724652820332584) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194929471084095471648) (lf 1117010363385823296) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050865) (lf 990896933999181884) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 122608163848252) (lf 90117)) (node (lf 100617059360903) (lf 116559171977280) (lf 891802892078989348) (lf 100617059360903)) (node (lf 1026930679425286276) (lf 95668786282536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005126304) (lf 1080987063388209216) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 2885787659) (lf 3547567) (lf 122610311200856) (lf 2885787659)) (node (lf 95119232770189) (lf 1117012567442522202) (lf 7748461266753439596586) (lf 95119232770189)) (node (lf 43435743043599) (lf 837764092986343468) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807751456828358694338600) (lf 8265105231896812109908) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10537312403) (lf 3260771) (lf 891789699281633292) (lf 10537312403)) (node (lf 417813) (lf 1080963973643681808) (lf 7748542339243313807416) (lf 417813)) (node (lf 8929206032956583854226) (lf 981880382318706734) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303419314385) (lf 909808494965243924) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8117414157133615939732) (lf 138551552344080) (lf 8560226080294565445652) (lf 8117414157133615939732)) (node (lf 7010609527555859234970) (lf 6346436651858344083484) (lf 114356457766992) (lf 7010609527555859234970)) (node (lf 50033349713947) (lf 136351656640566) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 1004400584847409194) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335431) (lf 3490065) (lf 1044942872669577284) (lf 1335431)) (node (lf 10920940896786378440740) (lf 954873085252239432) (lf 6789167522324991524902) (lf 10920940896786378440740)) (node (lf 118210990497927) (lf 11274813480) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 9150512912042392404040) (lf 1876131) (lf 1876131))) (node (node (lf 9887652990688889487364) (lf 3244363) (lf 6936642381429482881036) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 1008892084880637968) (lf 936842188229836842) (lf 855780147877691534)) (node (lf 1712209) (lf 7896107278036934131756) (lf 1712209) (lf 1712209)) (node (lf 9150666052579048063176) (lf 122608700391487) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12282159251) (lf 3482023) (lf 7674584206371291693076) (lf 12282159251)) (node (lf 93696104730989123407855654) (lf 116553870213136) (lf 882808886963765308) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 123156980039726) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 122605479493652) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269903) (lf 1080956280485314600) (lf 7748380198661611896868) (lf 1269903)) (node (lf 4362575901) (lf 819740898383806492) (lf 4362575901) (lf 4362575901)) (node (lf 68725987057755) (lf 119859250413626) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 122606955888682) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1220741) (lf 3309861) (lf 1044957722384859206) (lf 1220741)) (node (lf 90068884532266470469812234) (lf 14631329882) (lf 828753598149492774) (lf 90068884532266470469812234)) (node (lf 57729796874309) (lf 123156577386536) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 123159127523406) (lf 7315693637) (lf 7315693637))) (node (node (lf 5301985295) (lf 3227987) (lf 7305658327697637818380) (lf 5301985295)) (node (lf 3020234769) (lf 1134999473395925008) (lf 846774593728774194) (lf 3020234769)) (node (lf 132505178595529) (lf 8855401020266358947884) (lf 132505178595529) (lf 132505178595529)) (node (lf 15772246187) (lf 882782499154460684) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537361555) (lf 3408255) (lf 8560054943508725055508) (lf 10537361555)) (node (lf 4362543159) (lf 14227767312) (lf 990895278289256508) (lf 4362543159)) (node (lf 48934106587207) (lf 8855401021365870575662) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 909832139095752740) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319069) (lf 900827139535339566) (lf 6936777502612443775012) (lf 1319069)) (node (lf 138551150084252) (lf 7896107269240841109532) (lf 138551150084252) (lf 138551150084252)) (node (lf 139103322218709) (lf 1008916274136809536) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 105015306715186) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1630343) (lf 3359031) (lf 114362027802704) (lf 1630343)) (node (lf 3020251149) (lf 1008922875703066708) (lf 8560181054193896308774) (lf 3020251149)) (node (lf 50033081278475) (lf 9150666016837537234984) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257863) (lf 131956025983066) (lf 15638257863) (lf 15638257863))) (node (node (lf 5570453523) (lf 3539291) (lf 8560117989505461846028) (lf 5570453523)) (node (lf 133603213631667) (lf 900815587817930768) (lf 846777890921480248) (lf 133603213631667)) (node (lf 102157552558725185994768402) (lf 9297978763947629002798) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 1004392886789505044) (lf 16175194319) (lf 16175194319))) (node (node (lf 85837127663781805736280084) (lf 13086752784) (lf 7305757411287486660628) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 1080980466318344208) (lf 1044942872669519940) (lf 33539064487979)) (node (lf 53332287348809) (lf 927841584031465526) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121032761) (lf 122606553235492) (lf 8121032761) (lf 8121032761))) (node (node (lf 774711505958748292) (lf 1080963977066709046) (lf 828752498637864996) (lf 774711505958748292)) (node (lf 1614019) (lf 9298239962830412316700) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 1080977167783411776) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 1044957721445335096) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 90119) (lf 3252619) (lf 909834889686761540) (lf 90119)) (node (lf 8486285992611741450374) (lf 117653516083264) (lf 909817290588504100) (lf 8486285992611741450374)) (node (lf 56630151028807) (lf 8855220874082240544808) (lf 56630151028807) (lf 56630151028807)) (node (lf 942181) (lf 1135039055815114816) (lf 942181) (lf 942181))) (node (node (lf 10403029131) (lf 3260741) (lf 12818677848) (lf 10403029131)) (node (lf 103365704237220) (lf 1135030264486920288) (lf 7674692304856976687146) (lf 103365704237220)) (node (lf 114912858300615) (lf 11543248940) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789404873) (lf 9298239993616737894484) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295408773) (lf 3211625) (lf 945832893468000268) (lf 14295408773)) (node (lf 466965) (lf 900822184887795728) (lf 936849883469054008) (lf 466965)) (node (lf 48933972369477) (lf 1135002771931004974) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753663541456) (lf 945837291984273428) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 270351) (lf 13087506460) (lf 8560235087493820203028) (lf 270351)) (node (lf 9224227823600260169882) (lf 94568469331996) (lf 127550597431384) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 9150566945342316298294) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 882810541734133802) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597579) (lf 3391773) (lf 122608700719172) (lf 1597579)) (node (lf 12416524455) (lf 1008916280780783688) (lf 8560054953404329705510) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 1080956277062369320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892515) (lf 9150539933640156676168) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3440975) (lf 6272631652368769122316) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 774711497837576208) (lf 93465736839210) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 113261241024556) (lf 62128917192783) (lf 62128917192783)) (node (lf 1925227) (lf 860268902083624972) (lf 1925227) (lf 1925227))) (node (node (lf 14429905047) (lf 3375481) (lf 6272640663966070390804) (lf 14429905047)) (node (lf 101717107957927) (lf 131948912050192) (lf 7748524327043827548220) (lf 101717107957927)) (node (lf 5704818709) (lf 7896134300734210031662) (lf 5704818709) (lf 5704818709)) (node (lf 991347) (lf 1004396186398179364) (lf 991347) (lf 991347))) (node (node (lf 1564823) (lf 11544059948) (lf 747687705345048612) (lf 1564823)) (node (lf 68723839311901) (lf 9150422815860589019164) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 138550948364346) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946108) (lf 882810542271004722) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 1004418179181199434) (lf 11074117765)) (node (lf 102815948431499) (lf 16107044899) (lf 846767995316830246) (lf 102815948431499)) (node (lf 114912455614661) (lf 8855364989270316662824) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 117661971955796) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892706439) (lf 3424599) (lf 7231889365801174908940) (lf 13892706439)) (node (lf 7583670289) (lf 900814488306286608) (lf 8560172053591711318066) (lf 7583670289)) (node (lf 123159329751240) (lf 9150666019036560490540) (lf 123159329751240) (lf 123159329751240)) (node (lf 110016824881924623630630956) (lf 1004418175020449804) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12550627475) (lf 3539327) (lf 7231925398996240449556) (lf 12550627475)) (node (lf 66524816023607) (lf 16107044880) (lf 7674737355146901635140) (lf 66524816023607)) (node (lf 48934106488855) (lf 8855419035764380090414) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 945846088077295652) (lf 16712130775) (lf 16712130775))) (node (node (lf 319523) (lf 1008901980485435427) (lf 7748434241857140441124) (lf 319523)) (node (lf 516143) (lf 113260167282716) (lf 516143) (lf 516143)) (node (lf 1135030266232520916) (lf 13825065024) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056439) (lf 882810542673657912) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 122609506025552) (lf 13355901063)) (node (lf 59927477723179) (lf 1117009268907638868) (lf 8560226090190170095654) (lf 59927477723179)) (node (lf 12175328519691862294538) (lf 6862972516317008347180) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781959) (lf 136354475212896) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 3277149) (lf 7748479264659274694668) (lf 14161191059)) (node (lf 1089973376620322978) (lf 963865983540641808) (lf 7674728341350577111096) (lf 1089973376620322978)) (node (lf 133605092925651) (lf 7600896323561772761134) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911055) (lf 1004396185324437524) (lf 16040911055) (lf 16040911055))) (node (node (lf 121506572230797) (lf 113262784528400) (lf 846758099712180244) (lf 121506572230797)) (node (lf 67623924883483) (lf 1080981565829988368) (lf 936857580050448454) (lf 67623924883483)) (node (lf 66526963769429) (lf 1008906378532094006) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 860288695038050342) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1026915284114751620) (lf 900827140340645946) (lf 8117414159328276348964) (lf 1026915284114751620)) (node (lf 1613893) (lf 774711499179786280) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 1008922871206674496) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034801) (lf 882808887433527356) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 945863680263340100) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 123156241842240) (lf 936838889694953508) (lf 2751782949)) (node (lf 98531217821735768226848834) (lf 100066832859176) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876611) (lf 117661166649416) (lf 876611) (lf 876611))) (node (node (lf 13624270987) (lf 3211591) (lf 1044957723861254236) (lf 13624270987)) (node (lf 1433647) (lf 1135043458626453624) (lf 7674728333653995716650) (lf 1433647)) (node (lf 131405666967695) (lf 981879282807078956) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789388489) (lf 8855446079352376918102) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5838659603) (lf 3342697) (lf 1044912086612508684) (lf 5838659603)) (node (lf 303125) (lf 963872580610506768) (lf 945857082723811384) (lf 303125)) (node (lf 6241820755) (lf 8265042160611307880494) (lf 6241820755) (lf 6241820755)) (node (lf 942163) (lf 122605479329812) (lf 942163) (lf 942163))) (node (node (lf 778263) (lf 1080971123422527516) (lf 6272640672762163413028) (lf 778263)) (node (lf 35738222026781) (lf 6862972507520915324956) (lf 35738222026781) (lf 35738222026781)) (node (lf 120410684874907) (lf 963872580610555962) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 1004413778987139114) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3408159) (lf 945864779774967878) (lf 1089541)) (node (lf 128105521160357) (lf 1135017070347386952) (lf 8560090982201348735014) (lf 128105521160357)) (node (lf 1646665) (lf 7896107275837910876200) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 8265123239698251857992) (lf 1990819) (lf 1990819))) (node (node (lf 94567463469188) (lf 3178833) (lf 7305649320498383061004) (lf 94567463469188)) (node (lf 7583686701) (lf 900812289282998288) (lf 7305739413381651562546) (lf 7583686701)) (node (lf 53331750363153) (lf 131952938975276) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315742763) (lf 1004393985764278284) (lf 7315742763) (lf 7315742763))) (node (node (lf 1515669) (lf 3539321) (lf 7305658332095684329492) (lf 1515669)) (node (lf 100617327796375) (lf 954873077803057168) (lf 7748542341442337062972) (lf 100617327796375)) (node (lf 121510330671253) (lf 7896161322331974303790) (lf 121510330671253) (lf 121510330671253)) (node (lf 1024121) (lf 1004403882979688484) (lf 1024121) (lf 1024121))) (node (node (lf 8191210140627507527822) (lf 1080958479508570156) (lf 7231889378995314442276) (lf 8191210140627507527822)) (node (lf 103916399599773) (lf 927827290380304412) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718556701) (lf 9298140900131284402234) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468700348) (lf 1004411580500721714) (lf 140754468700348) (lf 140754468700348)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 990902981514461258) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 16912449571) (lf 7453367402570055188518) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 9150539916047970631720) (lf 15638012103) (lf 15638012103)) (node (lf 127558718357668) (lf 136353669906516) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 5435957263) (lf 3178841) (lf 8560090967907697573900) (lf 5435957263)) (node (lf 7583834129) (lf 963864884028997648) (lf 8560181060790966075442) (lf 7583834129)) (node (lf 131956429430984) (lf 819750793988456494) (lf 131956429430984) (lf 131956429430984)) (node (lf 13429788193594314358828) (lf 1004423672578670604) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14698373275) (lf 92369915805712) (lf 8560090972305744085012) (lf 14698373275)) (node (lf 8120639529) (lf 981897974504865808) (lf 7674755369545411149892) (lf 8120639529)) (node (lf 1108007568553951430) (lf 9298167915131978907694) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 122606553071652) (lf 16577781975) (lf 16577781975))) (node (node (lf 1368227) (lf 1116999921649516590) (lf 801730900873592868) (lf 1368227)) (node (lf 4362575929) (lf 123155772080156) (lf 4362575929) (lf 4362575929)) (node (lf 1135028616763703452) (lf 15033172032) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 1004413779926663224) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1384581) (lf 3506491) (lf 990907373118521426) (lf 1384581)) (node (lf 7315234853) (lf 1008923977362178134) (lf 91266713583654) (lf 7315234853)) (node (lf 981897982089117834) (lf 7822203208151649861676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1908841) (lf 138555109113976) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3440993) (lf 7453367388276404027404) (lf 14161240211)) (node (lf 3825623077) (lf 1116988373152940048) (lf 8560172056890246201400) (lf 3825623077)) (node (lf 133604958691475) (lf 8855274920576303972398) (lf 133604958691475) (lf 133604958691475)) (node (lf 1974385) (lf 1004403881905946644) (lf 1974385) (lf 1974385))) (node (node (lf 121506840682637) (lf 117660831105040) (lf 7748515297854340235284) (lf 121506840682637)) (node (lf 94905178124558541550600218) (lf 1117012562409111568) (lf 990900775847395398) (lf 94905178124558541550600218)) (node (lf 12691792317210438565960) (lf 109963377180726) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905708339384) (lf 1004413778718703654) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88859811120685952419553314) (lf 1080966176089964602) (lf 7453367401470543560740) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 8264916056523206393896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106390194929471084095537232) (lf 981902372551442496) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657969217) (lf 1004413780195098684) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 990899676537126980) (lf 1335429)) (node (lf 57728185999399) (lf 136352529055808) (lf 990882084149723172) (lf 57728185999399)) (node (lf 118211393167559) (lf 837761893963087912) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892581) (lf 136352864600136) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 127556167499880) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 900805692213133328) (lf 7674737340853250474026) (lf 91277957943849737030778894)) (node (lf 8191291231262545068174) (lf 1135001672419377196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905372803273) (lf 9298239996915272777818) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237139) (lf 3260781) (lf 6789140490831622602772) (lf 1237139)) (node (lf 65424767508519) (lf 1135009369000722448) (lf 101162318233656) (lf 65424767508519)) (node (lf 51133264076869) (lf 113261375242286) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880275) (lf 1044916484390510612) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319055) (lf 13087604776) (lf 7231871364596804927524) (lf 1319055)) (node (lf 8389107771) (lf 8264925057125391384604) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 1135009369000771642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389501021) (lf 1004423674591936554) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 122608834773062) (lf 2483200005)) (node (lf 1400875) (lf 14228676692) (lf 7453313359374526644262) (lf 1400875)) (node (lf 48933703852103) (lf 113260972589096) (lf 48933703852103) (lf 48933703852103)) (node (lf 860261) (lf 9298276015816687157320) (lf 860261) (lf 860261))) (node (node (lf 3154255887) (lf 3293521) (lf 8560027917512914272268) (lf 3154255887)) (node (lf 4362461201) (lf 963862685005709328) (lf 7674692309255023198258) (lf 4362461201)) (node (lf 12396644407632502259728) (lf 8855364991469339918380) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040943819) (lf 1004403881369075724) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946378259) (lf 3416479) (lf 747678909252026388) (lf 1946378259)) (node (lf 9076653869361651925142) (lf 1080973869248479248) (lf 8560226102284798001212) (lf 9076653869361651925142)) (node (lf 117112082825364) (lf 9150539919346505515054) (lf 117112082825364) (lf 117112082825364)) (node (lf 1024085) (lf 882795693293994020) (lf 1024085) (lf 1024085))) (node (node (lf 6509830173) (lf 878304193596047406) (lf 765702102512386084) (lf 6509830173)) (node (lf 103916332482716) (lf 1080949679992602652) (lf 103916332482716) (lf 103916332482716)) (node (lf 123709890977949) (lf 927851479636181056) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007735) (lf 1004423675128807474) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3408175) (lf 111063493083210) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1080977167783411747) (lf 8560172046994641551398) (lf 8633913991695749628042)) (node (lf 15638077641) (lf 9150548923247225389096) (lf 15638077641) (lf 15638077641)) (node (lf 7047274535) (lf 131955757547606) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3293529) (lf 7305739392490930634764) (lf 1204243)) (node (lf 1466419) (lf 1135001672419213328) (lf 990889780731117618) (lf 1466419)) (node (lf 50033483997203) (lf 7896026214343152943150) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449927759) (lf 76973062479884) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143888187405) (lf 107214061027344) (lf 7748461254658811691028) (lf 18143888187405)) (node (lf 16711622839) (lf 1135020364117164048) (lf 936856481880997956) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 837769590544482358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1044925280483532836) (lf 2039929) (lf 2039929))) (node (node (lf 88255274378863047984037892) (lf 900827140072210486) (lf 7674674287159932289060) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9150512887853136592924) (lf 565315) (lf 565315)) (node (lf 778331) (lf 954876376337989696) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 122607895248952) (lf 1958079) (lf 1958079)))) (node (node (node (lf 109962438164612) (lf 3408193) (lf 115455969452114) (lf 109962438164612)) (node (lf 59927477723173) (lf 1117010368419266646) (lf 6936804527508742930474) (lf 59927477723173)) (node (lf 1695823) (lf 9297942734051098345516) (lf 1695823) (lf 1695823)) (node (lf 66527500509225) (lf 8855419053356566134862) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1946329107) (lf 3539297) (lf 882782500026875916) (lf 1946329107)) (node (lf 4094058517) (lf 12214255632) (lf 891813887195267128) (lf 4094058517)) (node (lf 133605361344659) (lf 11677466670) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584194665) (lf 882786897200971796) (lf 7584194665) (lf 7584194665))) (node (node (lf 121508719730837) (lf 131952334995472) (lf 882786898073387028) (lf 121508719730837)) (node (lf 102816351084699) (lf 1135030259721961488) (lf 945866978328461386) (lf 102816351084699)) (node (lf 51133398278219) (lf 117659958689846) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 1004423674323501094) (lf 8389615707) (lf 8389615707))) (node (node (lf 100617059377319) (lf 1597504) (lf 8560172045895129923620) (lf 100617059377319)) (node (lf 125907571875973) (lf 6715398561528040243240) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194929471083827036192) (lf 1135024762163740736) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050849) (lf 1004423675799896124) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 891820491177246788) (lf 155653)) (node (lf 127005875364007) (lf 116553870237760) (lf 8560181053094384680996) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 7822203205952626606120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564843680) (lf 1117015860944044096) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5033271307) (lf 3178821) (lf 127556167467096) (lf 5033271307)) (node (lf 103915460059277) (lf 1135026965952036954) (lf 828755795830571050) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 102266124582956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751488355205487591464) (lf 9150548947436481200212) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14295408787) (lf 3309923) (lf 936825694213242892) (lf 14295408787)) (node (lf 499769) (lf 1116992771199516688) (lf 909828285704781880) (lf 499769)) (node (lf 8929206034056095482002) (lf 1008901980485582894) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731804368) (lf 1004413777510744084) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 8117414157133615939724) (lf 89620667170844) (lf 936830093601931284) (lf 8117414157133615939724)) (node (lf 9224227824150620029098) (lf 756690503600504860) (lf 1044949470007853136) (lf 9224227824150620029098)) (node (lf 67626072629275) (lf 138550679928886) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 1004403883382341674) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597575) (lf 3277077) (lf 1044957722250641476) (lf 1597575)) (node (lf 101716168335525) (lf 963880277192015907) (lf 7231889380094826070054) (lf 101716168335525)) (node (lf 127008023109831) (lf 954855485616947240) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 7896161336625625464904) (lf 1925351) (lf 1925351))) (node (node (lf 9887652997286160605194) (lf 3293515) (lf 8559955859918876213260) (lf 9887652997286160605194)) (node (lf 1071961176664260774) (lf 1080949679992307728) (lf 8560235099588448108586) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 8265042159511796252716) (lf 53331750412361) (lf 53331750412361)) (node (lf 9150666052579048063144) (lf 107764958093380) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14429642899) (lf 3178869) (lf 7748371182666264117268) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 117653516058640) (lf 8560172059089269456956) (lf 93696104730989123407855638)) (node (lf 5973385237) (lf 131953073193006) (lf 5973385237) (lf 5973385237)) (node (lf 1126035163082014898) (lf 860278799299035172) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1564827) (lf 94568939257900) (lf 747687704002871332) (lf 1564827)) (node (lf 8389140541) (lf 837755296893321244) (lf 8389140541) (lf 8389140541)) (node (lf 53332555816989) (lf 123157785346106) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 1004403883919212594) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1351813) (lf 3326245) (lf 108858899685446) (lf 1351813)) (node (lf 102816082665643) (lf 15033172003) (lf 7231970444888118886438) (lf 102816082665643)) (node (lf 57730333745221) (lf 131952670539816) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 131955220676686) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222795) (lf 3277139) (lf 747674509863337996) (lf 11745222795)) (node (lf 7583670313) (lf 783720896249823248) (lf 7305793456577180106802) (lf 7583670313)) (node (lf 132506252353743) (lf 9150548925446248644652) (lf 132506252353743) (lf 132506252353743)) (node (lf 1126030764498567338) (lf 1004410478438940684) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10537361547) (lf 3441023) (lf 765693307761541140) (lf 10537361547)) (node (lf 3825655849) (lf 14362001424) (lf 1044938474623008828) (lf 3825655849)) (node (lf 65426915254355) (lf 9150548926545760272430) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986667575) (lf 1004413778584485924) (lf 7986667575) (lf 7986667575))) (node (node (lf 15100813469) (lf 11678277678) (lf 7231925407792333471780) (lf 15100813469)) (node (lf 532543) (lf 8043681221830785957916) (lf 532543) (lf 532543)) (node (lf 123709890928797) (lf 1080973869248479296) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105583) (lf 122607492759602) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 122609505861712) (lf 11208351879)) (node (lf 7315234859) (lf 1008922877850550356) (lf 891803992932794406) (lf 7315234859)) (node (lf 12175328519692063694914) (lf 9298239969427482083368) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257831) (lf 136354072559706) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 3178845) (lf 828739304498331660) (lf 10134659219)) (node (lf 133602945163411) (lf 11677319184) (lf 8560136028093227171896) (lf 133602945163411)) (node (lf 102158438002440724053245970) (lf 837765192497971246) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 860278798225293332) (lf 16175194287) (lf 16175194287))) (node (node (lf 85837127663781805736280076) (lf 109964249595920) (lf 7453331363877431509012) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 1117009263874179088) (lf 107759388000324) (lf 32439015923739)) (node (lf 66526963769431) (lf 954863182198341686) (lf 66526963769431) (lf 66526963769431)) (node (lf 8120901689) (lf 1004396186532397094) (lf 8120901689) (lf 8120901689))) (node (node (lf 1026915284316102818) (lf 102258876825635) (lf 7305757420083579682852) (lf 1026915284316102818)) (node (lf 1630403) (lf 6420241649148895789096) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 1117005965339246656) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 105015709368376) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 155655) (lf 3260675) (lf 909834883244310596) (lf 155655)) (node (lf 8486322021408760414342) (lf 117660831105088) (lf 8560199067492894195748) (lf 8486322021408760414342)) (node (lf 43435608825863) (lf 9150368779262130241576) (lf 43435608825863) (lf 43435608825863)) (node (lf 876647) (lf 1135043453861691456) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3293509) (lf 7248535640) (lf 11476770955)) (node (lf 95119165653132) (lf 1117024657037197347) (lf 8560136020396645777450) (lf 95119165653132)) (node (lf 131405666967755) (lf 927836086473326636) (lf 131405666967755) (lf 131405666967755)) (node (lf 132506789404841) (lf 9298276022413756923988) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 954848892909928580) (lf 3228009) (lf 8560235083095773691916) (lf 954848892909928580)) (node (lf 4093943829) (lf 12482723856) (lf 8117504242315940200504) (lf 4093943829)) (node (lf 5973385299) (lf 109962840309806) (lf 5973385299) (lf 5973385299)) (node (lf 1153054011731804368) (lf 1004418175557320724) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 778273) (lf 954870333855924252) (lf 990873288056700948) (lf 778273)) (node (lf 1548349) (lf 8855211860285916020764) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 900822184887844922) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 882798991828877354) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335443) (lf 3490077) (lf 909835982755938374) (lf 1335443)) (node (lf 128105521160359) (lf 1080973872671359048) (lf 765703203366191142) (lf 128105521160359)) (node (lf 8486430125394151096454) (lf 1116985074618204200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 8265105225299742343240) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3457359) (lf 6789140486433576091660) (lf 95118293049477)) (node (lf 3154485289) (lf 783718697226534928) (lf 1044928579286925354) (lf 3154485289)) (node (lf 53331750412305) (lf 116559775957036) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449976939) (lf 1004384090159480844) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237141) (lf 3424633) (lf 6789149498030877360148) (lf 1237141)) (node (lf 101717107957911) (lf 136347495432208) (lf 891816086218522684) (lf 101717107957911)) (node (lf 121510330785989) (lf 8265069182209072152622) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389550165) (lf 860285396368900132) (lf 8389550165) (lf 8389550165))) (node (node (lf 1826967) (lf 13087637548) (lf 6567806592340562624548) (lf 1826967)) (node (lf 8389107757) (lf 9297996768450533867548) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057749) (lf 8043744288718243676218) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606779068) (lf 882803389875388466) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 111063492919370) (lf 13221601413)) (node (lf 129205167038635) (lf 16107724912) (lf 8560136018197622521894) (lf 129205167038635)) (node (lf 128106595147973) (lf 7896161319033439420456) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 119860995244116) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892968591) (lf 3473751) (lf 8560054939110678544396) (lf 13892968591)) (node (lf 4362412049) (lf 11543085072) (lf 882803390747803698) (lf 4362412049)) (node (lf 131955422773448) (lf 9298239971626505338924) (lf 131955422773448) (lf 131955422773448)) (node (lf 13429734148749317144620) (lf 105012756414476) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14698111123) (lf 107213926793251) (lf 7305712375291212873748) (lf 14698111123)) (node (lf 66524279136297) (lf 16643981328) (lf 891820484265033796) (lf 66524279136297)) (node (lf 103367511432038939215151126) (lf 9298140893534214635566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 1004418176631062564) (lf 16712130743) (lf 16712130743))) (node (node (lf 352291) (lf 1008901984982138926) (lf 801730899531415588) (lf 352291)) (node (lf 1564859) (lf 116558702215196) (lf 1564859) (lf 1564859)) (node (lf 1008927827197329564) (lf 14227767360) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056431) (lf 882806688410271800) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 115461539430482) (lf 13356032135)) (node (lf 59926403964941) (lf 1135023667417153620) (lf 936839989206581286) (lf 59926403964941)) (node (lf 129207314800843) (lf 783720897457799212) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 138553498501216) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3318163) (lf 846753701665669132) (lf 12013723795)) (node (lf 1089971177395601554) (lf 981880382318559248) (lf 7748515317645549535288) (lf 1089971177395601554)) (node (lf 118211795902611) (lf 7822257252446690033710) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911023) (lf 860285395295158292) (lf 16040911023) (lf 16040911023))) (node (node (lf 121508719730843) (lf 116559171977232) (lf 8117414150532183326740) (lf 121508719730843)) (node (lf 94902964506261946789871642) (lf 1117010363385823248) (lf 8560226107782356140102) (lf 94902964506261946789871642)) (node (lf 66526426865737) (lf 1080963973643763766) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200477928) (lf 1004403883113906214) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1368103) (lf 954870335869190202) (lf 8560136017098110894116) (lf 1368103)) (node (lf 11953940565910847266882) (lf 7379472340983537303592) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 70925010313305) (lf 1080980466318344256) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658034785) (lf 1004410481660166204) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1004418178778546244) (lf 1106053)) (node (lf 57727112241189) (lf 123158389325888) (lf 945846087607533604) (lf 57727112241189)) (node (lf 98530627489893313900199942) (lf 8264961092519480180776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 942147) (lf 119860189937736) (lf 942147) (lf 942147))) (node (node (lf 11476885643) (lf 3227975) (lf 120959097733212) (lf 11476885643)) (node (lf 3154468903) (lf 819740897712504848) (lf 882798991359115306) (lf 3154468903)) (node (lf 131405532717255) (lf 1008900880973955116) (lf 131405532717255) (lf 131405532717255)) (node (lf 132506789388457) (lf 9150593984532266614870) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3691175943) (lf 3178861) (lf 6125057704176870785044) (lf 3691175943)) (node (lf 1499191) (lf 1008908577555300368) (lf 8117513249515194957880) (lf 1499191)) (node (lf 5704933445) (lf 8855337970971087274030) (lf 5704933445) (lf 5704933445)) (node (lf 942131) (lf 990873288258060308) (lf 942131) (lf 942131))) (node (node (lf 86441664369572614215221262) (lf 783718705078321192) (lf 6567788577942053109796) (lf 86441664369572614215221262)) (node (lf 68723839311931) (lf 783712101364776988) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675210) (lf 1008908577555349562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 1004418177033715754) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1004418178912763974) (lf 1409392645)) (node (lf 15637749925) (lf 13825064995) (lf 6936804525309719674918) (lf 15637749925)) (node (lf 44535120453701) (lf 8265042157312772997160) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 9150566955237920948296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 94568470126730) (lf 3211601) (lf 7674584201973245181964) (lf 94568470126730)) (node (lf 4362461225) (lf 11274616848) (lf 7748461271151486107698) (lf 4362461225)) (node (lf 62127843385361) (lf 136350985551916) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449960523) (lf 1004396184787566604) (lf 7449960523) (lf 7449960523))) (node (node (lf 1515681) (lf 3187075) (lf 7674593213570546450452) (lf 1515681)) (node (lf 135801968418983) (lf 963880277192015888) (lf 909830484728037436) (lf 135801968418983)) (node (lf 120960574963908) (lf 8043735274921919152174) (lf 120960574963908) (lf 120960574963908)) (node (lf 991333) (lf 860290893927120932) (lf 991333) (lf 991333))) (node (node (lf 1318945) (lf 1080971124496269356) (lf 7305676355290286866468) (lf 1318945)) (node (lf 139100906021037) (lf 954848888547180572) (lf 139100906021037) (lf 139100906021037)) (node (lf 12839492374438441861204) (lf 9298167921729048674362) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056891) (lf 1004418177570586674) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3309867) (lf 1004423676739420234) (lf 1105927)) (node (lf 8633913991695816810658) (lf 16913031292) (lf 7674728331454972461094) (lf 8633913991695816810658)) (node (lf 128107132035269) (lf 9298113868637915480104) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 138552693194836) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3211609) (lf 801717706734059532) (lf 5435957261)) (node (lf 11216124835161132335144) (lf 1008900880973791248) (lf 936846584934170674) (lf 11216124835161132335144)) (node (lf 1728595) (lf 100067235512366) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1044940126306500620) (lf 1957999) (lf 1957999))) (node (node (lf 8043618171440365453450) (lf 94568939094032) (lf 6936804515414115024916) (lf 8043618171440365453450)) (node (lf 66524816023593) (lf 1008919572671741968) (lf 909834882774548548) (lf 66524816023593)) (node (lf 999917328870719638) (lf 9150666020136072118318) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 990896932388569124) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400995) (lf 1135014320159031342) (lf 6936804524210208047140) (lf 1400995)) (node (lf 8657575993) (lf 131951865233436) (lf 8657575993) (lf 8657575993)) (node (lf 1135030266232471708) (lf 16107044928) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023647) (lf 1004417078461595704) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1646725) (lf 3522875) (lf 1004423677276291154) (lf 1646725)) (node (lf 4094009357) (lf 1080981569252753494) (lf 1044926380263669798) (lf 4094009357)) (node (lf 1053955576127045770) (lf 8264925065921484406828) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642343) (lf 7896161339924160348238) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161436819) (lf 3473761) (lf 7674728317161321299980) (lf 14161436819)) (node (lf 3825623061) (lf 1135002771930857488) (lf 882806689282687032) (lf 3825623061)) (node (lf 133605361377491) (lf 9150422825756193669166) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946281) (lf 860290892853379092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121508719763613) (lf 119857706909712) (lf 882786896731209748) (lf 121508719763613)) (node (lf 103916399648939) (lf 1135026961187029008) (lf 1044943972181147718) (lf 103916399648939)) (node (lf 12691900403601495457864) (lf 7822320307239519846454) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153058410315186360) (lf 1004417077253636134) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88859811084653856798556166) (lf 109962102112320) (lf 7674728330355460833316) (lf 88859811084653856798556166)) (node (lf 11953940565910645915652) (lf 8855211866882985787432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106389051217826615441096736) (lf 1008923970718318656) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8657838145) (lf 1004418178241675324) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 1004423676336767044) (lf 1597573)) (node (lf 3825541157) (lf 138549404860480) (lf 1044925280483475492) (lf 3825541157)) (node (lf 127007486189767) (lf 102265856147496) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925349) (lf 138551887888456) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3457353) (lf 127550597431391) (lf 1155085)) (node (lf 96218744414351) (lf 10469212176) (lf 8560181056392919564330) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 109962706092076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905372803241) (lf 9298276037806919712880) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237127) (lf 3309933) (lf 6936714443421567451156) (lf 1237127)) (node (lf 30239992635415) (lf 109955995140112) (lf 1044936275868319800) (lf 30239992635415)) (node (lf 6241853525) (lf 116559910174766) (lf 6241853525) (lf 6241853525)) (node (lf 16577880243) (lf 1044957719029415956) (lf 16577880243) (lf 16577880243))) (node (node (lf 1564833) (lf 954870334661230632) (lf 7305658340891777351716) (lf 1564833)) (node (lf 68723570860077) (lf 8855220867485170778140) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 109963645616186) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389500989) (lf 1044940128319766570) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 990900776048754758) (lf 4630683653)) (node (lf 32438747504683) (lf 14362632278) (lf 7674674288259443916838) (lf 32438747504683)) (node (lf 57729796874311) (lf 116559507521576) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 116562057658446) (lf 7047258181) (lf 7047258181))) (node (node (lf 5301739535) (lf 3342673) (lf 738667311950757900) (lf 5301739535)) (node (lf 7583834159) (lf 1008898681950502928) (lf 846774592386596914) (lf 7583834159)) (node (lf 12396716465226540187664) (lf 7896161321232462676012) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040943787) (lf 860290892316508172) (lf 16040943787) (lf 16040943787))) (node (node (lf 3959660571) (lf 3539325) (lf 6567806583544469602324) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 1117002666804314128) (lf 936852083834486844) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 9298113871936450363438) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936103172049240148) (lf 1004410480049553444) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 4362346513) (lf 95661806960675) (lf 8560054952304818077732) (lf 4362346513)) (node (lf 138551150198956) (lf 1116978477548437532) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103053766869) (lf 954873077803057216) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007727) (lf 1044940128856637490) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1171591) (lf 3211569) (lf 111057922941002) (lf 1171591)) (node (lf 1417261) (lf 1080977171206242382) (lf 882796793678037030) (lf 1417261)) (node (lf 1044949476249747652) (lf 8855419032465845207080) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 6912794663) (lf 136353804124246) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3359067) (lf 7674674273965792755724) (lf 3422724115)) (node (lf 3959873587) (lf 819750793317302288) (lf 1044932977064869938) (lf 3959873587)) (node (lf 63228026216531) (lf 8264961095818015064110) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 122604942622732) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537050976269) (lf 100066497314832) (lf 828743701202665492) (lf 33537050976269)) (node (lf 16711622825) (lf 963886874261880848) (lf 945863679793578052) (lf 16711622825)) (node (lf 53332287348821) (lf 9150422830154240180278) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147497) (lf 1044957720103157796) (lf 8121147497) (lf 8121147497))) (node (node (lf 95119098552453) (lf 13087719478) (lf 7748461263454904713252) (lf 95119098552453)) (node (lf 581699) (lf 9150539909450900865052) (lf 581699) (lf 581699)) (node (lf 778327) (lf 963883575726948416) (lf 778327) (lf 778327)) (node (lf 1827007) (lf 1004423675531460664) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1138699) (lf 3440961) (lf 122609640243282) (lf 1138699)) (node (lf 59926403915789) (lf 1135024766928781398) (lf 7231952432688632627242) (lf 59926403915789)) (node (lf 44535523139655) (lf 819749694476828716) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751488355205487820872) (lf 9150593980134220103758) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 46731190509587) (lf 3162467) (lf 7674737324360576057356) (lf 46731190509587)) (node (lf 499763) (lf 954863182198259728) (lf 8560181064089500958776) (lf 499763)) (node (lf 8929206034056162730178) (lf 927837185984954414) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584194641) (lf 1004410478975811604) (lf 7584194641) (lf 7584194641))) (node (node (lf 121508719730829) (lf 136350381572112) (lf 891794095985967124) (lf 121508719730829)) (node (lf 138001260109995) (lf 1117024657037197328) (lf 1044946171204403274) (lf 138001260109995)) (node (lf 67626206978123) (lf 119858981978166) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 1044926379995160614) (lf 8389615675) (lf 8389615675))) (node (node (lf 96218610196615) (lf 113260637044800) (lf 882795694166409252) (lf 96218610196615)) (node (lf 125908377182341) (lf 6862972514117985091624) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 1080983764853276736) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249018097) (lf 1044940129527726140) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 891820484734795844) (lf 286725)) (node (lf 6715398561535624495238) (lf 117653516058659) (lf 891802893421166628) (lf 6715398561535624495238)) (node (lf 1630279) (lf 7895990182247599030312) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1135030259721961536) (lf 843877) (lf 843877))) (node (node (lf 5033517067) (lf 3195205) (lf 127550328922200) (lf 5033517067)) (node (lf 103915460010125) (lf 1080987066810892384) (lf 8560118005998136262698) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 8855274919476792344620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807751488355205353373736) (lf 9150566961834990714964) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10537312389) (lf 3342691) (lf 8560226075896518934540) (lf 10537312389)) (node (lf 3825508373) (lf 1135007169977434128) (lf 8560199078488010473528) (lf 3825508373)) (node (lf 1744981) (lf 1080959575597252654) (lf 1744981) (lf 1744981)) (node (lf 140753663541480) (lf 1004417076045676564) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 270363) (lf 900827138327379996) (lf 945837291514511380) (lf 270363)) (node (lf 9224227824150620029082) (lf 92369446043676) (lf 1044950569250914386) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 9150539923744552026166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 1004406082405629994) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 3326229) (lf 107764958199876) (lf 1204363)) (node (lf 11342766245) (lf 963880284506996808) (lf 7305676356389798494246) (lf 11342766245)) (node (lf 118211393151111) (lf 963862685005905960) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990887) (lf 8043735289215570313288) (lf 1990887) (lf 1990887))) (node (node (lf 9887652997285959254020) (lf 3359055) (lf 666609717912698892) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 1116978477548142608) (lf 990885382684606506) (lf 1071961176664260750)) (node (lf 62127843434569) (lf 8855337969871575646252) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855486620552901755048) (lf 12818571352) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12282159239) (lf 3277173) (lf 738671708655091732) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 119852807749648) (lf 882808888305942588) (lf 93696104730989123407757334)) (node (lf 6241820741) (lf 136351119769646) (lf 6241820741) (lf 6241820741)) (node (lf 8389599347) (lf 1004393987374891044) (lf 8389599347) (lf 8389599347))) (node (node (lf 1826971) (lf 107213926957100) (lf 8117315080136474017828) (lf 1826971)) (node (lf 35738221912093) (lf 102265050841116) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605909) (lf 131953878499386) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224522429) (lf 860290894866645042) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1613957) (lf 3162407) (lf 122608834936902) (lf 1613957)) (node (lf 96218878664843) (lf 15033720928) (lf 7305757421183091310630) (lf 96218878664843)) (node (lf 57730333810761) (lf 136350717116456) (lf 57730333810761) (lf 57730333810761)) (node (lf 827461) (lf 136353267253326) (lf 827461) (lf 827461))) (node (node (lf 13892706443) (lf 3359063) (lf 8560036924712169029644) (lf 13892706443)) (node (lf 4362444817) (lf 819749693805658128) (lf 7674728338052042227762) (lf 4362444817)) (node (lf 132506252353737) (lf 8855419034664868462636) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930605) (lf 1004411577950584844) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12550643867) (lf 3473791) (lf 6789203541226405904404) (lf 12550643867)) (node (lf 8120639543) (lf 14630469648) (lf 103361341489212) (lf 8120639543)) (node (lf 48934106587159) (lf 9298122879135705120814) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 1004417077119418404) (lf 16712130803) (lf 16712130803))) (node (node (lf 1843361) (lf 13087653934) (lf 7305712384087305895972) (lf 1843361)) (node (lf 516155) (lf 8265042150715703230492) (lf 516155) (lf 516155)) (node (lf 139103322218653) (lf 1117002666804314176) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 860290895269298232) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 1004423677142073424) (lf 13355835527)) (node (lf 24741897609229) (lf 1080980466318344227) (lf 8560199068592405823526) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 9298275998224501112872) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911047) (lf 138553095848026) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403094675) (lf 3195229) (lf 7231970430594467725324) (lf 10403094675)) (node (lf 133603213598867) (lf 927837185984806928) (lf 846777892263657528) (lf 133603213598867)) (node (lf 102158438020455122562727954) (lf 7379535394676855488558) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 1004393986301149204) (lf 16040943823) (lf 16040943823))) (node (node (lf 86322065875085) (lf 1597456) (lf 7674692292762348781588) (lf 86322065875085)) (node (lf 67623924949035) (lf 1135023662652096528) (lf 1044942872938086468) (lf 67623924949035)) (node (lf 66526426882121) (lf 963870381587300406) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926621024345) (lf 860285396503117862) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 8412490009117514285188) (lf 102265520652346) (lf 7748479277853414228004) (lf 8412490009117514285188)) (node (lf 1663171) (lf 6715389554328785485864) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 1135020364117164096) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 122607895412792) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 286727) (lf 3285391) (lf 1004413780731969604) (lf 286727)) (node (lf 8486322024707295297670) (lf 119857706909760) (lf 936838888352776228) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 819747495453573160) (lf 56630687948871) (lf 56630687948871)) (node (lf 942183) (lf 113263120072776) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3342661) (lf 14966161496) (lf 13624254603)) (node (lf 103365704237196) (lf 1117024659922944112) (lf 846770195682263082) (lf 103365704237196)) (node (lf 131405666967751) (lf 954857684640202796) (lf 131405666967751) (lf 131405666967751)) (node (lf 128108608430249) (lf 8265123247394833252438) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1237015) (lf 3260777) (lf 1044912086343942156) (lf 1237015)) (node (lf 499749) (lf 927843783054671888) (lf 8560226100085774745656) (lf 499749)) (node (lf 48933972369429) (lf 7822320302841473335342) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663492304) (lf 105013293285396) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 221207) (lf 963877533110681628) (lf 1044916484390453268) (lf 221207)) (node (lf 4362575931) (lf 9297933718055750565916) (lf 4362575931) (lf 4362575931)) (node (lf 138003542139083) (lf 12482773050) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 1004410480452206634) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3522845) (lf 1004413780866187334) (lf 1597587)) (node (lf 15637749927) (lf 1080973874818842696) (lf 7231925408891845099558) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 1134999473396121640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 9150548940839411433544) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3490127) (lf 6936714439023520940044) (lf 774704907278172292)) (node (lf 4362461229) (lf 819747494782369808) (lf 6936804531906789441586) (lf 4362461229)) (node (lf 62127843434513) (lf 119858310889516) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255283307) (lf 860277698176778252) (lf 8255283307) (lf 8255283307))) (node (node (lf 1515671) (lf 3449251) (lf 6936723450620822208532) (lf 1515671)) (node (lf 101717107859607) (lf 138546787123216) (lf 8560181066288524214332) (lf 101717107859607)) (node (lf 121510330785941) (lf 9150512897748741242926) (lf 121510330785941) (lf 121510330785941)) (node (lf 1024115) (lf 1004400584444756004) (lf 1024115) (lf 1024115))) (node (node (lf 1564815) (lf 927848737165393964) (lf 6789167521225479897124) (lf 1564815)) (node (lf 8389107741) (lf 900805692213428252) (lf 8389107741) (lf 8389107741)) (node (lf 53332555767837) (lf 8265105217603160948794) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606779068) (lf 1004410480989077554) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11074183301) (lf 3424553) (lf 111057050468426) (lf 11074183301)) (node (lf 102816082649227) (lf 16643981347) (lf 846767996659007526) (lf 102816082649227)) (node (lf 13490512069) (lf 8265096200508301541416) (lf 13490512069) (lf 13490512069)) (node (lf 15638241445) (lf 123159530176596) (lf 15638241445) (lf 15638241445))) (node (node (lf 927837190347636870) (lf 3490135) (lf 765688909715030028) (lf 927837190347636870)) (node (lf 7583834153) (lf 927836086473162768) (lf 7674737345251296985138) (lf 7583834153)) (node (lf 131956429430990) (lf 9298276000423524368428) (lf 131956429430990) (lf 131956429430990)) (node (lf 13429788193594314407980) (lf 76972190007308) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12550627467) (lf 89620666875920) (lf 7674647256766074994708) (lf 12550627467)) (node (lf 4362543145) (lf 16912449552) (lf 8560181070686570725444) (lf 4362543145)) (node (lf 103367511432038939215052822) (lf 8855446057362144362542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 105014367027236) (lf 16577880279) (lf 16577880279))) (node (node (lf 417827) (lf 1008901980485607470) (lf 8117369123332002562084) (lf 417827)) (node (lf 1564855) (lf 117658213859356) (lf 1564855) (lf 1564855)) (node (lf 9298167940976811344028) (lf 14362001472) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056415) (lf 1004410481391730744) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1384583) (lf 3391803) (lf 115455096979538) (lf 1384583)) (node (lf 4094009381) (lf 981902379597906006) (lf 990883183661350950) (lf 4094009381)) (node (lf 120410416439435) (lf 7379481350381815316524) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 136355548954736) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3375457) (lf 8560136003903971360780) (lf 14161207443)) (node (lf 1089973376418857106) (lf 1008901980485435408) (lf 882806687940509752) (lf 1089973376418857106)) (node (lf 133605361361107) (lf 7896044228741662457902) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040714415) (lf 1004400583371014164) (lf 16040714415) (lf 16040714415))) (node (node (lf 88521223348365) (lf 116561319460880) (lf 8560136008302017871892) (lf 88521223348365)) (node (lf 94905178124558541550665770) (lf 1135024762163740688) (lf 936857581392625734) (lf 94905178124558541550665770)) (node (lf 66526963769417) (lf 1116992771199598646) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315186360) (lf 1004410480183771174) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 30239724216359) (lf 963877535123947578) (lf 846766897147379748) (lf 30239724216359)) (node (lf 11953868501719538221060) (lf 94569274638376) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332555800609) (lf 1117009263874179136) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658034753) (lf 891816085010505788) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 107758515585092) (lf 1138821)) (node (lf 3825541159) (lf 131952334995520) (lf 8560235096289913225252) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 8855256902879259574312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942115) (lf 123158724870216) (lf 942115) (lf 942115))) (node (node (lf 13624369291) (lf 3260743) (lf 120953527591004) (lf 13624369291)) (node (lf 7449468971) (lf 837755296490422288) (lf 8560172049193664806954) (lf 7449468971)) (node (lf 113813078204559) (lf 1080958476085624876) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835899561) (lf 9298167937122211463254) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838659591) (lf 3195245) (lf 6272631656766815633428) (lf 5838659591)) (node (lf 31339772796967) (lf 1080966172666970128) (lf 990893079266000952) (lf 31339772796967)) (node (lf 46734814781461) (lf 9150485876150976970798) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 1004423673115541524) (lf 7986896979) (lf 7986896979))) (node (node (lf 1319067) (lf 92369916002344) (lf 6789149506826970382372) (lf 1319067)) (node (lf 4094124077) (lf 95667980976156) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 1080966172667019322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9298289549712696230074) (lf 105014769680426) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 108864469663814) (lf 2483134469)) (node (lf 15637881001) (lf 13826023502) (lf 7231952430489609371686) (lf 15637881001)) (node (lf 48933166964805) (lf 8855337967672552390696) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 9150593976835685220424) (lf 1876069) (lf 1876069))) (node (node (lf 94568470126724) (lf 3244369) (lf 7748371178268217606156) (lf 94568470126724)) (node (lf 3154452497) (lf 927833887449874448) (lf 828760193877082162) (lf 3154452497)) (node (lf 62128917192721) (lf 138550008840236) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255266891) (lf 860285394758287372) (lf 8255266891) (lf 8255266891))) (node (node (lf 101165808402580) (lf 3219847) (lf 747678907909849108) (lf 101165808402580)) (node (lf 7010591510958326464662) (lf 981894675969933328) (lf 8560199080687033729084) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 8265096203806836424750) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991317) (lf 1004406082002976804) (lf 991317) (lf 991317))) (node (node (lf 2214830097) (lf 878301994572759086) (lf 7674611236765148987428) (lf 2214830097)) (node (lf 139100906021021) (lf 963856087936139292) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890978005) (lf 9298239979323086733370) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056887) (lf 105015306551346) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764852231) (lf 3326251) (lf 1044946177043005514) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 963883583041880142) (lf 7748515307749944885286) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 8265105207707556298792) (lf 14027399365) (lf 14027399365)) (node (lf 7986815079) (lf 119861129461846) (lf 7986815079) (lf 7986815079))) (node (node (lf 5436088337) (lf 3227993) (lf 6936804511016068513804) (lf 5436088337)) (node (lf 11216124825265393434640) (lf 1080958476085461008) (lf 8560226096787239862322) (lf 11216124825265393434640)) (node (lf 50033618231379) (lf 7600878309163263246382) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 1044912086343999500) (lf 7584211023) (lf 7584211023))) (node (node (lf 1286173) (lf 107213926793232) (lf 7231952420594004721684) (lf 1286173)) (node (lf 12416639145) (lf 1080977167783411728) (lf 936856480538820676) (lf 12416639145)) (node (lf 1108007568553951382) (lf 9298239972726016966702) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 1004423674189283364) (lf 16577650871) (lf 16577650871))) (node (node (lf 1466531) (lf 100066497396790) (lf 7305739405685070168100) (lf 1466531)) (node (lf 96718788228421268288241696) (lf 136349911810076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1826911) (lf 16643981376) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 1004418177973239864) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13490266245) (lf 3350935) (lf 1044950569250971730) (lf 13490266245)) (node (lf 7315365933) (lf 1080981571400237142) (lf 7674647268860702900266) (lf 7315365933)) (node (lf 1053962173196812426) (lf 8855220876281263800364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642313) (lf 9150539936938691559502) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 882782498684698636) (lf 7748434236364146507923)) (node (lf 466995) (lf 837769590141796368) (lf 7453376419664914595896) (lf 466995)) (node (lf 120410953375891) (lf 9297996778346138517550) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926084186217) (lf 1004406080929234964) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 103914386137229) (lf 123156241842192) (lf 8117450179329202356244) (lf 103914386137229)) (node (lf 103916399648923) (lf 1080987063388209168) (lf 108858899628102) (lf 103916399648923)) (node (lf 12691900407449987498056) (lf 7896107283534492270646) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200363192) (lf 1004418176765280294) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 88859811120682653817520134) (lf 109964249595968) (lf 7748515306650433257508) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 9150359772062875484200) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194929471084095537184) (lf 1080981565829988416) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050873) (lf 105015977639996) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 1044942872669356095) (lf 1138823)) (node (lf 7046766629) (lf 138551552344128) (lf 90167201955876) (lf 7046766629)) (node (lf 113812943986823) (lf 8855274917277769089064) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 7896134315027861192776) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 3162443) (lf 127558314983528) (lf 15944059559947)) (node (lf 131403384971431) (lf 927827290380009488) (lf 8560199070791429079082) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 7600959372857044434988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132506789159081) (lf 122606687084582) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1499287) (lf 3342701) (lf 7231862348601457147924) (lf 1499287)) (node (lf 65424633258023) (lf 524304) (lf 7305793462074738245692) (lf 65424633258023)) (node (lf 51133264076821) (lf 117659421818926) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315731) (lf 105013293449236) (lf 16846315731) (lf 16846315731))) (node (node (lf 1826977) (lf 963877533915988008) (lf 7453232293481722200100) (lf 1826977)) (node (lf 68723570860061) (lf 9150368772665060474908) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 7822320309438543102010) (lf 1810525) (lf 1810525)) (node (lf 8389369917) (lf 1044957720505810986) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 1004423676470984774) (lf 4630814725)) (node (lf 90068884532267570048622626) (lf 14362894422) (lf 828753596807315494) (lf 90068884532267570048622626)) (node (lf 57730333745223) (lf 117659019165736) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 117661569302606) (lf 7047258149) (lf 7047258149))) (node (node (lf 5301723147) (lf 3162451) (lf 6789149493632830849036) (lf 5301723147)) (node (lf 7583686673) (lf 1080956277062172688) (lf 8117414167024857743410) (lf 7583686673)) (node (lf 12396716473473078771728) (lf 8855392013067104190508) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846250187) (lf 1004406080392364044) (lf 16846250187) (lf 16846250187))) (node (node (lf 6107144219) (lf 3359103) (lf 6936741465019331723284) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 1135017065582231568) (lf 945859281747066940) (lf 9076653868811560468630)) (node (lf 120960574849172) (lf 8043744282121173909550) (lf 120960574849172) (lf 120960574849172)) (node (lf 2023543) (lf 891817740586237988) (lf 2023543) (lf 2023543))) (node (node (lf 6509830161) (lf 95662008434734) (lf 765702103854563364) (lf 6509830161)) (node (lf 138551150198940) (lf 1134992876326354972) (lf 138551150198940) (lf 138551150198940)) (node (lf 121510733455517) (lf 963880277192015936) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 1044932977064927282) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1237127) (lf 3244337) (lf 122609103372362) (lf 1237127)) (node (lf 3020251173) (lf 963886881576763476) (lf 7674737338654227218470) (lf 3020251173)) (node (lf 1663051) (lf 8855446054063609479208) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 138552827412566) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570207763) (lf 3391835) (lf 7748461250260765179916) (lf 5570207763)) (node (lf 63225878470707) (lf 837765192095219728) (lf 1044932977333436466) (lf 63225878470707)) (node (lf 50033618214931) (lf 8855256906177794457646) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 860277698713649172) (lf 16175194347) (lf 16175194347))) (node (node (lf 51129237020685) (lf 102265520603152) (lf 8560117993903508357140) (lf 51129237020685)) (node (lf 136351858475176) (lf 981901273039798288) (lf 8117513256112264724548) (lf 136351858475176)) (node (lf 48934106603593) (lf 900819985864589366) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147449) (lf 105014367191076) (lf 8121147449) (lf 8121147449))) (node (node (lf 125905692598437) (lf 963877534855512118) (lf 828752497295687716) (lf 125905692598437)) (node (lf 614467) (lf 9298113862040845713436) (lf 614467) (lf 614467)) (node (lf 778319) (lf 981897974504865856) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 1044940129259290680) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1006739467) (lf 3506497) (lf 120959097602136) (lf 1006739467)) (node (lf 59927477723149) (lf 1008926176385433690) (lf 7305739408983605051434) (lf 59927477723149)) (node (lf 61028331806791) (lf 8855256905078282829868) (lf 61028331806791) (lf 61028331806791)) (node (lf 108807751488355205487820840) (lf 9150666037728258162766) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5704491029) (lf 3195235) (lf 891789697939456012) (lf 5704491029)) (node (lf 3422855189) (lf 963870381587218448) (lf 891813888537444408) (lf 3422855189)) (node (lf 8043744303020015894674) (lf 954858784151830574) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584161873) (lf 1004411578487455764) (lf 7584161873) (lf 7584161873))) (node (node (lf 6936696433977169445004) (lf 136352529055760) (lf 8560181044298291658772) (lf 6936696433977169445004)) (node (lf 138001260109979) (lf 1135039055815114768) (lf 111057922883658) (lf 138001260109979)) (node (lf 51133398212635) (lf 123157516910646) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332443) (lf 1044957720237375526) (lf 8255332443) (lf 8255332443))) (node (node (lf 127005338443943) (lf 113262784528448) (lf 7453376408669798318116) (lf 127005338443943)) (node (lf 1026937276696404162) (lf 783718698434543656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1013431976714698912) (lf 1117012562409111616) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249018081) (lf 1044957721713770556) (lf 17249018081) (lf 17249018081)))))))
set_option maxRecDepth 524288 in
private def p35116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x994a22940fa1c2020c1f88885100a2144a07544580be017400a8fd91fb651040d9944382d202baa20c171015d076e030923f0396008431b86230c3e08540ed830f06024b8c95b82ef06ea097c942543f839618dc311861d0ca2477c98d821503b60974134943584f60c04a1a9284908f018c97d80550042510497788470ca2477a423c05500c64bec41d8805108e018491f81cb0cb208540fa943f052a4a12a20c8431026223441d8805112219641ee86370c42187c21c841907e6150428385150a024c4aa1fc61d0c46018c97d865900c248fc41d8805108e01540e5821503ea0a4c12d830f25c60dd4a1ec301256d50ee17692b6a8731bec3405427a84e2142a1bd1df04e64c6aa1ac25925c60dd495b472f88661cbaa19c21f274950c60bc942f809202c2a16c13101c950ae32693190c6e188c310861f0c363f647ed8313274a45741088215061e0144074923f05de0bb497180610666082c1bb8031018a04c40d9541fa3be09f401b81c90c6e188c30f83db07d6194ca0f8313256e457418780e905de4b8c1b08375250a020c359824310a22014442891507ea1cec368541f8c9e0c048ef54098eae04ac19d48a58c46187c1ba82ee8e5f1cbc9828099011e4a1487088a504da4c6a452c72f260a50ac4468813108622244058819011e4384a04863700fa507c051472fa8120f6c31b861b00fa00ac00f88a5110a2224402880b113e23f448c942d2632193c8ef931b0392506435886d108d21cbc23d8619085a102c97d542da81222944428805113e0f6c30d807d0056007c21c92fb085a11ec23486b1263550267ec8fdb007200f4870941322b922961ed863707ea141c30f802b004e3f647ed94030a2a4574989850302a22294a04542b87b618dc30f802b004e023c870803907ea141c2938515262e508e98985890a05508628185152625501e30d807d0ca2193c977931926360f6c359942321c2023c982940707e22214402889f2841501e047930501160f6c03e802b003e3f647ed843925f610b4a03847b22ba11a4a019429913e509e49a8884a847193c98c865125de186c015801f284e110c21c930b25f610b4245801f002e193c98c865125de509c221930b0c3600ac21c92fb085a124404e83db0476009c982942307ea500c04d850722ba05140865427a6361acc32892ef07b6193c98c83f11112202c48c940ca84b50749d254238c362214402889f00fa1ae4a10c46908f6505c98588891016246498d86cd0de61332a0fc08f21c200e404c9285039a186c015801f01aa4c2ca0f81db23be193c98c843925f6122c216541f803e005ca0ec21100f5506e30f8029004e19448ef830105de4adaa0cc26904fa4a1404690e0a82f00ac00f847b08fa10b497d5415a63619448ef807d0056005c189915d282a438413e840126361ac41ef86370a6614c498b93130f3615ec9f993c508d5505632891df062645747ec8fdb2827022ca0354118d62503637d86cc914b05442bc801f002e01ec108807d1fb23f6c098812d0366024c0489305250a0f7c0e686b9114a4bbca0686370ca24c6c8ef826d006e11ac0ed889f126a20eaa06c02b002e100a452c6b9039a0f7c108846b113e2294402881310762154a0691df044e48fc131940f852a0902a06c039039a099c32581daa8170f6ca01915d1fb23f6c1f8803928134384a03c089280b04c409681b2a807191c01e852b07e950063ab812b0aad4ffe0dd81950bee20c44a088eea7fb227c49a8814a7f7013420153f98dc61c2a9fbc19b03320aa43e9833ca7eb1b94154527d811a02ba387c5e10c091b4e1f3927c865f1994116832f00d20832367c6d30c121b3a384c7090f8a1c3a9f9c6b10da149f6361809908e9039e3b1927c81cb039c07281b2a7e309949ec53dfa7be211a24ec6ef09394fbe1e886ef05514fb61e882a68f67179c37784a08f631ec43e087b2a797002400193caa7d7179c24e53e9a76606ca44cc8ed11314f9e49a889ea7cb201444853e383a207a29f0c0070002196c0fa53df926a24229eec93510a14f6e44988a0a7b3001c00186b304814f5e09081b2a7ab1acc3589290918b203c46253d3801200049e8c659082d4f3e403890a88ab193422a4893900e224a9e6c65127794f2e3588468a7934f0c42a53c78da24f1644f893512294f069e081f4909324dc424445587c6115420142a387a20a8a9e1c81311494f06424893710a54ee69dc90b10c9a42ea9dfc935108d4ef60e881eaa777196c34153b98c9e194487c53b791ea20864918820825304940948030a76b049c0918030a767047408d8030a7631e240a48598a75f01b410653ad81d20bb260cc7c90f8a091c1534c0f981e0d441a1834f1831303e6078d6f068a30b2607c34706a6303a867c27304e2097c86753aba43e09e485c53a9a752142428d92eca7534bbc2889312a74f1bfc37e931ca74b07240ed52afa74a4e9c95753a5860a4e929d3c2f70612470a9cdd39b13f54abe95793a585fa0c3c8e04adf857a0b4c56f52afa3aa0c0495753a38dfa1bfc9a4539f8dfa1bfc96f539da73a4e7c9d0ce17096e2cc29cfc4b1094e390a9cece69169612cc70c539b938e0af452653998f921f1c032806903654e5e15e82d315e54e561128290a72701342025391809204328c4c50b0a3646229c7c3db0a460fba9c6c1c107ad) (ReplayFast.packedGroup 6 0x23c43c2c93b1055079e3c387850c6902de0e881e6816b02d400b80b68417074c105541b811e11d29d7c1d3275d50663c485c10f5d12762f380cd093950560478476a81f01b4218540b8f1a13bc2cc54078d7e18d29e0c87f11ef23e447b49198f0605041b84793879a1e4c452c6df0fbd22462f085c50c0121460288402902707a4029804f0a7d203e39180f505d9202e30c941b0da1201632e805b083109fe22d807a84f71b94385416f8c3e188c31b816f2632193c8ef931b039209ec407830f25c609fc4488301114a4adc442888905de2014405836106ea214448c92850d6608fc15c86cc84ff05bc98c864f286d09ee4218813111a09ec9e092e284f7210c409888d107e202c48c816f2632193497783db0c9e477c01f931b0c6e1e7413d83f50da209fc3589304a78b010405853c182de4c6432692ef0c9e4c6ca0f90e107b6477c01f863728060fd48ae8507009205dca22810c914b05bc98c864d25de193c98d941f21c20f6c8ef803f0c6e0c4c187830122ba4b8c95b80e9009205dc086850707e9203e0b793190c9a4bbc32791df007e4c6c31b86230c3a4e9412e8269283250d2403c4d50a691dde3c587de8ee71ddc3e187728e5f1fe43d44615a88e20fa13fc52b0a4e14548ae9317262603ac9e041db8f361b420b7c16f03b61c5495b827f25de19448ef931b28321854982808f21c200dca15883b100a2144403461582de09fc977931b0ca2477ca0c81db0e264c4c30a861100fa009c31b86210c3e50541fb84570a064c2c2bc86f908d64f14366427f82de09fc870808d250a18dc397880f110a201442881db0e2a4adc30b861102de01f4013931b04ca188c30f88a484ff076c38a92b70c2e1854308860f02de01f401386370c46187c397880f26362214402885104fe4a1413688a584860d84177427f8072503c452827f25c5076e0ed931aa783188430f85070a2a508a44fc21f04be4e920edc16f0c6e4f048ef865125de0f6c397880f110a2224402880b11fa076c48c93050132023c94290e1039a1acc01c826d0c321b3432c86f9280e4bec228930a901f0f6c1f8803921c2022ca0541db83b61ac40b793c123be194497783db00fa009c00f8637113e23f4234847b282e4bec32c84390c3250840e6880f250a4b8c3ce808d0da209fc87054178c42186c228842c901f07340e79285114a4ada0edc6b102de4f048ef865125de0f6c03e86730c6e186c98584430df25084366825d03b6201444f880f08d21174a0b41db82de005c31b86231212076a407c6370d621be40b793c123be1944977844328421b3412e83db00fa009c00f80170c46188430f861b113e22fc23584690af211ec218943b0a06141c1f6880f110d50ee2a0865125de0f6c311861f1fb64c4ca00851509ca038ca1d542187b601f401386370c42187c48a8919100a202c44f888908d60fb42bc850728414f060b786730c6e07240ec94190ca64f041ef86b1282a115c227930b25f61be432c86cd0c32506e48a893511f94f0633981d90ca605bca0c9305011e438401b880710a2201441d942b2879201e0b7930501324a14359867303b2194ca0c81c900fa090c1b0941a82df05bc40393c123bd514610f91dea89f1ac436653c18c461884189830122ba4adc02180e900612246189830127824572403c16f0c461884022931b0062201c37d825d0ca24bbc98d863711224384143828325c64a143ce86b30d962464405888907b6500c8ae82fd278303a495b489184ba00e4a2288891016246436786cd0f3a1acc97182812509201e0b786230c420114018889121c24f04403544587b6500c1fa915d0a2a03ac989543f8d6609b4366490b8f3a1b3a403c65125de00e406d83db008a18dc311943f22ba03a407592b726261c5428a83f5110a221c4028807117e242c272854103b6188430d8433087210bc97d543f8ca24bbc98d83db0c6e188ca0188871112201c405890b123250fc1088227247e196c13c867f0e661b3aa1fc04503c54f0637d931a912301140594825838604da407c8071216076e0ed81e284d7222c40788250201076e10882270d02196c91f416f802a076c98d816f25c609ac32892ef007200f4870915d050e211e0bb80ae84d7076c98d816f25c6188c30e8fd91fb6477c01b90e104d64a14142943f04b109ae0ed91df00c248fc10a931b0396018c97d865900aa0a549e093f082df18dc02a8061247e018c97d865903b605bc942830f23be1944977803921c25114a27416f82de0c3c8ef416f83b6017c02e80151fb23f6c32892ef007200f4870915d050602bc0b3816f0365076e42381db23be09ac942889121c20a0ca27c015016550fe02f805d002a51041bc81b2912309ac942884700c248fca1f92ef2636018c97d84390cb20f7402a80210c6e0fc444288051122105c23d82792636072c310861d281e1ac423a9304a81f18dc1f88885100a23f498d8619289a1c543ce92b7114a4b8a135c84700c248fca1f92ef03b6477c98d806325f610e40e5865907ba015431b86b304d60974a07944584ba1acc0e5828725c61e7437d8219052a1b2c0fa93bf122909ae4238061247e50fc977931b0d66018c97d843907ba18dca2292e304d61e74a26c3f128971b44a24c889288f24a448c5445908e018491f943f25de4c6c359806325f610e40e583dd0c6e)) (q (ReplayFast.packedGroup 6 0xfb61ed83ec87eb0f6c1fa44e587c2139220ac3dd0829105e1ee841689c30f8427044e387c2138a242c5df090920d644188349103220c4404875910621d2435c88310d5065647c8194905b23e441648af91f222ba43bc8f911c1208e47c882290c321dc430484590ee211240ec8771039004e476801291b723b446d48bb91da22ea40dc8ed103522b649188ac913b248c44e48cb925e232a493c93b1271237e49d88de90df24ec43749039282240a408c941102123764a088dc918f250446348a79282229a436c94110d9218e4a088629243248449348eb924223aa46cc92111b123a649488e8916f24a445b48a39252228a42fc92910bd2066494881891ab24dc46a48b5926e22d242ec93710b923f649a88fc900724d440148bf926a22fa3dfc9470f7d250e4a587be927f250c3df490792921efa482c9450f7d240e49f87be8c33240c30c49019202186247fc8ff0c3123f647e86189073241c30c4837920a18620cac837032920d641c8194906320d40ca481190620652009c8110025203640680129013202400948039006004a415c1bb0bb217e4478893b105604f40b1877d11de2504436830306e153a6028853329cd0db61e3836c86e30f1c1b84373878e0dca2c3c5db0b0d15362ee854c8a9f17742a744898bbe1222243c5df090d119e1ef846688d70f7c235446587be1192273c3e109cd17de2ec85f68be717642f945f58bb217d28c4c523231153360e094cc8c0b1784302549f8bc2527aa4ac1d329294e4e1f19392a9370f8ca4d54758bca51d2a4cc3e929315176326945ca86b19bca1a41eb83a207aaa34c1d128d151c635c9470a8470f9ca1154378e4650daa0ac3e72829500e1ed940291230714448541780c6505a48cc3c71231506e1f3941a900b0f74402485187c621429fdc3e327f5502e2f1940aa7eb0f449fa53b18b824ec2152c3d105490aae1e882aa83c707440f141e583a20792250c5e70941094e0ea825284af075412b425583aa0952201c3e3080516562f1859488030f8c20054e787c610121ffc3e307fd11e61f3847888e70f9c239447187ce11c29d6c1d72759126e2f3849a8933179c24c449f8bce127a19cc3cf06710cf61e7833c867f0f3c19f44fd87d213f21c5c3cd07150e161e6838487070f341c1420d83a60832107c1d3041d09660ea825885d3075c17442ed83ae0bb2282c3e90a0913fe1f484fe840f074c103442f87ca10ba2adc5e50ab515662f285588aaf17942ab4337879e0cda19dc3cf067530660628c1885e3075c17842eb83ae0baa177c1d705dd096e0ea825a88630f94218442d87ca10b2214c3e5085110ae1f2842a88eb0f9c23a447787ce11da281c3e90a05154e2f285528aab17942aa46018bc218022cec5e30b3916662f185988b2f178c2cb459b8bc6166a2ffc5e10bfd17f62f085fc8c07178430154d587ca5352a67c35b299d524e1f49492a90b0754a4241e983a207a2a00c5e52801203e0eb880ea8130f3ca044455809a1152197c1d3065d5396032820a854f081c1068669054d538e0bd94e181d60432419c8330329537e2cf8534a9bb00f41f9484f925e213aa6dc869119f23e44674867925e219aa6cc6e50e0d535e0a3817ea9ab01b43378430a9a70324062803087e70f6c1f954d18c52009410554cf879e1d3408f833aa99b17643fa85f6a997170c30054c985860b145955187a30e1434292852122e5461e8c385190a2a45d28c3d1870a564d72280c3e90a01531ea6392590a5644daa63c5250a4244c2a62c1b9072604f40b154c3827a1774a5e84d711ba237c4a0893b105223240b181890a9952b63f6856b0b5e52b4a60c1bb11f652fe0b1882f910620baa5ec1410f06135c2c345fb8bb217eaa5dc56b0ac2315aa5cc6650d5152de89b924b02ba4312a5ac6e10dbe18d2a59c3cf023e0cdaa58c143006152be479892d925e24b2a56c5d9037616bc2fb45018e461402a55c3e907c614eaa54c145015605faa53c7f90f5552960e381368a0303d428054a38ff22294a488634a94317840e387fb0c010e1e1e68386a93f071c300549d8d66020c30c8241120e215e43b8856a937014c202549981d6140a284d4990a2214248fc5499a42a146c8fb54979eae3d342848f52a92b018410654938bc6179427e54918cda19a43ef548f848a0e12a46c2bf1a1122963fc88a4a9170fa42805489823e0cf2104c1d30cca08221c4c3cd0711521e1e6878b07115216361809904b10aa61e882a8a90718f43415481854a51fe37686e90c6951f62a1857487df0f6c1f7547b839a020c1214605898e2004302546b84da51aaa3cd3dd102951de7318e710b4639a2a3ac1210aad51ce01c946ca8e307340438242a8df074414381eaa8db190c1fa546b8c861acc1ed81cd010600e4121942707e92236476888c83d3194402981e8a8d3012c0f141eb809607aa413c877104d519e31286270f2d4ebe33793aea8cb03fc0b154638fd20f5aa30c3db0c860fc2a2fc6410f3a1b42a2ec64f23f9516e1f285e70bca10c2a2cc0870481515e123824908ed515665886c71cd9514e0e8804f03d1511615c82cf15c150ee324864123f950de07a8504864b0f2419240b78c9e02daa07c3e50bce503c7ba543586564eba172c031276a0b9419d542b809602daa11c08f08e5508625b84ab168121664a08858a83f) (ReplayFast.packedGroup 6 0x58ee3e487d70ee158e61e683cf2b660c4c77256378f32055c1df5635879a0f3c17582e90c3e00649f15633ac5a0d7ab18c04708b2100ab17c1ab033a04dab16c7c90fae1db2b14c7c9079e1f5cb148f672c5a3c9418182f71dca3daca29835f0c9e1db2b16d6292c573d9c17982ff1ed604cc7725629879a0f3c17582e92b66187c00c8ee527c60c4c7925627879e0f440308206ab031314ac05625874a2502b11c3c70efa240ab10c39502321d1416e8343064a25044318878ac3f00fc1f6953baa764e92b0dc627085a586ab0ec1d503a60a92b0dc4f90ab51c863fe869d0e0d1c76390871cac3335ac6af84b315f1585e3a182dd068e0c8ab0ad1590626476aacdc03129a6566ab09d3ed055209240ff8634ac23071c09086010f861562b07c1a10b39559e06195668c33231430c560da8ea582e3e187d30e0d23360df80bd2b7217ea3dcc0bd119a231c45688ef090e1ee4afb5609888a520ab03c1530f2a1662b02c7f70ee1580e3ff8770ac031ffca8155ff827a1df41b85487876a521aafec755067d57ee3f385a30bf157e63fa95f6a7331f149cc82a8abef06fc25985fa864f1d1408c8326abeb219c43855f390de24faaf8c64b07e557be2d18e64abdb21ac47d55eb84f209cc85d55e984f209cc85655e7a1ca09c48f15455a44209c48894e99a8aa39a2748c7610eca4c72718ce911c62159471a85a31c7538c65e185b11c613a462b785631d22168c74c53aba75609cc1389110abcb04ac2ad55e3828605fa077c0f301de06caaf0c4f10ba1577e22b9588abbb1b1c65a55db879a051c0d955d9828e0e2273bce77095a2d92aebce6f2bae12dc2578e7cabaf2de42558b58abab1bbc066849eab4b0464ad252afab664abaae9cb4d0966386aae8c3431609573e09f85a928c955de0a39576ab9b04643a2819510d20c92101c0c904060aa2ae5c105021600c2ae4c041015d571e2748556ab8b1bbcad355c3854657060d4833eab7f04240c1559dab3a058aadece6b0b622f5aaddc77b1bfd4ed6151824f27690b8617094d2ab731214adbc8ad11e956d616e8918ab5f0464ad755b381d20ba2ad8c12b0ab156be2ee83c70e8a0b74192886b128556b605e80bb1a5d249e3f38926ab57534c15455a987d20f9c2cb55a7819a0aa2ad2c745064953260378073276653240185545aa8a22aaad1c14d036556863e087c50b36068c9f5559f8efa1dec6d8559d905a21ca415c5b11055566e12393ecab330f1c436881106e2043c16d833aab2f068c2cd5595a79e23faac9c487090a1964aaf846aab2306a419e54fb819a53ea09dc81d111d03ee07d813a901311ac4518808ab1f4f3c443558d808652f4018558ba2d614ac9915589808e100243bc877027e1dec0ca85470b0d55ee125957aab0f0594416887eab0b0234ac1c04101655606400870eaaff1fe413d557d8f9a54aaabdc2e1006155e60308030aa1b1feca865577848a521aaa9c13d2aa555d60a18145006155ce0908558aaa70e7caa95571821204daab7c0a70da255b640e891eaad71d3c3ef5569821205faab3c6dd09091c7638e87deaacb013c9de5563a79e20f2ab0c87f11ee17eaaafd3c3106d557601c80a6aab70914a9581a3290d55662d887e70bf1555e12287c10f8a0e240d1952aaaab1f341c455538efa0dcaaa8c59d101e0e1a9ebc5e527ad553e33994d8913b227447a554d820e040c018554b80f2132aaa4c0732765551e4578906aa8b232c2a7554389d251d2aa0d3cf122d54fe0268400aa7b0a8c15486e904b154ee422888eaa734ed419e55378186121aa9ac7950b3904ee09d8162aa67158ca98c4092a5f1d1408c854eaa5b047c19d55098dae5422a95c24527d954a646e8828927b20bc49e5527846e1c32a92c1410f060dcaa91c0b9036554861708336aa3f096c146551d80c2082a493c9270bf1546e332820aaa3305242cd55178cde10baa8ac1c302120602a89c1530f2a166aa88c41b0935543e1b9823b27d9208e411887eaa1b171ca81550ba78217e2a84c0bd0909541e36b8409090d541602294caaa070714300550188121122a7fd4bd00f553f637293eca9f71bbc9f654f9808e53de031807aa9eb0a1ca3454f38c9a0ffaa78c8c5111553be3bd8586924f1e8c49388f0a9db223441b485790ae20e2a75c04f2997193c9f154c9820a04daa61c90311dd52f602e805f0365528e0098836a93b0654483548f88361562a44c04503c5520606282a2a8db1b94152546390ea23eaa2cc86d06e1515e07a872305dd513602293e2a88b074ca5154418b52530aa07c1cd29390b961e782e4a7ff17649ff53f787b65132423c049108d0a9e0e982a6a7a30f3ca44538f87a25202409c1d11025076e32081daa71b1784a65494b858253224a4c5db297922963c388a4880b0f9c202494787a2523a4a2c2d1288925061e2946292770f6ca3649398bca503a49bc6b928b124d61f39456925f06749fb492987ba4f42491c041288123e6020827e91db1fdc3d6489f8c7e227a11fc1cd047d090e0e682428483073412045f98bb217e2209c3dd082510661ee8418864f0f2419341f7839607da0f9c1cb03e507d60e581f483f3072c0fc446987be11a2194c3c906510c8e1e4832286430f24190436f878e0dba14dc3cb053523861e2938c87af0f141eb43f187b60fc2441c03d271d))) (q (q (ReplayFast.packedGroup 6 0x18947cf801f213e516c136904307ba190ca259472ae1f06b40cf8533026d5c362f285e31cae168c72f5707ae0e41a2b85c8d5110d2d762568b5cae131f643e38706ae0f17945a285e50bce5c1c2568e3eae0f17842f28e58ae0b179472d570387721ebaaf9c7832be656d2b80c1890bf55bfe16582d319215bf630d8402adf717942f187110e263b2cb7cc0eb0a0913fe2f285e301d613fab7bc3e9286d5bd676394d51d655bce2f285e7086610e4b778ec6ade310ccb77c06308555bb63ca815307115bae35896ad8c865ab2b74c1d303a208e2a8bc06d2a2d5b9e261849eadcb1ff43ba47778ff21ddab71c3570679563eac78680adc3111431e821b8ed2086c34156df80b607d2b6ec86f06e1596e04286b12cb55b6e331842cadb31ff43b687d30e090036272800d08315b5e3b08570adab1e242ca56d38ec219f2b68c6c308ed5a5e31c96972d9f558c9d256cd87720a42b65c08501455b2635896c78df21b32b62c37505dd5b0e04286b108d151ee359826d28f55b06195820cad7f1e2c3d556a1ad424e92b5ec32b05d95aee0908554ad7310dc1f855e58eae5792b5bc61d0c36122c216801f08e94f1e04286b1278e11a2425c85f10955ace10993a4ad43212441e56358b125262b19c237026d3d2601380b29e533e2c14a82069ddb08fc7558eec9e13204443c4ef5850a3daa776c30106263bb238cc0e30e32139a774cf6b1f153b7e75582f91f5524ce4408932847f3aac796823f1dd23b7c17d8f349b6736cc6da85a517593ba67558ee902663cc248dc921123508fe7558f2d1e723abc1e68ef5077605dc11f8ede9deb3cb47578207079a0f441428f29052a3d24674423f9dea3c2448e83cd047e3dac1de8f290f323d7c32186b304ca1b4211fc855040e09741428f5f1e521acc14a823f1e93081c1428f29052a0f3c1e882dd19a93c2601e888d12763d7a77acef51e123d227e3c52b1dbd3c2628396331eaa05f42958edf01d64e4277ac50b1e9d3ba617b8f2c9d573c24b508eab1d5e3ce41e683cf07a20ba4ad982eb004e3b7c316825b1e523ba47e383bf077a05f477a8f550f363d7a7e3cf391dbe1f441e687c90f323bd41dd817d0f513bd612e8f5f0d663bc6778891d0da13bc644694029dd33b7c1888f349d575aac1e783cd05d6187c774830b1d5651bc1828ef49dd30f341e782e905d6187c31683d1004e096cb1a96b32d56081c3e887db0f923f1c7558ef11dd251bc11987ab1dea3c64383879d052a1bec6ab4fc7879a0f3c175861f2c6a5adca378fc6ad6f08c475c4fc7862208c47e356b3ad563c7cb59830b1fc95ad61418f6aad6708c4b1a56a7a77e07d2b50c6470c82409a784c6492d425aacb538f0906263aaa784c3131e115ac635986ccad5f007c05956ad87ea5a1ea2486ccac5f05f41df4f09879a0f3c78c82eb2c863c24b178515040e0f4431696871dd25ab429d8213052a301467f8ae90d3a0b4c69c56ad8c5a5a1c774861f0c4e3bc401f82070426097c9d28843111a0fcc21982370d5158be1a0962ead570f341e795b2ad530a5416a5687879a0f44b4356a7879a0f3cad996a12c860c4c78496a70a163c3ab53c03f079a0f3c1e882e905d6009c316825b1dd25a9c1f9888f108a227ab53c4451e1d5a9631682eaad47006401380b0ad430f341e795b306263be2b4fc27d27495a7635981daad37009c17856998c2a1b32b4bc6590df210f434053db8dfe1a029e5c47d27964f6c9e9562785620b1c6834ee58cb21a025abc70d0dfe03545ab42079dca589c103569582f202c2b13c3cf07a208bc10442079dca589c1035693913220da42bc6b910ae51c2b48d42707e15a3e9ee8242acef149c84a5627844e589a103d677040e5a3c31f863d1e715a3e810864b1eb1081eb3b82071dc92f965f282bb17d55a2e9e7867eac67146c7a7543985a60afc67f4fc3879e58ca103d68b2d22081c7ac8fb186023ef2103c2072d1e3d7a103d68b2cc60f3c1e88301007e3ec47e1843900c2081c10894392d015a4679c83011f555a3e3ed87c90fae0f44b13822b0e0e3cc43b786fb0ec6355470482bb16f95a360be80b0a873084432c9438ad170f341e783d105d60ba43138021041d5a2612d828aad0f023412d568582fa0a2ab41c08301455a0613993a4acff0f341e8967d8d86026412d5439907a4f3ca1c56779dca0f3c1e896770c360184107567bab2a1a0ab3cc6b311f959deb148ee5079e0f44b3b8079040d59de0308ee4aceb03545a5567385a60afc67d5671844a514a68ecd1d05763732b37c52d0c0159b658f8ae5057a2d2ab35c62508e959a61758fb6accf10642729665918a225ab31c3cf07a219bc036820eacc31a6c3b6565f889e0ffab2ec01f0161596e41d8843107e4f9c40d944708d2028c25786ccacb30214421881b014d595e24586d2acab196420956538b125052b28c063085d593e04386b908d5592e04280a6ac870f341e7962b81ea1c8c1785629808e100a7b5c3cd07a2590a7b3c63928193c960bb83ba9dcb3d9c772962b1e4a58a4185964a9ecf0f3c1e695b31ece58ac792962904620bdc7b5564d922a1b2ab25c2311ed5592604180a6ac8f023c0585639903220fab15d6392c5559160bc9390ac87023412942df85be23f2b20c7c90fae1dd2a41c4390cb2520ab1fc663085d58f638c80e309c9) (ReplayFast.packedGroup 6 0x17b46c58e8b0f8e1f543b68e231d4614747294ea38bc23a1c73581090b4a2f5a743c5e31cc9388e2f190710af639926c5cfb502151c663b187611fb517b608587190bda2f6e3b090508e331f1c3ea876c8bdb3a2c825851302164144745904b0bda1c64541843f2d3a40ba541c5e10bc638d471b8e2b0b4a04245e447198bca112c81785ef8a8639722f6d0510bc241242f58e6a8aff17942f3865b0cb23dcca6a902e801b1844306800c8afb17942f3865b0cb23dbca6a900889bf0f7c38c80e309bd0ede002810b0f8e17943ea85e70eda0edc80790190a3a1d842be8f6f0bda15ec2bf9015086610fc40990090c4e10a22f6cf6f035a17943ea85e31d0e2a0c29a94371f5e0cfc0998d8b062e3f3a2bfc65b03961d8431d83df0af6405427f881317b61c4430f88ff279e1a0c10882150afd15f680c87610a3a18ec1ef8ea30bca178c2f394d52012196421f84830afa15ec80a83e9286e13fc4098faf17b61c4430f81cf11fe4f3c3418211060215fea268f3c8afb06b42f287d50bc63a1c5418535286e204c313813300f20ceca4a45498afe15f4a4e44838bc217942eb85e30bce388c71b8e351c5e120c24085ef0bda15fc2be854b0a9252721dbc7d50f8e1db4002810b076e3ed63b1876102663f6a1dbc0390c7a149c1fa8887279e39f41db4e8d8bca179c7bc94d5207539f601c863d0bc2178c307865b0cb239f4293853507ea3a1c744888b0b465c5a73ec0390bca179c27f850707ea222c490873d0f362f767c094d5208d2f6e2f085e708c239f42d2810917b5204e2f285e32df10ede01c863d0f9e1f1c2f085e30a4e0fd44458921100e14d47438e890b46169439e8e8d17ba1c4438a87130f5a0edc76c8fb4900f149c31e85e50bc60fa4a1b80eb0a0a1c4430f873d0f36201c7b183011f89201e02793e3042258248474005821617942f1863b1fc63ffc28380051f8240741fa8887279e201c83a83e9286e03ac7dd90830a0a1d84b04861f04220c044098f56900f3ffc4038fc182161f1c3ea8e8b20ea1db484187611f8240962f28e5c800b141c7f18001000a00e480e8e8b2d3a41d4841903f0e26150c21f96669fff13fc83a810b0f8e1f543b690830a1a1d847294fe38bca179c32d86591ef6535481f4fc18a863e7eb4e903e8e3315ec38c4f5da79e19f278ec6fb2dd53b6607482ee91471114841480d84625132288c5e30bce508a20bc05b0cba105a26fc8c5101910aea57876a82c3232c418410b82c2416484f86b12e4640940859093085641e42bd851109be1c4c2738011000a11aca14893a89bf1ac446188c51146222c23580031275137611396e2885717942f183e9286e3f04b9285e50bc60fa4a1b8fc10216424c84f9723204a190c0b090590d6213fc08285070a0a422430f879b2e3e0fb444494470da20c0412e95651eb9042eab7810b20f214bc26f8f1c8217058482c810b010e3e7c0ea807d2ade5c142158f1d2112150c82183e500c6572a215c10b0022000cb90888f104e55bc283810102ae058482c80871f3e021476c97050bca179c84485430082410c031842b28b601e430d927d289a0a147ae830d1ffd042eb90888527ce55bc283909f02c24164358846b02163c7426f907909ba422226fc5e50bc60fa4a1b83031f811376b8285e50bce5c9c2a1906920861144b77410b82c2416484f86b12e464094b90888527ce11acab7864307be5c14085852f20f2422426f84dd0a863f8c821800711fa1954b95c06328b55c86ab78507213e5c8c81286432e415c9e84f9723204a190cb8284dd2e4e2214b90d72107d95c9e84f9723204a190c0b090590d620f7c2f285e727ce11a423e904329aa018c7bf945b0396195447e556f8f9e1f1c2f085e30b961734ab797271db155be2f185e10b9a172c84f9723204a190c0b090590d62021401c82792add5ca63e787c70bc2178c2e585cd2e4f05f43d55723ae4e5c8c83c572787c617942f194371d163f04b92c3031e395c8e84497050a86410cb4ec5e50bce5a72b90d0892e3f5bc421b9042ae3317ac23e8e42ad3b018c227842a9fc7179c2f297050a86410ca6a8f7f0396058482c83df10060154a2d842b0c3601e409993e31fc60c247ae544b88ae58a2745c53109fd05860b08d4d20f136ce136969c9a9b17942f185e708e611c401381db8c5a14120b0c5e30bce0584a118ed882c35c6cb8287d903621f1c2f197191e3a427ca2590932e3e05849f687070f36076c26b8e011d361e8615e8d4c83b737c474582bd1a7905867cf87cf0bc2069c2f1810903b63ffc1c487a102c236cc1c78bbe83b7042413686b303b624549ee947b06c20efab8fd44b2e3b1f3c3e387a8a8975c6478e83e10bc2178cb8e817b2e3e17343cc85070a66512c812571f8bc2178c2e8571da13e5c6c7cf826d0d663ffcb8f971d0a0e14cc81294732892517ab8fc7cf0f8e1eaaab7c799213e055cab7571d8bc2178c2e5571b8bc6179c04c86c308f15c66b8290890a86410cb89806300f201d4a2d861b06264f8c7ae56f18bca179cb7840c18bc6179c2398471002e1874a7340bf817e0304401571792421cf2b8ac5e50bc65bdab89c5e50bc6179c214842b0c4a007c23c5707807e54ec1fa5705ae0e1f643e397130e0e5c12b89c5e10bce5c4637984cea897178c2f3942308e21b4c2398ed90d56)) (q (ReplayFast.packedGroup 6 0x150c4028f6f044e082a32bc10b000a2d5c5ed88191f5e2a4483c971b0cae1bd42858f948deb18e401c844507e2222c490971b0bc2178c3b0873d0f3a1e647c3867582f6174232bc10b16ae18e401c800517b62064548844507e22224a23888f103a22149ee83db1f5e167c3e385d70faa178c0e6808304da1acc33a947b01464fdcb2486cd11fa1db41e383612b3e04f41cf81b70dea1bdc32b8163105e250a7d7ca9120f218447d784450e2618e401c971b1f2a020c1368a67a7ee1e645334a91a0f22a4438990709f5f41e4389901495234064b8d8f9907b641e431c81cd0d6641c428a9473110a23f432d86591d192a36359826d010600e4546481997b6042cb8d8faf10323e647c780391f3618e4222851b07e2222c4908a911cfb1e6c39e4a918e22204c3898f9490332f6c08588190e22204c80748199f5e2f6c08586390f9e1f1c3ea87a90eda2a4440c8e7d1fc520661ed86b3039a206447e9083110a1484a394a918d6609b40e686390afa40743cd8a911015206601c83db0d6609b40e6890111fa202c40c88852c9216cca39500f8d66073431c900f07b635347f190750a2a1c4ca769472a01f1acc13681cd0c7240542be900f20393ebe5ed8faea01f0f843cd871310153ebeb8d810b0ec23e6480c90831a9b0f6c2938db3289251ca33ac6b3039a18e41ed83f1110a222447e94470cea1b325edc7d50f8e03043b687cf0a661ea4b8d810b17b63e6c7cc879b0ec239ca5edc0c10a661944745810b1a9a1d845ed90709a9b1f543e3876d0f9e14cc3d4865102161f64383944b0bc2179caeb90670f361bec74e4bdb8e260f84359826d039a18e43b08719210659c43cd8f790cb6202a5abc00502163c8c6a6907d16ae18f47d7902a96af042c0028f231a9a41f4b8d8fa316ae2f742f185e708e21aac7d7902b00722f6c44283f097b707345ed4faf8bc6179c239801f08e21894a2d90470c3a1f3c3e385e10bca53a43d49099211e150cb868e5897bb17942f3865b0cb22f725edc3e12ccd2d5e2199713208e10fc8474839ade210e477f457f8a660302004c27d04ce3e8a003c0050216184c41f944704e218fc2f185e71a9a11cc238801f0d561894a2d940d108a18fc0e4907d208e0f8432c87131071001608585e10bc600145ab8007039218fc01b82710c26210c40d80090afe417c2e6808502ae029a2bfc10b039218fc01b82710c2620f49e7821f0df63ebc2bf8bdb0cfd0026421888d20f2141c2998009201e40ac7d7c6b1010a41e4a5785070a6659ea749c8450c2700dc31f8271286500261f984451f5d001e0028b570c26042c3ec87c70e0e00e401990792c12001c7a697052029001e01980070a663a4c9e58f52800f18e401c8009000e403c2be86b104f25034b3389149d2718e400085e10bca14cc8178f450d621bec13c969d281a3d0432c843f1d2540be328949a9d27150c8178e92ac135c447b14613800a2d5c83c810b0f8e1f54309905f20fa3d8c0279687211e1db428696092e2340acb82c533279558263b080850c760fd44478887103a4f3c05196092df30b346eb5687809e41e483e863b04ba4ef40f18651042240ac28a83f5110e4f3c84796098bca179c3b096092906196c5ee5049899e41227c9c47d082d3d766cb82bf19c9299e2f085e30b961744283815702770fd409d80a68c271f643e38707021618e40028b5720f2184c13c8f5d209615fc7a283e10e26013c37d93cb201e145465f83f514ce221444488fd288e1acc3678f930f3a0a047f953cb8ca2539a7aec10b0c721ac47ae881d123e50327aec0850bc2178c05381570b992a362f085e3111e222440e93ca8c27042c0028b570a0e14cc30982791519184e31c860d0c261ac480790510df651cc3b084451e3b3d744434a8d800a2d5c2998507021618e483c8a8d2096403c1f086fb2d0e51ca546c7d50f8e00145ab876d0a66141c3ec8707021641e41ef8f1d0c7240542be90190e261d84a0686fb122a2a3447e567b87be20ec421888d07ea40542be96678e2623f2ab7c91527ce5b0aa57c5e10bc6210c41f881b2797511c05386d102ae1e642e7509f8c7e4e92849c43d27954226222844320c941e629784fea0d31ae447e50598cb61964821cf2729aa3d027d7d01920e214541fa4e2382760fc25abc0051e0a388c7d78f0708fa3c1c08587d90f8e179c5ab503b839e1c5447e4faf9e263ebc77e810b08721d8477e8039021618f41f88887279e3a1c2f085e72e2219f27d7cfaf08ae3ed2817c915122e4f949e784190aca19f27dac5e10bce132a7d7cf0708fa17842f285e71c7e390c78985431e1a15742968e3c9c473bfc7118fae9d473a1c78987130ec259ea711cf051d46179c2f28eff29aa3b9c0e583df02163a1c31e80392de2388c1f8888d1e461ac441b871129263c3426c8fb49fff1d847894fc18df61b22711cf050a0e388c7918fb59e0a3bfc08596f10bce179477f94d51dce072c74380390c7a0fd444683df106e2224a238887279e1bec36487270cf93a8e77f8ea31f5f5a7477e4ea382163c4c042863d007211141f8888527ce11ac711c6b11e45001604e819f034e001478b81811c453a1e2f285e70cb6196477394d51dfd388e08587c70bc21f54789876d0ec23a1c6c5cbd70b4a39aa2f6c43f2d3a3bfa1dbcbc90b4a38da002c005076e) (q (ReplayFast.packedGroup 6 0x296c2418f6f0c7a00f41f98511111e3acc40e815f04c65922241c0f91ef617840cf81a70a223acc0c0815f17ba17ac5e943b78c5210fc52d80f90f8e17842f2819f034e1f542f186731cfe3dec2418f730a223acc0c0815f17862f1c5e285650eda0eda73fc629087e1f1c2f287d50ce61db46d98e2b1c5e14b473bc5431eed120e3148e9f1ef610fc3e387d50ce61d843b684829c0317842f384572e323dd26d9c7611ef10cae030822b054f0cacb608627054d2f7622b8f7494b7296c53cc52b0a4a406252dc50714b6187c328949314f214647a64a798c52296c283861f29262f74b9480470182100422b8a790a1e36ca53cc63f20a23b448328a79211d36ce31f8ecb2096418483e8a7988fa55bc53c4a5b8fb2141c1ff84570f8e19cc38280c1272618a41ee82f50faa179c3b6863b0a4a41447689065211e11f437c86b12d8639fc3948a5b2abd2f76294851920e92f6e2f285e720852d5e074810c854f0bac1ba82a694f309f4b64462994f218ac314862505ea1f1c2f287d50bce19cc31d8bdd17b65354b4e806311fe3a343b68f6f086611443b085211eea380473b80f90afe2d5c79383011b6539de2f285e30bda14eca1b83031b6538062f085e71cee3a225abc3db000a15fc2f68b571e4e010c074891b039200fc0188f7307e6023444290691ec92f762f285e30e261c545ee94371b652f6e7008bdb1e813a6e1898f4097b70c4c7b88a790c4e19cc2f68301061236cc5ed832b275938067b88a790c36089ca264a798ce65cac53c8db31c022f6c74d8f41061615fa74dca791b6638041848bda9d0f145c1fa4a79ae563dc403081ad0faa0b6c53c8bdb0676083411382f31e812a360bb82852b9129e6181867315190bd633986550cb61964b958a790bda3a1c6d982f502662f6a743c6550cb619647008e9d17b53806b958e8694f3196c32c86551ee2380453c8227289a187c185831106062f6c7518db29c030bfc1838db31c022f6a17ac67305e60bd474d4ea38fb206c47b88ff106560bb4175802106ea4fb41074db38bca179c6d94e9d8ce60c241858e9b8afe29e2743cf711c0308ac6dbc0612d8136ce7d994d51ed12f762f285e71eee535481a4bdb8bca179c7e894d51ed92d5e2f285e72de92a461159494951b04cc2f64a798bca179c82c4a4b811a095a480c177272123fe2f285e72ddd20e610f810a8bdb17b4791482f8c7e087c9ed45ed800a3ab42f185e71202042c2f6857f1dc6072441c882f02163a1c31f83df11fe4f3c5258f07021615fc771863f1d0e17842f38f13099e1d84379867c949720e4743882f07be23fc9e786f91ffe19f248dc5e30bce023c23c48398d621acc782971b1dd517b641c8efd0bda3c4a480d4231e09206631f803f07e2223c422821f2d0115fe0038f23000e042c2bf8efd107224022bfc0070afe042c3e387d50ca23c4c3b6876128de2062480c0070bce15fc2f194231e0a1ac41ef882f021618ec743891b2e121bec52589009237001c2bf882f021618ec3ec87c70e0e179c2f194231e0a1ac41ef8e870df6292caca867c9203240441b9447111a1b2439883ec905f17942f187130e2a3c34b7b8eee90333c8c3e787c71dee1eac3ce8e72800f001c2bf81790f9e1f1c2f085e30ba21eac14380b48f3f242433e457f800e001408587c70faa3ab476e86390f3e3b1cb7d88190eda3b443b086fb0afd2066085879f1d8e41e476587c70bca1f543b68ed10ec2150c2868e848f3f3b7408585e70bca5354759882f0c7241e476583e12df61e7c40c892512361cf43b08ed0923717842f187990f3a173c0bd8ebe905f18e483c8ecb07c2141c2998ec52de65bec40c888507d9206632d81cb0c7223f40f186b10f433ad4b8d8ec88f3f143476846f78d6223f22bfc65920f23b2c1f085e50a0e14cc7628ed12de6150c33e8a7912124f9445f800d11f9078e0e686392cf1001e3e787c70f52001c00281e30dee1e6c3cf8edd0afe400a37bced321321e747fd857f850e05dc1e141e3800e001408587d90f9e1f1c0d3870703c61bdc2bf8ed321320a1c14186fb1ff60e24705838f1b6d1bde3ec81b10bc63a6c37d8edd05064fb43d08e008aff09742f285e30dee1bec76e8bdd050e0a0c28890031f46417c23981cd07be0fa4a1b8e8b10263f14815871106c618f442b41e38fb21f1c383810b0faa078c3b7857f0df63f9c3b18ccf059238322bfc57f0def17842f194768aff42647ee86fb0ec63a720f1c04f0462078a239d05f0af641f2003c00502161f3c3e385e50bc6179c7568e871e463c5c31c87a90f36508c78283df0d62294c52a8e670af63c34a1b8eef0e2a2404a238fc0800b11cc789800708e63b8c5ab800502161f3c3e387d50eda1d842bf8f170f52195e3cd8e728aff5c6c77586b3039a3a1c31c83e70afe195c29685ed1e1a0f8475186f5842207a232bc5070bca178c77e853b07b651cca1b888520763bba2bfd71b1dd618e40608efd007220e4546857d8a420fca239cb57000e0014b8d810b08e63cac2be8f571a9a3cf47458f4d1ea6525c31c87610e2636cc48d8e7c8afb5c6c79586b304da020c31c857f1e7a00e47a9844514cd11ce0858b570c720014b8d85e30bce2f6c40c907915223ebc32b8f8f0afa40540e6826d0d660f8447f940f11260a4c2398471003e1894a2d9009087e) (ReplayFast.packedGroup 6 0x2424a0694828cf31f143e687ab2762322c15e83a5171d137e33987d30f8a1dbc3e687ab24be19e426f904717d62fdc1e9940d9d224c6a9fbcc9b0e6632625c7c3a318f62e3c14f95d8a7e70c1498853dba5ce1d8c6658c99057a0d0c63c8c8103f64f42823c2190442490a26fc7cd0c42137c1c4814f02960114abc4679a08e4f6c33c82cf19314f6e5f58bf9072a2fa292fd2e70ec608845fb4385a4be4f2c13b8265070a4144ac291b0870b08c41c253cb8df632ca92fd25f070a19cc11891ef20a2194c130804d273246fa9d8ccb7190a0e54645525f870a08c48f787cd0f8a1eac92f5399811a02ca92fccb7074a322a1c2c3850df6497c6224385a9124e648f787cd0f8a08648d584df237e09841c25399a91247bc5f7905104c256148df525f99660b0c5a551d3887243a28a7c48d283545363068f66a15f018c21650718cb6110c340890912224efc44693e107e10e163d58384a0d30eb41d08e0aa0cb563c1f850598f9a1f143d5904ba0963332828d05104ee09d485e5051a15e09e48f74b85891e505a26fc61d0c36137a1d8cc2f07622e121c2c61d0c360184a8e96c1053e0e148e991bf208e0d8c1678c82a0970e9464b5047999a321c1ca8c96a0871e7466644df853e082c00f8256870b1f341c28387053e025412b41cf839e137a42bc3df10ad40eeb0e959aa06b51fcb09502f8bba5732172c63105c940ae32193f688471d3c2114057806e015a73ec6411cf93a1e01e8e86a04b00e4b5c50198c725b1a3dcc4a90f71233625688cca02b57aca2a482b873620aa541c0f1150517de0dd85f68c531694314500f806e5a7a23fc63d08fd1dde1e68776a013196cb704fff80720fd27f1c64327e53f1631c96c89f8303249cc4f77894e541a7b6c64b1eed08061368f6c824f049c1004fb3823e5b8a7d7c6e32dcd3e561cf95fe9f1f0ed4abb4f81837655627bfc3db28e524de0e6893691c31fd447040b7808a02da003c0f9000d3de62f193b0801b00347bf4f77807e0fc27bac6590cb6497a7b9c1bd1282208c06c4f718ca251ba7b7cc3b095a310a7b6c0831ed31acc1204f658b1211da027c04f1e4f05ec08644238c6618c4094803108461562782c0e502193bae3ab95b09da3197c33087de9d931934b184ec78c9a4fea762c74306493ad6046808927d93ace2fc8eadab6e121a05bc235016d3a8e0a48598838b07142ff4e9f8fa61f3439294b49d3b06840cc81809d1b0084092961a9d03199c2164e7f80ce06ca73bce77169212a47214e77896612945a04e1f9c3e12cc2588b4a9c3f2d2425a8e688403080419e4e019bc212a46e1448981861b7424442f99c02454417c91269c030c3417d91cc9b670b2c1698c88989f196c0fa4c4d86260c048a74bdd86020c4c8a64bc586020c4c8a94bc3846a541256ad4530c9e3f0a541c1a7034a23a638e82ee8bef16942fb48c391d2230a533c5d90bba3a5252dc6c30132170423b46e78dce18d2512c0bd095e1b5c24348078f8a1f343d447678bc6568a38bc1390346543a314c13f0b0518660dd81628bd706fc25695fa8b0706ec0b244ff85920b4c56a44e388fa3912241c31306063cba23fc43929b90ede2f285e30b4a395a06ec5e5179d03066268565189d02fe03c8e2e80af09f4b4b400f844e01ea006cf790c5219cc21f800f001a3dbc1db85e50bda3a2c7bb85431c2500360078629087e0bd43e387d50ce618f402b80bf0afe17b479381c9001a3ddc27f90790a0e3dec3b68db3150500361ee85430a160fcc44293e5117e0034b3340bf8ce6015c31e800f0c5210fc74f83dd05ea17842f285d70bce296c1f98885111e222c9f288bf104e236406080dd09063ddc2a184e509c6289470f8e2d08321c5c3bf80bf00b210fc080947d0ece04fc0dd81951022241c477847f0bf1120e2f285e314cd03762f285e301be03747bb96f71ed10306314843f001e1794709859f0c5203e41f585431eee14fc5e2400f8c5210fc2f285e30ce6120c7b7863d0bd6141c00783e9286e3da402b83f31116221c49093cf01822f0a240c5ab17c1030617a90791ef636cc4034057807a00fc2bf8f26801f17ac28384831ede18f4314843f05ea3ddc2a1800f11822314449888b083200041f9400f9eee18a42038673090611742a185eb0a0e3dbc31e80c11ee610fc74f83dd05ea17842f285d70bce0fb4442888727ca4f9c9e7841908260034007800b00b2015c24088fd08d61c5c3bf8583099e2d1472c86f3037e19f40ca8767120d17ae2418f6f01823dcc31485e50bc6186475985eb1ef6146c5e28f770a8615ec7404bc58bca178c33983e9286e13fc7b48bc3860617b230cc6290ce617942f1800514b618647bb8a6787d250dc1818f688c33150c72545eb89063dbc31e8629080e19cc22e843f05ea17842f185e7099e173437981790bda296c01e83f3110e4f3c6d9867c890718a43e387d50ce617ac75986191ef61db46d984832e5118660608f731c0218a22f5c0c11ee618a42f58e011ef517ae339800514b618a43e387d50ce61db46d98e53090714b473b9024818318a421f83dd05ea19ccb8d8f65039a1444759800514b6120c7c086390d6617ac060852d1eee037c2a187130c3213922f5d71b1eca3e0435985111d6609b40418005006a299c7b744838ce6144475980051ef65c6c7b28629087e))))) (q (q (q (ReplayFast.packedGroup 6 0xeac4a0487b91be21ea9edd53b1ed9481e01b92072d054ee601b80a5240f58e49d251af89461c3a825c92f090d3a4609e8b8581fe52b2497c4070ab11a663f3882a85c314bcb2240a9996646bc0548b8512960b8485582b30dde0a7c11c869927b65774903892f086a1334b3d492f8ce64ee4a2e42e18c9e1f4c3e2876f044e0114159953d05c25414b04904b1d210b86310861f0fa624bc19e82e12ab20ce2a82d5052bad58263e987c50ede4e9c748ce912d0d541616482cb23c652be1a38af8a35f02a46598b851296582402086210fb61f6415991af045e54f4a5795052d01584e16482cb164546be15987c50fa608e414f9613235e1dd4b1887692d0e478e16482cb165946be8f18265235d582611382b30082582260bcc2b0696305a748c16f1d221d8413c90e2ad93088410b91a8abaf575c16396c786862c0aaebce09068e35b2825c2b30dde0b241658b2d0e661cdc5978b232096133a159d5d705920b2c1598ae0a74f4e9c98886fb261d01a6034820cac3704bc0d950aba156586a5c2cb85046e252a9dcc27927715ae602d8c4eacf30c0c88b53f7a2420c0c8e34b85929602a465993f700f22e12a21d67923f92e165c283852886481c80a95dd2d3f10fc9d555ddabba0b241658b1ca8871f6c3ec8041026a04bc2668493288606ca9fbc94b015232cc03c93f6ad0f2df41638e08a7ef08ac30d83851136575caee86ef27ee4054b3d843d215e481a9fbd53d0dde0e143ed87d90f8a0104a57812f03661c3c150939d2bfd481e8598279240d252e65983ada7ee252c16483acad0306cc06280b2acf7484c13c90b4acf309948d956718fda5152b09d6132441599e036820aac63487c13291baac4f487437d921eac3746fc13190bcac2709948de56098166533606294cca15709e413290aaabff484c13291b6abd757ac5a555fb87ae24cc3b555eb858e12a46f1504b8f9a1f14825553d834654f415153b586ee0bba170c2e103524ed2170c7db0fb21f4c0d982e1067d577659d82c71b89575eb138b2b055e2bc2ae6c4e90a6956c63be95aeab471bec9ad559b81fe04fca565595ab365652acfd3810df64e0aacdc6ff0dfa4642acad1850df6460aac7c0d52171561690e82192349556609182ee9903556464083431931226688a8303232921364268899100955e6b7f8ad2913755e437e889aaaf3488437f9212a40310dc90055778382497aa21c08b288554060e3870e91371bec908454f881254042a788c7113555be6d98acaa8f351e4b41489d913a17eaab0c88527ca1062a9ec379012a54f2659d2f51965557e44083d6aab30d1c1a88c7caa1f1f6c3ec82ed05d60ddc07681b2a5bb463c18192dcaa0f0704a2a550583524ecca66c08d054552be0cd8171293749f415154978812153aa49c1c10ade497aa41c351192d51ce1a88c8aa7832b441698c8ea58753349e088e0a4bf1fd4ab088e0a097170c3d44c6f99120af463750438dde133a667cc9917eb0b4c56c46798f06530a1c2c23129110b1616282bf057a2b22162cc6d05a62b120f0c17d016902a630e87cd0f8a07841c282c5015209dc1328ccf20a247b48ea91b1011a1eac12b829f2332085c5fa8679058e410c34b925ea08709dc13291b10c3a41440468257053e466410b8c448cf330ac34b8678999f09dc3e287cd0fa6193c3d5876f25ca4b0c5fac2c905961b1c59740a98f8a07841c282c50f9a02a48258bf50f56410a5fac7c50f9a47b43d58ccd28e62fd434b8ccea8e747543e28c970fa60d543b88ccaa0971f143e6904b0f561e7465b54558ade10ae21585faa0970b1482591eca86f07ec7d9504ba3aa412c34b943705a62b32a1bcc990eca47a2054c7c50f9a1f4c32787ab0ede02a46668ccf8e66332a054c0a90f8a1f4c327876f0f3a193c972943719360d4466754378e665772a19c81b2d954f2e21b902aa5eb4f2c56642c58f9a1f143d582c504ee410c162879d25e9503e3a1876aa5eb09dc3e687c520b31eac054cc9b05a62b6a052c0a900060292162d2f50f9a1f143d591ed20b208dc162540d82a61672162c2c527ef37541608c44a7e7114c9edc0632db50b1616586c7058a2b0a82cc23720b14f2e1698c8aa5ff12b465d504ba096322a97ac2310c9e416413c827728d243ba82cd059191541a60a38386a0b332cc825c2cf17dd0e160f083852096416418291e2a0b3193c182931ca09707848258231046e4882825c7cd0f8a1eac0f08385209641a416482cb058a2ac2825c7cd0f8a1eac0f0838520960e1482c82cf074a2fe282ccbeb05a22b221c2d3490c9e47ba0f0c1e1070a4f2c3e687c50f564162961c679058e497e1a88b7ca0b319cc3e987c50ede1bec33c82c716fe2e3e3998e6e8cf3382c3998e0889bf2b5c15d8c76875b0b2c55841e189be1f141c286730fa61dbc0f091ef23c6098411083d30ec646fc6168e0904720a7c5c741e18f8a1f343d581e120d20b2416583ad165d078633987d30f8a1dbc310861f0f9a4b9c3b182210cf2078417b830b258645c40748ed905da049c018814f0712093c5c790479c120abc6aa4b8f85920acc684467998c60b2461644df8f8a0e1433987d309be47bc8f183d30eea487c3b48c9889bf1f1433987cd0fa619443d5876f09be08449ed90590dfe4fcc33c8b8527ee0af41e9924325ea4bfc02d8c4f277e) (ReplayFast.packedGroup 6 0x15364d397310dd21bb437780a90fa6333c5678957286e52b42a685652af115363a184ab0a9a0b4c0e0834b15a64dbc564d72711e515361e484ab0fe217643e686d5159232440df80bd119a04649b7845f11e623bc46589031022153409c858509aa167464949a7934e1ba437680a90fa6333c4ab856b09d64f0282cd7370c69269e3f897310dd21bb437780a90daa1f4c6678acf12ae12aca1b84eb2ae651d4a5693c1080e13d44d3834b0dde2b3c25587cd0f8a55dc398838d20b1269e5648c93037e02f42d08eb292af255c16989a5134e18d2b9bc3e907ca154ab9ac1d707d21c8c31a57338f8a1f4c3508774ae631b944a5572f8fa617d2b93c74502321f343e988cb10ce5c9aa28c30323993316a28931899831e0c0a08586997b32f42b3855f198132f665e856d1989231e463892b0ed558263a29608ae5b44e41099128ae5312a4b91c0bd19715616ac2821f2e455c9e2a695a509aa5c9616d8724ae47084c93844eb89d651d24abc95712aa18d2b8fd71f058e0abcb4396f12e43071c302571fae2e071c302963999f20ac458e40a9ae3e58e415782c701521b94572563981521b94b184c7995b20aec63c5631ac722b32affd6312bfd5c7e58f80a90dca322cb8cc2b119f55c5eb4382b11a095c4e1ae96e4ae23159c65c5705894a33e2497c121125d5bfe03c95c8adf7033c0d956f583762a62b79c5e90dc65722b78ccf9058e2b8ab53c56f2d4d5b9e38480790dc617a426556e38e86503c16e9455125606244318ec498ab1cdc3998c548beb048485785588b07160c2fa56e18122095ab5cc7371ce54dae9c0935708724daab18c2732d714aae9559630adbf030c65cc119197124f649e8162ad734a8c12f9212ad4f0ea4abb4cb988121d1465c52ab84be09cc955569f874a4b0a867d0cf2d3d5a863a19454ad3f4844109926aa19f087c10c91a0a157433c855568796520abc57756818b825462b1ccc8b057631c264dcc7b0576326a690c37504a933a62ed941e99ab346c6948ce919aa34842ef87e30e86507aaf9cd232bd712b468d55c989961c229dbd3b70bf1551666e82dd19e12f963f685fa958b12a4655432190c621b4190836f852a0dba156cbe52a8a2b1416082ad15c12b1656482b5158955165f28aab155a0abc5584be597ca0b0c16682b718d92f965f282c705622ffaa9ec12b067d54ee2f48f6ea98304642a6541f879257ca97fd4c10bf1472697f8ad6978b54ec5e24c4d989a448c18191c88b07507c2c1553b86060c4c8e8484d909a5562a85c1970b3132e6aa28486994b1fb405e95d6993f16c41d592c298eb17243d64c6f98de31d465286ef094e32e2637c4b1095631bc3778c9eaa0b19dc9c0549b96060b1c6b65483874255da9fbc7f52a1623829b7c7f10bf52f165e29128a5f31e0cad74bdd97ba4fda97ac5b90b354a6e1d1957698ef0acc1628c768153188c05452818ade44162529576a2070dec0d950fd81e206ca7bac295126d02a64a5807901510a8648493bf2ab102a6054894b05423dd437782b30dde4bd463bcad718ee0aec64b4f758152252c15092f503b2187430d86f11eea09cc8678271053e186c87e864d21f6440c2669108a20742bc88184352bb943f6864861d0c361bc414982110c6e405485791032d724efc484969f1dc93dd62668f74a1bb04ac19e4f758152252c15092f51eea1a5c6658ad7194e32ec254861d0c361bc414982110c6e1f4c11b822f215e43f486e900f107620fc9df885f25f20b541a5943718fd4376a4190dca1fb0c249884f75899a02a44a582a126de4bd456b8ca7197612a430d821103b218dc3e287d3215e4a0411c90fd201e20ec41e93dd277e4f3ca4d8f750cfe04d4097870f0ab23324661856f08124daa87ed0fd220e10fc88252818c3642bc30e86f10526084431b829f03f608ac63f953b201e20ec41f883d27ba4efc42f93cf0402526c16a92812a0a4a6aa9dc7c50fa6441c86e876f0ec6332a9b7d2f515ae329c65d84a9099a4dbaa82c34b0cb219fa9b7c61b270a42bc9b7843f270552c688986ff2211526e30e861b0de242bc149936d04024a8414f955924d54bd697a82b30dde01e4138827303b2186caee90af22065a7c80a823706124392646d6a710752b3e64682d3159d4fa625987ed2bad0a864a5807905414f6e35993d9903e1b32491c03f27b5207e48a891f27ba21149ec93a48543207c15986ef099a1884054894b103e248c159826f04e6097c03794b10dde5774af582a09247207c15986ef2bba02a412f827304de252c31082c905962c84253806f29621334150c0410fb61f6499e92a3011a0a8449193e8903f027436a87d32936325c56b8ca7057606f463b86ef197602f425480d9103e229c2438407081255cc661549b929602a43e982c52ade1bbca9d806f1d0250dc266949aa963010404594b12b91526e16286ef2a0a0a4c020809d0422076431b87c5295a54f411c864d0d2e333c3f5949b2c720d2c97592f9007e5a82b1ccac9191a02f4aeb870f1929582608c854eabaf06fc2b785fb276f4edc06c52f9a47a4be4aacc65d2dbd526e0cd81c3293554f63e287d3045e4e9c3ba8c80aa770b1437784cd046e55bc16286ef2a0a1f4c1ae806f025e333c74085590cee55e42b39380aa0b12d42538acea95b31f41698ac6a76b03c49da545d8372)) (q (ReplayFast.packedGroup 6 0x1f1476886eb0c3a1bc20b2c3c5037236b40b29587205e20a43da94591ab936b609f813d1b612f3e3f78bcf2b0e04fc09e8dacabd336f46f48d651972376aaf3c4a51441333666692c2ab0f06e41d19587192d570e3e694a6a93706e4b104bab87460e3c5d54de19a0a37d46f080c3293556763998a1eaadf0e8c1c78b9297530e8c1c78ba8aabf371c6fc8de5197235baa9dc3a3074a2e825f1c3a3074a2f8a2f9c7db0f9a1f643e285f2aa0b1aec23a54ad827a40baa4dcdc31bc232e46b548ab8e8222aaa22c9f70746261a455c409090e22ac45388cb11de5c04a4b423d8a9a08f4a2286e50759511611e82aca5c31f6c3ec8f79811602240d94eadaa762ad274fc0510a62539a033c0670859378e16e95a4999331842b18c5a918f02540d9423d847a153446382c9058e2d2a463c54d047a0acc3e9943719920b2c8f18af900f20b2c1a387430fd60acc3778b212bba258c33b8b250ace231a664c54d047a0acc3e994371c12526c03c8b2b05661bbc6f180bd0daa57744b184a92e2237da573c567031732e4637818b2abe23424b1c7d310b655ca4adcdc70abe37ba4accdf91b7e15b46f4485b8cce42ba2f9d491041d0e5e3f6886911ee17ca11ec54d01521f4c37186e50dc21b7c42d85e9038e18149e0971f193610a44ac8fb306ae047c4ab833b047a0b1c157895b15ce2bac31a840905c60e841a892e119920ef211ec0a90dbe1b843e9811f06765cd416d89570dca17a42a6971f0dc61f343e286d5047a256c5708cfd1a0218d425480bd0e82159c20482e3090e339445588a9072e232c43794971232063c68183710efa342c2dc8f7907761eb211ec54d015208f4ace495999361b942f4971f0dbe1b8437186d512c60f1416382af295a1fbc56e895b15ce256457587430c6a177c2b3811918de5c9c468890510d60c9416d8e9f19922bd43bd873115da13bc5744cc98dca071c3e2938d0e6e2ba24b1c6e50bd25c7c37186d512c62b846698cfd1a0212a405e971092c70ac458f485b8dca1b8c2a680a90fa6570c9e0956f1f660d5c11e950500f25bc442d856f058e2b9c1d083512209216e3728ae10dc633f425680bd0fda1b7c370854d01521b5466496f11a0215bcafb84091d5908f636f86e10fa654b4b9a82db03da1b8c3ed87cd0fb21b5415882af1642258c061944505c62c241cb823d0536216c437891906da2c9c09e8f79153155be2a680a92bce01e437295050dc65bc42b7956f058e52b457384a5290555be2b786e50dc61b54ab78ca90e6e33faaf3c6e50a9a02a415882af2d0e2be403c95e58dc62c8436a8b1d0ade328c5928ca90e6e2c8a69dcd45195234eaae1c6e50a9a4f04372854d2b3a570c163873315e9570e3998d0aab3b153415882af2af31ccc597556f95c233f4669956f1a0a5c1467e556fae4634024adc9c1058e256aa82caef058e5c5aa56c2c706962b72a32c3e9281b0f8c29a53ff8e6e2ed2508c1a3071526ee1f483e7142250344f449b9937626e4a5a53c1a7822bcc1638d08a7830ac41578b2c8cf3176433c85f6a537530c2fd52898b4a04fc9ff527b9c060b1c5bb50a784e609c485351b1a36209dc1309288a36349ec13292e69e1309948d84ccfabd2579a2f9c5f3199b167c40346ed83aa074c0eb95c28dd31f4c09586e92bca0f94a3f81d303ae0cfa374c6e90dda1f4c1f4973528fe074c19f4cc98fa6049ca04812b1d025cd42ad4cc78e021c3a661c8af10fd32ee2528409197617ea65ec65f0d4d231e4638c6e997756dca9b4ca98dc21b8c3e984eb02425cdc2ac94b5004610b2651c0c3094a32e2650c74318dd15362a696309937071c30286e10dc65cba64bc1b907460f5a64ac4f528e92b1e63482bb158d324e0df84ad0bf532462d6969e971b0a546384adb8d3e131c3844ad799362b6a569c69f0e112b2663c8c98936b04f41cc946492af074c0eb833892833e541cf813d2b391bae32f86a28dcf1e140b145f58dd61b9a2c2c1c10be9153637786e50a9a32ec2ef80a9136626d4a3f97310f8a1f4c56b80bd0b0a50dc64b8c7f078a06f42758cc30232255c665834b159233240e38601271a22442db8ccd171a331c1d58941027e3c22564cad7037a47242fa49578f8a1f4c56945f58fea0d2c2b28ac90bf5161637786e50a9a32ec56b80bd2e621bb436a87d3197e32442c2943712ae31fc65385f50952330c2af8cb88b0b1bbc372854d197602f405489b3136a51fcb9887cd0f8a1b543e98ccb286e071c64b8c7f0e1e0d2c0de87ef0e86128c6498cc30ac20464b93858510fa58946664c93838e1c3c25183c50bbe51d4ab984f5080e331c24388b1115a22043df83d70ef60e343d58ccc906312a465c458587921d042ef87cd0daa5c9c4558831120a121409c858508be4bd46634c918a9a02a4b9887c50fa62b4c3728ad7199206fc37791c9197e32ec05e89b3136a51fc36a87d319961fb42b585fb11e623bc4538487080e50dcab98c9718fe330c1a59726934f32f46518ca90ac232822a6c54d0f8a071c38786ef0dca269c2664c6f8232525a4d3c0792e6115362a689a6959f0d0c94d454d8a9a5cc43e287d3159e15bc5698cce959f5cc43e287d3159e2b4e1ae8770959f1bbc2a680a90dda1b9421984d1052631bc3519505199d15362a689a789fe32522a6d7310a9a55bc4abc35d2e65) (q (ReplayFast.packedGroup 6 0x70476282db05ba2c240a383b3070d37ae1ab8b93068237aa5bfcb7f165d37d66ac85e91bea341603c8d049beb5bd41ab8b9306821fb42fd88fb1bea2204ba84df591e624b46f5d40f0cee379e03c8d109b2f0e6c6cb4b99847201842f94b0396060b4c5cc4de18fa6049ca9680cf21fa00c24e9c7cd13a5083e11c806f041d356603c8d5893a70a1ca53497f93a625fa6ddc4ad1c8d35b6aa086ca9ab3355432f96f2973f2ef415d8b9e999b0f2c15d89031ade1d146fc4cc79ab20aec706442b8fda1d042b2842a994b033c87e465f80f2197a5b4c5b90f5122ae5968b1d15c22c845948b25018612943f688aa8cbf1f4c32f822f1f65233e1df828a8cbf1f1432f8b65038e1c3c38086f116d1197e3e288cf038e331c32f4a9b99f2379c669465f953608dc32f8d550d4633340b748cf953608dc32f8673013a35b434a86e3119e36ec1a883471abe358cb0c8ca51ad536ee6eb8ca985760d0c67048cf8dc6344c46780d70dc61b546938ca91b761cdc6f548cf8f9a1f140de82bb1bc2233c1c687aa9bc306f415d95f32b620e94abb8e0519b9344e6898dd69adb35546fa8ccd86a20d1c581cde11ad92a6e3e28a9b038e331c65082372e2d2a6e650867315361a545814ca1994252bc5964ca186a25742581cb4d16062be457095e516512c0e3718b4d2ba62d245988afb0e86328254dcd5515360d44a574a9b9aaa353c5778d110ce608f43e687c515361eac1c683b9199a2a645958af9037612c4b504a9b9aaa55e46aa8b030e86515206bce012c32035c54d55f381ae57ccb0c8a9b1c0157ce15d95f2aba739dc5985507976632e45db4de799fa5ca468049f79ae2342c6f389f71bf534c66718d311a325ca46a349b78576270c4db950713a156c66718d531a32541e3a1834b1265523659f8b7b160e2d6c252874306963282a2acd551a9e344457781c11c3e51529cbcbbb057e2e52705ce0b057e342a2a7c4a90a9d38163a1834b2bf537de25b8dd49beb34140b786a297272be4581cb931605378615f8cd29b7b1ccc39b8b669b7706fc54d87371ac924ce0df89329a4f37840df87ed1536357c6b18cd31976359a689c2bb1a4d32863f7950695371d0c3f68933281e36ec49888f7192524ce3f684b328a9233eafd8ccd0e8633723b5c7ef12661dac0dc893115362a8454f8a95119e328250dca1b1b7a33345808d1315452aa61d283a3155136f66de8df51bee2a6c5519281153d37de0dc8c9f2bf61d0c5804df596b637d45bd4dbdaa7636f41d28df5967e2c1c55484a5159d286e5968aa7160a2de4ae98ace93a7286c15d89d29b7b2a7c1d58b5a9abb007401580b093ef030c41849338fde5ccc499876a8c07065c30149c393860aec4fb4d4f8fde1fac5954ba192f60af44b04b998576337a5c9c2bd15b92e465c88b93174256c45cc46f18de234126a1c4b71a4b349415d8dd4962f0e3c58b4b7f95ea0af45bf46f19aaa1bc46a18d15ae8e34526a1c7c50fa6159c5b581c715db55cc247870e95bf0af456f8add15d64be45764b699aaa1f143e986f11a22159c0e3870f091e55cc5b44d3783725d2a689c1b90e865d2a688cb1d272e2cea5bbcb6b16d32da45754aef96ee2bba5b5cb6b057e0aec6fb4b779a9e0b4cba74b6b9a020b4c6a14aef95de2dda5b4cb25057a2daa5b2cd050d2a2d945b48d111a6e370c15d8d129a6f34442b685671a6e0aec6f58ca91be934de6a08ca91a6d34462b7856b1a220aec6ae8ca91b7934462b5856f1a2232a46874b699c062ce42b6856716c232a45b44e038aca15bc2b58b3519522cca5b2cd0516ca354469dcd3b1b8e0aec68b4d519aa20aec7024d3b8ad2158c69d82bb1bde32a46fc4b658fa62cf44be8b7912fe158ca5a856916da13ac5b24d059aaa52346828d4f0ade34526a7ce030576353a682c2d3057e34142b78cf8a91b52345bb856f16755236577856f163a4e5e15e8ae29aab5d249cb8e09057635529cbd39729195d26ba48b7caea32cac64b8aa4ae9f0afc68256f583825bd23b5c76b281e1d0457f553bae9a0aeca9d574d87462a8aba5c3a32bf52bbe57782bd16515d269cb8b2cae47203cb91574785a60afc67c56f1803600a405856878fa65a1c19d96f129695d161478dbf0f9a5c046d682e70061597600a965c9a2b345415d8dc4abcf2924af38a36ae8710e47724583827a160aba0c7e31c0d5cfe97d931908724bba87ec7db0fb203b487e482b8fc620aa2e3c7cd0f8a171cb81573d8f9a1f143d5573b8fe60f5ab9cc33b04560cfa44ec0952e01112644e8448ae671fbc1eb44238fa65cdc2ab94b509f2108ab98c5a51ba156f6ade8e72ade300bc17746678cce10c299ed33d0df64ceaabdd57b2de25c02b97cba91b2e0e645dd55fb8fde57eab91c7cd050a0e1cb80571fa6361bec98c559fab3e1bfc37e938aae2f05bc37552a7a54e0a5493757059c160ebc5dd57018d7a096aa8fc01703ba547ab78c02705dd5a7e333842883171d0c0c55687824e0b925d6c38f07460e945d65459851a0a441d9825a9b7f07540e8828c9b6336fc6d894590aca289a6dfcdbf151151662b78db092b70d446bc495992b2256c2b385611b7934462b785651a2136fe53d8563146136c65398567145536b6147838704b535762b785651b7d328e50689d913ee27fc4e0856719451bc63ed87cd0fb2) (ReplayFast.packedGroup 6 0x2dd63e687c516e70ed43d54b5f837e38042fc4b598b622a723afc7e90bb25bd42fc88ef11f6588c440875f11c12cfe1cd8d8e966f128c56995d296071f34573c3b5294d2b7e2de88068223177c0884a1583be0a42496cb591a5e0aec6f2472b998e2e02088c77d0fc61d0c16e893f10de3e5204fc7d30aad004e3f68c9311de229c24388f3125a23342ec8743281e240c32c86b70e561cd447e883712123b9420695d70142027c009959302224a224e9c4ad1c91197e70382bb1aa517ce6b882bb19c517a61d28d96873f574454c839f161106d6b6e886482cb2c0c5c940ff847a1f643e9865f15be1b8c07f80ad0156070c0b28357023e5ba40938de1019e1884aed968682cb03fc11e8adf0cbe059414381b51731059656f865f0dc603fc0e181650c0a326cb4f87cd0dbe08f4a0d8cd50b8e02ac36a85e9050657644e985f3142a2b9c585c73313ef37246fd856713ed2b9e57c8b2f164e54645844a1595ce2cb22f9c5f316ea285254fcd191a62159c6a34a158e6628524e9c2e9004232922f9ca9516e632845828b8116322db43bd87e92b5d17a60e18b99051637d40a39700836b070c05581691be903fe07f811f02ca071c9b7416595be1b8c32f96fe81ff197c11e8de7047a197c07f81c715be17a45bc8197036a1b7c384914f0dc6059466e83c90e860d1c4e98d6b2d421f3436a82bb2a760f5c6968d5310f2177c481877d0ef633c4aa88d4882cb08f432f80ff038e2b7c2f48b79036a2ca4ba68b0119425ccc3f787432bca21e207fc65f047a379c3e295f30cbe2b7c38495410c02167c11e802b01160234b2e85f32d465bc43718adb19365a7c36f914f094602743e686d505160e240ef82e9296a059454f8b0b271a4e444ac8a9b017657a459f80ff166e2e8a59fd137052a450259bd507175d2c2e5738b0b0e6635c2585cb3716161ccc6fd4b0b96160b7495e85671b712c2e67280bb16152cde68580bb161e2c2c6c94b0f87320e6c5df4b0b9b1a5c446c84ae7998e35bc6fc8dc71bca366458d840905ba4ae254fc7cd0f8a1eac54f4aa78ace15846874a9f85761b5454a87ef06a22e44ac38c97027a21f46688ce719de159cb934a95857606f46638ce119ea58846a241658f8a18042cf87cd0daa3284585938d25ea059458e8ae116422be459289592dbd05960b287ef153e2f3c3a08a97152a177c3f78ae705ba507c95e8b370ada2d7a54bc3a3071e2a5a0b2caa716b22bcc5828bab16322db406182dd02c92c2e6508b0b2af22cb2585caa929362bde3998b3e952b2a54b798af695cf1d0c3f78b1315ce2c2a54fca9f161e5bce09e9586967f1fbc5838b5b16de2cfc3a18ae6a9372a9c5c08b051632526c5b655f395be197c11e89d30bd257ccb73cb792c335864b50c7331c0d586615d87331aa557ce11e865f15be17a45bc8b2915462c0465087ef0e86325c43c95e51bcf0a1c6f355e58daa2ca41e286e316aa177c48186df0e12453caf28b7b13a7274c6f3cde7173157963e686d52c461dec58a8b712dda054c2ce808d2e4554663a1839b0fc633a266ac5bb2a312dd615d8d29074a335258dc3a50736366250ac7ef160e2d6c58d8b750e86177c1c7941e939b25dc50982bb139927464bc89d1057628526b5c7ef2e81354605e80bb1a5933766b582bb19b92de66a88b78aba30e541d58a96a6df4b84aa04adf8bd22bbca91950d047a17a43e28aef0cbe071ca91938d1aaa1f6c3e686d52a8201cc047808d01160224970948725ea4f5c08f8b7715be2c0c1a392f92ba215849b755d1838e1f1438780791a2a1004266848f025e5cfa97cc34705a61fac15f8d0325f2339256fc1c70f8a4e346aa8adf0e6e2d8aaa0c07301612b7e6aa8d4f038e08f43ed87cd0daa023c046808b01124b8497a948727ae047c5bb8ca117262b7c59392f91611548eb3696731aaa1ccc6ab54af82fa540aa2ad43926df4dbc6f64d579c160aec6ab536f857634e287ecb2316c60af45744e0d868e35c2700c4ad1a360aec6e54df58dc61f6c3ec806f025e5bea6f5cdf109d637ea69ecd4709d634f26f3c041026a04bc6f34d0b9a160e6c6724de7a5c202c22f4c5e90cbe5b9a211c121084535663e694a718eb1fb4495c1c10bf623ec440892a959f5bd4410957892630e9492f492ba4be589447ac38f16352086554925e8bd335643f6865f013a08f43ed87d9273624acb7489310bd202b405581c32766350c03c806f1a2a00c4aeb81432a4517a64988d430bd224c40df8d590fda02742fd8acf11ea208463a83511bd531d649885e9159e06fc6ac87ed0bf623d441088fb1102027406c80bb1a0e325c5ce45e98bd23412567c079126217a46ac8d150cee197c26993809263197c49596e9273608f449880ad0156070c9d9806f2a9a04da498c5e91a0a35644988351163d24c649896f51ab21fb42fd88fb11025d4432f971f125735642f4823d06820d5c4958b031a0a06fc3e287ed0f9a2b3c6a185fb11e624b4a0787330e6e379c63a8ded1c161724b814c75837e1f343e282bb24be34e46ab838d18e92b3e6a181bf0fda02742fd88f311ea24b4410940f1bce2b3c6f5cd0701760362567c2bb159e2e726f3c2d3057e19dc03c8cf8925724ac498c5e91c3e379a495cd590bd208f46fa8d0516960d5c5c983410fda1f346f58931125623dc431936f0312)))) (q (q (ReplayFast.packedGroup 6 0x4e43f381bf125a1f3436a8321070e0ecc5cf85b11d6610241cbc0791b8d04e60df85d90272051c41a8b9f11f63e02190cd6f0fce06fc16d880f2b4a21a447b85eb0bf237fc2cf960685d30aec65483a51a8a55dc2b180791a2d027e5a6839701a61f4c174809f169a1b8c1ab952d28ae5004399832088470a4414683bf073f070c43a43218fda2cbc5b783510aca2cdc49542e9813e1b5419082e9165e2ca45848af90fc617641cd882a85d3027c19080d30dc61b543f782e916aa2dec5808b150bbe0e9441542e9813e0c84650823d01a603fc06b86e305d22cdc3f786e30daa1f4c4958559080e0e7c1c688e110fe22bc3998422873f1f4cb9b856b0dc21b7c6df86d5142a0a3c31a887509d6070c5b38b1116b20e7c3af42e9813e0c8465080d30dc61b54174889d074a23d2190cca116f21cac5798b2d16362c6458288e10efa0b74088c87910da063c190409f81a61b8436f823d01fe36fc3e98b4d013e0d5ca9682e30be60dd414681df022117ce50a81118c6a1ccc4c1409f969a55e45a68397022232845a680d701a61b8c11e809f071a0ecc59b88e110fe22bc47b81c10fde1b8c36a87d30bf215642038b5908472bd4a9b8b5a813f08f407f8dbf01a6035c5a68ca102221b8c37086df142a0a4414781dd0496108c59b81c11262027a211c4231c05027e3e687d3130618d42758b67013e15ac4079069159d044658f8111169a0e5e3998b7a82232d34650823d01fe07041748111071a0eccb99957710fe159447b8b6f1f022a82174c0d30dc62cda088c1110e662dba088c1c10aca20846de81c3028e55a2087cbbf194a52d206bc0d30dc61b540878121023e0e5c088832901ae0d441a38e0d19ba356c6b18d670fc617640df83c70efa12b42b287412535035e11e80ff01a61b8c090811f072e044436a810f06520684174838d077e035c38484a30be60aec0de87ef2e6621f443f886711ee197c66e95451d89197e2fd85f90aca15ac2cf95151a65035e37186d50ce61a7c5b2865f01ae349a32fc2bb0e6656c2246c11f03be1a540978b9885d3047c08d82e903421b8436f8dbf0f9a28541488dad005618d411a87090946048408f848d0dc61b542f9c7330b0b01e44fb448d857606f4246865f19ba3504b108cf0891b1ccc1b7c2bb0be616146a3432996f21cac58d8a67152a1f9c6cc8d091bf235bc1e3877d05ba1d14482893f10ce21bc1b7832882230e5c08f812101a61b8c36a8ca1091a04441c688070e12128c44e8b2f16522c2457c87e30bb220aa44ec7ef113a2d545bd8b01162a177c415489d8fde176463a856516de2c4c57f882b8efa21aa403c6e30daa19cc34f8b6511561ccca4641118332068407f8111025a05fa088c121023e0e5c2468ca101a61b8c59b8111165e2a64594882b1611044636a86e3078a201c5aa8aa316f62c040888b14900f3564378c56516890e7e554839f165d12365bc872b165a2c645b68b05038258821cbc6d5047a034c37180ff072e1b84097848d046a5bfa249cb791b761bc2246c11f024236fc146820f049619cc34f8073276625fc4e889b719450e5e11e87cd01fe124c08f81a90332068406986e31b7e328440381dd05020e2ca878631091a117c5a68b370dc61f341cb8733160d201e08f8ca1047a1f3407f849307660e3409780d30dc61b846df828d041e092c339869f00e64ecc5b2897f14365672249c29103ba124a378cb79173e1cac49695ad2b723e02249c11f023606846df828f070e092c176863127650e5e0d0838b05b6043c76288690e6622bc57a956716b5034e3e280d3047a548c2e381c7271a0e5c07f8b7310ea0a340ee86f1038e1f6c3ec87c50e1e04dc03c8f0509261332378c23d01a6071c07f8b73072e21d4118828c872f08f40699523038e4e6c07f8dbf100e005c378848d0f8a1c3c30085b9072d1bc611e95230de20a04b9e46f1acda355408f8165068e04bc5cc80790de25c5a438cb750479201e9cd9548891b06840d4809b27650e5e35d848d08e106d60da8ec481a71f146aa823d0f9a59b45d580d307721eaa069c23d01fe3554b368b7317562bbc3f687d3173a4e5c7ae813d0732034c1ab811f2a5a2e0416d81bf04760db443988f7100e167c6a185f881a759b411e80ff1aaa2bbc5b98bab173a3d749cb8399027a2e144a183c7037e36fc0b2834705ba21c40ef8b6b021e04847628b770aca40bc069839690e32dcc6aa966d047a03fc5d58aef173a059436a8f5d272e0e642ec87ed0e86507c09e8b851286227417582dd068e06fc146823b10e20db4868887301aa23dc68285fa96d71b542ec87ed1eba1d0ca0f939b0fa622742fa82dd068e0f1c0df8ba9057e02ec5b58dfc975333f468180bd16d740bcae38b6a913b1b543e98adf09d637f497c8b7690e30b746aa83470fb608ec35e825b113a0db4048887110ce56945b5813527ad2e763e982bb05a60d445d48cf3173a238409e887d10f22e14433886d1a72324c0b283572a5a0b6c48c8adf1a9532960ef828c99270b74ad28ec52b6a2dac08795c71a952f3e08f88751701250ea1c8dec90eb1f6c3ec86bd04b6227404881b290d70f1c3a1834705ba250c43588751d8a063e0c7837096e71f1411e87cd16e6548a5dfc2e31b7e0dd4abd81dd05212eae3998b939aae0b4c7054b918b7a1ea25c0c4dd0519) (ReplayFast.packedGroup 6 0x36fc3e287cd0fa6027c0098357023e54b409380d72a3e04e4a2b940106420da4174968700fa529c3d4838d0b3e01646e98d510daa1f4c1e282bb037a1fbc1a88cf11396273c6968b9b1a82325c2ef813d10fe21e4acc88112b0e22bc3c087830226045c06a80a11012121202cc7c50f9a0d5c3e9952d1b7e047c36f951f024e0ba4b4380270f52167ca53838d05de1b8c7d99457280204e416d81ed0fda0ca45af88ef11e21e1470088a710da21643f681bf0e221b5414d8919072e01642b2856b1be62b7c6f44059837e02f436a8eb310da246403e87cd0fa6233422f805905c62ee202cc3dd10da24641e381bf0bb203ec2c1813d01425664408836d0f0201640e68808872f2ecc6ef89b515be376a14dc25d1b2627946728d9101760a6cab39537081e1cd442b42e98c420ba2194c6e3057657ac0df83510652497c2b28d1e86d3344c190c23d01fe027c009811f01ae04e41ab87d32a5a0b6c3e287cd169a0c845948b1515465d343f7835103720f5c3d4887f10f2167c416886d136a24645b08adf16e10c865a68013023e1f4c1ab952d01ae515ca00823d01fe027c09c86d50fda0c845708b0915322c941e5813d073215943a08b850cf22c8c56f8b2686432d3406986e30026047c3e983572a5a035ca2b9401047a03fc04f8139073e0d4459b96f50de2497a174cdbf0c3e077cabd828c8273070c1dc8396802704e40098cdd01ae034c3718321047a03fc1748dbf13a252d46e983470e861b543e982bb037a1fbc6788d2d2a8a0e3c2ef83d7283e21f46a488672b4a32546a040138272034c3718e01047a03fc6df80d301ae04e419082e9013e12343f681bf0dc61b8436f86d50fa6004c1a389d919a6358c6ad94b506d2359c090836f1aca15ac2fd88ef114e2374a9b84070ab6135427a8d690b4233021b4c23d01fe034c2468cd30dc6358c3f681bf0daa159465d80791abd004e11e80ff1b7e034c06b813906420ba404f848d0dc21b7c10887d306d20dbc009856b1b99004e37186f30daa570c1c683b909ba0f2c05d80131ab635947488ba280271cdc9ff8a01140a004c6ed44dd937a26fc67e8ce519a62e5405e83c700250da61b484938aca373a1b4c7ed037e08442fd88f309ba0f2c05d8d610fda06fc2fd88f311de176437186f30f9a1b54a5383b9092604641b488108927282c5038ddd00262eda1b4c8670daa1d0c762890306d227a42498d9289bb27046808cd309275c9ca5a448d837e0ba437182bb06a257ac37086df1b7e1f4c246812106de0ca4470957710f215ac43697370aae336467695b5296a13d469a4329871a0ca4ab7448d8fda176436a848d0aca15ac6778cdb1a660e3c3a18adf283e34fa246c7ed24be17ec1c788f319de3344b9389b8872f21d414742e9891a0ba2190c13901ae027c06986e30f8a08f45bc8dbb125a56b42ec81bf064236646b783c7092613746fc8119106a2344a99839689bb35bc6848d9901a61b8c496897f0dc21b7c11e80ff1b7e1f343e9812105d252d41b78def09ba20a42c289b5177a0ee4a5345858f9a1f142cf85af0f5e0ee45de44dd8f9a1b543e9886d114e54dc203855b09ea37fca53838d2b69124e09e8141177a37fc211c3b928310c8636a87d3057632a467a8ce105ba0e3c470887d10fe219c45795a5090e24bc6a2413981ae027c06986e30daa2d3409c8b5516522c0458a85df0fde1d0c1c7941f16e22b7c39b8b6082732c7c5a68ca101ae034c37180ff047a2cdc19082e902710e7e1c68a9706530e7c1474139827201e4701432182421bc409cc1c102710ba637081df0d2a0a34107813510e904e66ac838d24bd035e04f80d3160608f204fc23d01fe1f4c06b81390846137404f42e382a2167204fc09f2dce08f407f80d70272108c0ef809f01a636fc171854105d20c84399832886df13ac82c43298fa6287ca5a87371bd50c862a081df0dc60aec1a88e010e661f4c67b89d5071e52d4abb856b1a790ba611e80ff0846077c06986e31b7e1f4c4bf8dbb0e5624b4ad694b505d20c82171c09f047a03fc09c80d31b7e1b541b78329152a37e408c8d6e8273027c06986e301fe08f43e9836102720d5ca968127021e0fa44bf940113a21f3436a85d90fda0b8c50689ff1376287c4e087410ef617ac1e594c285c70aec39989d4821f0b8c6df810e8273027c24996190271124e09c809f01ae034c24987331bb21b8c15d83512bd606fc37186d50fa634a4b12887f115e15642038d1b017a121a249c09f027208f407f8dbf01a60dbe39986e30daa161437189d305760d441b78d4713aa52d42b28a15071a55da09cc09f01ae034c371823d0daa1f4c5bc8dbb0e5624b4ad681bf0fce04e4174849307662e7c2d8892f1d65124e11e80d30e5625fc37086df01fe36fc3e98a150c6a0c86275873b1bdd0ba636a87d319520e94470887f115e412a09cc09f01a61b8cad6872b047a2de46dd87cd0daa0ba46848df91ade0f2c08c813906420d04249880f070e0e2c1408b990d3e1a5469d955e8927027c5bc872b047a034c3718dbb05d237e4ad68d09079635bc08c813912fe124c1d980d30dc21b7c11e80ff1b7e2854148828f0c6a0774125806f2e89124e6848b790e561f9c2ec86e31b761f3436a8b9f09263e0422f88ef0b3a56ec6664321847a034c3718dbb2b5a34241e58d6f0232)) (q (ReplayFast.packedGroup 6 0x105631b8b0b007e2c447b6888527ce4f9483d841516260c4c7904b139d52188c31085df0bb6175c02180eb006201f4233905d012e024ca0244158bbe177402a8063082a4112588c51516212c2e585909c96230fcca7884e18bb6177438984e09617193c7b0493b92762c2c2218441210d2c2e49d9023088e405a580c0412c8d230e38985db0bba2c022dac5db0bba1c4c28985b5118613822dac5db0bb21e6c28985b4960f023c0184b0189c2143480b493b9276193c79d8b011df60c240998fcc960b02340184b018c9e24ec1898f3a9277193c31186210c3e18dc2eb8441086a423481c8ea71ea24fcc031803f127641bc58083f52806141c2938f112932420402180eb0b1a00c406394049603018c75386230c42175c44293e708ca413c24b83131e22010c0758031012e501249dc5db0bba14543898b0112752c0e3cd85b4960353c42704aff917e234a44bc8d9112d2bf6328840288cb177c2ed86b108c92be62ef85dd2ca92bde11b807a90832104a1248e5a7ce239257ac6ff09712bce075803095db1d2ca3a4a078bbe17645034aeb8d6211aa570c64b2d652b7e02993cc95bb1ffca4f4adb8f3a19043654ad18c365472567c1c127ed003e0228061001d2ab6ae98e17095a383a554c3cf0e9a1f7a54fc0992da101b60368a9e954f1a443448634954700647a44029803600a40594a95952a0c4c180914a954343dc87f8439221d2a7e337842c95372f1421f8bdc952f1d4c2ac4a95a23e0c0c8e24a0d8dca4fd450682a49527189430e86a8942b285453687371525285639d873314d511d63698a1508e9299e38f871b0fbd156e3a787df0e3e156a50fce550e66394a50dc8a504b1285606293ec941b031412c4a079eda281c25c4a0badb6198c033806d27e9281e45b8888940b1e2c1c54a0196de0e5458947499fb63f640d947478e921d1c31a49ff8dca1c824fbc74d06b6580a4f4c35b27a127963a5876c93b3106ca4781a9093d275634d96e493a75b2c9fe96c293a30d7411c49cf8e9a50da4e5c4c50dc6200438649c189461c322fdc7f10bf526fe3fb87a8937b1144a7b45fb837e12dc2fd49bbacf246b210ac2071e9e085484249b98e96156227dc4fb0b3926de0a28c0b157e0aec61549b59aaa15b44c1d45521f925fe76886a2926331544984943846207a20b2c34702c924fe68a8d10828b051416982bd155905165ff82bf1561041e3ff86008207041c08183d129a606cc0a2954c927b587401894d300c20aa2498cc530e76319a497cc2d15820b4c631492d8426087492042ab83a60aaa011c01b004601ea47ac73f1f65234647a88d105a60b1c65f48f591ea2c8a495d5dd159636cc653490596fa0b1c66548f596c60b2456848d1991e584c6f648239932478c70441b58abe29aa06cc1bd01b2208c1eb418980a210020c3c189030e06d20c7c87d10f2219c436818f064923363e687c10e0d22ae3e687c110b21c1a453c68b0d26079a44ec7c10f961db243bc7cd0f821c2a43ac6910d12079a438c11f067d2166346869503cd215e0e387ff0e1d20d6023807a9063088410c9236853f0a7c105482b842e088492648218c864092246c64b0919205e3c492f49013071c9c648078dba54da3d1c74f1d191e06322900e8ed71e24b4044eb8e9e13aa3afc75721b91b8633796668a93176c2a445858bb621da1cfc6e1073e38dc2ae8e2e86d316143af834d06aa357a194c32906d11d7e6bc83491b8d123e2478e808e6b1b24a2483ec8e57085c11092708e23362c732439f8dc215ac1cf46e19c5238ac2b28e248cf32e1c60e8393184519a6334934b087e4d62334c445086e4db232fd3450432492a30cc437088a11049b6420b80c2082a2f9c8b5122e1b3a2f5c8b5102d171e10c923e8b0b308461c834b1821160e5f58bf706962f9a26ec05b29451236321863d2441103e31f86450c964d9a105c66904150e7e2b08e2c872f305c6314369987230d42b28c32865333242b3856f18ad0c86b3d8273221209c4b3d42e98b4a3932171c7412bf50a6e09f85a50c31062e3a18322828f099c903413981ea14ea093c245028e0ecc1c44117848a0ed414541138ef604fc2d5858681ff24f43d140fb9f02518caa940d7ab8e1742050c1c70f8a1f4c576409f89de1752009c0ff047a1f4c00981c701ae2f3c11e80d301ae004c56d8c9b00b2027c05080fb021f0d1c6b040fb8dc6071c3e286d50e6627dc2e3938d12b22a6c1e580bb1b96373c6b088311b1a2ebc16e81b7295902860e386e30f8a0aec0de835101f6171c9c6956f2e6621f446588670142347c15d8aa70e820aec39b8d0f18de3362050cd2b19ae378c675409f8dc6328404f8b0916422be45928b1d05ba1d0c08c85672b4a536ca4b409f838e1b8c11e87c50daa02842e3938d152e044c5a2810f0ed6027c33980c389461c2204fc09f0e6e030c5998cb915f9044e39b8b508143071c3e291af0141043e2b385611665035e00981c701a61b8c07f823d0fb61f643e980d706ae047ca968127021e00ac06781b306f60ddc14740d781ae034c371801319362b6c438805901f61b5458540fb8daa0aec3998a9e81af0164438801301a63284abc81c70f8a46bc56d8c9b01431f1405088911b79028636a86e315522bda04fc7ef15ba2bac0c58ae280b3344c5a6401381a61b8c36f823d01fe) (q (ReplayFast.packedGroup 6 0x127c6ef8b5305a639ea450c79f0bb6228440088b69167057c45948a18f3e228425183e90006176c2eb85dd0e1e22dc0ce88c30dc6299c9f5849f1cae29042a88425280e1f7a461c5df1173176c72048b79c2a2d1c25a8e629167421c22090229143128c0cd870f1002176c4508e150bb612d45a348a18bb6398a44ac52120451e7e2ec85db1cc11e463c4859c8c07126424d87cd2b2d16d60a995348ae71fec2b945779cba397c3988e4a8ae716e43018816897f1e343c88634897717742ec8e58882b025c23b44058cc21d3c31a43fb8ff21c2a0e2ce490e62391a0afc15f0ae61be400185df0bb212fc2da84bb038a10541fd840515f2225445b84b8880b401c816852d008e101220ac5b50df2177c2ec84b9116622e49f288eb11862c0c28e903887f718ec84083fb2079071625f85b502be15cc3cf81c5082a15da2dac43d088e40e20e2c5b520de111c28e81c4897f057c2b986f90bbe17742ec84bf0f3e234c2bb85b520de111c3b0851d097222842b8479f8bba176480b9013088e1d84286879f0ae1234e25f8003082a21062199628882b057c37c80030bbe176420a906f29d23c4428c84e1118222d425c441580061054292850d29d23c2a20ac76102be1be431d8003082a234c46c88bf121e1384343821129d23c2c18981e91e9515de8409073088e143442044bf82be1be425f84470bbe17642bb48c580964f8a25fc8c502be15cc80b8003097e3b3c46b90810a5a4e4a46bc15f0ae6405c02686f90006177c2ec88d711ce22d425c88e58866100a25fc15f0ae6405c37c80030bbe1764b2f85070a5a420458188e7116a035425f48d788ca2c0a462c15f0ae6405c0018e9e8ae71be431d84430ae6281c25d8b13116622d49f288871186500c1f694610a2a00cc01c8ecf209e0f9c0478f5120723c4483781d101d6018c01848c3887a2be245ec0cb0061071645e88d3082a40e40e2906e917b4f9445f8af909c240ca450c8b711ad21068409073082a1e7e57f84e08be73c54292908088cb14742948f1087fb22dc44a41c595f25994270415fa11a071484b83fd02be000c2ee85d90ec214742b888d327ca2be4822844f2c5107161fe815f000617742ec94e91e4242343b085250ae2234c9f288bf15f20714b2f904487fb057c814863b162642320afc0030866110c2239629202d000e001864d02be0ff484e844721190ff621986510c9a186c1fe8f5b210e10ec82096510866176c2ec84a32b12119483b852d09d242443cd8e611cce1fec2fe44658b6a424429983131e350ff62198651088e0ff42f9958920de141c296904f210211944728b0287fb111c21e84330ca218dc3cf88a11ea256241fe903920de018c283852d21023b3c581827d006e23ac42048a18ca217ce0238447086610042f98f508f3f111c21e84330ca254fc7a8879f0be717cc29983131e211e7e30d861d282a54fc83784e92ca240e22f9c4470b6a420225dc5df0bb2119425c88b51141057e31b80030ca2057c25d86f90be6087c139879f116a22ec48b89110d0e20bc399860d0d951e7e2ef85d9097117ce37c85df0bb23d442bbc761097217742ec88b911b215da25dc6510c6e3d8437f821f211a1d8425d86870b77236448744bb8ec217742ec8576882b17742ec96d687f7196457c876127ca1e7a0e2c5070a5a138483d415f8006193484e84151dae071425d90910b6a41dc1fd853107ee3c6c0af8bc087f7193425d90910ca23d6c0e2909d0b7601441fd8f1b0a5238422ddc5b520ee0c4ca708f1a897719343288f5b038a0c4c1808f1b1f7e01442998b56882b000c3268415038b42742ed85d909461c2437e8e631cd216ec0e2441580060134326909d09461c2437e80b10bbe1774251808f0112386472d95111c89000e20a80031276177c2ec9029097617cc4598b108be718749f388bf08ca4034b2988c3202512ee0018ec3000640a449d861f0bbe176406a84bb117a20742f9864f1e7609f401b83132d060c3c1808efb1f1a3fac7d680e92d8917ce0019029127617642ef80d5097622cc9f38465201a22e446c84150c3e408c80b85dd0bb21d842b885070a4a143477d963520251056001893b082a408c814864f1e76406c3cd85df0bb21bf413985f309711056001901b1276177c2ee85d9202e1d8428e857111ae22dc57a4003927618dc20a80031636149c58988c507d92c6e31b8b132101231644388b5211a15ce2ef85d90df212e2001c415127618dc2ef85d9000600e4589857307e1000e49d86370006145427088c511160fb2585c1791601000e49d8415161618dc2ef85d91626000c2b99402962717742ec85210ec20fb4b858570800718dc2ef85d900060fb42b9c887116a15ca001c5df0bb2000c2b9c4b90df24232001c61f0c3a18dc2ef85db116622d49f3888707e2000c2338572961718dc2ef85d91db61be425c88b5110e0fb42908ece8ae72c6c78196531e15105649d8637082a15cc5858521210d2c2e2ef85d916260fb22b9c64f0c6e15cc4428f6d07da14847a84573917e15cc28a84e08ae710549f384650c3e18dc5858b1b07da15cc4454b1b8a0e1484293908120de58d4827457391d623642ee85d90ae62c0c840906f209e14bcb1a4b0b882a193c2ef85d916163b84a018b13910e22d4588c6fd09712c0e2ed85d916052c2e20a86fd140d) (ReplayFast.packedGroup 6 0x1874b95891b207e138c82a44dd88b2132408586ff0fb21f1c251870d08ca3d5c00387cf033e069c25d8283050e3fec1c481832e5d12ee22c84c902161bfc3ec87c709461c34b3a8ed288df014c57e4459a0ce11bc80e84c90216228c833845908de12ec80e4459a0ce11bc80e84c9021618f42328f570afe00f41f88885111e2074444944709ba415417a800707b6116484c86b111fa14fc51c44dda7ba11bc80e84651eae13242bf803d021618f4b8d851109ba3e6c769909904025a0c15f96b089bb5c6c2888f9b1da609b484c44c988ca2f0c7ab449583961372237c4651eae11b6328944a88cb11b480e8f9f09ea042c31f883908ca10cc270846f0dfe419a237c46d08ae4072232c4f51072042c23784950a22415423285e10bce426429c84c920cd14e6849969689eb11b4764901c89c311b480e846505ea1a04484891327ca21149d2800100763c5cb4e8e8b207e41d420c8543210511beb84846d203a125422a87d90f8e1c2a236c64b007e1194236810b10724e94421888d11460fc2236c5e10bce11b422d84ca88db179c24a85e308da508c82a446d88de419c2f393f3207e192c01f846508fa0fc4491888504224f9420b8f7b00c2199410e8fdd02665b042368f16892b3b4c01b8465092a20e427a845b20ce138480e864b097610cc1f9888f103a03540519683010a3e6cb8d905489eb13847da901d0bc2179c833846f1559138624a8ec9107112567698495203a0c4c7648004892b3b4c01b84650c964e94421888d092a12ee2909082892b3dfc84c446f8bce419c844843502164fcc81f446d85fe3eea232c2732131116638a87131f765c5483a444d8a2a4dc2214c71309cd109e64693a4830f0d1c16e8186884b1b84066806c883f169c4a4441d8b52573ca94894887ff1d2c2a943f991be23220e2c66308510146028810c831b010c086415182a21baa0afc041160d008e0a481c30301006e0e395808007006c251950109461e7c00d818d0f86008c00185df1c7a177c00d87ff0ff6000c0e240238b6e571c0cc85fe8007063400d879f0006128c0af802310a20ffc2db84e90a71008e251818d02be006c3cf80230b6e57320afc7c50f862762011c4a300061e7c0c687c32e6e008c00d88010ffe1a8c0af40238c4e18ac212802282bf000c00d88010f3e128c0af818d0f8a1ffc1fc88b31c210fe6283841d0932106c21283ff0d46109a0c6c01b0bba06341fc87ff1cb90fe625195010035063600d879f0006177c2ee84a3031a0fe4398841f0bfa1c3c2dc819b1cf210749f5441f87f21cc400d85dd0ff6397a20ec4650aa10fe62ef85dd1c7e063400d879f0006177425183f90b6e51942fe85ff2b4220040cb819b08da502c24f8a3d168a396c31a84b5083a384a1fcc5dd1c9506363ad801b0f3e177425187c50bfa16e42db85768037006c0c6841f02be0fe42298426883f128c24a879f07f206342a884bb003506361fc849500361e7c00185dd0bb2128c226845907ca106c20f841d14e23a0c25f85350a7622e42cf85bd0b7e03e474b8be1031a11bc2ec85dd14e2572a0c6c5dd0bb229c40c685b527d636bc3e985f52e4a250222cc44d094612542ec85dd116e3962226c3f9092a1e7c00185d70bba176425183e9089a13845388e8309e213bc2fa8499093e11bc2c98589033606bcac6853e889b125400d85dd0bb2106c72c43f9892a006c3cf80030bba176425183e3089a116427a841b083e29c474184f109de0fe401885f508de031c9f544f587c617742ec84e114e23a0c27884ef07f214b42fa8603093e11bc45e44e189ea13a4531802288b3113424a801b02be128c21985df0bba176422784592baa421c820907709c2230444988d5082620142b886551efa1d94a8e822b1fc11136001879f092a119400d815f094617cc44a844d0977126424d87d30352523c25d4895a10e149478d45f38a0e2252232c50729ce014423285f30b12230c292851920dd230e788850d1e15225602894e68dd7053401845518aa2148428e850d203616248094551a02e1454293906f0b12420224ac5df0bb2390a213c895210d006e00185df0bb2006c71084952c52109a24ac5d90bbe006c7108551000612522a8d0af0037176400d8e16804717d424c849f08da06a454b86348037006c3cf84bb09d2000c01183ff084f109c80b84352071109e21d8441200d008e00d879f097613d41f480030bb21094011846d148e18d2011c4bb00361e7c274800307fe128c24e84bb084e109400d85510f3e13dc1f480030bb222cc46184410dd64fac0638aef1d4a175c2ec8022918722cc251849d0976109c212801b0aa21e7c27b83e90006175c2ec8ea70dd64fac06388c30047008c35489cd00e600c2011c7fd0d3a1f7c01184be9187176457746eb8f8a1b8c65e86eb046e1dc23a7c6632ca1006e00d84ba892b198cb1488b280371e7c25188b700361f4c3e684952c1e155a00dc121094622dc21283e50f3e000c2ec85570f961d3c45c93eb08da18d400d8403145222cc25188b70006155c3cf846d07ca176452384049173068c24b859c8f3f176c2ec879f1cc122de2aa855303521f4c24f479f916e1e7ca3a84a30f8654023cfc79f116f17742ed8e5691431feca80479f8bbe2284251879f116e106c45c48b78bbe176c0e386050e1e1f0c3e285590352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc13c80d50dfa4ee405182d705b21384005807f01020a640dc83d50c1a1abc0fb83190636527226fc4df29a907ce10c86fb04f2196c31c86a7052a214c42493cf10ba07cc33f834b2d511cd60d981350675163e35f858f08ed1cb6348874684130834104806527d9062629981888dd75adc2458403002a005cb35842c8d973a4c489462b86020c3c1899148842b1d344f441f1840e1bac7fb908b0e6a1b2c7a786450c563b3477a8f9704d207c48428215052a1bec9ec41f1a1161b2c7a786eb1fee18ac7668ef51f2e07c40f7820708aa418c394c2690c8a084c14a86fd27b518ae84586cb1e9e09f401b862b040e0f341e882130f0220ec42193dd10361a9c7cb967d2c964132365c1f103de1bac7fb8f711d9a422c56f82811f2e081c14a820127ba245412e87351ece2f0c842462b8dd63fdc1e68157077609741df8799040e422c32087291d9a1cb439a86cb122a4f743158f4f05021a9c7cb4735879a0f4435986b11f2e59f4826472d83e207bc84586fb1d924212394c3cd0dd63fdc1df908b0c820eec12e879903e207bc1038ef5050e3e5c7a786b304260a5440f86cb0df61bf4842845520c51c9e5d68b0f17491bae37583111e1d1bae1e683cf2b660bf47db41f183e2422a368c799077d1a9e14a82008d475ad4776460f879a0efa0f8c1f10a0e1454295852720da3c3c83f964301d6183c7db4655852a0902307c30105fa183c7a741f18c860f6c1e683cf07a207c47cb967d209a1ac432a8ecd1efe22149f396c308f61a8c78783131e9e0c0c1888fb71fee0bac140862d1a411a8e10381cb2d563edc38a88fd0cba196c81b93f32109195677a96b51fee0c3c7a741f18caa1a8c0f8906c8cab3c3c18186551f6d1a8eb218fb7079a18ac7a786a31d9a0bf47fb82871e491a8e07596431f6e3534a35907f06c614bc307c04f1fed07c63158f4f0caa3edc38a8643040e1354071860f03e20fd47bf8ecd052a4fc49ee89150d4507c6359864307b6081c0e5888511124f7447e94470d463b34041820103e200e440146a38d660994a2f946f1fed1956359864307d60f6c10381cb2d56590c7558f0f20da00e40418f7f01be1c4c442880327ba23f40f882008c570f341e7831306023c3cad98fb68c1f41b4389851503561f5c2ab83cd079e186c30f860f210a193c7a783012cd1183e32183db040e196c0f1888507da10cc21c9651206d180e313861f0d5117f62f2956a8beb14fc7b2853a8be7010c57944b18ade1fc425896e28b731eec1b8425384a602444634589943e1cecb5c457793f627e401843a9875232dc1ca8c8487530ea41c88daa8ae307542a8d0ab135514e697793130a2e4572226c44d2699144630d842e89eb189430e86a28557075415544dfa8024eba1efc3d110021b943ef42f18d3a1ff41ac877485bf55d40bf4255879e0f4416e8c6883df095416f8eab1f5607bc7949027079a1f6c3e483cf07a2408438386fb19e60b7466f425589be07bc79483cd07a209541ef823705e22ff21efcf3905be3aac7d582f31f950bc60f782df1d563eac79483cf07a20b745fd425589be0b7c7558fab1d8207bc7948f8b04aa0f341e88287046a3fa41b18bfc85bf07bc12a8207013a0a3416f821905e10b7e0f78f8b204e3ca410088531092081caac900505be402c0f78f8b204e3ca410093dd122a095404e828d0d6609743ed8f672042132424593f285bf07bc7c590271e5208049ee891510aa4f0c359825504ba5b0c7b3847b27e640820f7c25507be0b7c76084df03de0f441e6967d2016409c358825504ba081c3c084e110761bec9df93e720425564b61900508f64fca26fc207042608641788f3883df081c1e784df056a07bc6b044df87a20f34b3e900b204e0b7c76086b104aa097426f82bf09c20f7e1ef8f3889c700d40ae80a689c31914b4c878089bf0b7c76083d1079a59f4805825504ba409c26f8f390f0200dca19884289bf09541efc2811fd2137c1ef8faa89bf5aac1888ef887bf095414082fd1fd10bc65e1902085bf09541418f391dea3fa404e8ede84ab409c12a827904ca3ba4760425585be3f2c103821717de0b7c7e582550fb60f4416282f10e42137a12ac207079a0f3c1e88c6d18fa3ca418b825504a63eac316969a85e30f3c1e88c7906962b1a16fd02709c23dac760827909c613d415a82df046e2fba16fc4e309ea0af41e683d109c2095431683cf04a6009c1788fab204e3dac7608279290a402c1ef86ab040e072c3ed87c920421c1c32d8f670c7231fc64382df122913d681384e11ed63b0413c83cf18fa0f3464183d104aa18b4129802705e213d2271d02709c23dac760827907a231c2270d027079a0f3c1e88f8b1e5209946358c6909c256cc27a44e189c23fa41e783d118d20f346358ef909c613d616e8faa89c71f441e687c9079e0f44b159011077a0eec28c87a90b9231ca270c3d1079a31ac63687d10f920e341ca87ab18f5137632d86808993198c22982350c9e1a9c35487fd0e150dfe08f83cf0fbe0cfc1bf8a8289771acc36844658c22183c232867d0e4e1ca439a44658c222444486888d288e0fb439686c888b31374264810b08b2128c2328f570fb206c43e385e10bce1c3437f84bb044e0aa415991c915dd12ee25d84590992042c37f87d90f8e128c38684dd08ca3d5c2f3942b0c36) (ReplayFast.packedGroup 6 0x9cc37d845108a61c2422784330cb620bc484890d277e511c9f08fc5052a214c50fc0791345214e020806307ca057c018808d25211ca613986390e52184c9d290c121ea00cc32d882f121224349df944727c23f1414a90f3143e432a394c6fb0c7201fe41f8853107901de2328451089e114c219840700ee07642078729202a248c9ac925b203e408c9b390f901aa1bf403f80370f024ee4421883f2cb622ec42f9447097a0b5c16c86cf0912330ca2e4729889e114c03b846508a210cc03183e50082290401881d50e52075451e4a41811a28f4394d35924b64d9c3949296947b103c50392ad04be248a503c2731245279637e80d526ce4ab413188509063444c37e910680ef051403b83e5106227940e8804529a52796229844f23f6148490e483180ee113c229806307ca0aa415181d513ca47ec90e88310a16148c2a692172252091c2f949e583aa018c1f280450062091c05493bc80ef1194229806307ca01dc0e8804500620514a6982a927de0a8c3e28667048e279411e41459356119403c8144939b534c15482a3048e15324d5c45108a61c24232894980f2311203bc45108a61c24227843323f6226c910848d07da2224a2380771063488403183e504ca40548de8041148101de22984512422018c1f286cd2d621ac48de920d03aa02640af8031217601dc06a8abe88cb114422784530866018c1f28709106256148678945091a242c37e84651292085c10988d513560fb44449447139a00f45038a3d008259d485d4a3d9216123451e8265202a46f4520c08d03aa00c251ed6eb2d6224ec8de8a1f83aa02640184a0788a6113c4188945139a00f42198451219e242c246958508ca2524109821711aa26ac1f6888f104e1c2406d810102ae1bf45a580d52d4642ea4e6c453106211944a48213042e273446a49ab8a4627324a4c46508a620c48d488c7062626aa232c8310866114cac28451219e113c4a2848d1216086410f86fd0a421d8423283ed1116221c4448921279e511c73e867d1186469c30691991ece097413c82652152464c020817d24f9242e4858219043e46aa485d221042649d2461c277121520c6229844f140e114410884332912513412e86371062230c1108219129249b491e92690df604cc3b09135007a0fcc4438889279e511c33e860d0d9925264618219044220c4108944d0c6e522412e8453089e281c2198a1f248604cc89d803d07e6223c40e8311249e53d414090c9129248b250fc8c30dfe08644188211289a18dca44825d08a6113c503843307da221c44493cf288e3d9cb5886cf0c1a19f451482810f3a287a514c7612451287e3b0865e918720c4108944d0c6e522412e8453089e281c2288433118649d493586fd07da2224a2396b10d9e48ac3ce82812499230e4188211289a18dca448453089e281c2288433042e230c9c2930f0266460c01e83f3110a4f7450f83112675287ea7a8281220e1a9c95048c3842e20c4108944d0c3a18dc30d948904ba114c2278a07008a10cc0318a2911861bf41f68885110e222445f88b5288e1b3c36696b10c221ac409986fd250e0a043ce8a1e9187114c09988c294530844a268637106210cc229844f140e018c02294890c3618745149191007a0fcc447881d147a0c449a44a3d84ba53d4140911312924ab2514c25d03a20f9437e83ed110a223c4438889117e207445a94472d621b3c36686110d621e7450f94f50502433494f80d50072028c25e801100fa11ec018843108f2150427b84e52549287e0e883e5251a4cdc141809921de00c406a80db097a11ec21884790a8213dc272934090630844a448453089e1144418821704324bcc0999179143e0c449924a1fa6ce4d6412e94f5050243e494b80d5006a51e43534831889e0844a26861f2912114c503804503a21144384806307ca495492d925d106204cc8988a29006228f41778a1e947b01f412e836104964894359824327ba245480c4a29a2621bf4514853b1ca128a607a8a1f860648ba503c211289a281c50f925b298e04cc4184a1f842e086497993630a4a04cc8bc4a078a42287c10b821902de04cc5034a1fa98e49c41108133247d281e29089f98a56463a210c3e5054a53ec15182990fa6199c21094d293d327a415b82b5164527a667f82cd15d12766af085d4939b04cc89449ab826644e24a4c0d52d0525164a2919b043247ea4a2c21f0426496a49dc93b043e084c933493ba41a08648cf42998c5a0a62496c2192175239e5948565164923664a288e711b1246e50b82d112c1243e1688dd491d70b3415a8ae48927124c6e948e7856e0ad459548d995e20b3468344f99d6a02ca210c3e5084204942ab84f90c69235e31e865b20c92356463919704324782469cbef1193322c1668acc918f087c49648c3a63a086492148bd8dca004a45ccab106962aba45bd38109ba49a2459cc2906963052451c291011a0a2a44ac28314952176443888910a74f3ca23914d0d01214601c80830146205440e93dd111e090430483f09093088410e921c8bf702f42b18f772b6e17ea41cc1bb0b4a17e2352c16f0d4a4c6240fc1bf17c91e7e3fc94d88e97047c034467f871a09bc82846778a9a1c1a258c7572a790f5622b807a863319dc258429984924e3a040c39b05ba56d4afa95a480ff1e0441f885f1086206c41d93bf0c8a)) (q (ReplayFast.packedGroup 6 0x208e0e18103026d1ca61c6972f2e0a555cb5f46af8ec24b9498794f501aa438a111c0630c36516c1f28d4f06a605bc35781310206088a357c3531a9e04dc0e18223aea221f44278761044515f62be82d1059e2cb22becb7d059a382228ec19b026d1086411890523c62fd218dc231291215f4143813308a2114c18d85f10622565218dc57d050e018c022823102661084337945b0a3a0a0ca7d84df026a0f441f281d1025e3de40188453089e1144a1a93af06b6535427680f307061c24356867906361abc39b8e088d5f0b3458b46ad96c61ab46284679ab161494290916089135cbc6318b8918ba3144acd8c5e884315f41418063008a08c428e81d108420a9430d84888afb018c0228231025e04d4099851d03a2114422983e50afa0294123824505be00c435784650e1219e42f88c448d970aa49f787d328ea199a357c3d10cde0a74a2d80ef0ece137c49a849c8d5b0b346f6441dae5e31646158abf1712307c62e8c51037a1072340c2d105a630922bec51d0462513430d813308a2113c22984330afa0a94244c7c5091115f614994350e1215f45a58c450cab0b346ea457dab2a15f441889e506064b5a309c3af1b3517c69d1933c8afb1bfc37d830325b1147611886e108ca11442298709136d1306632873318c512c62b5855d18b51226001802d004e006422884530e12119403183e5136e4ecc15294fb0fa610c43b6855706be03d4258431b8462114422987091889086e97580d521b1057e28692ec81cf14748bb40a585020e12045cd25169502262908515221501de01c83f1110e4f3c34086870cb601dc13c885c80ef1d84939400388ca10cc03b80030c7a022404586ff02be281c073821b07da000c29080a48437221c42e93cf04ca1a0432d90a900fe464a0afc07701161bfc04480030c7a1194219815f2356196c3408911111a00ec85e807f237e0a54838415f80ee022c37f80030c7a1194219803f1eda223c4438845279e184c44f86810cb6432403f922c811702940448077000618f4232845108a610cc0af921324da00fc32d808b0d02086c9d38489111e211430993a5063652c2244c63d07e6148c099918481171144909803f0c7a10cc4888913111a211404593a5063701fcaff415f8c7a119422884330df6057c8d0865b0d02242448893dd277e223400591b700fe00ec85a415f8c7a281a052c08900ee000c31e846508a2114c219959f014a4e0c90788b704e600fcb6740a588a61144acf808900ee000c31e84650866057c90f9273007e196c34080a512264444422807f25564e920afc63d08ca10cc50380e7234a42e4838829500fe46ea073c6fb0c7a09e442e803a80170994005408980ee0224232845108a61c2437d894881130f9403181d1008a00c403b80030c7a11942288433011249b49c1865b0ec21a0c4848911277e2234045808d25460a549f0857c811718f401d910881130f9403181d1008a00c403b80030c7a119422984330dfe039c00692730ec21a1c488888d007643240458089040e220ca02913a81cf01dc37f83e500c607440228031000618f423284330cb61a04488888d0076039c046808b011241c41f88295007a3e848a28fa32809039e31e84330cb61a04488888d222210cc29083ec807700e41f8400380ee11442298709089e000c9ad86ff00764a6403f967521f50296365882e807701dc227800324ba196c228935b08ca114c2198295007647f4207882f04be242448993bf108a4f849d2403b889e000c92e829500ee11449ad86ff08a61c24232806307ca07440228031007643ec06a8263139a2bc201dc3e500c60744022803108a2114c38494cd00f2302a001c07708a2114c384844f00c60f9437d803b0006097413c8265014a510c86581d1008a0e14018877301ce533482340a5889e114c03f90b121ee0e1486c87690ee639ba03fc1d500c60f940208b04800700ec03b86fb0c721144232844f086601fc32d86811222243445d944702be075400191f5014a3f148f9400382be075403b84650df618e4219803b00fe196c340890d288e1144227806307ca0114001803126ae02647e2935482bf119403b86fb007601fc31c84330cb61a0448493dd277e002c22791b300064a52005c2950d66313c0058240814b113c22891f50866018c1f2815f21625ac406a91b3097a11ec369400380ee119437d8639086600ec03f865b0d022434a23890927ba11442298709089e018c20383e503a20114018807d0006057c04693d5014a3f1432a8852814b4d4c7ba929280071bec31c84330cb61a04486944712124f7400190f50d4e4a4c04c944f26a5000e03e86fb0c7210cc32d8681121a511c7e28003013259d487940038df618e432d8681121a511c7e2891310c2244445d881b12124efc80c80030d5e1ab435990cb1f12035436784bd0146130416b82d9014a122400085f1075622c445681f711021efc18d88e080ff18e4228844f0866018c1f2925524b2466c0e8804500621d84343890d288e3f149298099244a1acc80c403b80ee1bec31c8465086609cc01d807f274900ee1f280630866113c228846500ee1ca402086fb0c72114c384803b24aa196c50f86810062242404693dd25260a549f8403b80760f940318433089e114423280770e52010437d81ef08a61c2451e800d2262287ca098030947b) (ReplayFast.packedGroup 6 0x122cabf849d9bb20b345a74449893a128c262815508920b3426487ed1bad11265a68b31163e1fbc0e086ca80470dbc001841d0caa137c45884252a564ebc036889b10a623fc031840707ca008c25184c500f6003c020829102aa1f9c3688449068213245a68b3129262c7a264c2cd037e36e43658dd6889304acb0e882281af2d0c1668dcc80471e6406b84df083a000c458842529fa092432a84652a5601b403193eb0e12132403d804100860a4423b8023077d05565a482cd1ba5035e26f841d000622c421293af0dc201b432a952b11360f44031807b001e010414884490e164facabf880101ae4f5c2c8815481af04ac0e180d68893003c031807b00820a4421294fd0492226c9d7812b0dc21954a95806d10a60f4447f84c5089253643fc885b02da035a224c6030e06162c3ef436f89be107400188b1113619540368853080e0dbc38584a3098a536433984488b171e942c587968893310c6188c47156a1fb42b7844886df018c00184df083a1954b0e88b1084a226c9d786e129fa01ec007866f116e09241b7804708ca01b4329804700861c0c2fa93ea889306fc22448bb8966112245bc00309be107444d87f910a624c2458c41d0006137cae293f3113f536440095c88b17162c2ab489baa2e5714b7748538caa1ff442980cd11074fcca6c4853a7ea54ac42993ae88cb005ca7b441d883a119242dc12b0e6a515c2ab41558032005c0b6815488cb1194622485395da515ca674791861e0c4417e91188913571474082a881af035c2ea441d8f22122420e4791859e10723a5d1ed0432466226fc4df11d633ec15b8b1e8e535bac7a146ff98420aec60044df89be2ad237ed581215d1ba62b783512aed1b8633587572ca11b2e2b7867b08911abe0f8844503dd1a9646396c911a9199e33382131259199e863821f21511956371885a89ef0b1c61444df98460aec60144c1932e254c15d8994892f3de4b7d448d8c96587a232c6f3083a0b4c55a4431ab8a1d7c3338431055219acac8441ba24e0c048a8439797de0b1c6114333ab1e483a14fc2cf1645088e16182c7185905165968ac105822b62092c333220500b63a69604800704941118451089e114c219829f028a113c2288453053e088c44d802d024a000c2198133072e5654232943505fe4e7a0a2c21102890a7e22884530e122d2c2298451053e1c2432a429f800611442298709135608ac62240d3ab8a5414260402d80f20494001822308a2113c2298433026600b42328397091900b6001802d025e04d4013841b01a60f44111845108a61c240f6866f1272252c1468249053a0a7c3b380ef09be11dc9f5448d88a2114c3848465188900b620d802c89130b345a5441d963e243c611402d81a600b4111845108a61c2403183e500ea00c44a582470519106e0698003005a018c1f28041026a04bc20d803125c23ad220dc223000604cc551841b286a1144626441b800604cc04e812501a60d04111845108a61c24227843308ca57141cb8abf189602f420e8c1f08360d6c615857d071e1fbc06c441d848a045c615828b18ca0e347b9441b88a2114c3848c4b017a02741a08c1f06be215c6158c5f071e1fd406c4397881e226cacf86fd2b2a148cb0f4145881e1bfa092c07908a2114c38483ac81a7000c0a2822b0dc1000e03c845308a2088c069841b0006137c9d7940901ea1c8c3708709089e018c1f294571296091414680412076194c374400381a6214c111845108a61c24227843300c61194001875f024a15f44db841d0d9651d40cd87c3026e1c3c0828489072e1ab462f856b0d5d122660793a6883b0f94031802d08a2114c38484650446214c0698003136e179409288231296009c2f984ed09ee04dca52819b05460914441848881a7214c22884530e12018c20e86670dde034c246441d883a125c2298223047211942288709136e5714260c6d30549107624b8003004e0064229822304721194429802d08a21c2403183e52766252c2be89b705520a940d1819b0362091409b88230be6041439484c10f22107224bc45129aa125c24e80790dc1125e3378853044611442298709089e10cc03c84972b3e1a944248c6306a230aa352c7090d5e477c10f86a4892f535403c86e129f6026424b889f1162114c22893a70dc2018c337945b005a088c384844f08660f943a58823075a252ca95972f116e087c97992e5263a00fc1df94610f322224a2386ce916f4e9c38491db2e5e47541429675215922c6429845108a61c241a9857c913f018c337945b2cc6214c016822308a2114c38483e5113e226c9d3807500620c1ca169594913f318c62c874b0aca158462f8c512b965292441c89b274e0c1caca485da3f2485428b912690a7114c3b9402d83a600b4001484f877e02c4148448d8dc211944db440f881e12348fe863923f51bfe44d89230dfb1bf437f95a28dfb4d6437e93669063476c13993108d5f4bbc98d91df091a281a18dc2590c5a0bba111c07908a60c6ca26877300c6186ca2d948903a2114438483e50afa1ca41118465000626dc55f811b10461aba394d59f0eca4e9a111c3e500c60744a26861b28b61b843a5882308a61dcc2be948903b2114411186af8e521abc1a8835318551abe357816e8447186c3a586e103da088c55f457d8afa24ba394c38d2e5e1ca4aab96bf17c5))) (q (q (ReplayFast.packedGroup 6 0x487a284c50923d1118e01c83f52dd6223c40e96cb08c30b4c2bb44278d620c2490f4317857615da0e7c3e323f20c4c1848460832f0f8c1f383e9062e073c9aa935d0af6109c29a8196884f0fa41f1851326b9073e18b8527003a021c219802500f608441f481cf03ee48520e7c01d010e10cc012807b04220f9c0e781f72415073e00e80870866009403d8211062e073c0fbc64b2e0d073e2198025003a01ec10883e5240610e490e822f234a07dc85c8735039d07de2bd819707d20f8c29b81091ab9073e1f292030cba016c318802f007202147ff81cf110a47349df82ed062a07da0cbc3e707d2298426495a90292165453681970f8218042184317810e10cc1f183e524364d849b9843927120f8c9b0803f0c960f949b98025005618bc00e807b042208dc11793a5262e49bc41d805b0cba109c9df8293254e07dc12d831725b60dd41e9934281c7042429b4087810e038c3d983e307d2118c3dc81330a751ee6017801d1476164608685908f671ecc52484630f7228ec429c1330b211ee61f183e90b8a14d23d9c9ad0aee0ee452a838d07c60fa4231834119224b0ca6f8a3a88c70c24318802f07c60f9ca1e92ef05de3db41b08375110a4f7498294712509038e04380e306120c4c971813322d511861f192ef026645d2199c3a30aed038e1878087810e038c8f483e724160f8c8fc921f0d621e7481540e3a3d20f8c8fc803d224e04cc1e991de810f021c8dd83e323f200ac0718039007a42e4546912681c7142404391bb07ca480c1f4921507ce482c1f191f9005618bc1ec8333050a253412b8259070216d41ba89af13624734231846101c50cce1f3920b217202141f191f90a120fbc447881d01460ccc51083e724160f8c8fc845b243e589cb754509805e0f8c00e83e90a0e142442e810d02f6486a043c3e72416021c35c87b310aa1ee41204411805e007479340e381c60fbc44293e7117e200c23484112c791ee61498295234a534403c89c312c91ece1f3920b0d72021c1f4921507c647e4017888d278611ac2bd921b0e6a0fc41f680390a0e2174b2290b88eef00ac00e96948e6b190c90f471787ce0fa49bd851723011bf61f186e187a64c8a368c577138651141d2838f14663e3c4f543d387a615da33fc74d05e119561a1835113b6085451845f78c4200749f145f58c964e922d9c9c7070228da2c8c3e307d2461a2bbc02f004a00ac00e85768b0706fc9db44fd8a8a161a27bc3e507ce0da224cc3e507ce1b8c262849889930f9c1f496d4886310c42d985b114c910c64c685ad132110963fe94d887031bbc1c043b1881254cc2b187b887030f941f380cd09410df61f283e92d750dbe1f485690ada157c5448aed14e50da6371849882930524ad442f985a629a2111c0cd0f6504ae18791cc824b04f40dd87ed0aca17dc47788f110da1e1448c830302c500ce38f84fc8007000c47f84df07a2107432a8023025600cc3fe87df06fa571444140338066000c26f812b0992107432a83810046226c1e888ff00c601ec0208045024a066c09a81c703864fd49d7837d28121f7c3fc822305f20f0482842f986ea4142111c23b17da2fdc5558beb17e62e0c5fc856f09660eac07d91e906ea2fa2095c66b0dc242bc9d795c4824b018c001807b002e132426f841d0caa0e0401183d111fe088c09287771435049655588ff0caa018c03d80430082226c5fc812517e61bf433182d6824b2fac5fb8bed070215bcafc8125034610940668bf102560d042188582824b23ec44088ef10da04841e893f527ae4ebc17c8be9024a576c19d8b830682517217cc3950761088e00188ff09be0f4420e86550046018c03d8045008200cc264889b04460be4ae280cd06fa56049eb87df0fc21fe41b48c2118522ac4617856f2bee23bc436836f183619fc1d8c77d0e2d0dbe1e8889b27ae018c03d8045024219541c088ff2bb60de41d891e886d313241638ab485f3132400188ff09be107432a802300c6088c9f9842d00da1894506877705ae0be461182c7156e2acc55e8ac3094a5a9a17cc063000601ec02184df113604841a081368067132400184df083a195401188ff00c600ccae2848927e610b405c81a3033601ec312866b0082010c506877705ae0be41a0843106d2160c138822311664fa445c42f985f22fac5f68bf917ee2fc40958bf285f309bc138822305f213dc55e422384462b0217cc2f9058e4fa461042f9956e2acc9408ab085af2004a6c412b8ade4a0464f838d02fe2e0a019c0030256192416b803329ed04ae01184c902562fac1a88bf68257000c26f889b275e0d0420e865507a223fc370802306fa1f7c3fc83812c3a04ac1b7806307ca09bc138827305f243c441183c085f30d04a04837521e10b5e20e800309be23fc9d786e100460df41ef836f09921bcc1498591026650d416b827304e2429c17f90d485af04cc0ec8bed17e62fac5fb93a50ade20fc42f82d709660be4a4945918006008c1b781d90992333c5f7458b8386576a264c0231192119616182c1163d0df69d786e10caa0e04360837c88932b2c1668c8886fb19541c0889b07a223fc1be4381a8da10949f6437d884a4ebc095846504b20df41c0873486df0104a7b40239162000c031836f00460e3403d800f00820a421b7c36f0006137c458889b083a01b442984070892) (ReplayFast.packedGroup 6 0x3842b28a4881c30df451f40a386fa28fc19980a3005a065c0dd80e082c70f941f48162837716dc2e183e307d214ec07c8577148604fc52a877b0b3e06e43f480ff04f20a444d640e182ae029c0708a3a82c7458c2a1916881c300bc00e83e90a0e0382051c15706fa00b4017801d07d2028c51f8163014e28ec070c0e10a1604348b4416382ae0f9c1f481bb0aee0e4c0b189ec8377055c1f383e90aba15dc1c989f102c716d42e640e187c60fa428785232641028e1be859f07ce0fa405180e114e629bc0dd85b50b7a27bc53e81cf12810386051802d07ca0fa452480e1032e058c2a1830f2165058e18790b681c303840b183e707d207cc2a1830f241107ce1f283e7061e47fa0b1c56302c6150c28383e307ca07cc18791f083e7021401c83ef110a222c9f3892108d6182430883af0e79058e2838563075e0f8c1f48163061e47da0b1c08500720fbc442888b27ce248423586090c221cf2070c5630376141c2cf83e507d203f404280a700720fbc442888b27ce22fc490846b15d6119c30486110d6a1adc070932b08fa249c39e40e183761774283859f0a8615142738fef01be03840b1882912061f9c39e40a787c60f941f493210a864c7a051ca49014e0df42bb80a314ae25cc1c082bb1391028e01680a70aee16cc15d83a3014602e43fa81bb027e167c1f283e7039e4bfc251849b12d5073e07c94aa832f0f941f490e90a8643aa051c19701fa158c3fa83c5037604fc2ed82af057a20cc408878511de18a414d8839010a00d405185eb0979065e1f283e90a8e152c99541958bb60654419890711be13f2053c59f014e292207ec3e507ce0fa499485432665029e09f83e307d206ec29d857701f21fd41d192ff095a259a016c37d014e28eca55817b131600b40bd80f9071a167c2bb83510fde06e41eb887f105a1ccc0cb81f30aca073c07e8a84805b00b409994aa83e70f9c1f494c5032e27bc2da8a6e839f0e342cf87a7101216f44c88a7f032f06e409f816281fb0f9c1f485b50b7e0efa016c0a70c6200bc1f383e9039e03f417682ef0b6a065c53d802d0e9a580c2e841978c6200bc177837506c20f8c1f283e7032e07cc324830925ee436c93f92e9010a3ffc13386b92d1e22120f9c3e307ca0f9c8f891ff236a42cc3238fff110a4f741319470832f0f8c1f48543032e0c248fb90b7237251ac90c419787c60f9c1f4930323ba437c94192ed010a099c35c8243086e509c7b640fd87ca0fa451f80fd0612065a0e7c17b2955065e9598543256903f61f283e92396150c8e340a78a0e00bc1f1801d07d23c9c8c340878e9a0ce203bc02504ba188400e93bc804b01dc1f1802501fa089c92c823125de08d49b180870c42007405393bd26ca0a040f99294814f0f8c03b802501fa08c437092ee80ef0094310801d27c60f941f380a726d2009411a937d087218f41138211010e4dfc37d8076814f009405386430c7a065a053c087004a073c18680fd046a089c18b83d3123a22340538ffe87a71184a2743178d62021c042803907b20f941f480a313a6205440e93e7111e247c5758fff1ece4e1c9ba927109b2136c2058494861b021c0428039004a188400e83f1110a223c44493bf103a511c051944f27c60f941088235044e1bec15f93752ab249c20e7c087010a00e401283e526ee073c1f88885111e4efc40e80a301fa084411a8227271649cc03b82bf2ab1073e1f293770872065e5e1938a807710d423e803b28525b0a07ec5f70049021e0128621003a021c9f140d18442171a043c02500560f8c00e8231010e43dc97780b3050e1bf2043c08700f2009411382311352259406886d101f9034611382310c4251bc06890e081fb4b8c068c6550aed021e0128231046a0f8c1f28aa12e7e0f4c0438089a65a10e49a24087804a1884a374025805600740438197039e022401280fd062e10e406891df21c25a343bb92e3061a109a068c02b07c600741f2823702660344550918f2d1a0c349a2431787ca480c97d851302664cb4186917c804b02241f183e9004a477c099885d295628ea012c087039e104421c80890866009400e83e7062e4df457b9304862f021c2198025003a507404281cf0c96104401c85f51076210c9df881b111a028c7ff8853003a021c219802500f602241f183e52e7e08bc91f83172ab1109e8ae8237231d10460448087086618c40178025003a0f9490192fb00f604cc1ab917d05da0bfc968440da6d610d4221937481fb10cc012801d00f5034690184392439029e1f183e507d2113421c8515270d02261e980d10112142430580d1039e00fc10e93a51076210c40d888d07d2029c389933e814f182c0e783f527ce185c30881970b3e021c01583d9003a0f941f4871326e25a34885808508d211ac05380a3081a04fc3bf8587036e200c47180fd297d03460e7819707ce482c99a864b007e08749d28843111a0fd428384110e2d022621383d3039e065c043802507b20f9428481c90c9600fc10e93a51076210c9f388fd103622340688089265a43b421a84390cba4ce49a2924b045e23e2044c02b003a0fd4b4683e90111144e015801d07ca5a3487f40d1839e065c2cf808707ca0fa404280a7014611ac23481b70952034409f840b0db6121c9b888a91d0e1b9a284c1cf032e00ac00e91e90e6a1424b4690b908c6)) (q (ReplayFast.packedGroup 6 0xdae0e083c90772253c1a182dd027a2b3c81785af0b4a25c41b3c96d2b8e25d218ec3c903ae074c0ea92bb25160c74924434d83a207541c6828a868b27140e881d303aa0d341b3838d2c3a51b450b828b06890d9e1a6837d132e27141a6961d0fa61bb44eb89c52c3a074c0ea946d069a0c7c50b81d70f9a0a8c0d1838b13ce1fc41be836707620b741a292bb246249dc1a083c9035202e436a87d3037e17641ae8a190e860c644358733283e0dac50e8a0f205e0ee4504884d130a3acc2d795c714050ec60ea81d3054606a4b0e87cd0fb21f14a3682ab07a2188cb7493f300f227d44bf83b1137228221b3c2ab13f90d3618f837d138a0d9c169836103a207541b2839113460f4c1c6828b06990f4e05e81bf0556074c0ea961d05461f4c36a87cd034606a437689e307a60d041a596e9151e01e49f989b9145a0ec453a43d38fea0f144708acf10fe167c4578487090a101c22f85590b3629d45408745023215221b3c9c505a6075c0e981d52c3a51b415187cd142227ca1b2c2ab03a60754a368a5c863f0ccc4e28391150e25dc1698a12863b0d941b3831d063e52721c8c1d303aa51b21bec9c503a60754a36837c870328141dd437d86fa25ec1668a1686fb0b3c48d436f86662714155837d06de25da1bec333138a0aac25b84af14b10dbe2558968869b26cc50b839113e50aae06686ef05550d16165854c820f1d14083433983a236fc2b84333938a0754b0e83332de2074419c43338f8a540c0e881d506660ce68558dbf0a990cce0e881d52d0a00a218bcf0923dd0c36b788dbe85f347ac18092be853f07440ea828a853716e4192426b84d6142c287915684d74c4c8ad852325d9099e377950484872b0455d8565157908a6332822f292907ce047942e8047113c011846f04710306a5d80c0839f38e45e385ab1c6506ee01e826b07e506d61d28bd8832f25744b0898112be58844b8416391b226da0afc59d0b2e1e242ea4077874a0e8c5ef402d8d5a1a0414f8ab880571a744e840258ffa598200ec02d00560074012825d016601da0a4c7fd0d3a1dba092c78b15cd041e08383f9083d01de03b93aa820f135ca6040ff8cf60d3449940fd8c7a11fc32c94ec81c71b8c38340e18ff62022053c8bd0e0d028e1cc85a5024900be88b830122790096012802d86fa00b41f183e90a6a0074051802f01fe00b40708add14ca029c0718a8a814f03fc01680e115ba29940518991005e00742648a7f0b52029a071c431014d038608380fd01c2158407f80e302bd041e051802f003a03f42c88a6a81ff00b41f483e30a6a090c070c02d07c60fa4070853514bd03f61f4802d2819038601680e114e6071c30081070ff629ec3988a7c81c3141c051898f005e00742d780a7821a00b41f183e901fd028e01683e307d2052407080a72c0203f45378a5f14e6168405180ffa31245dc287935e8147029c070802d2c0203f4051807914e605245378a5f0b4203fc4ef899f068a04cc01683e307d24c5428592f081ff01e44cf835b0e9a27541338a7681fb00b4b0080e1029203f451d802d07c60fa42ae855f14fe28ac26b8079134203fc1ad89fb069e4ea498a40ff934200b41f489e1068a03fc099931481ff0f8c1f48133275103f6016960102920f8c1f480fd0aba462453f84d722e6147c9af40fd81c228ea053c0a7147d038e532896f2e420be42bb40a781c2029c0168a3b0ac22a24a508a1481c300b41f183e901c500b607f8163005a0384515836f14ca065c07e40e1836a03fc1be81631b6228fc2ae8563144615dc07081bb094613dcaf340e181c20d3c33f89988377167c2bb87f5038217e447d8881159e5894a2285c9146506d61be8163147e06d42b18a2f08c225920dac0ff1491058e015802d003a02c40b1819782f252aa0b1c577037615dc07f837d147e15740e7415f82be28c42b08a2282bf159c0da40ff805a0f8c1f480fd02f217148c38a3a81fb3574016404f8a42057a016c02d0c4200749f1837d00f228fc0278563144103861a189da814f15742b28a6a8147297c1b78a26809f013c52480e10b8600b4310801d01464f8c9de828114aa07cc3998a510ffe1dcc3b8869d04521f4c152939a8147170c01680a302c6065c2bb80fd014e188400e93bd04ba167c2e18a550b6e290c3bd81b90fd204fc28383e307d214ec07c80ff0e72118a0f9c35d0e6629420b1c0a303e62952027ca49147603840518157005a013c070855f0536148c0178621003a4f8c0868079288a058a14dc0e1005a013c2bb83a3014d013e01783e307d2013c8c34267859e15da131c447269d07ce1d58576832b102440340bb8fe212ac36b81f2805b00b40708a490ac6288403c896713360b342bb402d805a5c84526846112cd00b6070802d1442157c05d85c3147502ee16d8a210ace167c13185c50b6e262c5288a4314aa533c4ee896702320f243bd813f036e099c51b83810932271c52686d901761f940ca4267836e0f2405e858510fe27ec1a1945c84c728842af8a3a83e7241c47b8838805b0df451f802d0146098c0f9898a84c72924121c55d147507ce08494aa839f01e44bc82cd134106ee03c896f059a2672051c0a3037654344c6855f038e261c302895108c2264a0ddca5501461cec51d40a38b8a262a016c0a301c215841998a3b01c200b40cb81bb0146) (q (ReplayFast.packedGroup 6 0x128c382833883030e3406e80090bc6179c1dc83a72e1a0edc2b283510e6655dc72484ad169d03762f08dd30302369406e818506760af473541858bc20ec206ec3c50bc2374c0c08da5071e03742f18e610b3e067c0d385e7030a3fd4a118372857b0f142f081811b4a374c2f28e590012167c1dc85131cda58846bf84730bc21f640d893ed1a461f5415e82b51cd20bc46214473834e0a14a8a43c58b3e142a19dc38f078a17942f08e590e820d443f79733067621e21b9c57b1fe506062f0818104db348c6e982bb1691060600487cf034e049c12294870a1103762f08dd30bc25c540c08da50bca39641e280dd071e09b473587410fde0cec43c83b107ad0cee2f085e31cc205043c185e71c8606c42eb886d12060dcc36b86dd047639a4a7e8d2284db1784b8a81811b4a037413684fb1cd909b62f085e31cc2179472c8081299e35fa0c0c0090f9e069c1c383b50766142206ec1ad0bc21f541a0833b068635fa004c5e30bca0604b7b85e101ba3984658859f0f9e1f1c2f387a90a2639b4136800928461e6c23941818b3e1f3c3e387a90a12144c0c084fd04db2b7c29e95650c9e001a0c0c7c70f9e167c3d485130a1212ac0cf81a709fa09b40c095650c3e204a136c7d90f8e07ac32787068013149c27f971b00123d8c1368f2a89ff11cc13e84fe8a4f3b747588ecb04d215ec3d044ff9e8a15ec7a644fd82120fe21d8c1bd16910526b988bb081bb167c3e787c70bc603743d4851e81bb03740a484ab09fa01e43ec87c70bc2179c1d884cb2a4e3f5227ec0dd0b3e069ca8a84fd00825abc03d44fd8b3e042425587d90f8e14fc76484570e190edeaf78e72874f37442d18dd8874331242d18c4082930d0425587d507420e9c2d08dcd06a20d3c729814918790e9e1a087d50bc637441a8834f1cca052462043a1868206b40cf957081bb0e9c255859f0666142406e83b717ae0e841a88bb087430e9c2558b8b17620e840e080dd0b3e0ccc28483b717ae1d042b287d90f8e57ec27f9576876f1f3c3ea88ed2c0a00941c68341176214dc5e043a789561f542f1815709fa16941db8333195e37441d385271cca581401283411c2a14de2b191048a4f15943a085e3195e1f643e3835106ca520c27fc67313810e161c281368957178c25584ff0b4a149a29ac3011e65144e2f085e30a3e398473685a71c9d12ae28984ab021213fc46885e30b42149e7318caf0592374227fc5e11cd2374c2f084fe8a3f147c2d685a11ccd147e72a85a31c99144e5c58bd505922ec2255c59f034e067c25581810a175c74284c5e10bc613de26b8e6d1cc216ac5e944d789fa2f642d18bd08957167c3e787c70f5213dc79185e10bc6179ca3b8e9909ae1b1c72484ab099e3c1a27bc4f70bc65c542f2848303d6187c551850489fb16942d88e6689ef178c2f394230b3e1f3c3e384f720be1ea42f185e72846178474c947709ae1b1c72484ab209113de27b85e10bc6179c2bd8e631cc2390465784ab09f6399c36384cf20d513ee2cf971c89ef167c3e787c720fa1ea42f085e30bce3a64a3b84d70d8e392425584cf20c1135e65785a3196d13061898f4c87f3120c77183011ddd0ce62558bd50b4a398a174c3390b5e0ba219ccbd10b422f32199c5e10bc6179c7208e430b4a2f2a18cc3b701b90c363e9872085630fe425f41d3872a4b0a09fc095026a586a088c64f09ad021e1a38318805716ac09f402980520c341998339053e065c0e881d30562021c15d84c1134a0ee450e873300562862043c2b1053e065c4bb896112aa0ad41d983b912a6257c4c0877d02222574043873312f9044614f838d032e0d0c16e811111c10ce627b83388983065c14982b709810ce6b78833889ef00a41998dbf100252bc14f402983a20754014855080d701ac73f425781321b0c12b44e78606470a065c0cb0061136e1c581b3053a539226cc0ad015604a209fc13f29de21eca2e44d78466514a0ccc5b70c020664ae344c98d0e181c342401d803a208a25fc01d2b5512de00e872c8533007414c449b803a17ca24cc01d097d101600e840482a300740a842df803a0b7a24ac01d1279121e00e88aa88ff0074aba446b803a2162234c01d10e9119e00e8746820700740814463803a54e2230c01d114d113600e8aa68863007481d4427803a40d220fc01d2a99104600e95ca87f30074a3f43ef803a53221f4c01d2969079e00e81e687cf00749d94129803a04a2018c01d00610f9600e8634853721f443c886710da0a6a1f1c79b0d9d00ee321803a81ff1d0c07f43df876a556a1eac04707a90f663c48b9087a700fc57043b19cee2ab2172c63305c90df601f85f486df17841ef414d829a13ea1b5c44b0dd50d9e00e8293032e534a050c0a112c50d961a88d36869b0f2481742e58ea20b921a2c38f161d0aae34e9712853f065c155829e8667065c1a282bb06650d165d0819686670afc50b42b1832e0aae15782b112c10a7e14f82ab032e0aec4aa431f9002540218ec80111210aae14f89a4810f075c0e98359010d065e0cb89c505560ccc1c884ce832f271418f819706de0d94256839112f5065e18f89c5068a075c0e981d52c3a51b415187d30daa1f344bd80b9034606a4376838b0fe225840cb82c912a9065e4b081c112be25742ec834d063a0dac4c0819706862b3c2d185ad06cd) (ReplayFast.packedGroup 6 0x2fc05d80bf03da06c43ec82a90012014400287c70bc217943ea823117860294085876d000e1c1c10c8295181630346048c070df6159484740bf800a250c0044007800a002408880070f8e17943ea85e31f323e0cb7b8231178614ec085876d0432052205dc0050012044453c821c8013001405f800902663c4a004c0c1017e02ec00285e701fa0fe40c28ee30bda14349f9810d1dfe3b9c02d865d030214ec77e8009007e5584af841819d9217b2060c005026602fc78985e7030a17b42a193f31dfd02fe05d85e701f213040d380c127e63b2429d80bf0a863a6a05fc0bb0982143c2f085e50bce39d474180091c4a116c5ae819e801317942f08e830bce39d4028838d017e00242528acf1bd1030606087d90f8e0604251870d00f217842f3939c830317842f380792e1213440cf40c189061f1c3ea876d031a06c43ec82a90302069c07c80bb0bc2179406083290a76115c3868162834f0c4c7a9419f86263d1a0c6c051000a1f740d8832a8303120c02880050fba06c41088181001a01841534051833e014479b83130319067e028830f062203f4771410d845a19946db40fd8266001205dc00908b2135483c818480a32f0c2bf831101763afc07e8f87039a014207ec04b000a1f640d88283277a51a430e822505522252028cbc30afe0c4408685e30bca001408880512dee2f0c2bf83111fea146438983e1021608c40f4944d1fda186c07e972b1fe102ee2f185e5000a044402896f7178615fc1888ff50a321c4c1f0810b0c760bd405d8f87039a043447e8885046207a47f68f7f200504363599002817700145e1857f062202ec4a18fec8177178c2f2800502220144b7b8bc30afe0c44b8d8ff31fea042c31d8e871112511c118948904ba50448014051800e3ea41888eee800b02fc0028fc9061e0c441784005817e001c7d2800908b202ec79983131de603a40bd80051f9e14cc0284005817e02ec799803f021a1e640e48f851fce1acc12f8005036206b40cf81a70bce1d249f993cb1fa1043605f80bb021a3cca0e4c0bf01763ccc1898ef3000e3e941ba8ed90c4e1f540d695b3067a002422c817b01d200143ec83bb0086018411784312a3902ee5e18005817e178c2f280071f4a5bdc7eb810b017600140e48f330afe51bc28c8ebb05ee3e147f380bf0c760bd42f185e5000e3e94b7b8fd70e260f840f1888512123dfc7e7805303d2100c10884330e321a0a17bc28106ea0ef20e4c005017e04362f1800908b2178418986751de5001605f810b0c760bd42f185e5000e3e94b7b8fd70e260f842f387991fce04347e7851505ee3ccc0e48313000a3aec38c94230e7a3f4c37b892485ef02fc2f185e5000e3e94b7b8fd7021a3f3c28a8fe70176042c17a871307c251bc75d8f7f110a078c7c2828106ea4ef400b80190635043605f8fe70f3202ec085863b05ea178c2f280071f4a5bdc7eb871307c204341898f3315be09741408f850df6078c359964c821b002422c94e91de502ee3ea87c70ede02fc0038fa50012116417b80bb1e66194c18980471de603a40bd810c81773f9c3cc861d021618ec17a85e30bca5bdc7eb871307c215fc32885191f9e0c6428c80df0c760bd438983e11d4217842eb85e30bce11c47e986b12806221444488bf11fa511c2148a351312293c52286c90b021d7405d4319801211647f385e30bce17240be8ebb08e23dfc7e98a390dee221217bc61d017e178c2f280071f4a5bdc7eb800908b20bdc2bf86510a320c640be80bf1d763f3c7f3810b0c760bd43ea87c70ede178c2f280071f4a5bdc7eb871307c2179c2388fd31ffe1ac4446883714a61ccc52743198bc6002422c85e10ba10bde05f800908b217842f18f3306263bcc0bd85cf0a66194a178cf33178615fa003c30305b6001c1fc821d978617b2003c0bf000e0c040998bc31e65001e05f8007026614d20c6cef7017e04cc7e440c18bc217940a480c10962318205fc0bf17860d040d680bf000e0cea05fc339068202fc1a783530faa1f1c00484590ee20c6483c8211035a17946078df9067a07b410e8f4d0a862f6a05fc3390012116418483051e6e05ec1998bdb20f23d3417880e906821f1c2f287d506321dc42a18765031a316c2998f3d086e02fa178c2f705e10cce1998341035a0cee0cf813686730c241858ee286670c6417b800908b241e419983091e9a3cbc28683050eca03a479b817b0672010c79e810d8a66043219cc5e727e63d0421b82bd112e51f2199c2f70612042c3b480f9000a002422c907906821f540d681ed067a3d347588f2f0a1a05e4074939105da5c3c3138f3d2e5611148048f410b7651f218cc3091ea50bc61848f2e8223044400341db83b611e215ec543100906162f185e507f25bdc2608f0c8303086408541498bc217940608c5281bb159c74140098b3e1f3c3e380090f5e002406e859f033e069c2f184d72b7e144a004c0dd0012178c0a483c507660ee41d385132e1a07040c08e671b4658846be81ad033e04241ad8136830300241e283b90a2606b40cf8181068255c20c0c0dd0b4600241e283b9071a178c1d3970d03821fd41d98dab0f0606046c2814907ae21e4436891905b6533a0c0c74506860b740c783d682930e3406e85e10bc606040a4871101ba070418c83330fb21f1c2f185650e820d44afd95770ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c741f6420b8dca082a197c3cd021509be7c9847d04dd03961f3803101ca04da12fc25f087611048f842f1a40247d2163c6610eb10b0612e83a91b1e0e746ec41cf89ae073a159ce1d0e66386a157c30907f9099618b952c847b06a428e414583520cbc154406780ce0e5a05bc04100f502a6ae093f480cf05141578067045e5712033c0a9056602dc0a286a100ce0bc42668856815309740548145055e02dc1ae822f299a01041ad40b780ce09741328421038e08f41578029028a02dc11682a903520314064963308221cdc46840b78582019c12e8421028a02dc9d58765199d0b0613281c704ba08f41578029028a02a475a88472c6601cc1f3426584ba08f41578067028a0b04119822d0552066c0d480c501920b1c210826500ce00a40a2825d275658cc2b5841111a10b1e157825d047a0514160822d055203140d4819b0152211cb1942c185660abc0338145058208bc03c95c505e10b06033826504ba1084159823d055e00a40a2809d045e010403c82a92b8a0a9449584f5017213449ce93e90582328441842b384ba02dc0a242af8566019e0a2823704ba02dc157822f27ea0314ac18ccf0d3e571434680670352066c34e823d002a00a49d580732c660fbc1b3849b01d25aeca598ca1058e256204fc09f0ba114f6a5c95fc89cf06cc29d4275879a04440a4827488cb1f5c0d58558875b1e3c1c5425fa3f210d4901425384be094a1adc84709cd05160a282ae864337243998dc680d701ac21742438f4a0c820a2c145075a53f4062824304ba560ca4490aa841b0c5c088406580ca083200ac01f002905161d6835b29b220043fe87c304860974a44800302890e5e12e8396828b55cc0a293aa872f11941cb43ad84860eb2233c7f70359065e3728293032e0f443fe8467022103ee5c380fb18391426001845c86630cc408844f9a3b6475c23e91d884ef1fe41de424384ee1e7c13b824328da07ec0ff94fd00ca06a4149819701520974548801d078509d63c783e4848709dc3cf8274802b005412144978bfa1d4c1f24489844e571438494d91002552a13ac25d01520ef41e1807304ea571403c889f04ed106e20d849728a10dfe2568dca86f31ccc71b433b9002131c386404b80964e62190c7a702210c5e3aa875107c90986149819707a2093c1bc826085e313449ce832085931afc0884265a4f60b2413242cb901e5aea13ac293032e0a7412782f084cb0b2c594425f86f2042a054c0a904be0974a4440a984be097405b82650152097c1188275060a0cea132c25d04be02dc12f831704ca1c24a6c8801044e0b0eae284ca84f3357c1a38dc684cb0994054825d04be2b7c1bf8317008a089c9de95c50c3642bc284892b0872122413c934884cb02a4161830504e902a612f825d03d6187432780a909f2292c16191b10a6e0c141328763278114de3908c7689f3097412f81eb0152012c27c4509a66209e4874437fa64e09e4873433b84be0c5c284837f067514d604880ce867714d413c934906764c9a29ad0ef21ce111487645138072144a28cc7c90fb61c1a25ec4bd264a10fc98f44bd886e111499744898a3243ba18bc25f04ba01e4a4442c38462097a132d28d04ca4d22160c2a9097e06a4048952104b109de24482c70596375213ac2c104ee09d487242af855e0b1cb8c42c1a1ae09e4973427182be1732130c3e70215097e138835b04bd090e01084948307068c0cd8182828b051416382c3185230b42b28c26828b09740a282430582239a12fc25f04c20c5a244cb4b05922c7a1fec30b224509ce031806d091109c612f905084df0ff425e425f84de09cc12f928f04e20d6c8784527862645521cbc397156914668e990e685cf0b9c1f242f187ce0bc228ac4a1099d09861308277237d144e31e90648a1f04d409781c88a1b04d4097810a8a1701e415642af963e0abc572413f812204fa284d639058e0abc57144ff839202ca27ec47f021513ee074803089cf00a405784db87ce2092260c7c30fa61c2a258cd5516ee159c49f44ab869635da15acae3163a0ad45594215a7a2085433086a8894b04443d4860e892f0c4c20d430785fe0c1c95b4483a4de084c90d43c581de00c20a7c14f029600c20b3c049025a04c40e483c50162059c0c644798cd24daa091c12301ed11ce39f87c32a9e59c2238c7ed037e1b2a22cc62b09ce4472214c24f029e55549f643f986ea515a1e2c0290392012420f80b082c3177c1e4856702320584a9843b7838e0eae0908136874f18ec9dd437f84ba2b7a1b9c65100a623921adc04104ba4e6219dc445268d0ce6a59875f0a010cce32394dc86570c047d3431b8686238218cc0cd1f5d0bde04a810a82a7054c1c483870da65cd42da4005800a136a035c00500d504fe002813e85eb001424b42f1800a162a00ec0050039094e0028252854f00141bf421d800a156a0f1c00511d1040e0028102839300147bc41b3800a299a0d8c00529fd06b60028aa8834f0014a02419f800a1c72077c00501dd063600294bc830b00144524181800a52420a4c0050f25039600280e4822300143ef410b800a06ca07ec6270e360cfcb9c951c81830184117951a817f0eac56740bb8ec217ba028c615289d00362b18e8480130a0ca3440078e26078a002c0070012014400287d9036208c45e180a5101a00349f68ad0800f) (ReplayFast.packedGroup 6 0x1a0e0338ac88ce307ecae243ed8c7a0fb2095c12b275a19c2032d4fd00ca0a92293c135013a3bb4293468198320fba305c6f116910936013824d04b517563e1860a86ef0ddc2b28a00813f027c2ea41238b56048c2d444f3815a02ac23f8031024713cc0914095812a1042256c4ad0aca38fa005c219001517969578308870f1e3c1c344fb8b7e179214cc0290531075e0eb84fa800b0f3400242c78d7a0b1a0a9c79502a5008e764802289eb20ac27a467f9bee2c7a293c12f00ea13fa185c07105bd0c262938309060a0c2c88e45278a4e0c3c188911a8cef578c03a8071006119d608f94a48ce319c41878311224d19c68b5831323d119b65a78dd905a639c2334c0611069112e22584d288ef009c07b84f108ed18861698bb08a2b07f4218444b889614522e6c41b0b9a0ca225ec62106bd022625e8089264514d65988db905a638621e2c029027e14d41e24267ab8a099a332c3d102c5127e063849e82a305442ce4623848e18ba133c62304cd123e0318451091d19869eb81c908fe4f1232ac45109a519265c98b7e8c6b06743004405880a55ca319ca990c630b445dd4529853e59f404c85288ad72bbc6aa856b130518be1b382a28c5318a41888303257918a68a882fd22d500ae71a8bc9005638ea313c2d31b99188e36994808c33188c30c8b3b059e2c72312d4fb153e088a311cab318420b4c61b4621862e182230cc2d1059a371230bc1a3033605fa30ac36727d9184e1e680ca868b14bca3a40cb8e4e2eb41a240c7818e032a308cbb10732363a307ce1f27423862305c7c50ce11826438835e8c0f15b42af8e948c0b1d8492d45fd8ec23ff2019c789006514f601096c0875f0ebc1d2838f1b69037606e839e85f314f417c412b8bfa0bf409545fda57a0c048f440ed81da0bb206ec00d01b917de0b9816b05e917ae2f586cc81c7038c384459d893216721a3c34706a20d0c6c343479aca0d1c6f740e381c6132a0f3c1e70f5517d66c483431bf10d2e636834b18d10bde18b93d0821f043c6eb409181220bda164d4731969094eb708252820f2d3c5a18b0d15f62d140838b4681370b2404d45f380ce58c22f7cb311b720aec686437786ee2ca22f6c0392d5917aea2483f08a8b151461145e786ce042a160c2c1276117962788ea28bc3072405842b5856a17822f1c6e50b550eb601485a929f90e1e1d68285070d178637f8ab28bbf1b9425f45818b0230fc0df842a8313062430040b582f202d2035c66300d50cf618b833c874f4f7c1d342098cca08222a9c63d0c864c72034d401275e154c2aa866d00d1149e29391d48baf42a40ae91148b472cfc6ec455b871e0e946d5407780ee156a017c02f062626ea17fd2db231a0bfc90d40e78a42039a22ccdc91b86168c6e043af9b2a0e6c703437796f60e5458a432d865a0ddc08541b58f2211620b8c1711bb20ebc5d84171874606d20b4c17102d2042a2e7c94b27ea0ab22e6cbc5043e086444c443d8426498a1bdc43d08350cbe2ae83be85df4ed4177837b051d03b607880ed065e0baa164c6bb059112be2579421169612b472241398c7e5b3a074c0e90271027e04f853a8b8f157417745bdae7e16f4979843725f916f621f844525d116e63a5821f04264932106c3cf041916d6a4591868b5309242d445b393f24d8a257cb491c8612bc73445af909233122d5c203086116a610283e488c70c5c23145a78a7e14ec2db8504873b141c1ce45a580ce234a2cdc63d0b35168649b93c92c9d166e78e83f28b2f32dc6588b8b0d3232122cac65906b5164692c821926c50b7e14f82de8207070c0814471896611c207ec72301f912feb0e84be890f019c33b42998c3a0a621c8c391090d0b1603382c48a93019c7b344278052109a16cc06705b10b5603382d488431524210404b8506012a214c0c50851163622794f88b1712bca8443d380ce0f4a270c4530e9d05363c6814c830307b40c0427d84fa13822c3c0d510a11536033854c8b0b2c7c1bf8dd28b033ab46214529806209360a5824c81cf14a429280e68a534d8429491748927124c6eb4095812202540d3457f93d215fc61242af855e58522bfcab9057630122bdd2eb0a56456215ac2b5056e0b3467c4577859a36e22b8c733189114f618782fd239d0d4e29e86a8869f0d4c1a8834f188d0d4e61183531bad158e146825b0abb0a341ba82908ab737c41d78bb48aa317542e8858d0a75118e4ab846284f309e41a1895a821f0d44087454b84960e2a21dcc432aee308a126c29f049a0e22179cdd705e31ccc6ec425f85e2097c90782f325a9097e12f82f325a210d496442f188760bc417992c7086e4b3a21dc25f088210ec17992c48a93085c10340dd81ba3a222a3c7fd0ee1108621082068a8b0e94624421d82420874ab944f5a46a0864972421d8fae087226bca9b08350de61bc8e3885cf027428c8ec71dd9093612682e7070d0d161a28612858f18b436082c7022104a6094855689a30a7c23494a6801b15a42b7800c892f11ac0884479892e044221ecbdd086e2a52210c2131e611056775835e881b1e2ca5343fd8f9a1eba1c0c38107850606103818082931894316875902910ea63b0835a873b14048c3439782a21052174c2e91cc2393c2d48bd284c711e4131840d269a10f49b142638c3210ec131421d843a2a5c1f2435b8c7a)) (q (ReplayFast.packedGroup 6 0xf440cc889b036601a20b2c1651aa909f6295833284f3110c417413980ce04e441742659eda223c42283d28497114ca7b40518c8a019c02883d284870d2c34141e18f0209f441e860d2d1505ce0428fe32ada55720b5d4d904b501ae1dc87b102d605cc0bc80ab015a01ac14f83e72c6501ae035841c82d72f0cb66406b87720a7c0358461294d01aea86806b099655fc5e1824280d707841dc806b0c9e08d40b588c50c2d05ae1dc86e3049601ac0b5864f0ff2108c3548a930cc6128452d9415051d05ae3278721289901ae1dc82910772529c0f0824b0b9253cc04e8eed02e605ac05586e307720a7c3c587870b1e099408584a109b201aa132c0cd2d1107861dc829f0f62529c0bc846b03c1090e06087f90772090c268823706be09941e781c3023e04cca5483c502160a9c3e594a684cb0ee4b9e424387720a7c12582430521092e1dc87b0848705e405680ab09b500de01b96590829079eb24956d09750786a758290838b04b4081419f8c3e186c29e96bc800f0f840034199ab8a282a0c2c4c527f105f62a6853682db17fc30088010999054e0b696ba82a31a7c19d41498072388caae40dd851a228c12583be813707bc0fb823e80bf1f141fe401f803e005c13f404f8a9a1854156402f8b6e13a40cc86010f96542a006c23701ba1a7c34e800d29e620040e3860100521a5434686f3046a00bc02783e50d56017c0bd812d045e01cc5ab8337013607bc0338521068e3f942f68eb881371d640a482c7030a0a341e0405f8d2a00a434683e50d3a04dc0d081a90356046c02f811f00e600c43ac82c70135013e34f869d001a0c7c06e8801038e1804380804f036606acb19807329c5013e34f869d001a0c7ca7980dd1002071c30087010d2a013c3eb87d1035658cc039817b16ae1c92027c62d0052067c13281511ca6013c13c855f0be905464ac81511c22159c72541518ac2013c2b684aa805f1a7c34e800d063e53cc11a80dd071a20040e3860112b21c0400d81c500521a54346809d03c205f4142965d02a60f94a0d81e71dda04dc0d9819f034206a408f822f00e6461c0a88387119e0aa4121873f05ce1fbc1bd802f1c4e35d46878d9f052e33a2173c37b1c55079e00681c7100218040be96a31201054e0be96a312025a8c316948b013a00a477681370342047c580859d0eb206142e940dd8d3e1a7400694f3038e200401486950d1a054c1f282e7046a03740f3809d011a0ddc7768137023e0b1a173c69500521a340a983e50d3a1a7c006880104660d5c06e81e7011a0b1c1bb82e682a708dc0a941e78516079a0a9c0290d3a1a7c00688010d1a0c7c34a862d038e1804380801b046a054c06e81790611079e03389a682a7079c2e98153093208342f240dd80ce0a444d3400d81ba0e7c0068606882b00dc9d24403840e3e747ba905687d30064010807a878b017406743af972e2a7415d8bb08737139c2d34377a85e50c4a814369acfa1282198d5c50dde0cc219fc89d137d0c2e288840284d709ac29c42f58ff61eaa0f5c34f087503ce35980f283cb456497585172611076e323943a839f226c31241758c8e18ec320936681e71904778409781e6025c2c981da82db5bbc857875328e9049e30f840282471574b52856281fb0c0c8e840ef988e159c61f40e9839e56f471885671d2e120474740a9826603bc0748ad301521fe429d80290e121c2c13d868b0d261b7c0609735097903a634d96d8815302a41af8eeb01de114c38440a981d203bc093835f023e14ec29f8709098221dc34582ad01fa0f0c1de816d02ea16fcb7b8005015103f60f281b52dee515cb9a82512dd903a61af811f0a7614fc07780290e12130443b868b0d2607ac3e2830b01fa2f0c03a81350b5603a4079860902460014b17828c81fb03bc2608709023e0f3c29d8029178601c403a80c1026a03f4229833f276a03a4a2b855d093e0bd2185c02901de14ec1af811f03d61f14384869309825c8429f830b2aae080ca2b860906d20a4414585a909de13cc2e8436981de2f0c384430b81de1c241e7853b17860a2c22987090d261a2c43b807100ea04d41e2852906d107ae384869306be1c2c13d80fd07d1049e349812681df03bc0f5845b0ff2121a0f5c53b01de168c1bb830b15460ebc282861f03d6149a185c53f098e0ddc2e885a30a7603bc01483af2dee0e6c22d81c30b462334b0580790c1201c403a812f06be0814185847f000a0ef21d7c07908a210521cdc0ef0a150dde29f853b01de131c2df850b07a2179a093d4890ca503be077845b0b4614ec09294570ff2582c38388bd04161822077c45b0b4614fc2cf853b0986131c2518341119a1464342809d0aa202ac056816b02fa05cc2fb86e529b2049c7e084310fc2515c27680ef017218a41bb8493159e03645a44377875e160c1cd838f06ee2c621cdcb0907362cba2fbc53f00520f9c03885f68aa31a1429f85510dca3ad49e24551898e154403c965d0a32168c261835f023e04d417a46858b4614fc2cf84c709460d04342807908a201d41af8eeb06160e343438493159e055462146878b46131c25183410876055496182f28d0b168c29d853f098e276403c835f09be01d42f145a38d361a122adc55b0b45179e09a812f00ea15444ec85e68d0b582c012430b83860c2a094c02709da04a2165ceeb0595) (q (ReplayFast.packedGroup 6 0x7247968f5f1e861c5435893c7101640ac23d840b27e63cfa0e4c06703e607da01bc7d1079a1f6c3e487d707a212943d48f5502ae0ef401b828d2cfa414a0dac7db0f9206d47ac8707039207461188fc283930f3c1e88fdf2c8205920dac1b52d563ec20dac1b51eb20c4c78c41b583de06d401c8067040e0f340e4828121363e7432186a710aa4f7440d89152c9258dc25d41c9835606741c241b580ce081c1e683d11d563b547de801f1dea3bb47ce8287052a095463541b3a87e0afc10041a186263c7a0bcc0a517864d9c94c8231026645ec001935126ca10fc3b0817924ba086414a83a72ab105e6118817906064b320cfc4cb0152133a0c4c6b3288e2b6a065c6390195061626f841d048a1b94123827f063e04aa0bbc2cd161905ae26f93f50839059e379841c82a74594369913e82a3019c2248bec8257005403d41299c3a0cfc70d40eb88ae14b4b5d8153091e059c24880eb0895049e321944e824718f4ba14019803204a2071c7fb01c50476228817682131b940a840f78c8617aa078c0f105dd03b60ea85a881c71e245b440dd8b6e527a06cc30d055502ee03587f901c502ae1e487e30e861efa04dd4a70ff210343c3816a812b042426d409186ba1dca015c8cd2c160dbc38486e5002a0f440149629099600ac04a94fa805700ac328861f0e12024404d9417092203b40da409bac1655cc0da812b101e026c055831322d2458c05d916e815747b48f280bb23cd026e1878311224a448405d9128812304d4184402b8e12115cb05802b033604d40e181c7099658a423786e30c36187c38387f907860efca95820f0cd216341f4957305da1732015c0470e12115c28c88cd005200ac0d081a9025e047408d83e70362024406c80ed0a9602ac1df87f908da026a055c04700520f9c090811d0352115c0558e9d0b8a132c37180dc81db011c22b812701d90376023845701560ecc265846f06160da414640d995be5bf410740918dca536430a843104c209da015c70908ae582c466813706be08ac015836f058500ae09b835f00de08c41a0838d008e1c2422b84a30a32582c466802901ba061437196290e0e186c30e861f0fc21fe40c4802b013a07242f0803102d20ecc27d812901721244175841b09ae06cc1bc80d908b2160a015c28d012200c4091825b28b204a40a7842f01ee135429684f109ee0bfc5e284d70ec200ac190418984a613fc85586830e662b5a0c2c70908ae132a06ec519005220040c280e1112217841df83c3029e03741e2810a8303155c2aa866b085905260a487f30fd239c20a4cdd50fca376201ac5070b69004601a83f1111e209c0088148820300d4271815d002300440804179833e51320bbc48b215d059e014804700c60c2c2488121038e1982065c6f908fa3f1406589168117022c5a740eb8a5a5832074c03f0c7e019c10f909f2ac65d0a065c65911264f3c45a84130cfa159425c40b3856a011400783e9016502d615a80b38bbe1862053c801014d026e11c8181041d022e69482bb1bb101f600f8166809359b4b39808a803f02741e887d70fb60f343e881ab003e0124755809b01d208fc0e896b5016603ac03e8b0b016a05dc17a86c50a5e058c39281f10312155c0ef83e509623554065868f0bf902d605a807c82ef1f441e882f50c921cec4c1407d80fa026a075c19d01361f240bc860081d303ac0ec80e881d702740248eab068e07c402481ef0a4206743e4809b0c021c3c12e804903de0764046837d10764f7477a8177003e1f6c0d787d707a21234219844516161334b2e84030942260c1a2963e813707c404e8049049602cc11f82070426019c04d81ef003e06ac3eb82e12c5a03ac2908557091a10cc220843706750b8604d801f03561f5c1e882330aae14bc2b5424b8136007c0d587d707a203a407581f10aae0624119caef16ee15946aa4189ac7658b41198ad481d703ac17040e98092027411f8eab061e0caa04dc09b02ee1f443ed87c90fae129204dc09b01d201240c441f38a4207c20c4c09d1d560be204dc04903de0f4400f809b013a03a411f87c90fa21eb40338aef0c9216b40fb40e9813a0124755801f0fa21f241e880b30f5a19240c480e92cd906267dc82fd1ff103a61e683d12ce617a43cd9000816702740248eab050e0d1a04dc211003e1992046c133084101f63e486348093007c1e8816300f21f240ce818900fa012420081f103561f443ed87c9034a1f5c29885330aae1ea42cc81090c2612940748ff880fb1f243eb876d0c9a1a849fd401f8fb61f2438381330fb61f2403e870b03e20124b1d824b003e116c23283770652532c210407d846a023410887db0f92012404e80670e1611540f7823f03b60df441d883f016602d49ee9447011e026c03e408d842208d412e87db0f920274385845503de08fc0ed837d107620fc9ee944703e601f42cf809a80fb1bcc103807d289e4254a18808d1eea3e8203ec20720b6414ca18807d011a3e4414a8f6883e707ccb3f81770515026e04e823f03de0df441f94470de60f8cb3b809a86f71f6c3e483d106971c1c0b143479ed606940bb8380867713842699030827700e409d433785961402199c35d046a1dca18fc1c3005219da173c5d723310b1e1f48502854f000c7754297aafa251a13fc61107460e3c5d341b3967a2cd42b28b3880d3) (ReplayFast.packedGroup 6 0x223c9ee881d2d060adc168820104824994939860d08720ea201dd225245a44ac9138a290df610e432c852b06b5002e01c92751efe223c40e96832d9648ac9338281290a0dd41819232800319cc00091610076115caef800b22c645ac21f8761007e14b48b485431c360ffc709403fa2e245b43cd8128801745c437d801f0002458401d944b2bbe115c30d965122d61d84339858d012208441b591710016447432281e1214603ac8b687b10cad00ee8b891670df200048b0804722d6111c01d80630b1a113c1858211080215042838761099216ec2ba403ba2ce45ac22391710df2002c88e864522c61964b6991710df2002c88e8645121a511c01d817b227d00ee48493e500024584023800b223a087c32c8447001644748b8805721464e6412e8139019601fc9e9400b800245840b9800b22ce003e000846d22c1002e00091610ca25134000916106e608c48aa800f225e086433984a30e1245c437d863900ce00048b0865100a60a7c26e8909122624349ee93bf10c2511c0058fc5227e459404c86c308c600048b08adf0506428c06a96c705b1003e0009161044e07a2000c03b22de45c401f916700024474221881880030004113800f007600fc1f58508807f0304000803f001e10cc01d916f015e0fb2060c3eb0cf102be05790a3007645bc8b886fb00ce000401f82270c862224a2396b1001244fa057c03b22de45c437d8001007e089c02289bd22c61964007916b0866190c4108887279e5b4a01fc03f223901863219691126d00fe01d916f000245c403386fb043e03a41be9163107e19bc08e9447024e459201dc001045e00ec001817f22c500ee000822f007e00ec0019162807f0004117806108b623e4007829102a100ee203800101820a4c8b891672baa00fc851814f0076054a01fc001045e08a40608061053e010401f812304163ad4057810d101a18ac88e40af823e007411e82e5075a02ba091c001045e107201fc0010c9e4474315810d061100068979171007e45bc37d865b0246458c000911d07a6014441d883d22ca4f749df93cf001609e489f965722cd00068b8803f22de1bec89782190c86000489f814b09ba24249ee93bf00150006897803f22de051c000414b807e05aa000c65b22e21bec10c864309ba144c46b8909121a428c00093bf288e313c2a482930d562252091d1710df60864033843900b6052c09182951212243489f93e5288e24a4093807f88f601fa01fd12f007e08dc8b5800322c605945e1911c82cb10dc132407f8da6459201fd12f22aa085c5e1911d07a620ec9df819d00fe447401f83d3108622348b1816522d610dc2f74165a2e210cca30407fa25e455410b8bc3223a0f4c41d93bf033a45c427080030cc61d7c0be8295227e059403f82c504ae01448b2417d800645540be81658d2a1a5c0b2417d8cc64554001806700fe05f4121407fa23a45c41458291114601fc0d086c322ca0144379804883430a7c1f2825b0f1e09320ced12f05265714aac93f322c505fe21b916a82f709a4b5841739d9245ba0b5c14722dd053e033858682970a840914147888a45aa09dc2450706068c14b404d803e01342f0408d80de01cc0a74085853e091421483890512052c0ee803103fa18ba01bd3c50521008e3729042803f02143ed87c907a20d2c00f802307a20d7403c81f10bde14644da401f8046007c3e4819d0fae0f44042803706ba01e40f885ef0a323554258856f28ea59bc5774037810a0dea011c01f1d9200dc00f8ec9003e051c3e4808d040e07b40d587d70eea008c2ac813a828f2b7c00f413b83e2007c32887db0f9206741e88ec928961c1c3878232811b2f0c0e840859d92007a01bc20703da1f6c3e483d104720d2a00fc03707a2007c03c85ee803f1abc00f4037803e19cc1bd401f83de00dc042808d1f3a007c76a83d1079a59f482b8ffd00ce426c09d879902e6055c13f413b806e02341e6855b1ff902360a3808d0276007e04e801f0d4504ee148820703da06bc11a816a811b051c0468bc30511023604e801f17863bb2042c08d010a2f0c84d408d811a08ec01b820707a23bb4033809d05122e32046c207052a019c1e88c71006e007c11d828e810b08ec01b87d10f9205ec00f828f00ce02143d58037040e0f341e8829518da31ac63d83950275021601b823b02f6007c033828f03de081c1e683d1011a0a5463580851d563af41b18eb6810b0f341e88207052a31ac6368643007202140d08f35072a079a0bdc23b006e07bc0ce81a502f60a2c7768067013a05fc5c581a1840e0f341e882950d4e31b463593dd072620ec1e98f3482f708ec01b820717863ff478c829502f6027475582fb1f7905ee0338037079a06740d283d1051e05fc6368c6b17160e4c09dc13b1ff900de0da803717860f4402483d109be1bcc1e883cd028e3bb404e828d2cfa07bc01c8067042205ec0fb87291ebd05ee1038fc7034201442958f00828f0f442f9413b87a208d41564037806e06d2042c64b00724e9441f944710764f740d98146806f2f0c033801f2d5607bc3e883cd0fb61f243eb83d1011a00dc2cf81db0f5212941de8157051a59f40bd81f10a3607dc09d80851e8500de00f96ab006e05ee75b83011d5d00de0f78039011a019cb55801f07b6081c0e583cd07a2076c01b817b07760efc14687992cfa)))) (q (q (ReplayFast.packedGroup 6 0x1c0998943178900f61ba80fc8077007c003813f0cce0004099800b004a04d403385b90522057412c94d717150096108917903d25cb2005c007026600041f5800b0a4216ca005c211000e04cc0008003001644e48bf918f2e5a197402d8437232200948528821110a22249ee93e5277e511c35382bd2286462c052916f11860bf415c915303f20c544074025803e000410880070266002cb96918f000645fc21b9191008a44e432e81cb07d600941ed80290a1e53d4004803d22de450c03886b305fa00c48a980f523161c4cb4982bc801708440008067001600ecac2938b29ea002432f92a90f3a03ca01dc00b07d608440008003007610dc00794f50622022201dc01f0016001c287804107d60094014803b007b0104108804e802315dc598400b800e0fac012803d0422002cac280030002003c21b83f3111e2074413888527ca4f743338067121604042dc801100730c4c8d44011886e084c35382bd237a485c18183f923a1002e01e800707d600941088135026600040018045101a522430f803f07e622149ee800b24e24e2c88786a706224aa4052865e8017007c00383eb004a00f41088003000204cc09a80452912203430f803f07e622149f2804b059603c4286818d036202e422e800b218e440415e841700ae4432005c2db07d6009401e83f3111e20744138885277e4f9410883410006019c008810102b60564005927526f2013432e805b100a4ab41a6829503f1002e1f58025007a0fcc44293e527ba019c1088039249a002c05282b7040248aa01cc0030596203430f86a7009a00e415e8417254a015e23d80f5066e169c0cf404d803e011401480a5027e4cbc01882bd01ea4d02025c3eb004a00f41f9888527ba0c0c96f90d324661a9c1889279014a4b0201fc01f086606c407892dd086e0c0c9694039a4c64de4353929c804b18dc406840e801f10f4902400784221a940f480010422000c00780070b7a00041088003042e496c0129262801f4c7410b9274800f084435281752912001c0008067001e085c92d90c700720fc4442888f27ba207401f82812456080415b9682807f0c14926400f84221a940ba9489000e0004979924121c600e41f8888511124f74a2386a7250e0a0427a81671185001e352800100ce01f4007821725e64c742a9804b250e0a54003800f042e1a9410880030b7a02ca003d15f25e600f42198061260e001c98c400f84220004001924124b6498c0078025886e1caa007c0010d4a084492080b30e561a9403e913924b600f493a86432482019c291800724ce5bac16882b900c21dcc915876505062b62003c523007d0006108800300ce088410f821900020094003800f0d4a42fc03e80b3248644b437d863903d248dc01e85232dd648ec01fc08f007d003e007804c809f0fa405a400f8432087c00786fb2355013600f82110432000410f800f2152143c001919d044200940038067009e013422b91a112161c24065919f01a6058a02ac54d054a0ab2026c04f003e084410c8001043e003c854804100f601740999115025e04d4026816900a70c442dc404f803e084410c8001043e003c854850f0266445409a8003044200940038067128a00f4291804f12765bac8d5404f803e18f4291803d07e622149f28041233a196401f807b03620154494841908f615042a18097234500fe0208029007701c401880db007d003e10881330006088410f8219004a001c00081e9001e432486190a1218214943b086fb0cb200f42cd400f803e08440f481330006088410f8219004a001c28794f5001200ec00791310622491201dc2190df6013a007c175008a000c01d80db07d21174007804fa49e0c4489d400f80ce013c007913322561d843ce86590d6635b433e404f8a4600fe0dd8157278900ee01480310c5e01c42f740258002086403382112b0a0094068813303d252248629273226e1644141828704fa1bec914924b03122222012c21100060092000c219043e088410880030002001c012c219043e08448d29261087207a492c4007887e11148ce923912864942000c007013a086410f8211000600fc01282e703d252dc000815d226244ec89985210ec21bec2ca4001a48a493c92380010df600ea01fc2190442084400181330d4a490c91c923f01661bec31c86590ee61d8433e857d12221c244468457104248da012c04f000e027410c822100ce084401f8025246a02cc038805700a62e2a02bc1c305bd014e0c2828e804b007c108809d000e00fc00181e929120a3c09f80b3063e014cb0580a92ae60094304839d1799014e0298aa5059e18ca029c2cd0c6100fe0338291007d013e003809d0432087c108800300ce010c0228047222a0b9cac2919d081e251421f8523002100fe5c586170b9d001e04e8219043e08841088003000e465c4859585233a04cc37d8639087e196488a803b128a011c29287610cfa244446d947d0606468c8ca872301ea171c1fc804e8077196421f85230751001e10c82210422000c0338007248648e437d803b24460a04a44403b8d661bd491b8039087203da003c2110432000c0528133101a07a431b803b039a00fc0bc925924a21bec359860507ba196421f867d12124f7447e800728f61c5492b836128ae48ba01fc80d0c6e08440f481330432000ca6380390106086403383f5110a) (ReplayFast.packedGroup 6 0x160462140138012571437282a50da60014379800f02aa009430584ad0025009600495c5247e4c1497d930b04de0b341bf40218012571437282a50da6169412293f5018a0a6400d87f90f86001400780290682000c03a8133101a55cc24a802107ca0534012815500023b2405485cb0a3e035c0738482804b308c6218c3f183a31241d0856503a5008634585d480370024372870708b609ea009c005001e1d6c249860b037a0b34621842b187d00160048801000a131c13d40058036002440086e5001e1d6c00287070256010c114835f00124fd40d494a4800b0fa400485a50bc600140218674800b007c00486e5100200141b081e3001e1d6c3838a0b0c06004c0a283530c9a3bac099801f00122004372839b006a035a002c0130012169440086e500520094122952b054a068c0cd81a901920014010802582ee363a010c0090b4a20043728245004a0a92009c0090b4a20043728013183a09141528021004b0824a6c402180121b942d2952b019206a40cd81a3048a0a944008029000b081400287cb04ea1c1c32780b705190016102836f066a0012009cc23002631040718c49072a00843398ab5184606f46188801001e1d6c62480250e6230f401780ef05c630fa012c75b069d008616b800880270d8455a8c3b017a002461181bd18622004372800f0eb615e40a08013181e304c0b08c3f038e05b42cf87070c06282cb5d84d5058e330444888e304fe2204b99401380122004a6c80090af20d8461d8c3110021b94007875b00522a4c3018a0b00421aa418b820d28ce0384a7980128043002440086e5001e1d6c033864f0c9a004c3ab80ef187e10240108507240607dc9a640218e6e30f2009c01f0af20d843ad81112ae61e5c0778c3f01c254343a08033187a09fc5c3944101f2461a007c009001e004c2d2841d0d3600ec012802118461fa455a81bd001e004c20e86890d221ff400486e50b4a00a4032823b0492091425b8197183a12641ca8c412a4a21b443c83d706821dc2010c025001e004c20e86890d361a443fe80090dca1694010802900722cc458f803d00ca2bec11d8249048a0d242268197161a1c7c24c8395168e5494436887911c251740aa8a9d11222bb45a18b450abe041a01ec009083a003c009869b007d00ee01d87fd007900e60078013083a1a6c01c8009007f1ff42d2803b007b09ec4fb84ca80771a4401486890ffa1b940d684990d3653ecae2862500d203b201cc2cd0012169420e86e5001e004c3448065048a363c34880290492065c24c8dd1089a1c7c25b8d61004a2bb42a38dcf06820202012c0211bb22d3c1668c488043004c00780090052169420e86e50d221a24234819708ce0924032400f801e004e62396f91699003e20e84250013012426f8009002600a4007802d007a022a007c0250042003c13680e10071003e01d83af09be1a7c2f78673004a003c0148009002615bc01e808b00161cfc1b2403d8e66009201dc0250be601ac01cc7330115003e01484df0012004c01e84df0012008401c83af063a17cc00780bb05e500e667d83cb0042009426f8009002600ec01f8407008a00e4136880101ba03844e5870b1ba2022c6e5806d0946176c3f1877b0dba201c45680ab0f7e23d46b04039808a00ec2f78b1f0042009401484df0012004c3f6856f2bee23bc46e80410242582c00585572a8600e2020c0250fda00ec2f7856f163e57dc47988cb007e101c26f8dcf2a2e0104a978fb31ac1011601f8407007617bc58f81b7004a19cc022826d0fda15bc45d4045807e006c9f9403f807617bc58f81b70042009426f8009002600fc39f87c30e16128c0208dcf02421d5c2aa960b0ce6011413681c72c2214bcb194045821e59c2020c5dd09be002400987c30e16128c39f803b0bde33ec1e58021004a011413680dd01c2006c6e8808b1b961dec3f18040808b00943e180210be61ccc6ec812507b2363c0518dd0807f137c0048013007d010636e9547032900fe014803d80160bca01dc07909bd00e604584d502263742010c0250e6e0082016d60b001500960048058804334745a1400f8d3e582a005c01f0ff2125c38340098092036426f400780ce53ec1288671049209fc6588cb5193a3204a494001803e08440008007026604d40058025001e25142c88045101a149430f8021001215fc181831101524b2c99293b50361002602281330bbe51b401383e90012029404d80a9063e01dc992402180160844003800f0b22000409980250a4a25140228135003e00b40b18303062214ec965932528ae203c07a83670659003e0038943000204cc5e2801f000208440038133001600944a195850042011c01c800f026a000c01482cb062216e43919457101e03d419b96f705624ed4196852d2a26063404980c7019d003e10985250422000c007921701be1c4c2a184e51182224c42082bc8043001c4a180010266002c01280390422001c4a19585000204cc00580250a4a04bc09a8021007a00ec5e2403d803e00840238007025e04d427f80210002001c4a181330016009414280528077007c30f804700760a2c9da818d008206c201dc01f09fd008610980071286084401f8021051a0152010c01f0002001c1088133001600944a1861f0c3a5614292813f007600f412c85c700420fa4020c3d507ee1c24016403f8002)) (q (ReplayFast.packedGroup 6 0x8bca6c8709004a029c3fc84a329f60064003401d803e070c27e40198012019c60c824f191632d464e8c8119620b04a494007801e0004006822f0e12128c00494d90ff227fc053807300de00bc01480670062001c0468143109e165a003c0090052000403983e7001e27fc03c800d045e0094a7d87090946029c0378067003a006412480071915006600f80210002003c004800d045e53643fc806f005201cc1f389ff00f20094066801d02e202c40d380312c1607fc0fd802f00ce0f94019802b0032226c15982230b7a022423b832f190100ceac486528043007c000806f001200a403983e7001e27fc03c800d045e0094066801d034e53643fc80a70c3e58a404f853f0b110036004800f000227fc039807900de00bc01493f528da57142ef8239033606a436986730d1a1a540108299048a0f9417b87a3029a04dc0828103001a09fc0198b1f15f62d345868b471c0a1e0c0c340338066391c72e8d831c3612a4b0440338066373c6e58d611b721d0408c854e806706f4702835105c635ea010c009005e000411c8ec9001e51b403980792732019c56680092b8a32745628cab001e00bc0008239141651b436989ff0de60b240109301043613e49888051247900860338009001e00044ff8cb52b8a4fd406280290996008439b8cac805f003c0008009046a1222012c0a72b9100460138622801f003c0018001001201cc03e8011004e091c31782270519004600f8011000201e426685350012003c0378029038a04c409680730822126c07281d72b1206040d1889b04c62f0c11780d3004a228442b8588804b183c0af827105d2097c9864011803e003c0018001001200a4a7d80cd2b8a091c0fe807302620392007c003000200240148011038e01e4037800f099a53ec0668247003e01cc0724021838e0fba007c001002200240e3800f000600a442b85890d025402008c01b09a6004200dc07900010046007866d0a6a183c00d801100421cec6e64021800200241698e511cd20e9437485691cde55dc4e783431b0100460008009163e2d0c5a483a50dd215a45a69577139e004200dc60f0a6a003c336800300020024014802f004a2c7c5a483a50dd22d344e78afb068601cc00d8021004e025454e402f8c1e14d4007866d0006000400480291baa39a41d286e91cde273c039801b1b02009c1a1809500422f52012c60f0a6a000c000800905a600cc6e9400f80060004004800f01c200bc0128b1f1ba637dc03c853509a600ce01983ab09d6066c21381df055d00ce0048dcf113617ecaea8dca804b00bc001800905a600941d1838f153a3e3c5864025801e038401782d31692000403c853509a6183c3748025169900be00780e1000600040048dd51cd2005403c853509a6183c3748e6f004b0ccc157401587460e3c5ea8f8f1b4d004e3138b4280230d0c57d400f8006000400480790a6a003c00884cd002a006c08d851d0025006e039806f005200c4123862f044e0aba009c01f000201cc0378029004e004c0724015896a129c5a040138012000403c9589002209cc2668535038e12bc1318bc3055d0046000807900e601bc0018009005253ec37795c5048e092424a822707ce00440e384d30c1e0aba008c01f019a1bbc014810b0ece0e5c0e7862527d60edc32a400f800201e4ac4800300123754728800f1c8a53ec33895c5048a36041138da706860b74135880f228e4ac48e08523060d003e7288dd51696000403c85352b12002423d84a9099a003c4e781fb067239bc1a881e4801f39446c083430af5001628a84be8007019c6594001883a003c3ad800306be0002001c003003600140048011099609ea008c01f0012169400780130006006c002800106820cc400887330939004600494fb048a00440aa957f01761e24251827f0c4a524c2038471163d000600080138006006c002800f0eb62ad46218c310ade12cc0f580030036169400280090dca15141ef80bb04fd000e001800f0ff215c2001c7f9001e000c1668733169d000e3fc8dd90e66003a000c00500121b94007802902aa00bc58f83550002080c00180251dd62a743058c9f02de2d3c3fc8707003600cc10a4001805e00140aa800f000600042b7860b002255cc3e1801a8003002437280150006003c0178afb0e862c7c1aa800502aa07040b792fb0002004441a867b25de10d4b3840018002004c11480c2805f00140aa800f0eb60024166802f181e358407f801100361f0c00195730632124c2c2816f00260002017c2cd0012003c00281550b4a1d6c0018eeb1b9e1d0401785e300ea004433d834f126500be0018009000a003c3ad83e900360c642c2834f0ff200140aa80090dca080c01782cd006a05bc9858703289a16ba01ac005001e1d6c1538492805f2c7c0178b4e806700140aa80090dca003c3ad8707003652e4008856f02dd00be004802900422a74012c11f003900862d880be802707b400d87f90f86001400793af002605540108b1f169e55cc305931b0f3a55da010c75b059a3584ab98dcf09260c9caf6881e8027310c6249573187e159421d879d2635000600d87f90b4a10cc00280090dca003c3ad802927ea0a94ae282990352032411d824500420cf4607801300022ad46218c491ede007407d40138f8619cc381800300124fd40d495c5000a003c2ac8013156a) (q (ReplayFast.packedGroup 5 0x2416d82dd003e0ecc09d400b804200340198799001500ce0108007000219b4019835d0e66375a019c00700020d74010866d00660b4c5c74033804219b4003800106ba1ccc5a6401f803e2c32010c0090002001c0108245045651b2010c0210ff20efc0048001000e008460c8231006d00be11b800080430004003823729b20022009c0d90001003e3cc82f30e662e3c1698b4c80170004004802100160ed43c58429010a02c40ee8116801700840188013001e000400480291b1e36a458681b905a6369c37283fb005a002c1c884a30d3e367439b84730e5e36842e18da4804300c4009800f02e237646d58e7303725ccc43e88670cda0024122800128da53f40f681fb034636140c582db000e0e2c11687c129b1007e1698da6801f00040048021001e007c01789ff00322bea00fc01f0056358200fc001001200a4003802b15f6360c00c86e5005a002c339869f0d2a08b439f83651ae6066414c8567080a35ea009c341000d003e18a80310026003c1a1810e802706dc0dc8b1e801f0b741cc813d00120a4c0338035001e2c7c5a687431d8a5cccb0b818f032221fc43c81ed0f7a1e0c457886d2b8a2d1c1b68b4104761684242946d054a128c25782670ae5003e09e8399006a0b74004829300ce004c43f8879053622bc436819106da56d41b8823b0b421eec3de94fb064607b4a3682a50546099c0d1801f05a6003a00fce631c8a205c257848480270b7409e8399006a56940008009005200cc0c98115002621cc457801f0072325cb9d831b2e661edc3f08e6b1cde39741918109014200b40f681990d2a0a6410e40398002084400480290526375c6e7961703da571414c8dcb007221ac3f587ed1baa374c372802d02121a54505840480731b5c36d82d5109607d200fc01f05ba5694000800900521ed43dd87790f060f5c1918dd71ba2373c0f6829900721b943fc802d0d2a11e201cc00903da57146e5800104220a4c6ea858b144a117c4268433010e13342b98dd280270b74ad28399027a00241b695b506e208ec3da87bb07ae0c8c6eb8dd11b9e07b4a3682a50546099c6ea87d30346550c40b8013170a374a01ac2dd00120a4c033886910ca218c457886f10f20db4ada8371047616843da87bd29f60f5c6e58b1f0b1602f46ea84850dca128c1fd40339d8a0c946eb87b7192d00c6003835d0001008600080211ce60d74003402f80020d6400340219bb206e41cc813d0fde0d441eb887d10f2219c43680211b0a00ae0008357000d008600482dd2c2e0db40f6823b28da19b200ccd6105a63602007c58b1b9500365ea86211539001e0008079001e00244ff800d03f6) (ReplayFast.packedGroup 4 0x400280028003001c000822b0036019c0028013196a0024ae2800b00021d6c012400b805e001a002c031001a002c002806b05e500160068015001a0bc400583b92e7a0024000800f001a002ca868dd3000e19fc6ea802b1ac2001400880158062375a002c017004e0012008c00d001654346e9800900022c7c0df83b9005200440fe8225272a0a2c056829d07ce0072008c743001a002ca868dd30fe200247c78d8f078e17641dc80292b8a034c1548dcb0ed6032436b8dd10f06240c47785f9083e167c0c1400f80521b94016400d800e0024006801127ea03240d4819b001e571400580010052107c00a88012a9658cc38440158012002c00686e5002200a400793f5019200c420f81a903365714000870b2a9658cc053401184560002007c01700210036018800d001e19b2006c009001600c400a801f10fa219c015806b2a1a0ee47c7800d169a2d2c57d8b0d0be2585c01184cf03da569a006c00b000e00247c783b90062005400f887910da21f4433802b06820064169800d1cde369c0c595b503da398cae282990b821dac02f8474802b0024005838f074a19b47c78014803f002c003834111c20084a8683b1003d00860038031068205241eb81bd169a1ccc3364015802a0b4c586401fae762384734400d8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35116 : (runProg 6 (evenMask 217) (s35116,get4 s35116 0) p35116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h38 h58 h68 h72 h76 h88 h90 h96 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3298 127),(R Z6526 u118 118),(R u1 Z3 1)⟩,⟨Z951,(R Z4525 u96 96),Z7258,Z951⟩,⟨(R Z1760 u102 102),Z5212,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2503 u108 108),(R Z5746 u96 96),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u1 Z199 1),Z3619,(R Z6675 u108 108),(R u1 Z199 1)⟩,⟨Z1107,Z4698,Z7427,Z1107⟩,⟨Z1989,Z5350,Z1989,Z1989⟩,⟨Z2670,Z5838,Z2670,Z2670⟩⟩,⟨⟨(R Z481 u12 12),Z3769,Z7006,(R Z481 u12 12)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z4834 u72 72),Z7660,(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2133,(R Z5458 u96 96),Z2133,Z2133⟩,⟨Z2891,Z6138,Z2891,Z2891⟩⟩,⟨⟨Z719,(R Z4046 u72 72),(R Z7147 u108 108),Z719⟩,⟨Z1493,(R Z4903 u72 72),(R Z7824 u108 108),Z1493⟩,⟨Z2312,(R (R Z5622 u38 38) u102 102),Z2312,Z2312⟩,⟨(R u63 Z3139 63),(R Z6288 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3395,Z6558,(R u65 Z25 65)⟩,⟨(R u24 Z988 24),(R (R Z4556 u38 38) u102 102),(R Z7290 u118 118),(R u24 Z988 24)⟩,⟨Z1799,(R Z5258 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2528 113),Z5764,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z258,Z3663,Z6885,Z258⟩,⟨Z1171,(R Z4762 u72 72),Z7471,Z1171⟩,⟨Z2029,Z5375,Z2029,Z2029⟩,⟨Z2693,Z5906,Z2693,Z2693⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3823,Z7044,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1362,(R (R Z4851 u72 72) u96 96),Z7691,Z1362⟩,⟨(R u58 Z2150 58),(R (R Z5476 u38 38) u102 102),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u113 Z2956 113),(R Z6163 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z747 79),Z4240,Z7181,(R u79 Z747 79)⟩,⟨(R u26 Z1511 26),Z5101,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2349,(R (R Z5673 u38 38) u102 102),Z2349,Z2349⟩,⟨Z3197,(R Z6342 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3493,Z6591,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1046,(R (R Z4602 u38 38) u102 102),Z7340,Z1046⟩,⟨Z1829,(R (R Z5280 u38 38) u102 102),Z1829,Z1829⟩,⟨(R u58 (R u49 Z2546 49) 58),(R (R Z5791 u38 38) u102 102),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R u15 Z318 15),Z3699,Z6922,(R u15 Z318 15)⟩,⟨(R u24 Z1193 24),(R Z4782 u72 72),Z7585,(R u24 Z1193 24)⟩,⟨(R Z2056 u38 38),Z5401,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2744 113),Z6062,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3881,(R Z7077 u108 108),(R u15 Z634 15)⟩,⟨Z1394,(R (R (R Z4868 u38 38) u72 72) u102 102),Z7720,Z1394⟩,⟨Z2189,Z5495,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6200,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4328 u96 96),Z7215,(R u15 Z768 15)⟩,⟨(R Z1550 u96 96),(R (R Z5148 u38 38) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2384,(R Z5712 u96 96),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z6440,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3551,Z6632,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1078 24),Z4656,(R Z7365 u108 108),(R u24 Z1078 24)⟩,⟨Z1885,Z5308,Z1885,Z1885⟩,⟨(R u113 Z2622 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3739,(R Z6977 u108 108),(R u1 Z424 1)⟩,⟨Z1273,(R (R Z4802 u72 72) u96 96),Z7634,Z1273⟩,⟨Z2104,Z5441,Z2104,Z2104⟩,⟨(R u127 Z2837 127),Z6103,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z691,(R (R Z4006 u72 72) u96 96),Z7118,Z691⟩,⟨Z1447,(R Z4885 u72 72),(R Z7759 u108 108),Z1447⟩,⟨Z2245,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2245,Z2245⟩,⟨(R u58 Z3085 58),(R Z6227 u118 118),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z906,Z4456,Z7235,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5179,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5728 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z6483,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3321,Z6536,(R u1 Z7 1)⟩,⟨Z965,(R Z4530 u96 96),Z7266,Z965⟩,⟨Z1770,Z5218,Z1770,Z1770⟩,⟨(R u49 Z2510 49),(R Z5750 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R Z6680 u108 108),(R u65 Z221 65)⟩,⟨(R Z1123 u88 88),Z4716,(R Z7432 u118 118),(R Z1123 u88 88)⟩,⟨Z2003,(R Z5363 u96 96),Z2003,Z2003⟩,⟨Z2678,Z5848,Z2678,Z2678⟩⟩,⟨⟨(R u76 Z498 76),Z3793,(R Z7020 u118 118),(R u76 Z498 76)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R (R Z4838 u72 72) u96 96),Z7667,(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2137,(R Z5462 u96 96),Z2137,Z2137⟩,⟨(R (R Z2908 u88 88) u118 118),Z6146,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4153 u38 38) u102 102),Z7159,(R u15 Z727 15)⟩,⟨Z1497,Z5070,(R Z7843 u108 108),Z1497⟩,⟨Z2326,Z5641,Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6309,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R Z6563 u118 118),(R u65 Z29 65)⟩,⟨Z1000,Z4574,(R Z7302 u108 108),Z1000⟩,⟨Z1812,(R Z5264 u96 96),Z1812,Z1812⟩,⟨(R u113 Z2532 113),Z5770,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3682,Z6901,(R Z273 u38 38)⟩,⟨(R Z1180 u88 88),(R Z4767 u72 72),(R Z7480 u108 108),(R Z1180 u88 88)⟩,⟨Z2037,Z5380,Z2037,Z2037⟩,⟨Z2697,(R Z5947 u118 118),Z2697,Z2697⟩⟩,⟨⟨(R u79 Z556 79),Z3854,Z7050,(R u79 Z556 79)⟩,⟨Z1367,(R (R Z4855 u72 72) u96 96),Z7697,Z1367⟩,⟨(R u58 Z2155 58),(R (R Z5480 u38 38) u102 102),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 Z2968 58),Z6174,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u79 Z751 79),Z4276,Z7185,(R u79 Z751 79)⟩,⟨Z1515,Z5135,Z1515,Z1515⟩,⟨Z2355,(R (R Z5678 u38 38) u102 102),Z2355,Z2355⟩,⟨(R (R Z3224 u118 118) u122 122),Z6408,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z6604,(R u65 Z66 65)⟩,⟨Z1053,(R (R Z4608 u38 38) u102 102),Z7346,Z1053⟩,⟨(R Z1843 u4 4),(R (R Z5284 u38 38) u102 102),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R (R Z5795 u38 38) u102 102),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R u79 Z343 79),Z3718,(R Z6930 u118 118),(R u79 Z343 79)⟩,⟨(R u24 Z1197 24),(R (R Z4788 u72 72) u96 96),(R Z7592 u108 108),(R u24 Z1197 24)⟩,⟨(R Z2077 u102 102),Z5412,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2774 u38 38),Z6072,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z648 79),Z3885,Z7096,(R u79 Z648 79)⟩,⟨Z1399,(R (R (R Z4872 u38 38) u72 72) u102 102),(R Z7730 u118 118),Z1399⟩,⟨Z2197,Z5499,Z2197,Z2197⟩,⟨(R u127 Z3049 127),Z6210,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4348,Z7220,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5155,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2393,(R Z5716 u96 96),Z2393,Z2393⟩,⟨(R u127 Z3252 127),Z6452,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z6644,(R u65 Z128 65)⟩,⟨Z1083,Z4664,(R Z7378 u108 108),Z1083⟩,⟨(R Z1894 u38 38),Z5314,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2633 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3745,Z6983,(R u65 Z440 65)⟩,⟨(R Z1282 u90 90),(R Z4806 u72 72),Z7643,(R Z1282 u90 90)⟩,⟨Z2110,(R (R Z5445 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u127 Z2847 127),Z6110,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z705,(R Z4018 u72 72),Z7122,Z705⟩,⟨Z1466,(R Z4890 u72 72),(R Z7771 u108 108),Z1466⟩,⟨Z2253,(R Z5603 u96 96),Z2253,Z2253⟩,⟨Z3091,Z6244,Z3091,Z3091⟩⟩,⟨⟨(R Z914 u90 90),(R Z4472 u96 96),(R Z7243 u108 108),(R Z914 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5196,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2454,(R Z5732 u96 96),Z2454,Z2454⟩,⟨(R u63 Z3268 63),Z6494,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z6546,(R u1 Z12 1)⟩,⟨Z970,(R Z4536 u96 96),Z7275,Z970⟩,⟨Z1783,Z5237,Z1783,Z1783⟩,⟨(R u49 Z2518 49),(R (R Z5754 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,Z6691,(R u65 Z232 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4731,Z7445,(R (R Z1128 u88 88) u118 118)⟩,⟨Z2010,(R Z5367 u96 96),Z2010,Z2010⟩,⟨Z2684,Z5855,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z524 15),Z3799,(R (R Z7029 u108 108) u118 118),(R u15 Z524 15)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z4842 u72 72),(R Z7671 u118 118),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2141,Z5467,Z2141,Z2141⟩,⟨Z2912,(R Z6151 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z735 15),Z4176,(R Z7170 u118 118),(R u15 Z735 15)⟩,⟨Z1502,Z5089,Z1502,Z1502⟩,⟨Z2330,(R Z5655 u96 96),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z6318,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z6574,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4584,Z7325,(R u68 Z1010 68)⟩,⟨Z1817,(R (R Z5268 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2537 113),Z5778,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3688,Z6907,(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1185 24),(R (R Z4773 u72 72) u96 96),Z7568,(R u24 Z1185 24)⟩,⟨Z2047,(R (R Z5386 u38 38) u102 102),Z2047,Z2047⟩,⟨(R u49 Z2706 49),Z6036,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z3863,Z7058,(R u76 (R u68 Z602 68) 76)⟩,⟨Z1376,(R (R (R Z4859 u38 38) u72 72) u102 102),(R Z7703 u118 118),Z1376⟩,⟨Z2171,Z5487,Z2171,Z2171⟩,⟨(R u58 Z2977 58),Z6186,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u79 Z755 79),Z4296,Z7191,(R u79 Z755 79)⟩,⟨Z1520,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1520,Z1520⟩,⟨Z2364,Z5700,Z2364,Z2364⟩,⟨(R (R Z3228 u118 118) u122 122),Z6414,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R Z6612 u108 108),(R u65 Z70 65)⟩,⟨Z1064,(R (R Z4616 u38 38) u102 102),Z7353,Z1064⟩,⟨(R u68 Z1851 68),Z5295,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2577 113),(R (R Z5799 u38 38) u102 102),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3724,Z6959,(R u24 Z356 24)⟩,⟨(R u24 Z1201 24),(R Z4792 u72 72),(R Z7600 u108 108),(R u24 Z1201 24)⟩,⟨(R Z2081 u72 72),Z5431,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R Z2778 u38 38),(R Z6084 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z659 79),(R Z3980 u72 72),(R Z7102 u108 108),(R u79 Z659 79)⟩,⟨(R u26 Z1407 26),(R Z4876 u72 72),(R Z7739 u118 118),(R u26 Z1407 26)⟩,⟨Z2229,Z5504,Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R Z6215 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4356,Z7224,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5160 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2398 u102 102),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),Z6460,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3593,(R Z6656 u108 108),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1088 24),Z4678,(R Z7389 u108 108),(R u24 Z1088 24)⟩,⟨(R Z1918 u102 102),(R (R Z5318 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2645,(R (R Z5815 u38 38) u102 102),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z449 65),Z3759,(R Z6990 u118 118),(R u65 Z449 65)⟩,⟨Z1287,(R Z4810 u72 72),Z7648,Z1287⟩,⟨Z2116,Z5450,Z2116,Z2116⟩,⟨Z2855,Z6122,Z2855,Z2855⟩⟩,⟨⟨Z711,(R Z4026 u72 72),(R Z7126 u118 118),Z711⟩,⟨Z1470,(R Z4894 u72 72),(R Z7782 u108 108),Z1470⟩,⟨Z2263,(R Z5607 u96 96),Z2263,Z2263⟩,⟨(R (R Z3120 u108 108) u122 122),Z6260,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z936,Z4500,Z7248,Z936⟩,⟨(R Z1735 u38 38),Z5200,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2471,(R Z5737 u96 96),Z2471,Z2471⟩,⟨(R u63 Z3272 63),Z6500,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R Z6552 u108 108),(R u65 Z21 65)⟩,⟨(R u24 Z977 24),(R Z4546 u96 96),(R Z7281 u118 118),(R u24 Z977 24)⟩,⟨Z1789,Z5245,Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R (R Z5758 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3649,(R Z6696 u118 118),(R u65 Z239 65)⟩,⟨(R u24 Z1136 24),(R (R Z4757 u72 72) u96 96),(R Z7451 u118 118),(R u24 Z1136 24)⟩,⟨Z2024,(R Z5371 u96 96),Z2024,Z2024⟩,⟨Z2689,Z5862,Z2689,Z2689⟩⟩,⟨⟨(R u15 Z531 15),Z3813,Z7040,(R u15 Z531 15)⟩,⟨Z1349,(R Z4847 u72 72),(R Z7679 u108 108),Z1349⟩,⟨(R u58 Z2146 58),Z5472,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u49 Z2932 49),Z6158,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z743 79),Z4216,Z7177,(R u79 Z743 79)⟩,⟨(R u26 Z1506 26),Z5096,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2344,(R Z5661 u96 96),Z2344,Z2344⟩,⟨Z3177,(R Z6332 u108 108),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R Z6583 u108 108),(R u1 Z42 1)⟩,⟨(R Z1018 u88 88),(R (R Z4593 u38 38) u102 102),Z7334,(R Z1018 u88 88)⟩,⟨Z1821,Z5275,Z1821,Z1821⟩,⟨(R u49 Z2542 49),Z5785,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z300,Z3692,(R Z6912 u108 108),Z300⟩,⟨(R u24 Z1189 24),(R Z4777 u72 72),Z7579,(R u24 Z1189 24)⟩,⟨(R Z2051 u38 38),Z5393,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2719 49),Z6054,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z618,Z3874,Z7065,Z618⟩,⟨Z1389,(R Z4864 u72 72),(R Z7713 u108 108),Z1389⟩,⟨(R (R Z2185 u108 108) u122 122),Z5491,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u58 (R u26 Z2983 26) 58),Z6194,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨(R u15 Z761 15),Z4322,Z7196,(R u15 Z761 15)⟩,⟨Z1546,(R Z5143 u96 96),Z1546,Z1546⟩,⟨Z2377,(R (R (R Z5708 u38 38) u96 96) u102 102),Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z6434,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,Z6620,(R u1 Z103 1)⟩,⟨Z1074,Z4634,(R Z7357 u108 108),Z1074⟩,⟨(R u68 Z1860 68),Z5300,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2597 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3729,Z6972,(R Z375 u4 4)⟩,⟨(R u24 Z1208 24),(R Z4797 u72 72),(R Z7616 u118 118),(R u24 Z1208 24)⟩,⟨Z2089,Z5436,Z2089,Z2089⟩,⟨(R u63 Z2815 63),Z6092,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z676,(R Z3990 u72 72),Z7111,Z676⟩,⟨Z1429,(R Z4881 u72 72),Z7751,Z1429⟩,⟨(R Z2240 u108 108),Z5508,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,Z6222,Z3068,Z3068⟩⟩,⟨⟨Z864,(R Z4428 u96 96),Z7230,Z864⟩,⟨Z1659,(R (R Z5164 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6474 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3614,Z6664,(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1092 24),Z4685,Z7420,(R u24 Z1092 24)⟩,⟨Z1923,Z5325,Z1923,Z1923⟩,⟨Z2665,Z5827,Z2665,Z2665⟩⟩,⟨⟨Z459,Z3763,Z6998,Z459⟩,⟨(R u26 Z1293 26),(R (R Z4827 u72 72) u96 96),Z7653,(R u26 Z1293 26)⟩,⟨Z2125,(R Z5454 u96 96),Z2125,Z2125⟩,⟨Z2871,Z6130,Z2871,Z2871⟩⟩,⟨⟨Z715,(R Z4036 u72 72),Z7134,Z715⟩,⟨Z1481,(R Z4899 u72 72),(R Z7794 u118 118),Z1481⟩,⟨Z2295,Z5615,Z2295,Z2295⟩,⟨Z3124,(R Z6276 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z943,(R (R (R Z4518 u38 38) u96 96) u102 102),(R Z7252 u108 108),Z943⟩,⟨Z1753,Z5207,Z1753,Z1753⟩,⟨Z2478,(R Z5741 u96 96),Z2478,Z2478⟩,⟨(R u127 Z3292 127),Z6518,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R Z6528 u118 118),(R u1 Z4 1)⟩,⟨Z960,(R Z4526 u96 96),(R Z7260 u108 108),Z960⟩,⟨(R Z1761 u102 102),(R (R Z5213 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2504,(R Z5747 u96 96),Z2504,Z2504⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R Z6676 u108 108),(R u1 Z200 1)⟩,⟨Z1108,Z4704,Z7428,Z1108⟩,⟨Z1990,(R Z5352 u96 96),Z1990,Z1990⟩,⟨Z2671,Z5839,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z486 76),Z3771,(R Z7007 u118 118),(R u76 Z486 76)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z4835 u72 72),Z7661,(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2134,(R Z5459 u96 96),Z2134,Z2134⟩,⟨Z2902,Z6139,Z2902,Z2902⟩⟩,⟨⟨Z720,(R Z4048 u72 72),Z7155,Z720⟩,⟨Z1494,Z5057,(R (R Z7825 u108 108) u118 118),Z1494⟩,⟨Z2313,(R (R Z5623 u38 38) u102 102),Z2313,Z2313⟩,⟨(R u63 Z3140 63),Z6300,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3397,Z6559,(R u65 Z26 65)⟩,⟨(R Z994 u4 4),Z4564,Z7295,(R Z994 u4 4)⟩,⟨Z1800,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2529 113),Z5766,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3665,Z6890,(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),(R Z4764 u72 72),(R Z7472 u118 118),(R Z1176 u88 88)⟩,⟨Z2030,Z5376,Z2030,Z2030⟩,⟨Z2694,Z5914,Z2694,Z2694⟩⟩,⟨⟨(R u79 Z550 79),Z3830,Z7046,(R u79 Z550 79)⟩,⟨Z1363,(R (R Z4852 u72 72) u96 96),(R Z7692 u108 108),Z1363⟩,⟨Z2151,(R (R Z5477 u38 38) u102 102),Z2151,Z2151⟩,⟨(R u113 Z2958 113),(R Z6164 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z748 79),Z4242,Z7182,(R u79 Z748 79)⟩,⟨(R u26 Z1512 26),(R Z5116 u96 96),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2351,(R (R Z5675 u38 38) u102 102),Z2351,Z2351⟩,⟨Z3201,(R Z6344 u118 118),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3495,Z6592,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1048,(R (R Z4604 u38 38) u102 102),(R Z7341 u118 118),Z1048⟩,⟨Z1830,(R (R Z5281 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u49 Z2547 49),(R (R Z5792 u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3701,Z6923,(R u15 Z320 15)⟩,⟨(R u24 Z1194 24),(R Z4783 u72 72),(R Z7586 u118 118),(R u24 Z1194 24)⟩,⟨Z2062,Z5405,Z2062,Z2062⟩,⟨(R u113 Z2745 113),Z6063,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3882,Z7079,(R u79 Z645 79)⟩,⟨(R u26 Z1395 26),(R (R (R Z4869 u38 38) u72 72) u102 102),(R Z7723 u108 108),(R u26 Z1395 26)⟩,⟨Z2191,Z5496,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6202,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4332,Z7216,(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5151,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2386,(R Z5713 u96 96),Z2386,Z2386⟩,⟨(R u127 Z3249 127),(R Z6442 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3572,(R Z6634 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1079 24),Z4658,Z7367,(R u24 Z1079 24)⟩,⟨Z1886,Z5310,Z1886,Z1886⟩,⟨(R u113 Z2623 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3741,Z6979,(R u1 Z426 1)⟩,⟨Z1274,(R Z4803 u72 72),(R Z7638 u108 108),Z1274⟩,⟨Z2105,Z5442,Z2105,Z2105⟩,⟨(R u127 Z2840 127),Z6104,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z694,(R (R Z4008 u72 72) u96 96),Z7119,Z694⟩,⟨Z1452,(R Z4886 u72 72),(R Z7760 u108 108),Z1452⟩,⟨Z2247,(R Z5600 u96 96),Z2247,Z2247⟩,⟨(R u58 Z3086 58),(R Z6228 u118 118),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R Z911 u90 90),Z4458,(R Z7236 u118 118),(R Z911 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5191,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5729 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z6484,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3322,Z6538,(R u1 Z8 1)⟩,⟨Z966,(R Z4531 u96 96),(R Z7267 u108 108),Z966⟩,⟨Z1771,Z5219,Z1771,Z1771⟩,⟨(R u49 Z2511 49),(R Z5751 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R (R Z6682 u108 108) u118 118),(R u65 Z225 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4720,Z7437,(R (R Z1124 u88 88) u118 118)⟩,⟨Z2004,(R (R (R Z5364 u38 38) u96 96) u102 102),Z2004,Z2004⟩,⟨Z2679,Z5851,Z2679,Z2679⟩⟩,⟨⟨(R u76 Z500 76),Z3794,(R Z7022 u108 108),(R u76 Z500 76)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z4839 u72 72),(R Z7668 u108 108),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2138,(R Z5463 u96 96),Z2138,Z2138⟩,⟨(R (R Z2909 u88 88) u118 118),Z6147,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4156 u38 38) u102 102),Z7160,(R u15 Z728 15)⟩,⟨Z1499,(R (R Z5079 u38 38) u102 102),(R (R Z7846 u108 108) u118 118),Z1499⟩,⟨Z2327,Z5645,Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6310,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z6564 u118 118),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z4576,Z7304,(R u68 Z1004 68)⟩,⟨Z1813,(R Z5265 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2533 113),Z5772,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z281,Z3683,Z6902,Z281⟩,⟨Z1181,(R Z4768 u72 72),(R (R Z7481 u108 108) u118 118),Z1181⟩,⟨Z2038,(R (R Z5382 u38 38) u102 102),Z2038,Z2038⟩,⟨Z2700,Z6030,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z557 79),Z3858,Z7053,(R u79 Z557 79)⟩,⟨Z1369,(R (R Z4856 u72 72) u96 96),Z7699,Z1369⟩,⟨(R u58 Z2156 58),Z5482,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u58 (R u26 Z2969 26) 58),Z6176,(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4278 u38 38) u102 102),(R Z7186 u118 118),(R u79 Z752 79)⟩,⟨Z1516,Z5136,Z1516,Z1516⟩,⟨Z2358,(R (R Z5679 u38 38) u102 102),Z2358,Z2358⟩,⟨(R (R Z3225 u118 118) u122 122),Z6410,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,Z6608,(R u65 Z67 65)⟩,⟨Z1057,(R (R Z4609 u38 38) u102 102),(R Z7348 u108 108),Z1057⟩,⟨Z1845,Z5289,Z1845,Z1845⟩,⟨(R u49 Z2551 49),(R (R Z5796 u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3719,Z6936,(R u79 Z344 79)⟩,⟨(R u24 Z1198 24),(R Z4789 u72 72),Z7594,(R u24 Z1198 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5415,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z2775,Z6080,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z656 79),Z3886,Z7097,(R u79 Z656 79)⟩,⟨Z1401,(R (R (R Z4873 u38 38) u72 72) u102 102),Z7734,Z1401⟩,⟨Z2198,Z5500,Z2198,Z2198⟩,⟨(R u127 Z3050 127),Z6211,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4353,Z7221,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5157 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2395 u102 102),(R (R (R Z5717 u38 38) u96 96) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3253 127),Z6454,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R Z6648 u118 118),(R u65 Z129 65)⟩,⟨Z1085,Z4668,Z7380,Z1085⟩,⟨(R Z1896 u38 38),Z5315,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2634 113),(R (R Z5812 u38 38) u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3746,Z6986,(R u65 Z441 65)⟩,⟨(R Z1283 u90 90),(R Z4807 u72 72),Z7645,(R Z1283 u90 90)⟩,⟨Z2112,Z5446,Z2112,Z2112⟩,⟨(R u127 Z2849 127),Z6112,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z706,(R Z4020 u72 72),(R Z7123 u108 108),Z706⟩,⟨Z1467,(R Z4891 u72 72),(R Z7777 u108 108),Z1467⟩,⟨Z2254,(R Z5604 u96 96),Z2254,Z2254⟩,⟨Z3096,Z6246,Z3096,Z3096⟩⟩,⟨⟨(R Z915 u90 90),Z4476,Z7244,(R Z915 u90 90)⟩,⟨Z1712,(R Z5197 u96 96),Z1712,Z1712⟩,⟨Z2465,(R Z5734 u96 96),Z2465,Z2465⟩,⟨(R u63 Z3269 63),Z6495,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,Z6547,(R u1 Z18 1)⟩,⟨(R u24 Z971 24),(R Z4538 u96 96),(R Z7276 u118 118),(R u24 Z971 24)⟩,⟨Z1786,(R (R Z5238 u38 38) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2519 49),(R (R Z5755 u38 38) u102 102),(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,Z6692,(R u65 Z233 65)⟩,⟨Z1129,Z4732,Z7446,Z1129⟩,⟨Z2013,(R Z5368 u96 96),Z2013,Z2013⟩,⟨Z2685,Z5857,Z2685,Z2685⟩⟩,⟨⟨(R u15 Z525 15),Z3800,(R Z7034 u118 118),(R u15 Z525 15)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z4843 u72 72),(R Z7673 u108 108),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u58 Z2142 58),Z5469,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6152 u108 108),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u15 Z737 15),Z4180,Z7173,(R u15 Z737 15)⟩,⟨Z1503,Z5090,Z1503,Z1503⟩,⟨Z2339,(R Z5657 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z6320,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z6579,Z35⟩,⟨Z1011,Z4588,Z7329,Z1011⟩,⟨Z1818,Z5271,Z1818,Z1818⟩,⟨(R u113 Z2538 113),Z5779,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3689,Z6908,(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1186 24),(R Z4774 u72 72),Z7569,(R u24 Z1186 24)⟩,⟨Z2048,(R (R Z5387 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u49 Z2707 49),Z6040,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z3864,Z7059,(R u76 (R u68 Z605 68) 76)⟩,⟨Z1381,(R Z4861 u72 72),Z7706,Z1381⟩,⟨Z2180,Z5488,Z2180,Z2180⟩,⟨(R u58 (R u26 Z2978 26) 58),Z6188,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u79 Z757 79),Z4302,Z7192,(R u79 Z757 79)⟩,⟨Z1534,(R Z5140 u96 96),Z1534,Z1534⟩,⟨Z2367,Z5701,Z2367,Z2367⟩,⟨(R (R Z3229 u118 118) u122 122),Z6416,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,Z6614,(R u65 Z71 65)⟩,⟨Z1070,(R (R Z4617 u38 38) u102 102),Z7354,Z1070⟩,⟨(R u68 Z1854 68),Z5296,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2593 u118 118) u122 122),(R (R Z5800 u38 38) u102 102),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨(R u24 Z363 24),Z3725,Z6968,(R u24 Z363 24)⟩,⟨(R u24 Z1202 24),(R Z4793 u72 72),Z7602,(R u24 Z1202 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5432 u96 96),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R Z2779 u38 38),Z6088,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z660 79),(R Z3982 u72 72),Z7104,(R u79 Z660 79)⟩,⟨(R u26 Z1409 26),(R Z4878 u72 72),Z7741,(R u26 Z1409 26)⟩,⟨(R Z2236 u108 108),Z5505,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6216 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4364,(R Z7225 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u24 Z1617 24),(R (R Z5161 u38 38) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2399 u102 102),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),Z6464,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3595,Z6659,(R u76 (R u68 Z181 68) 76)⟩,⟨(R u24 Z1089 24),Z4680,(R (R Z7390 u108 108) u118 118),(R u24 Z1089 24)⟩,⟨(R Z1919 u102 102),Z5320,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2647,(R (R Z5816 u38 38) u102 102),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z450 65),Z3760,Z6993,(R u65 Z450 65)⟩,⟨(R u26 Z1290 26),(R Z4811 u72 72),Z7649,(R u26 Z1290 26)⟩,⟨Z2119,Z5451,Z2119,Z2119⟩,⟨Z2859,Z6124,Z2859,Z2859⟩⟩,⟨⟨Z712,(R Z4028 u72 72),Z7131,Z712⟩,⟨Z1471,(R Z4896 u72 72),(R Z7787 u108 108),Z1471⟩,⟨(R Z2264 u12 12),(R (R Z5608 u38 38) u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6264,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z939,Z4502,Z7249,Z939⟩,⟨Z1736,Z5204,Z1736,Z1736⟩,⟨Z2475,(R Z5738 u96 96),Z2475,Z2475⟩,⟨(R u63 Z3273 63),Z6504,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z6555,(R u65 Z22 65)⟩,⟨Z979,(R Z4548 u96 96),(R Z7283 u108 108),Z979⟩,⟨Z1796,(R Z5247 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2525 113),(R (R Z5759 u38 38) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z244,Z3652,(R Z6702 u118 118),Z244⟩,⟨Z1155,(R Z4758 u72 72),Z7454,Z1155⟩,⟨Z2025,(R Z5372 u96 96),Z2025,Z2025⟩,⟨Z2690,Z5867,Z2690,Z2690⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3814,Z7041,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1350,(R Z4848 u72 72),(R (R Z7680 u108 108) u118 118),Z1350⟩,⟨Z2147,(R (R Z5473 u38 38) u102 102),Z2147,Z2147⟩,⟨(R u113 Z2952 113),Z6159,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4220 u38 38) u102 102),Z7178,(R u79 Z744 79)⟩,⟨(R u26 Z1507 26),Z5098,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2345,(R Z5662 u96 96),Z2345,Z2345⟩,⟨(R u58 Z3194 58),Z6336,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z6584 u108 108),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4596 u38 38) u102 102),Z7335,Z1023⟩,⟨Z1823,(R (R Z5277 u38 38) u102 102),Z1823,Z1823⟩,⟨(R u58 (R u49 Z2543 49) 58),Z5788,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨(R u15 Z308 15),Z3694,Z6914,(R u15 Z308 15)⟩,⟨(R u24 Z1190 24),(R Z4778 u72 72),Z7581,(R u24 Z1190 24)⟩,⟨(R Z2052 u38 38),Z5394,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2738 113),Z6056,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3875,(R Z7066 u118 118),(R u15 Z619 15)⟩,⟨Z1390,(R Z4865 u72 72),Z7715,Z1390⟩,⟨(R (R Z2186 u108 108) u122 122),Z5492,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u58 (R u26 Z2984 26) 58),Z6195,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R u15 Z762 15),Z4324,(R Z7197 u108 108),(R u15 Z762 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5145 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2378,(R Z5709 u96 96),Z2378,Z2378⟩,⟨(R u63 Z3237 63),Z6436,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3538,(R Z6622 u118 118),(R u1 Z104 1)⟩,⟨Z1075,Z4637,Z7359,Z1075⟩,⟨(R u68 Z1863 68),Z5301,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2598 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z406,Z3730,Z6973,Z406⟩,⟨Z1235,(R Z4798 u72 72),(R Z7623 u108 108),Z1235⟩,⟨Z2090,Z5437,Z2090,Z2090⟩,⟨(R u63 Z2823 63),(R Z6095 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z682,(R Z3992 u72 72),Z7112,Z682⟩,⟨(R u76 Z1430 76),(R Z4882 u72 72),(R Z7752 u118 118),(R u76 Z1430 76)⟩,⟨Z2241,(R Z5587 u96 96),Z2241,Z2241⟩,⟨Z3071,Z6223,Z3071,Z3071⟩⟩,⟨⟨Z887,Z4432,Z7231,Z887⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5725 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6476 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3615,(R Z6667 u118 118),(R (R u68 Z190 68) u72 72)⟩,⟨Z1094,Z4688,Z7423,Z1094⟩,⟨Z1977,Z5326,Z1977,Z1977⟩,⟨Z2667,Z5829,Z2667,Z2667⟩⟩,⟨⟨(R u26 Z465 26),Z3764,(R Z6999 u118 118),(R u26 Z465 26)⟩,⟨(R u26 Z1294 26),(R (R (R Z4829 u38 38) u72 72) u102 102),(R Z7655 u108 108),(R u26 Z1294 26)⟩,⟨Z2128,(R (R (R Z5455 u38 38) u96 96) u102 102),Z2128,Z2128⟩,⟨(R u24 Z2872 24),Z6131,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z716,(R Z4038 u72 72),(R Z7135 u118 118),Z716⟩,⟨Z1490,(R Z4900 u72 72),(R Z7803 u108 108),Z1490⟩,⟨Z2300,(R (R Z5619 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3127 63),Z6280,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z948,(R (R (R Z4520 u38 38) u96 96) u102 102),Z7254,Z948⟩,⟨Z1754,Z5209,Z1754,Z1754⟩,⟨Z2479,(R Z5742 u96 96),Z2479,Z2479⟩,⟨(R u127 Z3293 127),Z6520,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,Z6534,(R u1 Z5 1)⟩,⟨Z961,(R Z4527 u96 96),Z7262,Z961⟩,⟨(R Z1763 u102 102),Z5215,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2505 u108 108),(R Z5748 u96 96),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R Z6678 u108 108),(R u1 Z201 1)⟩,⟨Z1110,Z4708,(R Z7429 u108 108),Z1110⟩,⟨Z2001,(R (R Z5354 u38 38) u102 102),Z2001,Z2001⟩,⟨Z2672,Z5841,Z2672,Z2672⟩⟩,⟨⟨(R u76 Z489 76),Z3773,(R Z7017 u108 108),(R u76 Z489 76)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z4836 u72 72),(R Z7662 u108 108),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2135,(R Z5460 u96 96),Z2135,Z2135⟩,⟨(R Z2906 u118 118),Z6140,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z721,(R Z4146 u96 96),(R Z7156 u118 118),Z721⟩,⟨Z1495,(R Z5062 u96 96),(R Z7830 u118 118),Z1495⟩,⟨Z2315,(R (R Z5624 u38 38) u102 102),Z2315,Z2315⟩,⟨(R u127 Z3151 127),Z6304,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,Z6560,(R u65 Z27 65)⟩,⟨Z998,Z4565,Z7297,Z998⟩,⟨Z1808,(R Z5261 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2530 113),Z5768,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3668,Z6898,(R Z271 u38 38)⟩,⟨(R Z1177 u88 88),(R Z4765 u72 72),Z7476,(R Z1177 u88 88)⟩,⟨Z2035,Z5378,Z2035,Z2035⟩,⟨Z2695,Z5915,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z551 79),Z3842,Z7047,(R u79 Z551 79)⟩,⟨Z1364,(R (R Z4853 u72 72) u96 96),Z7694,Z1364⟩,⟨(R u58 Z2152 58),(R (R Z5478 u38 38) u102 102),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R Z2961 u122 122),Z6170,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4270 u96 96),(R Z7183 u108 108),(R u79 Z749 79)⟩,⟨(R u26 Z1513 26),(R Z5127 u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2352,(R (R Z5676 u38 38) u102 102),Z2352,Z2352⟩,⟨Z3213,Z6404,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3496,(R Z6595 u118 118),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1051,(R (R Z4605 u38 38) u102 102),Z7343,Z1051⟩,⟨Z1832,(R (R Z5282 u38 38) u102 102),Z1832,Z1832⟩,⟨(R u49 Z2548 49),(R (R Z5793 u38 38) u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3703,(R Z6927 u108 108),(R u79 Z340 79)⟩,⟨(R u24 Z1195 24),(R Z4784 u72 72),Z7588,(R u24 Z1195 24)⟩,⟨Z2064,Z5406,Z2064,Z2064⟩,⟨(R Z2750 u118 118),Z6064,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z3883,(R Z7080 u118 118),(R u79 Z646 79)⟩,⟨(R u26 Z1396 26),(R (R (R Z4870 u38 38) u72 72) u102 102),(R Z7724 u108 108),(R u26 Z1396 26)⟩,⟨Z2192,Z5497,Z2192,Z2192⟩,⟨(R u63 Z3037 63),Z6204,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4334 u38 38) u102 102),Z7217,(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5152,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2387,(R Z5714 u96 96),Z2387,Z2387⟩,⟨(R u127 Z3250 127),(R Z6444 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R Z6636 u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1080 24),Z4660,(R Z7368 u118 118),(R u24 Z1080 24)⟩,⟨(R Z1892 u38 38),Z5311,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2624 113),(R (R Z5809 u38 38) u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3742,(R Z6980 u118 118),(R u65 Z434 65)⟩,⟨Z1277,(R (R (R Z4804 u38 38) u72 72) u102 102),Z7640,Z1277⟩,⟨Z2107,(R Z5443 u96 96),Z2107,Z2107⟩,⟨(R u127 Z2841 127),Z6106,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z695,(R Z4012 u72 72),Z7120,Z695⟩,⟨Z1464,(R Z4887 u72 72),(R (R Z7761 u108 108) u118 118),Z1464⟩,⟨Z2248,(R Z5601 u96 96),Z2248,Z2248⟩,⟨(R u58 Z3087 58),Z6236,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4469 u96 96),Z7239,(R Z912 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5193,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5730 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6486 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3323,Z6539,(R u1 Z9 1)⟩,⟨Z967,(R Z4532 u96 96),Z7269,Z967⟩,⟨Z1772,Z5220,Z1772,Z1772⟩,⟨(R u49 Z2514 49),(R Z5752 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R (R Z6683 u108 108) u118 118),(R u65 Z226 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4721,Z7441,(R (R Z1125 u88 88) u118 118)⟩,⟨Z2006,(R Z5365 u96 96),Z2006,Z2006⟩,⟨Z2680,Z5852,Z2680,Z2680⟩⟩,⟨⟨(R Z510 u90 90),Z3795,Z7024,(R Z510 u90 90)⟩,⟨(R u26 Z1305 26),(R (R (R Z4840 u38 38) u72 72) u102 102),Z7669,(R u26 Z1305 26)⟩,⟨(R u58 Z2139 58),(R (R Z5464 u38 38) u102 102),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R Z2910 u88 88),Z6148,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z730 15),Z4164,(R Z7163 u108 108),(R u15 Z730 15)⟩,⟨Z1500,Z5085,Z1500,Z1500⟩,⟨Z2328,(R Z5653 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z6311,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z6571,(R u65 Z31 65)⟩,⟨Z1005,Z4578,(R Z7305 u118 118),Z1005⟩,⟨Z1814,(R Z5266 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2534 113),Z5775,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z290,Z3684,Z6905,Z290⟩,⟨(R u24 Z1183 24),(R Z4769 u72 72),(R Z7486 u118 118),(R u24 Z1183 24)⟩,⟨Z2039,(R (R Z5383 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u49 Z2701 49),Z6032,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z3860,Z7056,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1370,(R (R Z4857 u72 72) u96 96),(R Z7700 u108 108),Z1370⟩,⟨Z2167,Z5484,Z2167,Z2167⟩,⟨(R u58 Z2971 58),Z6182,(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4280 u38 38) u102 102),Z7189,(R u79 Z753 79)⟩,⟨(R u26 Z1518 26),Z5137,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2360,Z5693,Z2360,Z2360⟩,⟨(R Z3226 u122 122),Z6411,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R Z6610 u108 108),(R u65 Z68 65)⟩,⟨Z1058,(R (R Z4612 u38 38) u102 102),Z7350,Z1058⟩,⟨Z1847,Z5292,Z1847,Z1847⟩,⟨(R u113 Z2570 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3721,Z6943,(R u79 Z346 79)⟩,⟨(R u24 Z1199 24),(R (R (R Z4790 u38 38) u72 72) u102 102),(R Z7595 u118 118),(R u24 Z1199 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5416,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z2776 u38 38),(R Z6082 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z657 79),Z3910,Z7098,(R u79 Z657 79)⟩,⟨Z1403,(R (R (R Z4874 u38 38) u72 72) u102 102),(R Z7736 u108 108),Z1403⟩,⟨Z2212,Z5502,Z2212,Z2212⟩,⟨(R u127 Z3051 127),Z6212,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4354,(R Z7222 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5158 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2396 u102 102),(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3254 127),Z6455,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z6654 u108 108),(R u65 Z130 65)⟩,⟨Z1086,Z4672,(R Z7381 u118 118),Z1086⟩,⟨Z1911,(R Z5316 u96 96),Z1911,Z1911⟩,⟨(R u113 Z2635 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R Z6987 u108 108),(R u65 Z446 65)⟩,⟨(R Z1285 u90 90),(R Z4808 u72 72),Z7646,(R Z1285 u90 90)⟩,⟨Z2113,Z5447,Z2113,Z2113⟩,⟨(R u127 Z2850 127),Z6118,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z707,(R Z4022 u72 72),Z7124,Z707⟩,⟨Z1468,(R Z4892 u72 72),Z7779,Z1468⟩,⟨Z2256,(R Z5605 u96 96),Z2256,Z2256⟩,⟨(R (R Z3118 u108 108) u122 122),Z6248,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z917,Z4488,Z7245,Z917⟩,⟨(R Z1733 u38 38),Z5198,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2466,(R Z5735 u96 96),Z2466,Z2466⟩,⟨(R u63 Z3270 63),Z6496,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,Z6548,(R u65 Z19 65)⟩,⟨Z974,(R Z4540 u96 96),(R Z7278 u108 108),Z974⟩,⟨Z1787,Z5243,Z1787,Z1787⟩,⟨(R u49 Z2521 49),(R (R Z5756 u38 38) u102 102),(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3645,(R Z6694 u118 118),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),(R Z4755 u72 72),(R Z7448 u108 108),(R u24 Z1130 24)⟩,⟨Z2015,(R Z5369 u96 96),Z2015,Z2015⟩,⟨Z2686,Z5858,Z2686,Z2686⟩⟩,⟨⟨(R u15 Z529 15),Z3810,Z7037,(R u15 Z529 15)⟩,⟨Z1341,(R Z4845 u72 72),Z7674,Z1341⟩,⟨(R u58 Z2144 58),Z5470,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6155,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u15 Z741 15),Z4194,Z7175,(R u15 Z741 15)⟩,⟨Z1504,(R Z5091 u96 96),Z1504,Z1504⟩,⟨Z2342,(R Z5659 u96 96),Z2342,Z2342⟩,⟨(R u127 Z3166 127),Z6328,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,Z6580,(R u1 Z40 1)⟩,⟨(R u68 Z1012 68),(R (R Z4589 u38 38) u102 102),Z7332,(R u68 Z1012 68)⟩,⟨Z1819,Z5273,Z1819,Z1819⟩,⟨(R u113 Z2540 113),Z5781,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3690,Z6910,(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1187 24),(R (R (R Z4775 u38 38) u72 72) u102 102),Z7572,(R u24 Z1187 24)⟩,⟨Z2049,(R (R Z5388 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u49 Z2712 49),Z6044,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z3866,Z7061,(R u76 (R u68 Z608 68) 76)⟩,⟨Z1382,(R Z4862 u72 72),(R Z7707 u108 108),Z1382⟩,⟨(R (R Z2183 u108 108) u122 122),Z5489,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u58 (R u26 Z2980 26) 58),Z6190,(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨Z758,Z4304,Z7193,Z758⟩,⟨Z1535,(R Z5141 u96 96),Z1535,Z1535⟩,⟨(R Z2369 u38 38),Z5704,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3232 63),Z6428,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z6616,Z88⟩,⟨Z1071,(R (R Z4620 u38 38) u102 102),Z7355,Z1071⟩,⟨Z1856,Z5297,Z1856,Z1856⟩,⟨Z2594,(R (R Z5801 u38 38) u102 102),Z2594,Z2594⟩⟩,⟨⟨(R u24 Z369 24),Z3726,(R Z6969 u118 118),(R u24 Z369 24)⟩,⟨(R u24 Z1204 24),(R Z4795 u72 72),(R Z7613 u108 108),(R u24 Z1204 24)⟩,⟨Z2083,(R (R Z5434 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2806,Z6090,Z2806,Z2806⟩⟩,⟨⟨Z669,(R Z3986 u72 72),Z7107,Z669⟩,⟨Z1412,(R Z4879 u72 72),(R Z7743 u108 108),Z1412⟩,⟨(R Z2237 u108 108),Z5506,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),Z6218,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4368,Z7227,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u24 Z1624 24),(R (R Z5162 u38 38) u102 102),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2400 u102 102),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3258 127),Z6468,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3596,Z6660,(R u76 (R u68 Z182 68) 76)⟩,⟨(R u24 Z1090 24),Z4682,(R Z7395 u118 118),(R u24 Z1090 24)⟩,⟨(R Z1920 u102 102),Z5323,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2652,Z5817,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z452 65),Z3761,Z6994,(R u65 Z452 65)⟩,⟨(R u26 Z1291 26),(R Z4812 u72 72),(R Z7650 u118 118),(R u26 Z1291 26)⟩,⟨Z2121,Z5452,Z2121,Z2121⟩,⟨Z2860,Z6126,Z2860,Z2860⟩⟩,⟨⟨Z713,(R Z4030 u72 72),(R Z7132 u108 108),Z713⟩,⟨Z1478,(R Z4897 u72 72),(R Z7788 u108 108),Z1478⟩,⟨(R Z2266 u12 12),Z5610,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3122 u108 108),Z6268,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z940,(R Z4514 u96 96),Z7250,Z940⟩,⟨(R Z1737 u38 38),Z5205,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2476,(R Z5739 u96 96),Z2476,Z2476⟩,⟨(R u63 Z3274 63),Z6512,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z6556,(R u65 Z23 65)⟩,⟨(R u24 Z981 24),(R Z4550 u96 96),(R Z7284 u108 108),(R u24 Z981 24)⟩,⟨Z1797,(R (R Z5249 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u113 Z2526 113),(R (R Z5760 u38 38) u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z247,Z3656,(R Z6703 u118 118),Z247⟩,⟨Z1167,(R (R (R Z4759 u38 38) u72 72) u102 102),Z7458,Z1167⟩,⟨Z2027,(R (R Z5373 u38 38) u102 102),Z2027,Z2027⟩,⟨Z2691,Z5872,Z2691,Z2691⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3816,Z7042,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1355,(R (R Z4849 u72 72) u96 96),(R Z7685 u118 118),Z1355⟩,⟨(R u58 Z2148 58),(R (R Z5474 u38 38) u102 102),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u113 Z2953 113),Z6160,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z745 79),Z4228,Z7179,(R u79 Z745 79)⟩,⟨Z1509,Z5099,Z1509,Z1509⟩,⟨Z2347,(R (R Z5663 u38 38) u102 102),Z2347,Z2347⟩,⟨(R u58 Z3195 58),Z6338,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,Z6587,(R u1 Z44 1)⟩,⟨Z1025,(R (R Z4598 u38 38) u102 102),Z7336,Z1025⟩,⟨Z1824,(R (R Z5278 u38 38) u102 102),Z1824,Z1824⟩,⟨(R u49 Z2544 49),(R (R Z5789 u38 38) u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3696,(R Z6915 u118 118),(R u15 Z309 15)⟩,⟨(R u24 Z1191 24),(R Z4780 u72 72),(R Z7583 u108 108),(R u24 Z1191 24)⟩,⟨(R Z2053 u38 38),Z5397,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2739 113),Z6058,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3879,Z7069,(R u15 Z621 15)⟩,⟨Z1392,(R Z4866 u72 72),(R Z7716 u118 118),Z1392⟩,⟨(R Z2187 u122 122),Z5493,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u58 Z2986 58),Z6196,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4325 u96 96),Z7199,(R u15 Z766 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5146 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2380,(R Z5710 u96 96),Z2380,Z2380⟩,⟨(R u63 Z3238 63),Z6438,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,(R Z6623 u118 118),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z4638,(R Z7360 u118 118),Z1076⟩,⟨(R Z1865 u108 108),Z5304,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2610 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,Z6975,(R u1 Z414 1)⟩,⟨(R u26 Z1236 26),(R Z4800 u72 72),(R Z7624 u108 108),(R u26 Z1236 26)⟩,⟨Z2095,Z5439,Z2095,Z2095⟩,⟨(R u63 Z2826 63),(R Z6096 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z688,(R Z3998 u72 72),(R Z7113 u108 108),Z688⟩,⟨(R u76 Z1440 76),(R Z4883 u72 72),(R Z7754 u108 108),(R u76 Z1440 76)⟩,⟨Z2243,Z5596,Z2243,Z2243⟩,⟨(R u58 Z3073 58),Z6224,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨Z902,(R (R Z4436 u38 38) u102 102),Z7232,Z902⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5176,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5726 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3262 127),Z6480,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z194,Z3616,(R Z6668 u118 118),Z194⟩,⟨Z1095,Z4692,Z7424,Z1095⟩,⟨Z1978,(R Z5341 u96 96),Z1978,Z1978⟩,⟨Z2668,Z5833,Z2668,Z2668⟩⟩,⟨⟨Z466,Z3765,Z7002,Z466⟩,⟨(R u58 (R u26 Z1295 26) 58),(R Z4831 u72 72),Z7657,(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2130,(R Z5456 u96 96),Z2130,Z2130⟩,⟨(R u24 Z2875 24),Z6132,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z717,(R Z4042 u72 72),(R Z7140 u108 108),Z717⟩,⟨Z1491,(R Z4901 u72 72),(R Z7809 u108 108),Z1491⟩,⟨Z2303,(R (R Z5620 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u63 Z3128 63),Z6283,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z949,(R Z4522 u96 96),(R Z7255 u118 118),Z949⟩,⟨Z1758,Z5210,Z1758,Z1758⟩,⟨(R Z2501 u108 108),(R Z5744 u96 96),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3295 127),Z6522,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,Z6535,(R u1 Z6 1)⟩,⟨Z964,(R Z4529 u96 96),(R Z7263 u118 118),Z964⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨(R u49 Z2509 49),(R Z5749 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R Z6679 u108 108),(R u1 Z213 1)⟩,⟨Z1119,Z4710,Z7431,Z1119⟩,⟨Z2002,Z5360,Z2002,Z2002⟩,⟨Z2673,Z5845,Z2673,Z2673⟩⟩,⟨⟨(R u76 Z496 76),Z3774,Z7019,(R u76 Z496 76)⟩,⟨(R u26 Z1302 26),(R Z4837 u72 72),Z7664,(R u26 Z1302 26)⟩,⟨Z2136,(R Z5461 u96 96),Z2136,Z2136⟩,⟨(R (R Z2907 u88 88) u118 118),Z6144,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4152,(R Z7158 u108 108),(R u15 Z726 15)⟩,⟨Z1496,(R (R Z5064 u38 38) u102 102),(R Z7834 u108 108),Z1496⟩,⟨Z2318,Z5636,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6308,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3420,(R Z6562 u118 118),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z4568,Z7298,(R u68 Z999 68)⟩,⟨Z1809,(R Z5262 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2531 113),Z5769,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3680,(R Z6899 u118 118),(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),(R Z4766 u72 72),(R Z7479 u108 108),(R Z1179 u88 88)⟩,⟨Z2036,Z5379,Z2036,Z2036⟩,⟨Z2696,(R Z5935 u108 108),Z2696,Z2696⟩⟩,⟨⟨(R u79 Z555 79),Z3847,(R Z7048 u108 108),(R u79 Z555 79)⟩,⟨Z1366,(R (R Z4854 u72 72) u96 96),(R Z7695 u118 118),Z1366⟩,⟨(R u58 Z2153 58),(R (R Z5479 u38 38) u102 102),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z2966 58),Z6172,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4272 u96 96),Z7184,(R u79 Z750 79)⟩,⟨Z1514,(R (R Z5129 u38 38) u102 102),Z1514,Z1514⟩,⟨Z2354,(R (R Z5677 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3219,Z6406,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3498,(R Z6596 u118 118),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1052,(R (R Z4606 u38 38) u102 102),Z7344,Z1052⟩,⟨Z1835,(R (R Z5283 u38 38) u102 102),Z1835,Z1835⟩,⟨(R u58 (R u49 Z2549 49) 58),(R (R Z5794 u38 38) u102 102),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R u79 Z341 79),Z3716,Z6929,(R u79 Z341 79)⟩,⟨(R u24 Z1196 24),(R Z4786 u72 72),Z7590,(R u24 Z1196 24)⟩,⟨Z2073,Z5409,Z2073,Z2073⟩,⟨Z2768,Z6068,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z647 79),Z3884,Z7095,(R u79 Z647 79)⟩,⟨(R u26 Z1398 26),(R (R (R Z4871 u38 38) u72 72) u102 102),(R (R Z7725 u108 108) u118 118),(R u26 Z1398 26)⟩,⟨Z2193,Z5498,Z2193,Z2193⟩,⟨(R u127 Z3045 127),Z6208,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4336 u38 38) u102 102),Z7218,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5153,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2390,(R Z5715 u96 96),Z2390,Z2390⟩,⟨(R u127 Z3251 127),Z6450,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z6640,(R u65 Z127 65)⟩,⟨Z1082,Z4661,Z7374,Z1082⟩,⟨(R Z1893 u38 38),Z5312,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2632 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3743,Z6982,(R u65 Z437 65)⟩,⟨Z1280,(R Z4805 u72 72),(R Z7641 u118 118),Z1280⟩,⟨Z2108,Z5444,Z2108,Z2108⟩,⟨(R u127 Z2846 127),Z6108,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z702,(R (R (R Z4016 u38 38) u72 72) u102 102),Z7121,Z702⟩,⟨Z1465,(R Z4888 u72 72),(R Z7766 u118 118),Z1465⟩,⟨Z2250,(R Z5602 u96 96),Z2250,Z2250⟩,⟨Z3088,Z6242,Z3088,Z3088⟩⟩,⟨⟨Z913,(R Z4470 u96 96),Z7242,Z913⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5195,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5731 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6488 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3324,Z6540,(R u1 Z10 1)⟩,⟨Z969,(R Z4534 u96 96),(R Z7273 u108 108),Z969⟩,⟨Z1782,(R Z5236 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2515 49),(R (R Z5753 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R (R Z6684 u108 108) u118 118),(R u65 Z227 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4722,(R Z7442 u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2009,(R Z5366 u96 96),Z2009,Z2009⟩,⟨Z2683,Z5853,Z2683,Z2683⟩⟩,⟨⟨Z512,Z3797,(R Z7028 u108 108),Z512⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z4841 u72 72),Z7670,(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2140,Z5466,Z2140,Z2140⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6150 u108 108),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4168,(R Z7164 u108 108),(R u15 Z731 15)⟩,⟨(R u26 Z1501 26),Z5087,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2329,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z6312,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z6572,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4580,Z7322,(R u68 Z1006 68)⟩,⟨Z1815,(R Z5267 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2535 113),Z5777,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3686,Z6906,(R Z294 u72 72)⟩,⟨(R u24 Z1184 24),(R Z4771 u72 72),Z7567,(R u24 Z1184 24)⟩,⟨Z2040,(R (R Z5385 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u49 Z2705 49),Z6034,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z3861,Z7057,(R u76 (R u68 Z599 68) 76)⟩,⟨Z1375,(R (R Z4858 u72 72) u96 96),Z7702,Z1375⟩,⟨Z2169,Z5486,Z2169,Z2169⟩,⟨(R u58 (R u26 Z2972 26) 58),Z6184,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u79 Z754 79),Z4284,Z7190,(R u79 Z754 79)⟩,⟨(R u26 Z1519 26),(R Z5138 u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2361,Z5694,Z2361,Z2361⟩,⟨(R Z3227 u118 118),Z6412,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,(R Z6611 u108 108),(R u65 Z69 65)⟩,⟨Z1063,(R (R Z4613 u38 38) u102 102),(R Z7351 u118 118),Z1063⟩,⟨(R u68 Z1848 68),Z5294,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2571 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3722,(R Z6944 u118 118),(R Z349 u72 72)⟩,⟨(R u24 Z1200 24),(R Z4791 u72 72),Z7598,(R u24 Z1200 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5417,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R Z2777 u38 38),(R Z6083 u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z658 79),(R Z3978 u72 72),Z7100,(R u79 Z658 79)⟩,⟨(R u26 Z1405 26),(R (R (R Z4875 u38 38) u72 72) u102 102),Z7738,(R u26 Z1405 26)⟩,⟨Z2214,Z5503,Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R Z6214 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4355,Z7223,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5159 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2397,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2397,Z2397⟩,⟨(R u127 Z3255 127),Z6456,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3591,(R Z6655 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1087 24),Z4676,(R Z7388 u108 108),(R u24 Z1087 24)⟩,⟨Z1912,Z5317,Z1912,Z1912⟩,⟨(R u113 Z2636 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,Z6989,(R u65 Z447 65)⟩,⟨(R Z1286 u90 90),(R Z4809 u72 72),(R Z7647 u108 108),(R Z1286 u90 90)⟩,⟨Z2115,Z5448,Z2115,Z2115⟩,⟨(R u127 Z2852 127),Z6120,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z708,(R Z4024 u72 72),Z7125,Z708⟩,⟨Z1469,(R Z4893 u72 72),(R Z7780 u118 118),Z1469⟩,⟨Z2259,(R Z5606 u96 96),Z2259,Z2259⟩,⟨(R Z3119 u122 122),Z6256,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z922,Z4492,(R Z7246 u118 118),Z922⟩,⟨(R Z1734 u38 38),(R (R Z5199 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2467,(R Z5736 u96 96),Z2467,Z2467⟩,⟨(R u63 Z3271 63),Z6497,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R Z6551 u108 108),(R u65 Z20 65)⟩,⟨(R u24 Z975 24),(R Z4542 u96 96),Z7280,(R u24 Z975 24)⟩,⟨Z1788,Z5244,Z1788,Z1788⟩,⟨(R u49 Z2522 49),(R (R Z5757 u38 38) u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3647,(R Z6695 u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1133 24),(R Z4756 u72 72),Z7450,(R u24 Z1133 24)⟩,⟨Z2016,(R Z5370 u96 96),Z2016,Z2016⟩,⟨Z2688,Z5859,Z2688,Z2688⟩⟩,⟨⟨(R u15 Z530 15),Z3811,Z7038,(R u15 Z530 15)⟩,⟨Z1343,(R Z4846 u72 72),(R Z7678 u108 108),Z1343⟩,⟨Z2145,Z5471,Z2145,Z2145⟩,⟨(R u49 Z2926 49),Z6156,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4210 u96 96),Z7176,(R u79 Z742 79)⟩,⟨(R u26 Z1505 26),(R (R Z5093 u38 38) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2343,(R Z5660 u96 96),Z2343,Z2343⟩,⟨Z3175,(R Z6330 u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R Z6582 u108 108),(R u1 Z41 1)⟩,⟨(R u68 Z1016 68),(R (R Z4592 u38 38) u102 102),Z7333,(R u68 Z1016 68)⟩,⟨Z1820,Z5274,Z1820,Z1820⟩,⟨Z2541,Z5784,Z2541,Z2541⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3691,Z6911,(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1188 24),(R Z4776 u72 72),(R Z7573 u108 108),(R u24 Z1188 24)⟩,⟨Z2050,(R (R Z5389 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u49 Z2717 49),Z6050,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3868,(R Z7063 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1388,(R Z4863 u72 72),Z7709,Z1388⟩,⟨(R Z2184 u108 108),Z5490,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u58 (R u26 Z2981 26) 58),Z6192,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u15 Z760 15),Z4320,Z7195,(R u15 Z760 15)⟩,⟨Z1536,(R Z5142 u96 96),Z1536,Z1536⟩,⟨Z2375,Z5706,Z2375,Z2375⟩,⟨(R u63 Z3233 63),(R Z6430 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,Z6618,(R u1 Z101 1)⟩,⟨Z1072,Z4628,Z7356,Z1072⟩,⟨(R u68 Z1857 68),Z5299,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2596 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u24 Z373 24),Z3727,Z6971,(R u24 Z373 24)⟩,⟨(R u24 Z1205 24),(R Z4796 u72 72),Z7615,(R u24 Z1205 24)⟩,⟨Z2084,Z5435,Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6091,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z671,(R Z3988 u72 72),Z7108,Z671⟩,⟨(R u76 Z1428 76),(R Z4880 u72 72),(R Z7749 u108 108),(R u76 Z1428 76)⟩,⟨(R Z2238 u108 108),Z5507,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),Z6220,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4426 u96 96),Z7229,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1629,(R (R Z5163 u38 38) u102 102),Z1629,Z1629⟩,⟨Z2401,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z6472,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3613,Z6663,(R u68 Z183 68)⟩,⟨(R u24 Z1091 24),Z4684,Z7416,(R u24 Z1091 24)⟩,⟨(R Z1922 u102 102),Z5324,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2664,Z5821,Z2664,Z2664⟩⟩,⟨⟨Z455,Z3762,(R Z6996 u108 108),Z455⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z4826 u72 72),Z7652,(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2122,Z5453,Z2122,Z2122⟩,⟨Z2870,Z6128,Z2870,Z2870⟩⟩,⟨⟨Z714,(R Z4034 u72 72),Z7133,Z714⟩,⟨Z1479,(R Z4898 u72 72),(R (R Z7789 u108 108) u118 118),Z1479⟩,⟨(R Z2267 u12 12),Z5611,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6272,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z941,(R Z4516 u96 96),Z7251,Z941⟩,⟨Z1752,Z5206,Z1752,Z1752⟩,⟨Z2477,(R Z5740 u96 96),Z2477,Z2477⟩,⟨(R u127 Z3291 127),(R Z6514 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,Z6557,(R u65 Z24 65)⟩,⟨(R u24 Z983 24),(R Z4552 u96 96),(R (R Z7285 u108 108) u118 118),(R u24 Z983 24)⟩,⟨Z1798,Z5255,Z1798,Z1798⟩,⟨(R u113 Z2527 113),Z5762,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z249,Z3661,(R Z6704 u118 118),Z249⟩,⟨Z1168,(R Z4760 u72 72),Z7465,Z1168⟩,⟨Z2028,Z5374,Z2028,Z2028⟩,⟨Z2692,Z5890,Z2692,Z2692⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3817,Z7043,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1356,(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),Z7688,Z1356⟩,⟨Z2149,(R (R Z5475 u38 38) u102 102),Z2149,Z2149⟩,⟨(R u113 Z2955 113),(R Z6162 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z746 79),Z4232,Z7180,(R u79 Z746 79)⟩,⟨Z1510,Z5100,Z1510,Z1510⟩,⟨Z2348,Z5665,Z2348,Z2348⟩,⟨(R u58 Z3196 58),Z6340,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z6588,(R u1 Z45 1)⟩,⟨Z1045,(R (R Z4600 u38 38) u102 102),(R Z7338 u108 108),Z1045⟩,⟨Z1826,(R (R Z5279 u38 38) u102 102),Z1826,Z1826⟩,⟨(R u49 Z2545 49),(R (R Z5790 u38 38) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3697,Z6920,(R u15 Z315 15)⟩,⟨(R u24 Z1192 24),(R Z4781 u72 72),Z7584,(R u24 Z1192 24)⟩,⟨(R Z2054 u38 38),Z5400,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2743 113),Z6060,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3880,Z7071,(R u15 Z622 15)⟩,⟨Z1393,(R Z4867 u72 72),(R Z7718 u108 108),Z1393⟩,⟨(R (R Z2188 u108 108) u122 122),Z5494,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3018,Z6198,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z767 15),(R Z4327 u96 96),(R Z7200 u118 118),(R u15 Z767 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5147 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2381,(R Z5711 u96 96),Z2381,Z2381⟩,⟨(R u63 Z3247 63),Z6439,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,(R Z6624 u118 118),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1077 24),Z4652,Z7363,(R u24 Z1077 24)⟩,⟨Z1871,Z5307,Z1871,Z1871⟩,⟨(R u113 Z2621 113),(R (R Z5806 u38 38) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3735,Z6976,(R u1 Z415 1)⟩,⟨Z1248,(R Z4801 u72 72),(R Z7630 u118 118),Z1248⟩,⟨Z2096,Z5440,Z2096,Z2096⟩,⟨(R u127 Z2834 127),Z6102,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z689,(R Z4002 u72 72),Z7115,Z689⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z4884 u72 72),Z7755,(R (R Z1442 u90 90) u96 96)⟩,⟨Z2244,(R Z5598 u96 96),Z2244,Z2244⟩,⟨(R u58 Z3075 58),(R Z6226 u118 118),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨Z903,Z4448,(R Z7233 u108 108),Z903⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5177,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5727 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z6482,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3618,(R Z6674 u108 108),(R u1 Z195 1)⟩,⟨Z1096,Z4696,Z7425,Z1096⟩,⟨Z1983,Z5349,Z1983,Z1983⟩,⟨Z2669,Z5835,Z2669,Z2669⟩⟩,⟨⟨(R u26 Z478 26),Z3767,(R Z7004 u108 108),(R u26 Z478 26)⟩,⟨(R u26 Z1296 26),(R Z4832 u72 72),(R Z7658 u118 118),(R u26 Z1296 26)⟩,⟨Z2131,(R Z5457 u96 96),Z2131,Z2131⟩,⟨(R u24 Z2878 24),Z6136,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z718,(R Z4044 u72 72),Z7142,Z718⟩,⟨Z1492,(R Z4902 u72 72),(R (R Z7810 u108 108) u118 118),Z1492⟩,⟨Z2304,(R (R Z5621 u38 38) u102 102),Z2304,Z2304⟩,⟨(R u63 Z3136 63),Z6284,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z950,(R Z4524 u96 96),Z7257,Z950⟩,⟨(R Z1759 u102 102),(R Z5211 u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2502 u108 108),(R Z5745 u96 96),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3296 127),Z6524,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35116 ok35116)
