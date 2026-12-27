import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s35031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 134148203708472) (lf 57349)) (node (lf 1564815) (lf 963883583041880142) (lf 1564815) (lf 1564815)) (node (lf 5973270537) (lf 7084387493895012302902) (lf 5973270537) (lf 5973270537)) (node (lf 68727060930605) (lf 9002902895471056437256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11342520455) (lf 3473761) (lf 972886377069412422) (lf 11342520455)) (node (lf 57728185999369) (lf 9150368766067990708240) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965263) (lf 14966423564) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 81369229656084) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389081661512712200) (lf 963877532305375248) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 855780147877691534) (lf 9297996768450533867548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 729175) (lf 12819251250) (lf 729175) (lf 729175)) (node (lf 8255332443) (lf 1044925280483409956) (lf 8255332443) (lf 8255332443))) (node (node (lf 118757994446996) (lf 1080958479508570156) (lf 118757994446996) (lf 118757994446996)) (node (lf 1126004372998078618) (lf 9298275998224501112872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 1004418178912763974) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 14764703800) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3211577) (lf 107757508788284) (lf 1204363)) (node (lf 303139) (lf 1080981571400237142) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 9150449853951027707962) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399415980) (lf 738667310071709708) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11476885643) (lf 3441009) (lf 990907372917112912) (lf 11476885643)) (node (lf 58827831894059) (lf 9150512881256066826256) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 12819005460) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 945837291111841812) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 10134659219) (lf 10134659219)) (node (lf 102816619585683) (lf 9150666010240467468316) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696388745191374874) (lf 14966997074) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727329366109) (lf 127554489745446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 1080959575597105187) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 9297996777246626889772) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1099000919389798492) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 13153992772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 1099005860212703292) (lf 4630814725)) (node (lf 11342749829) (lf 7084252365015470014480) (lf 11342749829) (lf 11342749829)) (node (lf 15906611403) (lf 1117005965339295822) (lf 15906611403) (lf 15906611403)) (node (lf 16040911055) (lf 801717703512834060) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 3391869) (lf 10537279629) (lf 10537279629)) (node (lf 1417261) (lf 9297915703657241051164) (lf 1417261) (lf 1417261)) (node (lf 51133264076869) (lf 14966620196) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880247) (lf 93469494558756) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243039678052057092) (lf 1135014318951071772) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772796967) (lf 783718699776720936) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 107764957872184) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131228) (lf 11408998442) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86322065875085) (lf 1080963977066709046) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 9150666019036560490540) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 738665111048454152) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 14496235600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 1062957271447371844) (lf 9597689991)) (node (lf 127005875298439) (lf 6420241635954756255760) (lf 127005875298439) (lf 127005875298439)) (node (lf 43435743043599) (lf 1004392885984198664) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731837160) (lf 9932570644) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892722831) (lf 138551552344099) (lf 13892722831) (lf 13892722831)) (node (lf 130303739076749) (lf 783712102706954268) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104419557713690646) (lf 1062972118612672548) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775554793) (lf 891802890870915108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1499287) (lf 1116985077504344104) (lf 1499287) (lf 1499287)) (node (lf 66524816023593) (lf 8855301938875533361192) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 134155384815676) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 11945836594) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 1135009371618508858) (lf 221207) (lf 221207)) (node (lf 127008023109831) (lf 8043645202929371578414) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 134149546344456) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 134155183489116) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 1098986069003108408) (lf 155655)) (node (lf 2214830097) (lf 1080977173353726030) (lf 2214830097) (lf 2214830097)) (node (lf 5436383241) (lf 864791189650931766) (lf 5436383241) (lf 5436383241)) (node (lf 13429788191944845590572) (lf 1044909887320621064) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 756683911430455428) (lf 3162467) (lf 1098987168514834502) (lf 756683911430455428)) (node (lf 92919941079177) (lf 819734302656217104) (lf 92919941079177) (lf 92919941079177)) (node (lf 663569) (lf 122604942229516) (lf 663569) (lf 663569)) (node (lf 2007157) (lf 882786896194338836) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 1116999919636250640) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 8855301932278463594524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901717) (lf 1564732) (lf 8120901717) (lf 8120901717)) (node (lf 8255135803) (lf 9003074047650059616292) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 1135001675037114412) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 783720898799976492) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 122609640030288) (lf 1990851) (lf 1990851)) (node (lf 1056881) (lf 13153894460) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1597587) (lf 3359035) (lf 108857020432444) (lf 1597587)) (node (lf 1351843) (lf 1080983770423492698) (lf 1351843) (lf 1351843)) (node (lf 14698537163) (lf 9150548933142830039098) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 9395699724) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3539313) (lf 1098997064119550032) (lf 1155085)) (node (lf 96218878664843) (lf 1116971880478834704) (lf 96218878664843) (lf 96218878664843)) (node (lf 1089990970752647314) (lf 122605479100436) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 8117513229723985657876) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 878307490923020316) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 6715389554328785485864) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 14967079004) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 91264834306086) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944730714125) (lf 1116999921649516590) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 9298023798844391161900) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 8117459212916736180292) (lf 13221568645)) (node (lf 30239724216359) (lf 8855139796094808195088) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832672909) (lf 1080981565829988436) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 990868890009927692) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 3359103) (lf 11611119757) (lf 11611119757)) (node (lf 33538124898317) (lf 7084324429206577840156) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972254741) (lf 1004410480049553444) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150697582724241866934) (lf 11006312484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220755) (lf 819747502097350696) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 819747496795750440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 12818448440) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703836) (lf 118758665027626) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506840682645) (lf 1135014320695902262) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 7084369475098456277038) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 93467615510536) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326229) (lf 16375513168) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 8560235113882099269700) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 7600833256674315042832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920481182758518798) (lf 1004410478170505224) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140753663541480) (lf 115458653700116) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706439) (lf 774708755769425936) (lf 13892706439) (lf 13892706439)) (node (lf 129753983303820) (lf 9150368772665060474908) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804250415303) (lf 1004421475300212774) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 882795691481989156) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159239) (lf 783720904101576748) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 8855364989270316662824) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585337443753328672) (lf 1004418178778546244) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2056415) (lf 11946033202) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 105564055699520) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 927837186387722286) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 74772159889416) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 972875381952938034) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 990907372917112888) (lf 1138821)) (node (lf 270353) (lf 117660831105108) (lf 270353) (lf 270353)) (node (lf 7047159889) (lf 927841584434233398) (lf 7047159889) (lf 7047159889)) (node (lf 132507057873069) (lf 8707854069482969071624) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033271307) (lf 3260777) (lf 8560262136579375169606) (lf 5033271307)) (node (lf 92919873962120) (lf 7600923328666862616592) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033618231379) (lf 945860934504169484) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 8560172037099036901396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87970662154376) (lf 774704900767768604) (lf 87970662154376) (lf 87970662154376)) (node (lf 11289920813158002606098) (lf 8855364982673246896156) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16644776150) (lf 13289119814) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 97867675353126) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 864786796906020910) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 7084369473998944649260) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 134155384815696) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 14093533244) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1062960569982206012) (lf 1409359877)) (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 1080969471202066496) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 111060070252556) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 3342709) (lf 9002984000946279481426) (lf 9887652997285959254020)) (node (lf 129204227498123) (lf 9298239956233342550032) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327403610195) (lf 1004413777510744084) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896951) (lf 9002983966861419020308) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 107212853379100) (lf 14161436819) (lf 14161436819)) (node (lf 16443023509) (lf 774711500521963560) (lf 16443023509) (lf 16443023509)) (node (lf 120410684874907) (lf 15839518828) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792886373586534460) (lf 8707745999584586399782) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 864791194952532022) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 1080958476085788716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 8707493781512778776584) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 13288210502) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 909834882237677636) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 6715371526736136437776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120959836651660) (lf 1135026961187029076) (lf 120959836651660) (lf 120959836651660)) (node (lf 111225898279995991999184976) (lf 1044912086343876620) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 59927477723173) (lf 8043555121041219354652) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045589) (lf 105014366961700) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 11006509092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220741) (lf 878307491728326696) (lf 1220741) (lf 1220741)) (node (lf 855784546461073558) (lf 7084387486198430908456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556701) (lf 134153237332024) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 801734196187250730) (lf 1056879) (lf 1056879))) (node (node (lf 8117288054694580748428) (lf 927848738104918074) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 7084387489496965791790) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 108860778528776) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 129756465823826) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 8560280149878373056580) (lf 13356032135)) (node (lf 22542605918217) (lf 9297933711458680799248) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 1004421473286946824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 129752305074196) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 9346855575561) (lf 9346855575561)) (node (lf 25841409253391) (lf 819740899725983772) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191327264458147414166) (lf 122606955462698) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284712) (lf 7969876235535350530084) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14563860629) (lf 864785697394393132) (lf 14563860629) (lf 14563860629)) (node (lf 94905178124558541550665754) (lf 1080956277062533160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 990899682979577924) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 134152364916786) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 981890282822516800) (lf 1826977) (lf 1826977)) (node (lf 5436399685) (lf 1080959575597416494) (lf 5436399685) (lf 5436399685)) (node (lf 15906726059) (lf 7969876220142187741192) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 9003001997752602951730) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1062970465587003448) (lf 1138823)) (node (lf 12953329821) (lf 136352529055828) (lf 12953329821) (lf 12953329821)) (node (lf 12101532535098593296452) (lf 9150548930943806783542) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16980517101) (lf 666609716033650700) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 3342701) (lf 945866977925791818) (lf 11476770955)) (node (lf 127554691580040) (lf 9150449830861283524624) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438002440724053245970) (lf 860277698713649172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724918087124272316500) (lf 8117459186528457113620) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 1116978477548601372) (lf 16308953267) (lf 16308953267)) (node (lf 51133398212635) (lf 655423) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 111061815083046) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 107214061338670) (lf 14698127515) (lf 14698127515)) (node (lf 68723570745373) (lf 9297978762848117375020) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852630117) (lf 1062972122102333528) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 15838576700) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 1098993765584617532) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 6198808649475800924176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 9150666030031676768320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 120955675049996) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 3449251) (lf 9003002018643323879512) (lf 10537246859)) (node (lf 8633913991695816810658) (lf 7084306414808068325404) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995624981) (lf 1099000914557960212) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 9003056024455457079316) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509573) (lf 1080953531236483100) (lf 46731190509573) (lf 46731190509573)) (node (lf 134152365310100) (lf 9150359772062875484200) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956933029609626) (lf 1004410480989077554) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 9002956955159259398182) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 107214598209590) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953567392) (lf 9150548925446248644652) (lf 12953567392) (lf 12953567392)) (node (lf 16577781959) (lf 90169080578056) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 129755660517446) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 945863679390908484) (lf 2617319431)) (node (lf 100616656707719) (lf 756683907872915472) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137633420) (lf 9298276023513268551766) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577380161132323209296) (lf 7231871355800711905300) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301985295) (lf 13086916643) (lf 5301985295) (lf 5301985295)) (node (lf 11068532865973856059404) (lf 6715398554930970476572) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48934106587207) (lf 1004421475165995044) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 127554355527716) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838659603) (lf 981877088682983464) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 9297996775047603634216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 122609640030268) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889000144529899582) (lf 990885382684377130) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 990879889489035404) (lf 981891933633462330) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 136355549880550) (lf 118756383326216) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490079) (lf 129756868477016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1140924421) (lf 3318163) (lf 9003074065242245660740) (lf 1140924421)) (node (lf 57727112241161) (lf 783705505637187600) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 860277698176778252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 81369229623316) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907356971112272592904) (lf 878307490117713936) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11142328850567594819598) (lf 837755298235498524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1777753) (lf 1004418177033715754) (lf 1777753) (lf 1777753)) (node (lf 1153058410180968664) (lf 891802891542118436) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14563844233) (lf 107213927120940) (lf 14563844233) (lf 14563844233)) (node (lf 138001260109979) (lf 9150548923247225389096) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1062972120760156228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 13556596792) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 1116999922857476160) (lf 1826971) (lf 1826971)) (node (lf 5973352519) (lf 9298140893534214635566) (lf 5973352519) (lf 5973352519)) (node (lf 16846250155) (lf 7748524298456525225992) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 118753161871416) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 891820483057057848) (lf 90117)) (node (lf 1826959) (lf 981897979403911246) (lf 1826959) (lf 1826959)) (node (lf 7047012361) (lf 8855274924974350483510) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314408036) (lf 945830694042075144) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731907717) (lf 3490145) (lf 990900775847329862) (lf 9731907717)) (node (lf 10920940888539839889416) (lf 9297942718657935556624) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436465169) (lf 1004400582834143244) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 1098959680723976212) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 981891930814890000) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 7600923335263932383260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120901719) (lf 14966734898) (lf 8120901719) (lf 8120901719)) (node (lf 8255332411) (lf 8560262117887677497380) (lf 8255332411) (lf 8255332411))) (node (node (lf 118757323341960) (lf 1080971124496269356) (lf 118757323341960) (lf 118757323341960)) (node (lf 1126004372998013082) (lf 6715398563727063498796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 1004421477447696454) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 15570108472) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3277113) (lf 972885277557686332) (lf 1335435)) (node (lf 319523) (lf 1117010368419266646) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 9298023806540972556346) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 747674507984289804) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3457393) (lf 1098993765584617552) (lf 13624369291)) (node (lf 90068884478223274941366282) (lf 9298086833846011674640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970954113218) (lf 14966489108) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980549875) (lf 990873288056635412) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 10403094675) (lf 10403094675)) (node (lf 133603213631667) (lf 9298239962830412316700) (lf 133603213631667) (lf 133603213631667)) (node (lf 12765696388745191309338) (lf 14497079384) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68727329366077) (lf 129753513033766) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 1080959579020197934) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 864785692092792876) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1099008066416705644) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 115461874925636) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 891820483728162884) (lf 9463472261)) (node (lf 11611185285) (lf 7600761199080276983824) (lf 11611185285) (lf 11611185285)) (node (lf 14832722061) (lf 1135020364117213262) (lf 14832722061) (lf 14832722061)) (node (lf 16040911023) (lf 76969840934924) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611021453) (lf 3416479) (lf 11611021453) (lf 11611021453)) (node (lf 33538124898341) (lf 6420241642551826022428) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672078421) (lf 1004400584444756004) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781975) (lf 765702100633337892) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046450943836164) (lf 774711497837576227) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 9150368779262130241576) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241869853) (lf 122608700391480) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975724) (lf 107763548586026) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506572230805) (lf 1080971125167358006) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 9298239971626505338924) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 7969732104954111623176) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227925) (lf 14764703824) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 1098986069003206724) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 6715389541134645952528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197556239) (lf 12818907144) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731837160) (lf 9932603412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 11745222795) (lf 11745222795)) (node (lf 95119165653132) (lf 7895990175650529263644) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311441748167) (lf 1099000915631702052) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 972867685371543588) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1761431) (lf 1116999921246863400) (lf 1761431) (lf 1761431)) (node (lf 1405189058262908968) (lf 9150449844055423057960) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827023) (lf 1004411581708681284) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 11945869362) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 1135014320964337722) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 8855301942174068244526) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 74772159856648) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 129757942218856) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 108857020432440) (lf 155659)) (node (lf 4362346525) (lf 1117005970372755534) (lf 4362346525) (lf 4362346525)) (node (lf 7047159877) (lf 7896071254737473241142) (lf 7047159877) (lf 7047159877)) (node (lf 13429788193594314358828) (lf 1062924286098538504) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1006739467) (lf 3228003) (lf 7969939304621831503942) (lf 1006739467)) (node (lf 128104447402149) (lf 9150404794865009737744) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965201) (lf 882810539720867852) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867123) (lf 7748515297854340235284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 79724123619464) (lf 1134996725959720976) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1826876) (lf 8120901717) (lf 8120901717)) (node (lf 16980599027) (lf 93469628776486) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 1135014320024813612) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 9150368781461153497132) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 122610042732624) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 13288128572) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 972886377069330492) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1117012567442522202) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 9298239979323086733370) (lf 15772278987) (lf 15772278987)) (node (lf 7584210991) (lf 9395732492) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3178869) (lf 1044956066809086032) (lf 15944059559947)) (node (lf 129204361732267) (lf 1134986279256752144) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056095482002) (lf 882810540257738772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 8560235087493820203028) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 927831143905607708) (lf 14161207443) (lf 14161207443)) (node (lf 12013838485) (lf 6862963506918730334248) (lf 12013838485) (lf 12013838485)) (node (lf 138003542139083) (lf 15570821224) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 990883183661121574) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537319477269) (lf 1135002774548742190) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564847) (lf 927836086876094508) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 630578718380752904) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 56628540137479) (lf 9297861653864642740240) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906414733) (lf 1117010363385823316) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 76971183144972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59927477723179) (lf 7600833263271384809500) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610133) (lf 891817740586237988) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 11006345252) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 878301994170105896) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 8855256902879259574312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 14965932088) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609204256988) (lf 127554758180906) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 121506840682637) (lf 864793393975787578) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 819750795330633774) (lf 1630403) (lf 1630403)) (node (lf 7584161833) (lf 9127264264) (lf 7584161833) (lf 7584161833)) (node (lf 3244315) (lf 118761349382226) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 9002956971651933814852) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 774698306382430224) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 1004411577682149384) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663525096) (lf 118757188632596) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13892968591) (lf 783715955024183312) (lf 13892968591) (lf 13892968591)) (node (lf 1062944631225090188) (lf 9297942725255005323292) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 12819185706) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 990882084149493796) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 819749701120606252) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232299) (lf 9150512894450206359592) (lf 67624059232299) (lf 67624059232299)) (node (lf 1585337443753263136) (lf 972885284470063172) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 2056383) (lf 118759201898546) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 107215269298240) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 9298086850338686091310) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 1044909887320457224) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 97861904072754) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1098993765584617528) (lf 1204357)) (node (lf 532513) (lf 119859854393428) (lf 532513) (lf 532513)) (node (lf 5973352457) (lf 1080963973643927606) (lf 5973352457) (lf 5973352457)) (node (lf 16980484331) (lf 6051198665889813790732) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033517067) (lf 3178861) (lf 9002983994349209714758) (lf 5033517067)) (node (lf 127554691580068) (lf 864770298930003984) (lf 127554691580068) (lf 127554691580068)) (node (lf 47834460741651) (lf 1004423672578670604) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306045013) (lf 9002893894868871446548) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1204243) (lf 774708756574732316) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 9298086840443081441308) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 14966898758) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 11140530214) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 878307492130979886) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 819749695819005996) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 972892981051457618) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 14496235580) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3326269) (lf 120952453726268) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 1135039058432458864) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 1116998268757901376) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 9395896332) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743115) (lf 3252619) (lf 8560280157574954451026) (lf 95117487743115)) (node (lf 102816082649227) (lf 6346436651858344083484) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369429) (lf 122605479264276) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 8560280123490093989908) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11946721428) (lf 7895981175048344272936) (lf 11946721428) (lf 11946721428)) (node (lf 9224371956933029675210) (lf 16376127604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 9002893904764476096550) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 878307492667850806) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 1116987273641623596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257831) (lf 6051198663690790535176) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 118760544075846) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 7748542345840383574084) (lf 13221666949)) (node (lf 100617059377319) (lf 6862945479326081286160) (lf 100617059377319) (lf 100617059377319)) (node (lf 129755929673868) (lf 1117024657037197396) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577380161132323242088) (lf 1098955282677628940) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723147) (lf 3539327) (lf 5301723147) (lf 5301723147)) (node (lf 59926403915789) (lf 8855211860285916020764) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 122606553006116) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 115459727441956) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312389) (lf 927833893154439208) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220161190) (lf 837761895305265192) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492372788973043740) (lf 107764957872188) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007735) (lf 93462515351594) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084564) (lf 102265520816186) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6778691653) (lf 837765193840148526) (lf 6778691653) (lf 6778691653)) (node (lf 132506789404841) (lf 111059801817096) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 134154512400466) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 8707854102468317904964) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 6715398548333900709904) (lf 57727112241189) (lf 57727112241189)) (node (lf 999912930287337614) (lf 1062972116733624328) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 134150351650836) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143082815497) (lf 837759150552727568) (lf 18143082815497) (lf 18143082815497)) (node (lf 61026049810471) (lf 7896026204447548293148) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571222) (lf 122606955495466) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 8560172045895129923620) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14563860617) (lf 878307491996762156) (lf 14563860617) (lf 14563860617)) (node (lf 94905178124558541550600218) (lf 1116985074618368040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827459) (lf 1004423676336767044) (lf 827459) (lf 827459)) (node (lf 1958111) (lf 491576) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 981891934036115520) (lf 1269911) (lf 1269911)) (node (lf 5973270597) (lf 1116988373153251374) (lf 5973270597) (lf 5973270597)) (node (lf 16040943819) (lf 8560172030501967134728) (lf 16040943819) (lf 16040943819)) (node (lf 3424553) (lf 107756703416376) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1098999263142838328) (lf 1204359)) (node (lf 1319057) (lf 138551552344148) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593296392) (lf 9298276005921082507318) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 139104396091565) (lf 6272631652368769122316) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 3285391) (lf 990902974870585418) (lf 13624254603)) (node (lf 127554691563656) (lf 9298023783451228373008) (lf 127554691563656) (lf 127554691563656)) (node (lf 102158438020455122562727954) (lf 1004392886789505044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 9002902902068126203924) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 783712101566103580) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 1134992876326518812) (lf 12550824083) (lf 12550824083)) (node (lf 67626072694859) (lf 1564752) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 11140726822) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 963877534318641198) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767532) (lf 7084387488397454164012) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315693637) (lf 1098997069152944216) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281792) (lf 16375513148) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 1044953867785797692) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 6346382602065745772560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832722117) (lf 9298239982621621616704) (lf 14832722117) (lf 14832722117)) (node (lf 16175194287) (lf 127552744914956) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988683) (lf 3187075) (lf 9003056064037875679324) (lf 11610988683)) (node (lf 8633859947400709554314) (lf 756690504942682140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158341) (lf 860280998322323492) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 91270471270436) (lf 16712130775) (lf 16712130775))) (node (node (lf 1243008891726479364) (lf 1080971123422527516) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 134152365310100) (lf 9297933724652820332584) (lf 134152365310100) (lf 134152365310100)) (node (lf 9224371956382669815962) (lf 1004411580500721714) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 8707854085975643488294) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 963877534855512118) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441922720) (lf 9298122878036193493036) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781927) (lf 738665109437841416) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 13556645962) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3440975) (lf 972885277557784644) (lf 4764803079)) (node (lf 127005875314855) (lf 8855193839290336739344) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991568) (lf 7748380189865518874644) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731956875) (lf 117660831105059) (lf 9731956875) (lf 9731956875)) (node (lf 95119232770189) (lf 6862972507520915324956) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419557713788998) (lf 1004423674189283364) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643491687329514818043960) (lf 129753378816036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838921751) (lf 1080956277062172707) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 7600923341861002149928) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 118760074313788) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 1062942977796046890) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 1080966176089964602) (lf 270363) (lf 270363)) (node (lf 5839118407) (lf 7600923345159537033262) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582760) (lf 120955406614536) (lf 131957033582760) (lf 131957033582760)) (node (lf 3522847) (lf 134154915053656) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2751602697) (lf 3375457) (lf 7748542346939895201862) (lf 2751602697)) (node (lf 31338833158153) (lf 7895990169053459496976) (lf 31338833158153) (lf 31338833158153)) (node (lf 663631) (lf 1004392886252634124) (lf 663631) (lf 663631)) (node (lf 16443662515) (lf 945837291111645204) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 927831143100301328) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 96218744414351) (lf 8043618171436002656284) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973401685) (lf 972882534281707562) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 7969885242734605287460) (lf 2056315) (lf 2056315))) (node (node (lf 14563942537) (lf 963864889196724268) (lf 14563942537) (lf 14563942537)) (node (lf 138001260044443) (lf 8855419032465845207080) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925351) (lf 1098986074036666436) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 655416) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 1135012670153392192) (lf 1237135) (lf 1237135)) (node (lf 7047094343) (lf 9150666020136072118318) (lf 7047094343) (lf 7047094343)) (node (lf 15772246187) (lf 7969885227341442498568) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 120952453562424) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 107757508788280) (lf 155653)) (node (lf 8191210140627507527822) (lf 981897981551394894) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5973352517) (lf 9297996782744185028662) (lf 5973352517) (lf 5973352517)) (node (lf 13429734148749317144620) (lf 972852292208951304) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11342520453) (lf 3514795) (lf 1044943972181082182) (lf 11342520453)) (node (lf 10920940896786378440712) (lf 6863008529720864587792) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62127843434513) (lf 105012756152332) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 7305793440084505690132) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 88520417976457) (lf 88520417976457)) (node (lf 1071961176664260750) (lf 864776895999770652) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120901719) (lf 1564728) (lf 8120901719) (lf 8120901719)) (node (lf 8255266907) (lf 9002983975657512042532) (lf 8255266907) (lf 8255266907))) (node (node (lf 118757994446984) (lf 1116987276527599660) (lf 118757994446984) (lf 118757994446984)) (node (lf 9224227823600260169882) (lf 6862972516317008347180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 1062972120894373958) (lf 1925315) (lf 1925315)) (node (lf 1056889) (lf 15838576696) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1597579) (lf 3309881) (lf 1044942872669356092) (lf 1597579)) (node (lf 352291) (lf 1135024766928781398) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 1080966172667183162) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 93467883945996) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3482023) (lf 990910671452045392) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 981863889644453904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 981902380672499858) (lf 1004400583371014164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980582645) (lf 1044916484390387732) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 878304192388087836) (lf 12013707411) (lf 12013707411)) (node (lf 133602945163411) (lf 9298275991627431346204) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 14967046232) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 882796790993616934) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 1080959575597277230) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 8855301941074556616748) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 118760409858116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 7748524331441874059332) (lf 10000343173)) (node (lf 774711505958748292) (lf 702640712344371216) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15906463885) (lf 9150666037728258162766) (lf 15906463885) (lf 15906463885)) (node (lf 16040714415) (lf 882782497342423052) (lf 16040714415) (lf 16040714415))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 6715389547731715719196) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 105014366765092) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 765702101975515172) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243039678521843716) (lf 774711505823563816) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 65424633258023) (lf 6863008542915004121128) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 108864469516344) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975708) (lf 108863060230186) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230797) (lf 1116999922186387510) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 9298276000423524368428) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 8707601867903835865096) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 15570108496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3293523) (lf 7969939303522319876164) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 6862963493724590800912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322785372643846045710) (lf 105012487716872) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507124990184) (lf 107762072190996) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892706443) (lf 878287698908119056) (lf 13892706443) (lf 13892706443)) (node (lf 129753983303844) (lf 8043564128240474112028) (lf 129753983303844) (lf 129753983303844)) (node (lf 135804250415315) (lf 12819152934) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 1044925280483213348) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159251) (lf 1134999476013858856) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058732695592) (lf 9298023796645367906344) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1585337443753328720) (lf 122608700489796) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 2056439) (lf 107764085456946) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 927847087293972544) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 9150449847353957941294) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 882780298319200264) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 134155988795496) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 115454224498744) (lf 77978150488493595035746308)) (node (lf 270365) (lf 1135020366734786638) (lf 270365) (lf 270365)) (node (lf 5973254153) (lf 8855301946572114755638) (lf 5973254153) (lf 5973254153)) (node (lf 139104396091627) (lf 8707809033486695284744) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1812045835) (lf 3309923) (lf 8117513257211776352326) (lf 1812045835)) (node (lf 128104447402121) (lf 7084387473004291375120) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965201) (lf 1004410478438940684) (lf 7583965201) (lf 7583965201)) (node (lf 66528306159701) (lf 7969876226739257507860) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 87970662170764) (lf 1135014318145765392) (lf 87970662170764) (lf 87970662170764)) (node (lf 11289668611578869858322) (lf 9298023790048298139676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 991321) (lf 13154902084) (lf 991321) (lf 991321)) (node (lf 16980599019) (lf 765703200144965670) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 878301994572759086) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 9297942734051098345516) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 120952453726271) (lf 1597603) (lf 1597603)) (node (lf 1056833) (lf 13556596796) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1089541) (lf 3473723) (lf 1044943972181000252) (lf 1089541)) (node (lf 1400995) (lf 1135026965952036954) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 9298276008120105762874) (lf 13893197963) (lf 13893197963)) (node (lf 7449960527) (lf 107761535320076) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957921293) (lf 3277173) (lf 1099005860212703312) (lf 24740957921293)) (node (lf 102815948431499) (lf 9298140877041540218896) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133264076883) (lf 1004410478975811604) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147479) (lf 9002956945263654748180) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 12013756563) (lf 12013756563)) (node (lf 16443138213) (lf 7084324435803647606824) (lf 16443138213) (lf 16443138213)) (node (lf 121510733373595) (lf 15571083368) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 1062940778772791334) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 1135014320159031342) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 8855364991469339918380) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 7305541231908302716936) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 134153572876356) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 8707755023276515573828) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 6346436645261274316816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906611341) (lf 1080983764853276756) (lf 15906611341) (lf 15906611341)) (node (lf 62129722695761) (lf 972854491232206860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 59926403964941) (lf 774704903452196892) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045637) (lf 1004411579561197604) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 107763145932836) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312389) (lf 837761900606865448) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 9150404808059149271080) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820701) (lf 115461539381304) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 129753781469226) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 878307492936286266) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 8855256906177794457646) (lf 1663171) (lf 1663171)) (node (lf 8121032745) (lf 9127297032) (lf 8121032745) (lf 8121032745)) (node (lf 3391773) (lf 120960372670546) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 8117540277710028996676) (lf 11208417415)) (node (lf 1384489) (lf 8855211853688846254096) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 122604673957896) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 120956211920916) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 878297594512916496) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 129753983254668) (lf 7084369465202851627036) (lf 129753983254668) (lf 129753983254668)) (node (lf 135804116164807) (lf 14966669354) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185305) (lf 7305793448880598712356) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429905047) (lf 878301994438541356) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 9298086847040151207976) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585337443484827680) (lf 1004421477313478724) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 2023663) (lf 127555295051826) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 963875884313002048) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 963865983540953134) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 7305793433487435923464) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 990889780730888242) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 1062968266563715128) (lf 1335429)) (node (lf 1319069) (lf 131952334995540) (lf 1319069) (lf 1319069)) (node (lf 7047094281) (lf 1116992771199762486) (lf 7047094281) (lf 7047094281)) (node (lf 139104127639725) (lf 81373255860236) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3244397) (lf 9003002008747719229510) (lf 9597722763)) (node (lf 1044928033423917192) (lf 7896071233846752313360) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63228026200147) (lf 1098983321835044876) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 891794095449096212) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1543675923) (lf 774704902311346204) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 981870486714220572) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 13557555274) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 11140562982) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 927848737299611694) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 8855256905078282829868) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 1004421478253002834) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 14764703804) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 127550328799292) (lf 4630585349)) (node (lf 10773348923201055662114) (lf 1135039060579942512) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410416439435) (lf 1135012667535818816) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 115458116829196) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940491) (lf 3375481) (lf 9003002015344788996178) (lf 9731940491)) (node (lf 129205167055019) (lf 6715371533333206204444) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 1004418175557320724) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 8707854076080038838292) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 981874339434151964) (lf 1220629) (lf 1220629)) (node (lf 16376021156) (lf 8043555127638289121320) (lf 16376021156) (lf 16376021156)) (node (lf 8191345281055680184474) (lf 16376389748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 8560199068592405823526) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85835946946058649289785356) (lf 927841589735833654) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 1135001672419541036) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 120959567364166) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 8117477227315245695044) (lf 13221798021)) (node (lf 96218610196615) (lf 7084306408210998558736) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137682572) (lf 1135039055815114836) (lf 129757137682572) (lf 129757137682572)) (node (lf 13577312605488510992464) (lf 90169885884436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154239495) (lf 107214597963811) (lf 3154239495) (lf 3154239495)) (node (lf 59927477723149) (lf 9150359765465805717532) (lf 59927477723149) (lf 59927477723149)) (node (lf 102762974726248130400518164) (lf 945860936114782244) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66527500640313) (lf 118758262374436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 92369916166184) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 8855274917277769089064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 122608700391484) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 972870983906426922) (lf 1007727) (lf 1007727))) (node (node (lf 990879889489084556) (lf 107214866645050) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565910645915652) (lf 8855274920576303972398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835915945) (lf 9127460872) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 120960775323736) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3490139) (lf 9003002007648207601732) (lf 1122313)) (node (lf 31338833174537) (lf 6862972500923845558288) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 1099000913752653832) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 81367887446036) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 878304191582781456) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142112669538808283150) (lf 9150404801462079504412) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061472918) (lf 882810541734133802) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521933528) (lf 8707745998485074772004) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805747849) (lf 927836092177694764) (lf 10805747849) (lf 10805747849)) (node (lf 102816351084699) (lf 1134999473396285480) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 1044942878508122180) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 13153894456) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 1080969474624847936) (lf 1269903) (lf 1269903)) (node (lf 7047012421) (lf 1135002771931168814) (lf 7047012421) (lf 7047012421)) (node (lf 16040943787) (lf 9002893888271801679880) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 108856349261880) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 1099008059235991608) (lf 1335431)) (node (lf 1581217) (lf 981902379597906006) (lf 1581217) (lf 1581217)) (node (lf 12101532535098593280008) (lf 864793388674187322) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175177901) (lf 90169349013516) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476787339) (lf 3375473) (lf 8117513259410799607882) (lf 11476787339)) (node (lf 1400875) (lf 927820693713305616) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 1004393986301149204) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 7748542319452104507412) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570256915) (lf 878297595318222876) (lf 5570256915) (lf 5570256915)) (node (lf 16308986035) (lf 8855419025868775440412) (lf 16308986035) (lf 16308986035)) (node (lf 12765696388745191374922) (lf 1826896) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9298289549712696230074) (lf 118758396592166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 981880387217866798) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 8855274919476792344620) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 1099000919121363032) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 108864805060676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 1098997064119550012) (lf 2483200005)) (node (lf 11611218085) (lf 6420169578360718196752) (lf 11611218085) (lf 11611218085)) (node (lf 15906463941) (lf 9298276011418640646208) (lf 15906463941) (lf 15906463941)) (node (lf 16040943823) (lf 129751768203276) (lf 16040943823) (lf 16040943823))) (node (node (lf 95117487743109) (lf 3219847) (lf 9003074078436385194076) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 8855193845887406506012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 46734814781461) (lf 1004396186398179364) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 747687702123823140) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 1116999920441557020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16375906452) (lf 7084333443002902364200) (lf 16375906452) (lf 16375906452)) (node (lf 1810525) (lf 105015306485810) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 97867943788586) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663780156267462668) (lf 981884785264377910) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922720) (lf 8855419034664868462636) (lf 140750441922720) (lf 140750441922720)) (node (lf 15503777959) (lf 7231862342004387381256) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 118760812511306) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 990899676335702084) (lf 2617434119)) (node (lf 100617059360903) (lf 9150341744470226436112) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 9298276025712291807322) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192107241) (lf 9002758786880050085908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956871) (lf 119859854393379) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125925) (lf 7084333436405832597532) (lf 130303739125925) (lf 130303739125925)) (node (lf 12617969311018801217558) (lf 1044940127917113380) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 113643749955258445145505848) (lf 134151425392676) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237139) (lf 1080956280485314600) (lf 1237139) (lf 1237139)) (node (lf 66524816023607) (lf 864783493069537320) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 122610311200828) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 972870983906623530) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 1080971125435793466) (lf 270359) (lf 270359)) (node (lf 5302181895) (lf 864786791604420654) (lf 5302181895) (lf 5302181895)) (node (lf 136355080093864) (lf 127552476479496) (lf 136355080093864) (lf 136355080093864)) (node (lf 3178789) (lf 127558113624156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9002920943954426413126) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 8043564121643404345360) (lf 57728185999397) (lf 57728185999397)) (node (lf 7583965263) (lf 1004396184787566604) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 990873288056438804) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728588) (lf 927848735286345744) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 131403384971431) (lf 8855274910680699322396) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973401685) (lf 1062972119015325738) (lf 5973401685) (lf 5973401685)) (node (lf 8389615707) (lf 8560181053094384680996) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970997764232) (lf 981879287706239020) (lf 87970997764232) (lf 87970997764232)) (node (lf 855786745484361882) (lf 9150666016837537234984) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 1099000917779185732) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 14093533240) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 1135014321366990912) (lf 1564823) (lf 1564823)) (node (lf 5436399625) (lf 9298239972726016966702) (lf 5436399625) (lf 5436399625)) (node (lf 9224444023324234301610) (lf 8117459179931387346952) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375405) (lf 127550328635448) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 945863679390810168) (lf 90119)) (node (lf 1318945) (lf 1080977171206242382) (lf 1318945) (lf 1318945)) (node (lf 7047094341) (lf 7600923349557583544374) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314407980) (lf 990866690986868744) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11342585993) (lf 3539297) (lf 1062958370958999622) (lf 11342585993)) (node (lf 10920940896786378424328) (lf 7084369458605781860368) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 925777) (lf 122604942196748) (lf 925777) (lf 925777)) (node (lf 9224480056519836713138) (lf 7453367392674450538516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 1080971122617221136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071961176664227982) (lf 8043645193033766928412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 729173) (lf 1826872) (lf 729173) (lf 729173)) (node (lf 8255266875) (lf 9003056033251550101540) (lf 8255266875) (lf 8255266875))) (node (node (lf 118757994430600) (lf 1116999921515298860) (lf 118757994430600) (lf 118757994430600)) (node (lf 35738222026797) (lf 7084333445201925619756) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 1099000917913403462) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 16375513144) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335443) (lf 3326265) (lf 1098986069003108412) (lf 1335443)) (node (lf 417827) (lf 1080983768276009050) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 1135009369000935482) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 765688906493804556) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 1044953867785797712) (lf 7453250302387237781643)) (node (lf 102816082665643) (lf 1080943082922999824) (lf 102816082665643) (lf 102816082665643)) (node (lf 1089988771729391762) (lf 122605479067668) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105330) (lf 7969939277134040809492) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 14161191059) (lf 14161191059)) (node (lf 133603213598867) (lf 6420241649148895789096) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 14765514844) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 909818389160493094) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 1080971124630487086) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 9150449846254446313516) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 6051162634893771505672) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 120959433146436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 1368103) (lf 8043483056850111528976) (lf 1368103) (lf 1368103)) (node (lf 15906611397) (lf 9298239990318203011150) (lf 15906611397) (lf 15906611397)) (node (lf 8855513644349823500462) (lf 891789696731381772) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 3539325) (lf 10537246853) (lf 10537246853)) (node (lf 59926403964965) (lf 6862963500321660567580) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327403610181) (lf 882810541331480612) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 97867541135396) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 774711499381112872) (lf 10537312403) (lf 10537312403)) (node (lf 65424633258007) (lf 7084369471799921393704) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398294557) (lf 122608834625592) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606910172) (lf 11409162282) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88521223348365) (lf 1135007172595253302) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 6863008546213539004462) (lf 680003) (lf 680003)) (node (lf 8121098345) (lf 91268592222216) (lf 8121098345) (lf 8121098345)) (node (lf 3293461) (lf 15838576720) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 8117513256112264724548) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 7084324422609508073488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758551566) (lf 122604673761288) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140753663541484) (lf 9932767252) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222791) (lf 756694357259911184) (lf 11745222791) (lf 11745222791)) (node (lf 1062944631225090188) (lf 8855220867485170778140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748119) (lf 1004410480183771174) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283625) (lf 1098968476816965668) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 927833887852838952) (lf 1531963) (lf 1531963)) (node (lf 1585317652275527712) (lf 945863686705791044) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 2056431) (lf 111062620389426) (lf 2056431) (lf 2056431))) (node (node (lf 10551816850932691550222) (lf 927848738507571264) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1035945575865442498) (lf 9298023799943902789678) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960523) (lf 891787497708158984) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 134156257230956) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 134148203872312) (lf 1106053)) (node (lf 4362346513) (lf 1135020368882270286) (lf 4362346513) (lf 4362346513)) (node (lf 7046995977) (lf 9298023804341949300790) (lf 7046995977) (lf 7046995977)) (node (lf 16175177963) (lf 8560262102494514708488) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885787659) (lf 3342691) (lf 9002956972751445442630) (lf 2885787659)) (node (lf 128104447385737) (lf 9297996761853464100880) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 122604942393356) (lf 1728595) (lf 1728595)) (node (lf 68727597867109) (lf 8117450179329202356244) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87970662170760) (lf 756694358065217564) (lf 87970662170760) (lf 87970662170760)) (node (lf 11289920815357227327522) (lf 8043708243428550230044) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16711885015) (lf 14966882372) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 8707628905994274553894) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 837765199141748782) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 6863008545114027376684) (lf 68723570860077) (lf 68723570860077)) (node (lf 1089999768120737954) (lf 122610311200848) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 17249050873) (lf 655420) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 872488965) (lf 3506491) (lf 1062958370958917692) (lf 872488965)) (node (lf 1466531) (lf 1117024659922944112) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 8855365002464456196160) (lf 15772377291) (lf 15772377291)) (node (lf 7449927759) (lf 108861046964236) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 3309941) (lf 8117540285406610391122) (lf 9887652990688889487364)) (node (lf 129205167038635) (lf 9150666003643397701648) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972369477) (lf 1004411578487455764) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 8117540251321749930004) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 89620667334684) (lf 14161240211) (lf 14161240211)) (node (lf 16443138197) (lf 7600833269868454576168) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 15839256684) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 7748515307749944885286) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129237020685) (lf 878304194132918326) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222010401) (lf 9298086849239174463532) (lf 35738222010401) (lf 35738222010401)) (node (lf 16577798375) (lf 7748263089678137262088) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 111063962566726) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 9002902928456405270596) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 6420223621556246741008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137682628) (lf 1117012562409111636) (lf 129757137682628) (lf 129757137682628)) (node (lf 70926084186193) (lf 990868890010124300) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3154255887) (lf 3441023) (lf 3154255887) (lf 3154255887)) (node (lf 33538124849165) (lf 7895981168451274506268) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995510293) (lf 909832139095752740) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 108862657576996) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286293) (lf 864783498371137576) (lf 1286293) (lf 1286293)) (node (lf 135801968418983) (lf 9297978760649094119464) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 127556167467064) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 134151828045866) (lf 1056887) (lf 1056887))) (node (node (lf 720662262378037388) (lf 927843788759089210) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1728707) (lf 9297978763947629002798) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 107761266884616) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473693) (lf 127557442535506) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 9002983993249698086980) (lf 13355901063)) (node (lf 31338833174565) (lf 9150359758868735950864) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 1004418174752014344) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 127553281785876) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 819744752043212816) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 7600878299267658596380) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 105014769418282) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812360920) (lf 882795692287361060) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10134659209) (lf 837764099630121004) (lf 10134659209) (lf 10134659209)) (node (lf 67623924949035) (lf 963862685006069800) (lf 67623924949035) (lf 67623924949035)) (node (lf 876645) (lf 990899676335603775) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 129754318340146) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 963877535526600768) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 981880382318870574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 882780299124572168) (lf 15906726091) (lf 15906726091)) (node (lf 3260711) (lf 945853783786258482) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 1098997064119550008) (lf 1597573)) (node (lf 10805813393) (lf 131954482479188) (lf 10805813393) (lf 10805813393)) (node (lf 7047159817) (lf 1135007169977679926) (lf 7047159817) (lf 7047159817)) (node (lf 15906726061) (lf 666609714423037964) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403029131) (lf 3309933) (lf 9003056051943247773766) (lf 10403029131)) (node (lf 1044928033423917192) (lf 8855301925681393827856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63228026216531) (lf 1099000914021089292) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936103172250681428) (lf 7748524305053594992660) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1812111379) (lf 783712100156727324) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1080949679992766492) (lf 12282388627) (lf 12282388627)) (node (lf 67626206978123) (lf 14966931530) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 107763280150566) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 95668451049518) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 9150404810258172526636) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 1098993770618060882) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 15570108476) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 129749620490300) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 1135043458626453624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509461643) (lf 9150548936441364922432) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194343) (lf 118756651761676) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049483) (lf 3424633) (lf 9003056058540317540434) (lf 95118293049483)) (node (lf 6862972516324592599178) (lf 6862945485923151052828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045651) (lf 1062972117538930708) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 9003001981259928535060) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190509587) (lf 981891931620196380) (lf 46731190509587) (lf 46731190509587)) (node (lf 16376021140) (lf 8855211866882985787432) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029675162) (lf 105015306289202) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 8707773021182350671910) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127537679366701088780) (lf 927848737836482614) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 8855401020266358947884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 127556637229126) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 9002920942854914785348) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 7600815242275805528080) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062970471896088716) (lf 1135043453861691476) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242064) (lf 738671708118220820) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301723143) (lf 107215269134371) (lf 5301723143) (lf 5301723143)) (node (lf 11068532865973856059428) (lf 9297933718055750565916) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1761367) (lf 1004418176631062564) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 120957285662756) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 963862690173468712) (lf 3691175955) (lf 3691175955)) (node (lf 1107989974220062870) (lf 9150422822457658785832) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 14965932092) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 93463857561642) (lf 974959) (lf 974959))) (node (node (lf 990878240020267148) (lf 981886984287633466) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13222035588) (lf 9150422825756193669166) (lf 13222035588) (lf 13222035588)) (node (lf 136905372803241) (lf 115457848393736) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473695) (lf 127557845188696) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1140924423) (lf 3277149) (lf 9003056050843736145988) (lf 1140924423)) (node (lf 57728185999399) (lf 7084333429808762830864) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998018190) (lf 1004384090159480844) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 882786895388934164) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 864780748316999696) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11142328850567594852366) (lf 7084387479601361141788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1004410480452206634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186392) (lf 9002893903664964468772) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563942549) (lf 94568939421740) (lf 14563942549) (lf 14563942549)) (node (lf 138001260109995) (lf 8855401018067335692328) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 1062957277017636932) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 13288128568) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 1080971125838446656) (lf 1564827) (lf 1564827)) (node (lf 4765294601) (lf 9298122879135705120814) (lf 4765294601) (lf 4765294601)) (node (lf 16846250187) (lf 891787498379329544) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 5369200696) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 891820483057057852) (lf 1597575)) (node (lf 12953329809) (lf 1080981569252753494) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 738667308729532428) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624270987) (lf 3408241) (lf 9003002010946742485066) (lf 13624270987)) (node (lf 32438747504683) (lf 8855364976076177129488) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 1004396185324437524) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 9002920916466635718676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 819744752848519196) (lf 5570453523) (lf 5570453523)) (node (lf 16308920467) (lf 9298140883638609985564) (lf 16308920467) (lf 16308920467)) (node (lf 12765561280206010400794) (lf 14094426194) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2072701) (lf 120957419880486) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 981891932828155950) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 9150422824656682041388) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1062972122370768988) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 111063828348996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 1098999263142838332) (lf 4630683653)) (node (lf 95119098552453) (lf 6862891436130552741904) (lf 95119098552453) (lf 95119098552453)) (node (lf 13624713357) (lf 1080977167783460942) (lf 13624713357) (lf 13624713357)) (node (lf 16040943791) (lf 134149814779916) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 3375485) (lf 9731940485) (lf 9731940485)) (node (lf 8633913991695749628042) (lf 9150341751067296202780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 12819136548) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 8707610890496253411364) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243039678521843730) (lf 1134996726765027356) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1499191) (lf 7600842277067709333544) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 12818284600) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527069) (lf 11408965674) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736230924) (lf 981891933365026870) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 9298140892434703007788) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 7305649318299359805448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 14093533264) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 1044942872669454404) (lf 4765048839)) (node (lf 127005875364007) (lf 9297915697060171284496) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 1004384089891045384) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303419347177) (lf 93468420816916) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 136352529055779) (lf 11745239183) (lf 11745239183)) (node (lf 130303739125901) (lf 7600842270470639566876) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104419557713788950) (lf 1062954526426628132) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955257345633878072) (lf 882795691481956388) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237127) (lf 1080956277062393896) (lf 1237127) (lf 1237127)) (node (lf 66524279136297) (lf 7896071247040891846696) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 129757338239036) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 9003001993354556440618) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 1116999922454822970) (lf 270351) (lf 270351)) (node (lf 56630687948871) (lf 7896071250339426730030) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355549880488) (lf 129751499767816) (lf 136355549880488) (lf 136355549880488)) (node (lf 3195173) (lf 129757136912476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9731907719) (lf 3440993) (lf 945864778902536262) (lf 9731907719)) (node (lf 57727112224777) (lf 8855220860888101011472) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 12818939916) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 1098959680723943444) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512728584) (lf 107212048072720) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 131403384971407) (lf 9150422815860589019164) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882133) (lf 1099000916034355242) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615675) (lf 972867685371740196) (lf 8389615675) (lf 8389615675))) (node (node (lf 972865490509791368) (lf 981891932693938220) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1126004372998078634) (lf 9298239969427482083368) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 122608834707526) (lf 1892547) (lf 1892547)) (node (lf 1056893) (lf 14496235576) (lf 1056893) (lf 1056893))) (node (node (lf 1826967) (lf 113262784577614) (lf 1826967) (lf 1826967)) (node (lf 7047159879) (lf 9298276001523035996206) (lf 7047159879) (lf 7047159879)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613)) (node (lf 3391789) (lf 129749620326456) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p35031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18342c7520180e216f41f751ff81ce038c01551fd802e09128fdc3a90d7a05841aa51f98f1a15a2863ce6d1f2a06b471c4f2f833e431a72dce5b0962132c2638e8a9d4f0e248fa4e5b9cb612fc25d8e8c9cb73a9c2699064894f0f3c2534e599cb2396c2698f2e9cb312fc25d8e58a3ef0e4c8fac54d238947ce1d580df220147c611485b3048a003c13451ef84160e248f6c18b037147ae25f9066a0d3134c25f9068a3d3068406d8204a3cf1e148f1849110e221cc46588c310f621ac3dd81dd09bd4796106888703721f4e42187d2a38b084c8e251e3831e1c248f0c4910a41477e10d817ca3bb1c441bf51db856a0dfa1ebc04907ad47662b08510a3af16cc2ee51d58c6e18d42c751d3875205841a851d18f0a1eec36b91cf90fe22de45c88b6a39b08342a68568a3973adc83a84bd216947263ae87650e81129e34284a6a387470c49e5039973e2c2c57f838715a9409e0ca80b7039d3ce63c8861b0e853cce2b087ed23661b0c27a4e5d9cba3ce425e8f329d073a0c81c84bd204d471e7d68e73097a3f4a253c131094d47163c6856922a6434228fc18d0922147a8e1c9f90712277a8d5c3cd0bf6163a5cfd1ab174e0e245cf51c1809a0b8412251bf8afe007c1344381874e0e028dec1e903e605f23fdc5e5011e15e4151888f106a1fea8ddc1f103fe05f28dcd1ad236f08540f981d2a36b049c25451b380ca09a28d8c55f0ac2128a8d7c5bb0b6e1dda188c227062146b610a817ca3570e341c98c20a3530b5470e51a7879e049c25351a58e220e028a2c7912289468e1e784a68f5b21e43d651a1843606128cfc16106ad46761e585b107d5466e827905708ba418a8ccc22b0b6609921ddc3a5043a0eea8cbc0cf05f1464e10b855b23250e0e1d38382a32b0e9c3888382a327065c0ea51918bf6029415e430787560c1a8c7c3a504320ee28c6ce251c560b2c71e518b86064626321863f0b1d461e112808f054946163b2875b0ded460e3be872aa303058c27947a5878a17a43d2917aa2ff00ec8bc517d83d207cc0bf517b844a024c15251798b360f52425c8791095435e0f481f30309222e8858140900721e43e347c9906a1f223fcc05504891fde2bd857d0e391fb62de90d68f7714242b44157891a08443c4862b0746033c1b3887b1102232c45287d5100623243dd88a322ee0be407e80ff0cae196414e85a900b2023c01785e50b220a943fc87f710f222cc3d1888b0fda00342bc824f02ae1ac40f3875903121bec1c151778c560e8c06782f6a2eb2304461889ea2e7037c08651718f260ef21dac77f073a084c1ca83b4a2df1e24246856aa2db087c1de513f8b3200cc89f50f3811e44da83cc59921e53bde2ce85e5044a023c89082a31deb43d43ee480d8e161e3c3bb411191762032085c11103da042a0c3c1870b42167483c41879dea166477b4183830607ac0c3516b826212aa1a4c3a10691453e1ce914ea2d301341225167906e45964658802a2c721f43e6c8c30f99458610e915f82c6061244ec7890c5211a432c889d10b11c2e386870b0b1d45767688f1b04e23752122c2290489099e1158266a1af08ac86b515b831a148a8acc62b0cb111d62b180eb08e9455e109914f22ab15ac8a9c83f11072214441515187420d6c8a7c213076d453602581210055452e0b0821d03094526384818f06e1451e1d38719228b18d43bb41d98abe0e9c38d877683af075c0f481d8a26715e48998608a287165c11c47ab8fbe22f43d551418c76199a89fc22105a208ea37cc7110eed1bd637c875d0de944f63c88740a27722543f051398e42182289bc02f01ea02ba89ac5792267224c45d8888a2631c84268869aa243088401c9120a25f178c302512d84420b0c11d512b8bca0b343025129842a0602893c0cb0382071c1025125908e22564598894a2471c8c34d47a18f4222b434d512185a608ea88fc6c702da0d5288ec097012a446e0ba816f040944662cf803f09a60f5288bc65f0cba1dda88ac4bf0236050a889c5a104754446363816d09e5443e10681e70ad21f54465887aa21b050c885c7e30f8b226c3e2485390a622ec3d751098dc21b9c3bb51078c72199a882c1ed03d60c1c3b68356a20717c42c780250579440631d83068cd71c3c29b460b8132032a303c6e50dda1dda2b7c60b0ade181a332c6650ebe19aa87fc5e30c1143f638c837e8243048c090820488eb191423a430587560c123a5c5630c8a11e23a4c7490eb61d2a87dc16102f943be2b184748feb43bc3fa50f98eb21964464889d9196227287bc8bb10a543d645d87f4a1e71c8c304482782c608123d4c7a9104d218e3d0886290271e8440947eb8fd622f440747a5884a1e943fc50f18c12214c877c8bb112543b61958e6690ab22f43f5430187560c023d2c7a510a91fa645d87e8a1d70f241eb50e99022439e45987f6a1cb0404871c88121c322943dd50df82ce05ac01550dd82d2059401550db82be057401543bd874a0ef286cc0cf01fd435e0388268a1ab157c2148474a1a720a446588bea1a30e741da50cf9c4a0b4c7a650cd9c3a3b6c865c2cd1d81432610a8161030908de1108236a18f1d8c3ad82ad070543167cc864d1f2d430e034806d0409384e86190c5005e00cc70950c5a18636cc01c8da4a18700c401b803d1b4d430616a82cb1c4942fe16582d11d81) (ReplayFast.packedGroup 6 0x4abe3cc8668a55b434439692ab915a20e2428c85111014aa60a6814700554a9e1469100a54b21b427052a3833249aa950d23f0cad4a7e20f8466a53b438c2b6529b83f605f294cd0dd06ad4a5e06c8468817b153c05e52538e3614ea05ec20d091a02b48b792531102078c87080fc816702f4059802aa52b14041ed92938d6a056c27052918c3a1992318c6ff03160e7c2a7877f041a21ec43e88290f9a22b41b98371037206ec396872b224e023c2f286710232181444990f5022215e415183110d6618c43ed528f810e041e10d8106a51b1234926528b82c20d52925c62924954a26067925ba1a2496c07e43278e2a0c9a943c0dd021d0c9e0cd832707094a1606f9283854e0c12940c7d3118d49fe0c7870906e549f60c78522a4f711348a0527980ca099a93bc63901c2441c086844521dd481e903856aa4eb16cc13352738c720384334922b08ed49c60cc8538a4df01ec07f526d8dfa148a935c4290a7149a62ce82d3224244ec3045253841a494a933c42908e9499607092638182043232dc76d09e9195632d87510ca94986105925f8f16434292ec0e10219496e3de883ea4b3037c1825257900220f292ac78d21a1494e8b79251a2c606ea404c8831011493e06f9230a49b1e348aa90d0a4970344233524981c24802923c61f01861162922c62924870f6c2345241908222a291fd2370ad948f68d48088a3c3063437e91e0a47718a432c52398ad648de44188a6a46b1efc07f523381be0a9c918c63b060948be3228304a45b18cc17c522b8b621772914cdd91b9e131c6f0522781fe48963df865890c7218c42452238dfa1482910c1fb0309481e39691e9915a21f28f3d0e301fd476e42587d6a3a31f6c43d51a980c2018c10247a38f461f5a872c48d21ca45ba8cfc1e71119465e07e86570f7f1efc454518b8c7211da8bcc6fd22b5455e06880fea2a33b342cf8edca28b1dfc2a78568a28712ec73251399b52377c1668dc8a26318ec181512d9062221a893c72b0b321cb20abc3a702ad444e02591268ff708943fd51058d5a479a881c50923a143ce1d4919ea1b30eac8c54f338456481a77bc22b1e651eee3c287ba91a708b488148d18b3244c2467c599227123361ce9156913b120444e48cb8abe47a2464c3ab23b51c3638691448f4b024c3d248c385a246a2460c3a3232d22f61e0917891770b4c77b48b9859a43ca459c1ef2209229601e9112910b168489648798442450a43ac78d22a10c36113830c8467088411943b7873a0eda17bc3a305ed0a9611282a4854708941514843841e43621a5c3a10695093e111824e849b088c12642518446094217cc3a305f10bd61d182f4884b0f14212434d87420d3211cc221047108d611082348477088411d4313844e0c4a187c227061d0ece1ce83b287630e741d843d587820f5224cc3c709311f2e42187ca9083210c4204831908620c2405c84310151efe42187be83cf22140f347d1910a1f4242fc88510bd20d644288748f7b22143de400d906a0032419c83510651f9e41a87e68f6f20d43db4817906a205a3d1c8790f451ed643c87b490cb21e443248a3914a228a42ec8a510b921464528850900f22944034801914a2002436c8b910d9213e45c884e915b230c4604873918621ca433c8c310cd20ae461882a8fff230c3ff47db91961f6a3d3c8cb0f4d21c6465887090d3232c434485991962162414c8cb1051206646588189137226c4564877913621da411c89b1045064645981908f6322cc3d84821917a20822bcc8bb0af11e7645d879c90c322ec430475991a61d62447c8cd0eb1223646887589113233c3ac47db91921d622bcc8890af11f6644785788faf22342bc41e78fb2079a3eac7d703cd1f2e3ed81e68f4f1f540f341918f960642006c7a700191e8e3d1800c8f3f1e7c006479d8f3a00321b8c39f06e10dce1cf8372884f0f14213449b878e126a8fcc21323f147c614591f0a3bb0e9c8ee43d787920f5a335c55f0cd546ce11591b2a30315848c051ab845a46aa8d2c3a72349464e0609192a36b0f3c8da516f842245ba8a7c78d229d45ee2f4917aa2d71a148b5511987824462890c59d224145261cf9148a2030eac88050fd874e43f2181c3ab06050c261d5830888f3158c23c42b7845a0ada15dc22d05750ae611682b88a67157c2994439879a10e2239c56308e511c62b1847088ef158c23b435387520d4a1abc3a906ad0d661d4835889470f3c2514385874e0e121bfc3a706fd0df61d3837c84d308ac134426584560992135c22b04d50af611682bc89570f3c25544a5879e1292131c22b04c50fb61e583ec89ef158427b44f58ac213d2279c56109e50d461d4835086ab0ea41aa4329845e0ca215fc22d057d0fbe1e583ee87d70f2c1f543e787960f9a1f4c3cb07d112a61e784a889df158427744f18ac213c21dcc3a50771480631c90d48a77157c29d45378abe14da29ac55f0a6914e62af8538a37f0f2c90051b1879e46c28c8c22d232116362c691bea43f08648b851118ac2444288fc3a9223d487631d8668a437043c0348266a433436c0c047c790f21f1c0a047f391721fca40dc8b91035485e0348204a42b483434c52138c76198a908c21b021d483e0cb81cea41b212c4574e5d9cb23972905c2190779482640188aea40f01a48ff8266a40b16ec2d986f0a407)) (q (ReplayFast.packedGroup 6 0x31946a6d43b047134dea10866d061634dc6a6869898cb3394137827118c950fe6728247052135369f9830b1a6e12ec6a6543d89761a62a1dd3ff0fc950e61d383ab0be25062a1bc2d3046d233e2f288cea86b024428a8426a86708d4a12d13b0c0933966729425281e34441fd8d1aa84b509469554319a1a112c697542f8cf2468aa16c11b028150961d48ce5075646641468c63285a3394a0794251a1950b61d48ce5075616cc1358d51801e43aa69bcd51065e34daa15c6eb0bb150a608d83a707524fcc194867b1b2d509e36585d8a84b0fdc688540b874e0ea41d582b928160adaa11c2dd27c935d66ba85970b2a331a6bacd750b463372a10c3a70752507e0928328982b0d6c60a541d8e7e1a9aa0dc679234d506604c82bea82f023c05754158af609aaa09c5fb014a0afaa08c03310f1503e1d483ab281b16f4038826aa81715ec00c826aa813167411d913b21fd501e3ee87e50fc243dc3da8895084a02bc2428604a7fb02449fe54058c9a1812a01c4e32803019c1f653ff90960f529fec7e527f71ed405853f9839e11240e953f78cf21a9a9fac03d02814fce1d383a927e304c43428328a7df08cc9f6d3dd015d000e0018005054a43a418953eb83fa07bc0be53e9874e0eac9ed53e780aa43aa9f2c3a707564aca9f1d20902811f1e338811927c60c443e38814a7c70d7c9f0c14124121a629efc08f01614f763d887e0a7b7026415b510b807a05048858238a79307f40f793c8a7b305e414853d789c6469a9eac4e327a716c41f653d18ce6047c24c53cf808a43aa9e6c6992797226c3f1405380a643aa9e4d0eb07ae014c0be53c78cf246d29e2c3a907564f0e0328262a78318ac32b53bf873e1bfc3ed533d83da07d499e53bd8f16496e107925aa77715f41f593b6a77308b41158302a76f128427b53b58f320eea9d9c7950bae198a968c68325a14ec637f872ca75f0c7c099867906714c8601591ff26414eb601e8232a7570c1418382ab04ae163a9d4c6ad0a0a1b5a9d3c62b091619629d2c1ed21dd4e8e3e08140a5ab036496a486f8eba1db43314869813e0254229485d8182085c0ea475181a221bc434885d10f611a43a89390a74308741dc47ab8f5608e29cfc1a30e3614da99bc77f266d4e7606d80dd00554e6e0ca81932733020c03f802aa72f062c37f8370a72b1dfc2a0856aa7271e349c852f98422120c97c5391842212242b652b787320a7c95b538f8a9e06ea9c6c68906754e2e2a78b74a71309ec76c53879db609f47f153859b963e0c13f8ec8a7074374015831706a94e0618d83808f9f228c3e7514d813208b48a6421f843e0ee29bfc48708f62c429bec20d031a150c928d2510ad14dee71482d31d9140ae3489102a04740ac81183f520754de69bc8bbf0a862b5a9bcc5410a9e2b4291dc5c924754dde0b684f6a6eb1bf490353738d5a1b629b8c12f025608129b7c5cb08354db63af83bca6d7377c1fb8fb8a6d30e9c0cb8204a6cf065c1c15365833210bc29c53638e2a1c642c753618182042a622c47b18892a865508aaf09063112550c48d09022a829afc64501d611da9aec2c5197d4d6e7658e2b058a3d021a4c15b069149fe1c3829f24fd4d661b9935721a1495614f83870e12063c92a837326af20ac41c5355813220062f882ba8ffb18ac1c3829f05b21ff44009165107a0bdc0ef925ea6a7084c92a5351891211ec550534f847a0bb29a6d2b92697438c07e52f78f12084497b534981ce097418353478086032a02cc059049d4cce3229332a68b0c040fd8358a6871bf43965341a2b2055a993d32703714cfe42e8880a67b03240e7533b82da13d299cc16309e94cde2b491e90e55481e3bf9206a66b47fc1834535879e0f3429a533381d60c1a998c19703a50d2635a8348a65f11d48c8922e886310c40d08538a5cf18a43dc87bd10b2229c97352a5a54a216a996c19d04094cae29c81f521dd4c6e1de875d0ebe4c6a994d28103754c9e3e8882ea64b012c30553238096032a990c2a906094c7e1cf88290f4e0dc40aa830b06a94c760fa8538a633094c18183010eda4c6298dc253060e4c660fd8356a62f16f403883eca45f03ac91753158e324c4e1578382a5a70e9c9695311808a46a4015530fa3d215a2986c1f5021d4c2e1c992fca4d71c3c935530982c20602926c21324994c1e06d810ca60b068c1c052ef855a4bba981c21503a94c06439887ca5ff124428e52fda1a206ec97dc7d1107d4be606880fca5ef18a40689196a5eb3f1c1688ed0a5e71e4430d9140a5e3058c27b52ef864200aa976c79922d94ad60c592b4a5d7064c0ca802aa5d3066c10252b587224ad2973c46907fe1962972c21f22e14b8e29084b10e514b862e5807b244d4b7e0cb9194a59718ac067887b1102459487088a322ee4b2c07e52dd8eba1d943a352db8f6e226296cc29f1e814b5e35f8776a5ab18cc23352d38e2a0e04968c67f0eed4b3e10c879907794b3631982f6a5970b3432b52c98ebe0c1a963c83f110615b2962c03b01614b0e3ce87dd04754b060c5838903754afe1cb878121a14af610492b90c630e4431852bb819e03f295cc54f0efe15aa3c9c7930775456644088a321c221ec8b280cf0c564564460827901fd4ade0c592b58dfe0dca959c5f105714a9e31d80df0cd24a9c08748278ac2209a958c7812559) (q (ReplayFast.packedGroup 6 0x34b463988d319da102c34a4cf18fa61d62674c695081633a234ad44b0d2a33a46788cfd1b2933c6337833119fa3672674d44b1a1635a234ad44b0b22518c34a851999ee14646b48225059a17941e391351ac91a56a318ce90d2a33c43688cfe99d30f04a258591044a179467e8d950662367425d917f108a15e42d485a719d11a562c88cff289633e41e084bb22fe212444d86950e4633ca67fc33119fd33f61fa840f28ba05e463548cf87821334467912522fd33b602890ea98e734b463988d2996f234c6968d0319da31ce65b945d1b0a100c1ff8c7302f23662676cca319da234ca318d0319fa34b411880a90ee61d8433182e71a26512c6904d138442165c68b945d1a25345e2f285a71a3a0f1c2b0855f0c9a44d45db84971779342e339866f1a720cbc6be4c5b8a86316a676c8d328c633b267ec2d3058a33f2681cd2d28d6234c21e8d0e91a751cc4698d03007234b42cb8d171a620b4c89085e301225202681c447198351fc68748d39982234a670d3cf18c13306660803b1a1d330601690ea91a734fc6988ce10d12317ca258d0319820b043b481f90ede0144122832b07021a1c4698d0b059233b2469c773040617c415c88d304ae0c1a681d47318be111c6708d0f289634b42c98d171a42330404884bb07aa2114426884902221edc44d80b11a1619bc1958d030d36047c1c8831299c351cc62f8d3f19c251fc2238cc9066235f2a3fd46b1a59338667083311b4534fe62f8d3f19820cc469a4d3fa8e6317ca418d171a5a1644a25947f00a61a2469685911a7e343aa3fc5e30122157c42688470f6e51faa41c2d51a1552062af87e50fc21ed4a3fc89501621824a3ec1a70e3e1572a3dc3310e8551e62f882bca8d7103c1fa84071afe51a46364d3f9a5a1d843b786f10816476469f51bf84261e341db915323f134fe6b68d9d1a7e365264ec5610ac616a42d38c9d237e32ba627d46b189d317e62f8d2ca8d7150c58c4c5f99660fec6579469082a317a94ec5610abe51aa673c48301a2084494e80fe8a3315842b185a90b4e339c8df8d628a2f146428b919e99d315842b18ce9237e360aa39cca300a651caa3bc5f10c4151d691b8656a8e702a4228547187ae46ea444c6d7116e2222a37d1cf0db951b690a83d4a8d7129400990eaa8d315842b194468f431e8442447b381621ecc3e28144919f0b3446754678b0612aaa32c55f1636150c62854638abe158ca30c0a50bf610e263cc03f18f1035e00c80ca81a7034c06b879ca8bf15842af916aa8bb15842af856307ce0fa42bd8019087132560208c94a8b70d541ab831928b3096c2c7545781b24b32a2ac14f0ab9514e106944f0ad551463c4848d22de513e91b8658a89b030c94752aba5561caaa25c5610abe51228d8c6792361512609384a4a2d70f3c8b5544780ce0fa2a22cb1b162b150458a54438e36068c1c152ad8f021bf49564d4d8bc6166c6a65441845608a4149543b8a961a443dd91cf0db150e63ca86f68df31e4437c48a585a62292a14c5770935501e89080910bc6501aa10d10d224144d689a9404a75b1c3c2995377812202ba97ec1990a75109604885e30849321664281ad115e200c88a51878bca0b348c351238d8e4dda878c0910bc643c42124d9b855a067c1be4003800615c411a87dd21ea04446cd4003861e000c40987e30465366e187830d0aee002c1524d978fca212c6c9c0410b460f526bdc78d0ad535de2d0867104720c4408887dc9aeb1e9c41b4d7184164bf26b3c11f1acd35ae2d18041047533ee2d1804119f5359e339849a9ab715cc1994d5386820d8a6a0c00b062533eea1d823a99eb179430447d98626205c3ec4cef8f0e0eda66fc397174133562ff82e4999f050c3e2884907a92e7e2cf803f173e21341ea4b9f82322e7a665c5830d4d331e2d89402910b15d41884573910a15cc65f4b9f8f9205022b9ccc7173e0cac2b993f31a1a328468f8d09190a33bc4574cc7865a34ca5cfc32d1a6634345cf8d2e99770b6c9f44b9f8ae62e7c63f4cab8de232663689038973f4fcc1958b9e991700fc269811b18f305043e2884922312e7e6828d0905c2470434483a70ec61dc41d28ca11a3e00fc269866f02364fac14786f11a561b445cf86992412050a2b9c5730b3e34322b9c88527e60e9c1d48c8b1a6619ec194832d065e044c66a8c99097a00fc2ca859b0ae215cc6728223074e0ea433d832900360cb466e8c7919be50e465d81410f82218424c84d7088a333c049879d00be4f4c6654c8b998e0cb46bd4885a7e6339411888851aea168c2d0859d1916359c6bd8d77065e19eca1c8d411aa632ac67a826f007a33ec16193ad0fca200c0a084b9096635c46b5873f1a6d35361ea91250c0934fe25d83d49a6f1bac3534885910a32846828d0d27e634dc25e8d1e9a6f33940208d4c99f7044ca144cef9096446264ad43b046d324625f811b1115321625f866f224522166868ce50082221445887e7047209bc682488580820cbc9f98ce5110a324464a8c8509763532442d4210b060cbc9f994411b2634dc6cb8d33110a33bc369817919f522164428d3f0da605e46ad4885808250ec4424d97874e0eaca0c4d37a7e60cbc6c9804119ca34dc6a6c26f1a99364e6c98d97095e05e46cd4d93898e12ec0bc8d92a8830cbc9f994411a6612ec68f54418082) (ReplayFast.packedGroup 6 0x191a843c16d06ad418602082389c17382c83083f7210d505e108850d0ada4f7687180f89bc7053c9914819a00a378c1fb900a869720641a553298072505c9ee8236837f06349949342837b06f40ed81be99e333c493554838a9e37dc8b181bea903134c67d532d9dc201c4996547398a630c41ae8c12981b0d7c606546b96c20d745a5545d94b6120452b543b80da09a2031c06309ed3be606f92109dc301c41334c2f88f630ba6b3c483185d1e7e3578d66832306443cf4edf80de13ac1f640d7801e035a6ddcedf1dc236ea6e1c3f31df136f66e1943b1b7a0fcc6df543b88021034776541184265042a1bc0e12421370e6e18ef107ee3bea770c3f71dc150d6a1a8b2e90a321442b6543587b62ccaa19c3db09c150a62e68b36a84347e48a98da2a8231e349638da2a80b1c248e853d18042032a9e7c55503494f2e28693bba8de15b29dbc25306ad4eae12990f28dbb1abc36e51dba3b644629cbc06723394e3e2418baca713086c0865375a39e15b29b9c19707014d9606f83008ca322044518650a6174c2c59b535580ce0faa99dcb7f072a2d82996c6451a154c865b2839915714c2e2e38b388017050c00580b0a5ef2cec559839716594b9e00c82baa583028415d48cf832604ca1e3c3c7119d4afe2ce9432a57700e4a1052b9a7724c82953d18927554a8e23e92e68ff70b343fd4ca98a7e32a234ac08f0d29359e3bd8d66990b1664642528d8a824dd23a8c47f0ea14a2624292f6a4d708349c75245841e4a22882c5032209344e2d68d1299b3083466c4cd38422334a655c5431955478601c9436a2ff00f411c46f9874e1be2452c221114944d601d83d4a1ff166c87f510d843a05f2872c20f257502f61cc80bca15b11f4922509784224a32844c54723c1147e2a3851e85470b341514d79851a35e267fc16919fd42161c99260a0bf1afc9db504b87224e5a704c55726c937fe10592be9bef083495c4df38aaa49aa6f8c5572545232638c88c887830f048bf4da38f1a0eca6aec0471ab9368616f9354844b04d41124d9f81c2462a6cec1e903ea04326cccd991b3a27841c4893e9b3b0e2c1cb89229b33272c4fd8391124d36561fd84071dd925d623d89748547023c2f282a29b1f10b407284729b0b1b1c99d4d798dd6475a6b9c5ad0b5e1dda6a9c26f1aa5359e284943a9ac3026404a83049abf15ac99f84689abb0a3c1224d578eda1d9c34391d49a9f15fc2ec4d318e2634c26a5c06f07d134fe69f840907fa411a69fcdfb07e237c269ac1f303d60742698c199093a155c29b4d218036059c9dd4d178be610e2689c5eb0b1d2a7e244848708f62a7a685c5b507d5340e035820499ff09641ab4cfd85024e22676c0d109061192674cfc11bb203d471b4ce399fa338c676840319d1338e67e8ce31bde0fec6f94cfd99fe33b467e8ce899ff338c6f64cfd99da10548214ce999d2417a676c40919d933e61fa84071df133ce67983f507e242b2679d097080e4222676c40f07ee4212674c41507fa412a671cce31c120fd46fb4ce3880e0fc46ff4ce199ca09cc1378d4e99b7158c070820499b3150c2b44c9d8a06327266bc63d0b1d334e067848d269645ba661c20d0f1a4c2a466c78d1199330606884850c5211a265ec67b0d4d32de04c82bc9197086c46593990abe4cb23cbc797077532ae0c68c9e995313ec8f193010acd329610681b8994708442419394993f08340dd40d384164b02057c0d101a61ebc0574c9d8f0a4dca64bc8871082453a649c6710621136626c93d0991300f488682389907046c8854c81987e120c5534c7d8512022263bc515285250d2639c7e5100604ea259c11b0966050262ec4bf0d31316e9e5823898af12ec6c04c4584fe504245cc0990575089645c8225089a34b411288b928d61dcc3b08661089234b43b785631af2350c6b2864d06621bc46be86d11889234e1ff83f51ad922e628c8c80908f084487242258ed21d8411287471946089442383311172368c6d087271ac122e645c87210e4a357a45ccd9f0e463572423cca30ec234b43b7855f06621bc46948d351a0e1b4462e853f18ad17a662d8b22844b14641128cb30662363c69687690ec207c40fc876f0e8a323c170832b1aae36446a58381077a1bc439286d1185a2f141c38c3c844b14644238c7705c222e41128cb91a5a1da43b081f103f21dbc0e98ca90706329c1de8caa844b146463b8445196222e464f85e9044a0f146968c9d065a32946548369236232d422588cf0b2a32b2467c11f0ce61f6245cc2e1238201343b481f90be2026415e8381065a026440085f10ed21d840f881f903a61d1430592a70c41211e3b987690ec2211c2f882dd06621d143348620908f233c45c88d303f21da41c18d2d0ec21dbc198832b0de21d142258c7d1912325c6418847190d234e2258c92919f101c69648b983f21da41c18d2d0ec21dbc67b8d731aaa0cc41958d7d0de21d1469c8d43108f1c941b486d1185914664698519087a330234ac2c9036602c228ccca318e632dc46985191a5a518c65e869519b6211c66485e5059a16446699405112e1ed445c8ce0908f1794166808f0b220f0401d88cf19c6512c66b84b522fe2114426884710c21edc44a832f0162182466185491acd1a5621d8cc919fa102c66c45199a5a31cc2c888d328c633b4a258ce90a32)))) (q (q (ReplayFast.packedGroup 6 0x4e74087555b8d0a556a9f7c08f058a4fbaad0c59d047151ee3b3875f28f5567e2cd8186ab3b37547d0959b87ee3ec2ac8cf751eee0fdc6e5536ba6d63eaaac1ced105a638ca7dbd5832b223edc1f98fa8ab230ffc2058f9c9e9b3d34ac855999bba10347d455979e860b1c7664f459d9e0b1c7a2557ba17e55ec7d483f11f6d42fe7d08fb107ea3f127a6d0bf1e9a0b0c76d55959e820b347cc50c1859243047a6559385963d1aac8cf411f320b1c765558f8f12513aac6c18b1ae154f6320952d0136058ca9e54eba9d605f2ac5d37109495166a2c8ad3070e2bf2ac4c29f28ad561ea4a85c7289d56162e386589d533aa425d8e8eaa4306342a18ca4a86f021ca1b4c2f890e30baa1bcef90c3217ac0439521286d1ff63fe89e8ab073f5c7d983f51f495236243948caa1f1d9c3b6950eab03101c7d2557f8f160edaabec78b0cad32667c78fc91f8a32647bd5143a28639a2abdc3fb080e3e7291bd2370ca955e6963914eaaef3dfc7eb86d11fb555d6a7b9575045e335aabac31d29ed4a863c492a0aae7084c3c6856d22a64d4aab8c75f0eda55be35286f0a8b71a94379545987260e245ce5329a9ca516a50ad4e502da421ca64945892ef0b1499447fd92ee28544cb87fd13a553de8ee94f7234955b635684daaad7030c22941b98dfe062c0dc55698dfa06342a48520837306e43965567854e0b92896c1270d0d30b66fb912d25692bfe616838b072e2bfa616cb25071230b211fc23f010a0a6aab2ca3f1535029e0f981fb014e436aab1c6910a12152c99b5561845a08a4171555f80be093a51fca3f14820e4454650d3a1a64ad251fc38b072e28faaaec2130ad95226a44802aa42f0a6c149808104d542463ba87732122485c13553dda7ba15aaa9bc7672a6e47529ddc7850d5a140c9dd555b826212a2aacd48f09ed555e0b09090aaab053c8d655538aba113aaa8c1350671553e0a7833caa330c54a8c8380aa9b08443c284892795552e32e94e0aa9311ec551554786321a1aaa2c3cd0792114aaa1c23d052555060989122a61f153c9874d9b862a366aa44c7750ee604a4a44553f85120d5a428c851083554f61f684728c8f16042c38646a9d30f2ca74553b8b6a0fbaa74c3cd29d2429e0708472a12301b4a914e0f87961db4148908100e2548a6fdd0a71c1e10541fd8dfa9c1f383c1fe9090a10333fc9c14e058bea0afa69fcd3f1c0a416c1fb9080a14f38148538403210154e62da83e6987730ec5848391183d54de3518f388dbf534436f54f583d653d2a9ac23d053554ce061810aaa630ba41c082beaa5f16b42db8294a9070834a4154e98afe53a2a91c7750ece1dcc3af9522a17741d485d83f5212954b63ba87732a57025c04a8204aa53013c0654a5788f6295aa47c06b07d5138635683db291e1382a93c5f505752de62808b78aa4b02841025523a35e09aaa83d0db2a0e00aaa90c5ad0b6e0a62a8fc47b13cd547610a814f2372074c0428081032606540158229045e0cca855d0ab07ea420a986c1e92619546e18a91a52a3307cc1aa551783ea0e12a79c1eb29e5434e86993b0aa2b00641f5540582aa0d6266cd40519b1544e1e7939f145952962a794a524d554462fa82b88c1701343055373863a4dcaa87c6a30d0d4d16116822b045e4d12952c47b07b64a942b6550d8b5a176aa85c3cd089d4a9699f929694d31224534506381b211ec9524cf399e6418aa84c44b0cc9541e0a4817ca9d753ac0c15505845608a414855038422120c2b655018afa160c32354ff87b61372982c31d260953f68b48245008e042aa7dc619089d53e61aa835302d2099a960c37f25820e02a7bc19f057553d60fd810ea9e707ec08654f183d20ef2a77c15509ed53b60c191ad29d7058c28854e98b0a191a1e3c227078d499610b9264a9cf17ac31054e5845608bc1a951cf8bea22e236dd1cf0db5538e9df86ff072222fc39554e18b5a176266bc64119ad537e18e8380a9bb2b4c1cb8bc2a9b71dec34886d8a9b3065c8d254d384a6534aa6bc55d08ad53562e394c6a9a70c641a954c58ebe1db4a62416b89e613bc0b583eaa9a30f3c1e584eea99f08bc1e786850b1d4c6e98d94cd84a622caa65c985130e163aa64c31906a9531e1ae86dca98b1a8437854c382c24682a60c31925152ee62868501177150a62e39428a6cb08b411593648dbf437c27a46db8dbe1d3c36d54b1a9622f9aa5fc199095152f60b1850f09e952ee0cc81d0a97303b410254b7841a2902534c47b14d1394e7298566a96b027415d52a582b64a92a59c6fd031a1cac0dcd281037152c65f2869117b94c3e98793b0a54b0f6c35a92a499e733cc83b83fb209d49c62e6841ca43749e490d45598ab249c2a57c7850ad952b618a911ea95705b41ac54a982b6137a8f2d1e50ad5529e246848114d152968b185689ca7458c64f4e519ca21b4472954a380ce11ca779c3f11de552462439490a9431dfc2a585688f47108c3d152a5a54a11a2780ccf91e01527e2a78397284152761298292a0c733cc8314cf999f23bbaa4dc315234952660f98358a92f143c1f3548d8b8e084ca4651558f1a45546d154958f1215b2a49c7890ac952462e3948ca91f079423447ab8f5601f2a46c50d0ca1522e02083d48ca31e24328856ca91304b410254878e4e1c8c80d54858346066c2545437a86e) (ReplayFast.packedGroup 6 0x15f42ec5077ab3616c42ec4eb99d7241da9c2d5f52b7e4e12a19c6ad0a0a50cab09c57d291d57a6af48fa71fc2134c7365611899e3e8ab07c3330cf60ca2b06c57b0c41582e044806100ce11da9dec4852779580e7c196031d91581e1f395ff87da01ac87755f782f20cf2af8c067011157767d3840f1bb556de5b985c716e13f3e7e78fa9097a39baacfcfa71f9a12f4736558f8c3e1d22ac3c209073202b40df55758bda1882ab8c783090e561aa98c55b029e543e06481d6a9d343147c754d38b961962963c7870426453c28692c6a6b31d9c3ad8666905717443854805870e0a7c3c5862b100a0bdc0ef81e326b120164029165105620dc1b981db24bd53261c392d8a983174c3854c838bae05163ca8668827f168c25e8c82800b0514002813ea8f716c42ed54538f12514aa1bc5ad28552ade1c58ab69d2b06bc0d98e629d133a241fa8e94a7030f2caff5373814a504c9c0802aa65b2ae45b2839116a12c8e1c58b22a60b0bf4af54b078a9a14fc58352558a9a14fc58e47fd8b961952323d2550ece191c3fe821b05da0ba4aee85f5021a367406f80db2a6149560618646990b00dc64251c784264952882c53f22090ab615691c6a5c317fcacf52978d82532290cc6c129a5478638d9304a10f18cc94b4d218d7e348282fc59d23c13be636094c09dc31c549b945598e1e1562704c6c7210d1f662de8ee082cf059c82f40af8e2e3822045c08b015d089e11387d89cff122c9704e0f8ece1d7c2d696092ae125567c196071ee9018e03380628ffb187c323ce0f12aa50dc32385ad0bb9191e90c83c904363be44aa87fd1cfe1dd43b9866529e63674086818119b6036c06f81490c8e4c4290cce7f00fe4cb477cce7f07ae39fc03f89550ffa199408281030086383c3b680b5243257dc322863d0c823edca74846b2802543c77c844f2302162c199855523694866114947b23fa48624aac7670ebe1ff470789550b5a55c6adb8742aa7b563ca4a49559cfe0f5c73f817302f2255403f932d84364cb2a96cf2104de3b62996c10d2af6038468549558436383ca9691691cfe040c03f8083043655ec1e58ef9066516de2db932c8ffb186473f960d1c1e58241eb821b2bee49747078e7f25ca57ecb0495712c1a17fc1eb960b2bee1914a74807f0106086c2f580a9020654f477c8333029e052401595750ffa255428395f0ac17383cb05560d9cfe0f5c70796092ae239fcafd85eb0eda05e4199960d0c6e18e49aa94cf2b1958367078e7f2bf605e4199822f2c0a01fc041817304361dd43b3960d1b3a043466d80db01be53a40158451026214dc68b560d9c1e39fcafd960902f20ccc03f808302e6086cab8876d020654b477c83cf07965632b05c5b7265a55eab04c65d2a19581e1fa8f76ac0b1cfc19e560384e63c4ab00cf83080e3dd2affc5b50b1d57f6abb86d30daa3f92afdc047048957e67d295db9f82433e1f88fb2a19b4334aed90cf058a38f2afbd5f31f6d57d69c284c7099239ca713cb9304922e2270fca211452124450b4e1b9c3e0b5416582d11c35387e8658e1f058e389a865c2d3219557ce0338d0aabe33b547eb82731e3957be2e58650abdb0fc4203902c88d716d42359354abd70194ae255bd814614c40d250b797a62f741c48ae09d7342dc25e8eb8a38f067c1c15143ab7a450c8e355e9abd239cc2668e64abd313442678facabcf3b447e282731e35579644c856ea9270d745a454758f1251d4a4955e38b6e099291cc7892472195aaf0cb4507122ad213ccdcb1f0609e478955df965a2ce41ae8b28abbb1d9c3af832d0e85576e86682c7219d57662718132a483490492f55d78426083455c55d59f063dd42078dcaaba713341ea55d18b9a172c6295241a48255f2ae7c369158d525ea2c8ba49cff525c0854bab976212045d54e7b845a08a41724e779cee39fc25d8e7aab9b0d841af8b90ab9709ec6e355c988921d02ae3c5a11fcd252e4b1894b06ba2542ae2c5b704cd45467f384d31ce1404e8a885a10b463eb2804d00909a612f48095009a01212fc80355c38c9a377aae0cf49058e3f62adfcfdb09a639aa9c2cfad1f4a132c7324cfda70a33f46ee827d1b7156f68e384bf09a63e8aaddc66f0d3556e66ef8db9058e3722adbc6a50bb9525ead895b70c7216b470780bf0bba43aca4b959bab363e84adc8dceab37566cadc83f11ba1566eacd8dd4a92f56d4a2d85ad292d56e61fe84091f3956dead885ad1c1e176aadad5b5082610146e755b59baa10347d055b39f8e0b1c7a3550f8b1e0fb4015831f0942543aad8d5a52b5f013c87555ad88965692ad5cf4b1f2e0b0c76c55a99f5233ec76c55a5ab4a569e6ea8fc5081e3e82ad2d5a5080e10546e755a59bba10247d455a3a9ea4c340878cdb291d56369788510ab031d9c3af87430d464752aabc3892b192586a358b7c92ab25544b0850912aa253c4878ea712992de62868b789bd7555c6f58de5080e37a2aabd557082a103c8105557a04a102481a552fab023f5a707c0871c1e53aea7a91a0a9130bf4a93545b9f8237642048fa4a86f1d7c3b6945aa123436c0c24ef9845e5222707c0870216021c707943728f653d48ef4e0f9df254bc05f80b50eda0a6c148822b1c1e175ca74930d2102086c8484e0f845602d405f8e0f04561db4288821b29d6555c0a484f7079e)) (q (ReplayFast.packedGroup 6 0x10da782c69f0b1d3c0e78186d11e09065610a819503015c9e74984c31d1d59f611680670796010cb3e57258d7613cab8fc5f12e3d3b9e65e83329dcb0a241224a559dca1b3c7734a5194aa0d74528572385da026417257218eba1db43344d4186d23504152571fa8f20ae404e8306886f10dc877553b8c7254eab8ecfc91f82131c7d0571b81be0c1ab8cc0e12d294cfe0b186bb0a1e13ca856c0d10a0242b499f8190ae2f18643335715841a150c2b554af8be20b7c65b536f890e525443f884f090e4dba8bac211295d194e39491750ca55c4e0b0943aa18343048c648c391863b6c1678e3ca9571b1ca555711855e1c641c2570f865a447ab86c269233201a4182449b90c2126ab85c6790a4a12a2b84c253060d5c1e77c91fb0d4e0cdab82c6eb22855c0e35e90f2ae03153446656ff862a47ea930c38924c11fd616586090fea45eab7ec18b072206ea0dfc549037d5bee31c83e308ed544615b80e52a21324e29293c6849704441118671023215e43ce824b19255be62c184a8a53f20fc42f84850c52034494f80d1090a20fc41e87bd114603f491380a90bfe115296bc56125ad5bde2be85dca4d703249a7526381be085c9315127a5a20ca23fdc30305160b92359c48524811ac6414854f0dfe062c95a8391277e4ec4893926b0d621acc3fd5567847a559a9f0c66f02364f82b3bcf3f1ec20da47b941df8152034a080c0452ced03ee07d81df0201219e0f9838089ab15a426a886710f95bd63c0818d0a9235c29dec0d127795bce2b593010a455bc631c8668a9bf1c54a6f56efabc646643345237891a48dc8b75525856e0274a9256ed86c2453ab75c26f04e2372aae5d5cb1e255ba635286f4adc718aca27c78903221234a2755ed8f12064424692caa117149c25150098b3a422a73bd0091ced40d6b7195ed20695b9eaad9122aceb047cb3a56e58eda57ac1ab56e3a04a40841fd901eadc317542c756df8eca0e02b17c4512c5e1162b55d6ab0669303e3488c0eadbb556c9e38334a80f049c279508b80720b4ca035047a116411ab6dc57b0bb1588e1169622adb336143ec8e08adaf175ca1c56d58d7a0d52b69c31706a15b4697581cead9f475433153cb806e06b405848b58b3a509482f46dd8f2a199a1a5c6eb0bb9077628687850b9a0d7c12486dd279622d40ee834aad4b1a94b5256cd86b6092478956cb877a1e642ef4e959d2a38540d88e2aad93014412255bb8ac2158cb53520d8dd65632849c4bb226a4834add4c5b8b42316cadd508ba12612ec84556c7823612fc337849aad8b1f640759660ad87153c1069336ad8306448a9957e90e715148f1486b90e621aab5fd1d50cd149461069250ad4f16c41f341a183425a9ab3fc0432cfd5af630f82ecad7708540bf56b9865a0e02027d0eb009e042ab5bc42926555ace0d19253094e5acab5ac1a32d671c6c1c056b190824342b57c44f2b5e1152b56c5b128015aae2c586a6ad5319e48c056a7833a00aab52c78f0de55a8e21785550c26113ab50c75f0c721bcca70569f88e211cc3b681fb09ed5a760fa853aad37086cad1531d88e211cc3b3931ca4a7068c92956998aaa14cab4bc7130e2e163ab4ac63921dd5a4e2d084b70e4a56eab48c0e108ed5a3e3f3905ead1b53842ec85b108ed5a2e2d786bf0b1d5a263c88666ad0f0134065568585de5032b41c46d291d5a061689078acff026c015567d813200aab3dc095013643bab3cc27d22fd59de093802aaceb19cc188558f8ab6563ab39c2dd100159c62f18426a8a718a42a6848128a559be2879602acdb153c1cb9096acd71e242b551558426455263ec04700ca31f2a88d511282643bab34c69f19ad599e1d486bd0eed5996308858e9cff1e2c73f566180e25982b31c5d10b1d430e861826aacc316f41f5565f9dea08eab2ec6c309e9595e31d91012cae0c0ab2dc57b0bb937461f98dd0a64f062c99392b481c700640718269220119f6340867d0eed596635f87770d0213dab2bc0e3057959568ce85b1291e01c488056538b6609a2b28c6770cea1ddab27c209073202b40dd564d8dfa1514394564b872a4342b24c20f08fe49bab23c79522815916107838721a1590e1c081330e361c54251522d81b248b2a90c3972a41341e6838d05222d55e63c58213090e55e2b20c6b90d6e163a3dfc48b0f16210c3df93a6ac7f08f419e563d8c2a163ab1dc79524061adc34f86f0a44f18a4242865690a7083c068878b0c5212149134425a6ee214c21256358d7a4eaa0c8c7892c6902360468190ac731e3c3a056378f061234b1a887f110222dc45186d70eae1962b1ac211091a15b2b19c1d10152356ab01c6bb09e939fe31580cf1cfd5666acc8dd91fae103c7d25599ab32105c2058dceaa5b580ca96827d04ee3aeab18c4b71ce558be2f78438ac5b16e43bb562b9ae61762b14d5f50bbd228687584508a0b14144505627a62e0c1c3229538832b05340a383ab23fe08140ca92a8ac4b4ee401591ff00ca0c1ab11c22b061158861e683c908ad587610790d0ab0b053c0eb4ea58f065612450c6290f06171c32c88a1114e21b4b0e4e899d123a92639c03d18e608e2b0fc4b91f7d4ebe2c493aeac3b217c27053af8b164ebc015561b99961882b0cc3cd07921614310844eac2f57fc23856159f423f0c2678e66abeb0a442d985d8ab7f) (q (ReplayFast.packedGroup 6 0x87c747951e88c31de497290bb2ef624a41068e530bfe3a3c4f3877901be118423d976b0c3227dc31495ef12a211349474461aef624a47298e8f13ce1de40c68543041a17fc1e483cb079e11ecbb5856710f6220444388a3213618644fb86290f121944a698dfd20ce35bc824851b08c20f6c3ed87cb13de1aa4a774dfd8a860f2c20783f5010e37f284dc543079a426a729c9eb2a8a02a4bc083c9079a113cbbd89290aaa27cc0c6854d12e6083474789e70ef2037c00f857f08f65dacbb68e5310fa0e343e689cd036e191c09a83072422021c8fe82692f070c5419954d393ee534c4a857818ef25dfe1e483cd2ad55df63239284aef7498c3bc52598c8e4962bbcc3c9079a03042ad8456aeef02a4b7e57758eda0c0abb9c75d09ed5dc60f683bca76318049d848f191e2448c48057698f0a14342b250ab8f0a1e245184779a7421de282ed0ab20b95a664909123126548d60448ce28ffb1ff403d9234a75b0f341e793aca52b153c2a589308ef31de431d9294aae30a9c174556782c613c29eec6bb29a141c61e583cf0d5e1ab44d9912313dd1de694a88f91d1e279c06883c9079a084424187792ae2115c054977112e60324494969913fa1dfc838854f27ba21f403d87cd2ace2542b4cd76b079a0f3cbb485432d315da624182112ed2159abb8d295079a0f243bc88f91d1e279c241957108ae009400b82c10196069c6c6557184220f241e785ff0c3a18644b989fd0efe41c443e88ad2ae224a429a89f30a821bf4394905d214212ec4f555718a9e55c2838cdf7272a41c2ac3c53513e51de674789e711f24a54241821101a214f43bc85ff0c3a18644b989fd0efe15ac43e8881115a4384ab889290aae4bcc4f989eb13f24d0cb26838f0d12273464191fd2b0e5d9e18a8334ab0f23e44a891fd0b1a03fc03a915caae308443bf856b10fa1f341e683cf0732593cac39207031227cc37d853aa5e7155c4f989eb0d2259323bcce8f13ce23e4241821101a21de42ad855713fa27cc9ca888121c203fc3bc929511f24bcc03d93b312a14bce2ad89fd11f23a3c4f3848313d616244fc86a70d223f223bcc53d1d1e279c47c9295090608442bf89292ece450497986652c8e1de44fe856b10fa1f34ab885dcaedf4cfc4f7576d8a7a159cbb5c50713d55d9e4948e8f13ce23e494a84830422009400b8973019602b4bb393b313f21e142b597699102438497c576791f2007c00b8951011201ec6d455718a9e0f241e6957108a55a669d689f2aae302a4ab3d6fd2ace2732951c50d2ae14a564fb8e8f13ce23e41e483cb079e4a5403a90ad19c627bc99f8d4ea52b27dc3c488f913ee3a3c4f3848501a2084407f90e111024a8c0c8515387224ec285dc9f321670f341e7870f2d3142362ab85349d1f19147475083939a1bf492989f2a0e327cc29a89289d670f6c94a85010ea13a3e1e583cd01d611e26c6d1c71b1a141c841858929f65d9c74786a70a223a62747ceb31d323a3c0a791b89d1f007c00b8e8f0bae02240bc80c103ad3a661e483cf215d3a3e1e483cb21763a3c0bc86f49d1f0f241e78e9920ce12fc7474eb387920f2c0a791530dd63a64824907107f6417274cc3cb079e3acc1fa908d097a3a62759d0b3097a3acabb3d4fb079e4cfcbb350afa15e41b425d90b8aecf162435383cb079e448c0148215029e074c0cb976386520cdaa85c3cf267d53ee30c83c92a1548363c887470ece1d2496e866307960f3c906515387920f3c857906d097a3aba841c53507920f34283854b0a7e28b43c8861908ae1d1c06080c90e22240c4bf89d91c0e487c4f94e078f1a4e4c8a996449b1b471c1e683cf1b1a152c29f8941275a24da6c6d1c71c0e239424482110a0e0f2c1e683cf0ace21ec8528d8d2136428484194fb125a5d6631c8470a9f70f2c1e683cf07b6117c49991230a1e248449e958d0f0a1abc3b287db0a66146c49b4e078a0e0f2c6cf892d08f653ec70357578eca5632703c3c907964294841905d07ee5d5c0bc8e06a9f70f241e6854b29f62502babc3cf1d4612f48504535833214d28e3c931232f5614baf81991426065c4ea81f5232e27acbb1878d01525d648e389ff090603244bc838724b5471e1e583cd08f219144cc91c72ead465e967975f03ea030447f9759042202a41e483cb079a285c3c4848d08e627fc314844f0bfe465abacc3cb079a033c0689758ac330324b0c5765a34a1c441978744aec7030447f474b81d61d2abb0c3830eb6482abafc215029e074abaec5ff089d424e2cf9092aeb726e48918a10aeb327fc3a58998aeaf03244bc56cf8afa1744b6757558d7a0d4c90294f88327064c0a581d2aea71a0425142198432074aba8c7ed26655d3e10a9368a9770854a5d574d8a1a141c5b9574b8716558aba4c1630a1e0602ba3c73d0e6e1ddaba2c67d09515d0e9158668ae8316e4363940083bb1abc0ee573f8a9a4942b9ec38b2761214628685cd10a1481e2a7820d240d5cee2dc86bb28015ce631c95f2ae6f086c93b57358bd617b43bb54b9aa5652e2b99c6170b1d5cc62ae962ea5d30bec9749478ae5f0e4c525572da312163c2f8830498771e3c37b4c2b8a4a1572591c5eb0be2496257ecc3b16462bf41cb8c2a96470e24591538fa71e29b25b4c48316d119ae2aa866aae5719e425457298eda1d7c37b443781ca) (ReplayFast.packedGroup 6 0x25464a883cb2bb5264e110803901224b0a4b9c5a3192925461e48fa492530f241e58fb682af055c246915891f300cc2ce9425046d219e18a835306a21d9443348d78d7a5b5a46ac5a3046d077e0ef800c916718ac3148a0b1d1e26a23fdc7650eb61bca3d1c5ab2abd1de61e483cf1cb641bc75884bd216113863b2874281f30cfc00f857f04d64ecc07c884300ea125e11e829081f326b44d48791298e01e62e0866280ef08443c684890ada2204870887f116e3a3c31d861d276601dc03c849724261704a638a0b269e034405480f8892f3a3c1e583cf0eba1e445078eb3144a22cc27b817329a101e603b82110f1a15b444090e100f203e4054861d269d01e631d8e8f019a0344b8489b680ef01d431d861d27663a3c108878d0ada21ec414887f116e01e403b88b30f2242cc90985c10ff61de4108878d0ada21fc45b83bf07960f3c4e289b711aa26fc46b849725e226ea24bc2110ada21ec42c887f116e21b442783db09c250cc9d4956d02b233b420c862d0c5e167c24b87a291af1e3435487650dae1a2479c47fb8c3a1e4490985c10c764ecc747878d075a0f2c1e794c714163acc511816309ee1fec8598a2b053a0a9c4ef818f0e120dcc8e1855b25b922ce31d93b31d1e1e341e583cf141e28dc3bc89c91d66531c51285c102c65dcc331477982c2094c8e988b302fa0cac14846b184221e34244856d11024384358807507920f2cacd46b188c21ac43c887790c3245023bcc8430ef11ee64e4912314491de68ab89948d63455c5074423859a18c20edc3a10746263209cc7930019036631492a2801b0f2c00683cd214e279c23d808b13260364319976b03b627f41d183c9079e42cc09c83dd13e624a42a1820d0ace21ec42c87a708d2119c0aa83db13de448c27b89b30d521aec4fc878503ba1f6c4a8851b010e380c1fb905887bb42cc01283c90ab60304b17413983b627f485989f3001a06240c689290ab62172006c1db13fa0f749d689f3027202a4045800d13ee264c47c80cf004a16141088d8d19a603f42a187b9125245940649177057625cc14f842287bb04e4054800d13ee23e404589930a7a334a09cc00d13ee23e4045899307ba14f466981db13fa04e42aa89f2827323e4045800d13ee363410889930c5614f491c81390f1245bc96581db28a21644878887b22ca23042d491770bca21c44fe88d7077e156c89989290e02456a211d2df13990f7647c8d8d0422022c4c9800d13ee18acb1085ff2ed64a8209cc8f91b1a084400689f70f12022c4c9862b019e14f48b794511abe2204870840301fd00360ed89fd07920f3430c845311f2076c4fe8017004a1ac42ad89eb0c32192405480cb08c20b044f381db13fa36342aa89f30ab624a40c682090a7a32940458993019e0e8c46b83bf07920f2cbb6887b10fa220442c87a70f9a43842348467036e03e41ee8423022a04e403a800d2bca382a358c1db29f627f20edc1db1ade1ac4494853d0a82561a0edc1db0bfe0f241e68d8d0ef223e26c6c48d090627dc23089e69adf1dfc04589931b1a23e406782110ad622048708d6f015203f23bcc77908a536363bc8d6f83b617fcaa2489f84224d2c2b547798d62030449441db8d621de40ed8d8d13ed1de665281db13ee1dfc35889291ade022c4c983a3079e14f42ab89f313d6227c979872913f21a243bc887b10e21f6cbb786a90f2a022c35a88731366273418a86f10bae5d523bcc53d1ade1dfc44f872913d61de41e483cf0aca131c2589058913f27ac29e8779194a1dfc6b7808b13260e8c46288bf11061f6c2b286a909f213eca6889ee8ef3076c4fb84612a3d076e803853d1cb21de404589930c561dfc35889291ade155c4f989eb0cae48e4a3a88a7113e076c41a88ad25c540be043810aa00f1ac4494853513e6150472c86b112520304ac2477987960f3424087789cb3022c4c9862b11f2084424692389adf0f341e786ff21051ac665286b113f21dec838808b13260e8c1e683cf041a153cbb5856910f6220c44693bf21053296045899307960f34311863308e2279a3bcd0a713cd1ac62a7820d0efe022c00f83c90afe0f341e789eb0d62494c4e6818b07221bfca8589ef09f615a499b887b10fa20a43e6904b194a0c2c09a84bf09a647ec803826b13660d0472c46b193d60f3c4f9976f0b1b153c106877f09f64224980856888c30f2c1e69758811711843bc977b043e27f485d89cd0dfe24a40c5858d1ade27dc3be8e8f13ce18a446b82ef077e40bc160820d0a9e1204b3591e510f621f441493bf0f9a22b482586a92dfa1ac408c80371366022c98f502f88c21de410f89fd0b1a35bc4fb8e8f13ce16141e583cd12e61884300902f2062117481b50bb8b1a11843bc977b043e27f46b789f70efa24a42c283c9079a0f3c92989f3031a152485d89730c4218049a188c50fa2114c0548c9ea1771de4bbd8461043e16344fe8d6f13ee24a474789e7079e0f3492989f3054e030c174820d090217fc946458d8ef25dec230821f13fa24a406f8391073227344b99285054e0c043b3837f062a163411e909b81860b8a6b7c4610ef25dec10f89fd125235bc1c88399139a48cc4b94d6faef61de4230821f12520834927829d13fa0f241e683cf1ade37dc616887d139a1f3492989f3251a32ac729c5ff1bfb02a42294d6f8ef2))))) (q (q (q (ReplayFast.packedGroup 6 0x18a446e871f1b1a27f4aae8887108222044518213077e43449508659070e170c2e291328e0312044fe887b239a55746c689368caf1244a5441dfa15601dc4fe86570e0240c40ef86290c5627fc4ca91050a7e022c4db835d237d077e855807707960f3c0ef87050e5b1ab4357975a8e0b0e7c4fe8cd912620f762ad919683bf42ac32b87010e0a12048188709073e01dc4fe853f0aca21ec3ed83dd1cb2171c10689fd0aca21f43e683c9079a19442ff92e503be114a382d031073e01dc4fe89ff220a26dc3578cd907ba24b2380c709073e01dc1e583cd079e23fc882853f120223c435786ab0fb621ecbb484812d3e23f2355c6290c5623f474788ec8caf063c384839f00ee27f4108848d032221ec32b86ad19521aaa32bc9fd032221ec03b83cb079e195c508912313721abc355c7db0c5218ac64a89fe8caf27f40c8887b10e21234108871f0a7e5bcc29084950e02236c32b86af0fb618a43158a011d1e266a32bc9fd03222204451887b091a08441df872d0fb6195ca2886ab0bc6171436691332d8243a40458e5a8e0327f40c8888710f608441e583cf0e021cb43ed86a909ee05543e580cf01a21c12396c6290c561c164db8e8f1cb51c064fe819110fe22dca6a81388b4f18a431989a688470f2c1e786ad0d5e287203bc77910f601dc8558a311166258c21187db0d5227f41e583cf01f1108e39687791102228c870887b10b228642118a2b0a7e01dc51888b311be0efc37e87050e02261c747808b141624f4484957d25f2425c660945105aa169c2c89132927b261c045842314561c244ef86fd146e1de4443884100ee28c42c485850afe464c49e90852efa532a4c3c42314561c244ef87050dfa1cb43bc8881114621ec42c9165143214fc03b8a31116642ac46f89fd135227140068213238a32949508591130e24248188a0b25aa1fd4a2b49c59352108c515870913be1bf451b872d0ef201dc51890ab11be261c9728908930f27f41df821121d24d024b1c39d0746022c4d4472d80ee28c4246872c8ef328642118a2b0a7e01dc8558a3113fa06442b2872d921212048188a0a8847108c846893c884728648598a37079e0f3492989df0dfe0e7c03b8a31116642ac4fe83cb239a21ec3ed86a901f356344a840779432237c4fe83bf079a0f3c324807724a642cc4ef8a370efe03e42ab893d041a47341c8818b10f64c3ca52882908464ad207cc077216628dc50c854b0b121a9c1e783cd13fa0f2c29997571d3101de2308a0b143227f401283c9079a28ac29f807701f228dc3bf86fd0ef2022c006962f089e17fc30e8da1130e1cb44628883239a540c49e80c112111cb63bf872d07320e3c49e89df032e5d823bcc0f9146e01dc50c8a2b0a7e27f41e483cd0ef2261cbae90588ef32864515853f13fa47e443e87cd01f228dc03b83c9079a187422b80a9019224f41cb8caa81f353ec03bca2b0ef2156c49e8139143214fc0c68e8508c2282c1068a231102438443e87cd10fe22dc30c871f13fa16242c2857f193e47b41c9895129962424068878d13fa0f2c1e785112b1a5924891876d12c6271403b80f8a3db286429f89fd2389327e1e483cd2ad6114c4c380a90726327a742c46114160834511887d0f9a18641e483cd0906114c48480a901864bb464f898707260032511c9fd1445328e22e8e84944747e42b3800d09064bb44844779943228ac29f8461141627f42c486a7146e157437e91ed12121de46518a2310fe21ec248886d10e214840f094fea3db28dc50c853f13fa0f241e680c108a617fc30e898721474164976800ca0b31dfc1ca91f923d24d0a74fc3c9079e416426990a28ef30f2c1e79123138a1bf450c853f08c2282c4fe8909194621ec4388e9f0a4206240c789df029e1de41d384610ac2007c1e583cf2b1a08540b1875d039e49eca5c4e9f88c2282c651887b07421bf43bf814f08c2282c50c89fd07920f2c1e683cf0ef23a7c25f84bd20ae413c22f87db1d431aa4ac64e9f943227f43bc846114160f241e583cd079e3a14ac686a90fb6117c74384bb1d3d3a161e483cb1d3612ec7424e9d87960f341e78e9d1d42117474b51e58c3e032a8e1c6472e35456e2e6835f2a99325e64b955ca2af11ec2438a08a1e321ec42c887f10da50cc1ed81e508c91ee61e583cf0d5a1ee2874c2112bd9420e8418487146942ee10891e6a14f353c844c3c9079655ea841c47b08c2283a838c6332549418611e954ea06f4b3c006503187960f348535007872247b24dbc3cb079e26dc8918a0091e30f2c1e788f0993b1e144fe83cb079e1b6464e87b98d5e1ee2758c5c71385396e1e583cf131a448c4cd4e5987960f3c35686af2d31382e4fe89508433065c10c4a1d943a448c4df4e0387ea1b5a6c6d21f00191ace2a1820d0efe52ca339c6290d65047e339811e9adf08540e78ced83e606024fec4f913fa35bc4f98cec9adf13ec2818a1899db28442848a2293fb13e49ee850113f9334e1ed9086994b1e2c32c4c959d1e26624fec507142127e63158a0893ef1bf43c0872a93e70f2c1e7956693df4d5c82549e793ce3b524f5d5c11da9279e7a482c51c6d27360fc87769377168c83048178b3e19c4b3a8817116250f242ac6bd06a50c4e1a083132ce9203e04589988627203c42a87a2823f047c1b4831321d245ea4d9c19706f9) (ReplayFast.packedGroup 6 0xf241e5862f08be18cc824909513321a3c345808b0af2548442291188a2b01e403b89fd07920f341e7851507ba275450d92530ef6284c37e858513fe120c29a88ff1262157422880a901864df41cc89788b0b3a3c2f383a3133114d61e783cd24a6284c2a089fd0792120c24088ff142e030422985ff0c3a428c4bc45158b121a9c28a85a70b0a0fc425e89fd07920f2c1e78535208d161628a83cb0b4e162435385848b4f14542c486a713fa0f241e583cf0976134c1f88409208e3a5c0bc8df88b0b0f3c1f8908e8a6b102474d81791c0114562d385150aae169c2c285890d4e01dc1e483cb079e14d43488a2d0db2411422e8a0f20621184486848d14691b6634883cb079a0f3c25f8491144a5a7c0a78ca3141d14d62c486a707920f3c83583cd0796466c36c8491209e15fc29a846119e60ff424485dd1bea021c47e4535a2ae0f2c1e683cf20625a7c29a89008db30f2c1e683cf140a40c4230969f120614d62468e1e8a2b169c2c285890d4e0f241e583cd079e14d438286d920ea466c8358515140a114423096188db3065c03b869110ba122448645a78b0a1624353807707920f2c1e683cf0b4e1b6438287090d222504a89854720ce4124248845d144a5a7c507470987920f3c83a906b0a2a24dc2a895128e0b1624353807900ee0f244f189d90d22151483a46d98b121a9c03c807707920f2c1e683cf24a64c744f189d10d22466a2d3c5890d4e01e41e483cb079a0f3c2d3919b0aba494c4e8903108c223d424689dc8b4f01e403b83cd079e1a444f192530ab916162c486a700f201dc1e483cd079e169c82990570d2212dc25f89e30b0a3a1c92994548b4f0f2c1e683cf0b4e12ec1f8907a8b4f162435383cb079a0fc483e458587920f341e79055213a12ec84f45658f0a15922b4c3c9079a0f3c82884bb2131108e357835d0db10e7e0cb975e86e71d943a2424b8c8e199a0ddd73d23d247e203cc079037601dc12589310e0e1ac203cc3730376471c03b824b0b1201e43538367005200942c286910a961c1c2b4808b06520afc7f88f5f06d240fa1b9c53d00ee092c3bd86ff073e27f42b4837307ba26e438285e7011627fc211899886e70dcc03b824b07960f3c2d386a925e1169e29e85a70e0e0034348877b0dfe0e7c4fe83c907960f341e7888d0fb6222444188bf0aca1cac394838f0bfe1934b4f920b08a61e6406080c9271d169e383808b07960f341e787092d3e169c4fc89948e1340dc383c6ff04265d2a382c38b06ba5082381c14f1d351c0632b886b10e5179e4fe8e8f206211844cc88ff142e064431591d08ad30f2c1e78495a2460dce4fe82a18a222542125c1bb00f201dc1e583cf143625041259123144a44148468a2c849715a403c89c90376250415080770f72286c1cf87850e0228b40c7853f06e621ec43887db24fa148424a8a0f1d1e092a24ac4950bce14fc1b9887f116e23841df83c9079618cc314862f08be26b451a808b070e0d744c58c9d0c3a1a4c25d9133209915a603c81bb128242342b4470180f206ec84689408ad301e451689c90376250415080770f72286c1cf87850a7e0dcc43d88870fb6092c420808b06ba368a125c24b13590dce3c289fd21061592150c3cd079e1bec38492fd145906ee0dd807906e6003403b820d13fa1e1450d854d0ad221ec443884105421bec1e683cf0e1228b429d81e907710dce03b8079037608344fe8785143615342b4887b110e210415086fb079a0f3c3848a2d0a7607cc0f4887d0f9a0f2c1c48da323de0d7409a89c90302448c28842a190521e143dc818b073e1f6c12589ad01160e246d1835d06e60d844e4829d2632259a125c6330c56283c2308a348377069c94a820d04961c044ff83dd00ee1dec0dd899901160a8403b877b13fa221c2b442a187225ac20ddc3910dfe062c1cf83c9079a18cc3ac888f0fa622b40dd8e5322a5092e38083dd072201dc3bd86ff03160e7c1df8e8f206211844cc88ff142e0824067862b0e061d64a7187d3101620c434781bb200e45dc17c904b011e00dc08a82a104964e8a381c9fd221d1c062c480790d4e01dc38083c907221a441e78e828e031bfc03b877b07221a4439588c50fa204d48f786b1a742003203cd0b300f117162e390f887bb01dc1e583cf0e59077e1e583cd0c4618a4238892c80f301dc0ef807907ba25fc2e2871f027227f435889028b8b186cbbf43dd8f0a27f41e483cd0c32118450283dd1206114cbbc844f015224dc29e818b071a49421eec9fd2a0621ec4439165108259140459589133d01e603c81de82734ed4006407988c201e41ee89310a8627fc23d8139071249322e1c76d2b1a382a03cc61900f2156c9068e0a80f314fc03b91050f0a118430c87090f220e7c4fe83cb079e1de472c892d1266448c490807901162474211c6330fb621ec23d856480f31e148fc887f10f622dc3ed94c70c4601e20efc07713fa0f2c1e790ab03be285c51491050a7e288489189c30846159443f88b702721abc4fe835d28421b641c383890d12260cac7893a88470f2c1e683cf2d3e455a0efd0ab0e3e0e7c03b89fd077e077c50988dd08461c045028e8f2062267c481862b042212340c890e92dc621ec95085c30b8a1f6c381870722651c06211839f0c521c043ed87030e0e1c1449b8779827227f475347058902)) (q (ReplayFast.packedGroup 6 0x8bc11483348d570324ab04693a742264432589ab0d260e5c1c589190cae263a349c6930c5a2462349c64b13561a249d089910d262674355868c8d274e844c889a30c9626ac344878b0792263c37f86930e561aae46388411bfd1a4e2a889968d1b15244fb4657845e08b44d9464b845208b4319c61f05c918be1158f148c5b08bc114814f0665179e114822d213517163be93b08793068c1e445c38a9a265a2d3c22f045a47722c4c63f0611161628395788aff025c08640b3801a086c2bf807f273202cc983457f801a042c90880dd016515a6398874d0e5d15963b2875d29e20e0200fc01f272514d62d9828d2365147627193168a370e041be85f911711456070810e89631b8c3748776895b5d0487944958d7216fa232c049011111863c092ab0765117e69f846108be3742231c00d0e2a1c64b31446188be37b41fc8dee88bf1004209840d2085108626384b120cd0f7e26184c1095a41aa1e7ce95218d0f3631c81448797392c81981af1d010f26117822d0e360e121dfc00d03f603940748185020206021cfc79524250a863199062844f1e3464b41df8c3a0b920edc28d0bb5047635a8656801b0f241e5959b03b63a3c08e800d13fa25441e4857f079e05e484485c10bb61bac0439143142e23fcb71899883b71ac43c6811d13fa00341e7933f07920f2c8ab955d1102228c0ed8a21140218a432c85c12af5076e00689fd12a20f241e583cf03b627fcacd957b02f25c120edc11d22ae0f2c0acc3db1f61047600689fd12a20f3c99f83c907961184acd957b02f21bac8a189ff14220f6c23d8fb081f30b6c14d408b8f2a175c37840798f1e55ba03bd6eb2b9500a641087de804b1d9c3a2401fa1c6210a00bc6bd06ad003600b811d003e18646a78929023a007c3c983cb079e1444891811d0c32353c006807707920f2c671808712aa0d844a5401fa14e0f2c1e785c32d12047200bc017003e04741e483cd0ab6113a00fc11d00f201dc2ff802511ea186496f801f120e3684355948d011500961e6811d0ab201e41e483cb004a353c00f855b0152338c03a839f13aa27644ee853f108d009630c811c803f04741e483cd0ab6114200bc11d00ee005c4728211003e17fc30c893b03be524200fc48900ee27f48ba887f116e0f2c1e780f90eda1d7408e8079124a1c4403b87851cb227f43a186890dae17042e386631275005e4fe82a103b6353c0ac89f300ee162401283c9002e0f2c1e683cf2d3e2a7c00f80cb08a650746718cf302f225547448e510da206b481a401f83b6007c08e90b30c3e00a200fcd4f003e0f2400b83cb246900a61e583cf1a9e058c27b877113e6448c01480250afe08f4a9a829305ca485c0bd82fb054e069441341db87960f3c0b184f70eda1d74b8b811c82b3047401283c9002e0f3422791e508a104761e583cf092a047209cc315251504764fe80770a2a04741df854b0aca21fc45b8079027205644d7413993fa01dc28a811d077e152c2b2887f116e04e40acc6af044e536a09cc3cf079a494c4fe80770a2a04741df854b0aca21f445681590f0a26fc37e964d0e5617fc09c808b072e0e54490896d019255c209cc0770f0a0efc08e89fd0a2a152c2b286fd1c16220c09c83cb079e076c4c686331d4222321dfc15900ee27f428a811d079e0f3403c89e324a628b429f856510fe22dc64e83cb044e27248918462844f0d74358415980ee1e1409c811d0a2a01e44fe83c907960f341e786910d261a344f187b924a628b429f856510fe220c4368569084205644e483a1044e12ec28d904308be2232113c3cf079a01e44f192530272047428a85890d4e428474f855d029e3a720acc3cf079a278c9298a2d13fa0efc1e59123062a2894248907f09be3fbc1ef8159044d118e09c811d0b121a9c4fe83c907960f3c512851107b6411a09cc11d00ee04e43488465141d04e609c846308cb3a3c03b89fd135a40c4230890d146a171cb71446393fa01dc28a811d0a96159443f88b70f0a04e4705811d08c201dc4fe83cb079a0f3cac685110d521d743b691230dae536c23c8eb106ba07b41de800c8273047428a807900ee27f41e683cf141e27443bd92530a961594502887f10f621f444186fd10da22dc43888ad2c9a04e44db86ad09220f7626f81e1244504e63bd89fd07421abc36b888d29b6192c1ae81391411047628a807900ee0f341e783dd13aa286c929877b14261bf42c2811d13fe3a3c2308999142e18ac2e2411d879a14541e4846320a2118c28a89fd00ee286c1e783cd00f227549298a130a82159443d885910e249b40f184650dfa147408e877b07ba16143ed862f0c5a21fc45b88d9077e14d4347868b0fae219487884988a6b01dc50d877b07ba27f470144638a6a24c44fe80770a2a286c1e783cd00f227549298a130a8215943bd887b0dfa0f742c287db0c66266404586290c5e18b443e88ad11b2162435383bf0796117c23185e70b4e1c0c03b877b11b20efc347868b0af221141ea9135006a505c93188fe8bcf0f241e590428b4f1bf43bd803f0b4e27dc39483951a99169e347868b23b514d61e783cd00f227549298a1300ee286c3bd89fd0a2a15042b2887b0dfa0f742c287db10fa1f3443885890d4e069c8bc855d0a6916161ce83a3101d14d61e783cd00f227549298a130842150446c8077077e) (q (ReplayFast.packedGroup 6 0xd046b587dd0fd204443d196751f163e44a0183ed1f2652ac4e380870f02101492288ee88c308a476543b3845e08a40de84610ad106fe0aa863312e206fc31989fb2ac20ecc4e583c913e2194c32b8927045e08b41bf86fb04520b942ff80a9045e08a41998335026a1a240de92810e5d194e2a480c9124d179e117822b10a90ece31989fb0dfe08a411682e50bfe077c117827106660cd4a2086890b82175c0a789e913ea249c315877d0aa2194a1b6c22f1ec509c6114822f2d5506fe31989712ac218cc3ef863313f61f4c114822d05ca558411783c906fe0df432b844513e21d9c0fa89270c3a11342a490ef13ea1c247e141558c6608bc114822d037e05544a78971139609c41a383b306d20db476043b3845e08a41168ec706db09bcb3b4347845e08ac1168f0b06d23c42138d5610c66253c061827082ab0d1c2f381df02aa06fc319858b045e08a42c3822b0b0208b44c4896f0ef21e0478a8ecb1e820924179826f12d60ecca55883712f64efc356970329950d1e0aa81bf0c660d1c4c4896f11d21de43c0820f10ba58721a3c6332ac209c40648d9884e308a400e822b002a3c547658271011237320aac1bf03be0e8c117822b045a25944a2894d10421e042f388e71e2a3d047b180cf041e1c14179836d107e20dc0f393bf02aa0d1c354835912911de63bc897090bb20fc41b81df074608bc115822d1e2a3d047b1824905e60bc41b6896b277e079c418c6a9280920864b2838b12991f4e3558d9888c304d49c641bf837e25943e589c703be18cc4fd822b2d9906fe117822d06fa065c3e5863303be08ac0df84610e621f4cb6689269017111478c47d780764f7a3e9c1df0c6608bc116837d032e06fc23087cb0e6209241e48229072e25c44f885490fa60b8c11587d7089a3c7a3efc0c311ed1f5e1b38229045608b475f8f0f1e76110c79b917b21ea1f742248d6b1e611f4e319839712e208b41148cd48e6326c41cb891e88c3253c1cb890e837f18cc0ef873108c209240df89448e6308bc116837d032e0dfc37d87cb079208a44d8896b137a247c10585490e61118611582291d7a08bc1168f0d06fa065c1bf86fb07920d9c31984610fa606fe117822d06fa065c1e4894f12b2243c3c0820b037d1cc6b7a873125611f4e3198367079208bc116837d032e08ac786818903be1f4c49389350f020d6c1d9883f106e20d48b2922d0a8a1e9493645458a8a24ba3e9c22b04523af41168f0d06ce1f4c796854f1e5611042238f271e4a45ec77a8d6a8fa708ac114863306ce0f24117822d06fe1bec1be81971e1a3af466a846192e225144be891306b6152410596f508c24ab401c85a12cbe461a3e5c22f045608b41bf837d0eca52623b9c1eb07791cc62ff80a905d51cb649180ad11e51c0e2c085da8c671e5c11782290f265aaa29cc22f0456474a28bc1632cdd119e3c48629244a4be20efc1df08ce4d943e588650906202c482446783be119c117822b045a4d949dc913106021db4311875f0ece241406681f503da4d141c283bd11e61e24114822d11ee084c28b88e9070e3d1c76882c72481145e47b821311e623bc28b83a1045e08ac1168feb1eae208479445178d561f5a233c4670fbe077c115822d27720c043af81ed0a2e0ef44a7451783be119c9dc876d268a1d7c28b83bb1361145e0ef84670a2e14e4116822b060207ec9dc87670ee61d7c8988703075608a41489441272e58ac759966f13d914e69dc822d04560c040f6936c8a2f4ee4116822b060207b43af8703077a2792233c21101de1f7c0ef8703045608b43c6872d08ce145c3e9935310ba4ee4180876d0c4603349a288311369145e396822f045a11a67b483691e8d119e1b383ad045208b4432880b12ba119c1c587310c6628ca233c0d104221c0c114822b045a4ee4180876d0c461d9c0fa81fb268a2704233835d0522510451793972cde3acc50f44678f1a0e746d19155282220fc29e84f910be11a423383d9083e13d429c8a1f144e1ad40ad85168e5b077c396822f045608b49dc913106021d9ca8b89da90cb1c0c115822d2262281a396c78d04221c0c117872d249a4d4c42e89cf0792280c2a1854112565364506485d8a7a4a7a396c703045208b439689cf10ba25bcab082e5015217fc944485d845208b442e928905960b44762485d845208b416482cf1d8920c61d0822f045608b43c5820f1ed23d1c78d882186da203e1b78343068a467a405c22b045a44c23efc1df045608b489881df0e064d943ef87cb120a120c50347df8b0209b4114822b0bb6579a3e5c1df0e0612343e547d791ee23cc1c488e28fa7425c92687cb890223ea3dcc54f24991dee109848124711de61c5896e8eb31d64489838912dd1d661c3839312451d364b889fb071e272a398c98113ea0e1c4ed472d845e08b41be837f03ea1d9cb114709890a2792339c20f0ce51c161c5961c8e0703ac32296228e0308a411585810522176a36cc6b50e011ac671982c51da1170e244924c83bf1ac40ef8969045208b434985c31e991a4e114822d26b5170e3588693134611347ca8f8f0db2170c48c46d98182123447546b183be25a49d08991070e0e544c785a713551a4e3498919018223ac2448f8e8d27113430c89ab0a9e3e520efc229045a077c34941bf845208b417282e30bfe02a40df46938d26) (ReplayFast.packedGroup 6 0x65247ec00d2e5923ee0068f0491ef0034b9948f5801a58f2479c00d2d9d23c600693348203003408048ef801a5b82476c00d2cfd23ae006969691d30034b4541a1801a0682473c00d2da1239600696be91c70034b1248e1801a4baa46fc00d298120ae006882a91bb0034b1d48db801a590246cc00d25312356006966891970034b3148c7801a5992462c00d212122fe0069580814f003405348b3801a4ca2447c00d142922360069536911300349774873801a4202435c00d2a0d2196006951c90bb003466b4835801a232a418c00d1aad20be0068d12905b00349cc4821801a4e6a407c00d25712036006939c901700349534805801a4e0a3ffc00d25511f7e006914c8fa700348c447cb801a4d8a3dfc00d26211de60068f328eb30034901474d801a4752398c00d21b11cbe006880c8e170034385472d801a4372384c00d21b51c1600690de80570034015458f801a163a358c5c727511aae390856e8d27339466e827719891a363b386688caf07dc4e646538f0206ea1a3c20d068d192e10783b68c671e0438244c3872e1a32210c4c3084118be3158ca48c5b1abc8ad460384265b022e2c20f1cfd161e0689648854314041504569808223522a2c78d2ab9148e340908a88c3319465f443781d25bea1e4c63b2e110ece2cb96788763083cabf416582ca5b4a1d1c05328e10dbe31e843686db003417781df23fd06e61c881b8868f1dfc987434580724fba1a1c78729a90bce280907085b3365467c42c58f0e531a03bc0771d763b2413a8db8853f56cc76842718d623d1a0dfc59b0c05063e7c884b51f11063607090ee82ab38941618e1c804718b401140efa6a6459c17c4023804603bc30f8e7b00470554117822d01de47740ef822b004625bc489818b041a06fc1b68f1506de0bcc178827112d6063c0c6427183be0bc417983a3101e1e340c641bf845e08b407791dd0eb206320c7c1df074608bc115878d26a620fc41b81e710621f6a011c155045e08b407791dd03be0a7c4918229004600540c7839305860b244e592e5019638720c7c22d04523d3411780ef23ba18644ed84871f1d06363c9897082ab03bc3c98155045e08b407791dd031e06344b8418f8c9603ba0aac22f045a03bc8ee8155037e063c4e541bf858208bc11680ef23ba008c00a81bf01961cb47124155845a05541c68f40837f4b94077415581de05541c38793124d063e160822f045a03bc8ee818d8eb23d020aac22d1e8103be0ef815501de0a7c11682711e8103be1a280ef031a152c4e9418d82aa08a411685450c660d140c789cb031a09c40778f950aae275c10992ac831f09c40aa81df045a0d0a0c6c34504e205540ef822d031a4b64491418d831a0d1413880ef02aa18cc0ef818f13960a7c0c592b7105e20b441487d1100e22fcb2785c511ee27d4924945713c9063e1a2827101de05540ef8229045a37fc41f883710721f448b288290ffe4adc0c781bf059a386c16381bd1dd611244e98ee9099247120dfc15503be03bc6ff883722ca20e43ff8829256e063c456883f0fa206fc13880ef02aa08a477582c50765063e0c6834504e2055416081df0b0e08b47ac9457139e063c7ad82d90c424924396418f868a03bc0aa82c10452008c11680150c02386c4ed80cb08865c620c6c34504e203bc0aa863303be08a4116818f076218cc0aa80ef04e20d140c781df045a06344e58343853e3d640dfc343089a0d1a0c7c1df124e24d449186fd053e49fc0c78805105e20b44148939106a201c41b852328ae06fc20f971912550ec64f889d70f020a7c869955705a63b0a0c6c18d04e203bc0aa8229045a1e041058d7121964ab21a2c22f045a0df40cb83c901de0d142a783b0868b08bc1168155068a03bc1bf86fb04e208a423085458bfe3d32230c21325610ec62a28934868b0d0c1a2834782aa08a41168f4c868b08bc116837d032e02a4319892701de0f244f885490f9626c40c4837f0df609c40ef83a3045611347f68f591e560d14179877f19e10d0e138869302a909c60778155058218cc117822d072a0e643a689b3124d03be0aa8633045e08b44fd80ef070e0e4c4f089b3127d03be0aa81df045a03bc4b2862f0492271c3e592d913c103be117822d03be05541a1829f13c20df4077890b045208ac19a8271010e435c3758296868708bc115822d1e1a3d447a9834123a6271a077c15503be18cc4fd822d01de53244f040ef8c6627ec10781df019e03bc0aa82c1074608bc011822b045a00541be87cb032e06244e380cb127e0e4c0568e231c820d041a18d75076106fe3c0961d1bfe238a0aac155288217041158229052201d41a381bf03be08bc8e9808712d623a43df89810bae26141ae86af2a990d1e0aa8633045e08a4115822d2ac20b94148944108c215a41a380870ca6175c3558d99088a0dfc1be876703ea43bc54f8f7a8ca75104114822d05ca160430e85d88ad318cc3e587d2868f5584114822d05ca1184225822f0ad20d1c7638f651ad61f7487a822d045e3cf4114846105ca55843198333029e3664222836722f63d9a1a3c461045208b417295610456112c1a08ebb1e160d1c78b8d6b0fba43d48bd880a8ad318cc1178229138e0ccc0a7873088c305540df8229045a0b94ab0822b0522112c054826d03be08bc00e858106da3dcc2308f151f12)))) (q (q (ReplayFast.packedGroup 6 0x15924efd1ab0be2114a4eed46b06c230324edc06d00d2081224cc66f093127668e98e09094d275e0e0820493ab1aec28786f293a7274c4ea8ead099a3a2a4eac4b5096e3a4a4e9cea91d6d274688f940c939f028410249cd8dfe0e44b6149cbab7e1a9a499c59d04690426084893291ff042447f45b5821216d2481c109120512c608484b09393042497449c782125cd24e2c1092e89270e084974e93830424ba3419582120652303c1090c0d26fe0849524937b042489349b98212562a4dbc1092cb126d6084962a93670424a95467d821219f24d8c1092ca126be08490c29353042491e49a78212599a4cac109223526460848d728df3042437c498f82124b424c6c10926d11f7e08487de930f04249b847bf82121efa4c1c10925a525c608491a891a70424889470d82121c323bbc109235d1cbe084872e8edf042488447618212445a2b1c109228d1586084911c82430424090455f82121dda102c10904090896084893307d506a6084822b0e661ce430991af0b1d045e08b81a902850426112947f0abe347411281090ac64e5c1f8840502f2360a2afc2250abe3474084856318be4e5c1f88cae8abf089401f8d1d021215842af856307e2101c20294471b0634b44c18d8709a644645cf884d1a761f248b5942d1b01151e2698c788a330194146927487470e5c8aa42258746343a0ffd12100724fb20fcc57d0bb507c62808c4a821307e42b08109131a14441d186eb28fe31a2084c1ff03e206140848053237504260fc8c750212158463491bb289631bc46985110cde1b2c4c341f9844a07e44d7810904f600cc3b085610ede144436586f1237656eca2580531352168411c87e31136146434c899107ee315a28cc9710cde0fdc6c042259362151a0fcc9b10a8e46ec02989831a5a07e44c78d64821307fc0f889a7044a318464d81091a5a56ec0298995199904261128c610b82042469481350a3231ec224840f199126464c88d62931f1054634498d931e151e4c685471a592636add898d1b05263e4d8898f1a5a1044636498fab76263c63549b1882e10042098d2d2b7635fa4d7c1ff03e2269c6338ca7135e56ec0298d4707ee350a4d7c1091a5234b428c8c870892103c6a147698d9651b2112c22503fe07c48ec8184844b089411481091a521da43b0876f0abe1bc48dd944b00a20cac343814f0aba1d0c309861f11de0912469cc7518de12ec6344225844a34b44c195bb27ce234a112c1f103fe1704112817c935b537c2c7499b8c1e199a469c99b1b06234c69695bb18d610346b148d38816234a422c845226926ae01082bc935331d46be83f71b0d269e09a817c934743dc4308c76933f00cc13d8c5a933b16c41f7499b933631c41fb8d6c933710041f98c68933316cc2ed498f8802263a4cbd467087126561fb8cc8932326446b283f718d9151e6c5841507f6151c63848d391a615842b18d6d1ac6105ca238c6893230fc41fe8c68931b2634638898f87f231b24c6c40107fa362a4c5c1b1000926165258541148d25fe2e385cb157d0f562ca803f07a904264c281091316158435285108a8f51a46c142039b2e26ea084c203021214346924109821225fc2af8c4e877b0d8460a4203930a1a944c541098ed2262c3b0853d02121d1a0fcc40f1a5904264c291b11316080c0f885630c32151c0fc8d69089604246c441f9931626148d885471ab2187c4bf853d0ec207c40fc84cf196a0ef4bb2855f0a7e15345838ad1070e2bea2a3c4b9096a26344c5861912fe151c4c7844b13221464add8053196632c422e8cae9323080c0f88563191e04261eb8109153d263e25a898b0c3225fc2a3855f1aca120492a498d9316187c4c2897f0ed207e4a318445087a0e0c67b8d55195a323419782c90366573c69c498b92fe26344c59464931b14fc2af854d0a962c7a4c2c97f131a261423d8547931e151c2af85630a9a2c3a4c7c55f0ac614fc5874985931e3624a258d9109a226124c7c4b71b2126364bf853d0ed21d844c5874528c9262e4bf855f0a9e2c524c3c59f242a522a4c2ccb9096e133465a929d1959260e37591d89303152c29f8bbe92ff14f40fc975e92fb2a942a58aac92f700640444979842649024b8c66f0ce235a4a2f8d3892df1ae435b876d118e4eca4b6c509239925ae06892cc92d31db43af86410c7a259e4ac86f28d2733843494965a93a094c90c824102ca1dce3e988f08d6b1ad4a5445658aca54641aa875b0ee5258e307858e92bb184c46d49598d42163a446c79111192546641894f8bae2536a62874c911b186c4468666915719c42cc87230bca1a6c45590f50222350224cc11b097a12623d0c59f099a1c843d088bc9297122495e4941815a4d3249fc7912e2d24f635d86f29277084407e49398f9a593a49bc1f703de58ca49ac70902fd24ce0378d029263068c38d939f094e0e02497c0ad24b524b647081d0925702942fd82ba925308548de81ce924f03a401549258422558a491c2af0b1d248606280b70e09247e33c891da90a469248cc7d908ea5982004c06708c9000600080090281243e2c085dc921b16042d985b100e600aa485c46311d60692484c70f0e85241e33189058eda1d7c37849038b1e1c342ec490189f655ca47fc5b304561b9c88496510bf2163a0edc5b303b516d62da962c801b00349b94195801a) (q (ReplayFast.packedGroup 6 0x3b3274ad40d2b353a4e7c78e879d0e3732747d6612b353a2e6ef8e899f8e0ff47dc4e8788123e22742cfd905a23b52741cdb91d9e0fdc7664e7b93d252d2396ce7b1f1d0c8639683209d033e3c73fcf971cf7101c7c44e7999d60b0c65f4e5b87e23e2a0aad35b02aa0b3c1648ec09cb339641678ed908223b5272cce3b082238da720c2c127ca3902715c60d0e163592461c8c31d9638ac1698f989ca7433c7d24e519eea3dec725c3f11eed391e3c886470cd139163c888e49c8333ac9ae8c7e859b3d0c71682cd1f55389601f8e549c4710447d44e1f8b3a571a125c7910495386e65c83049c1717bc8774e03931e232a0b5c16b03f643ba700cce106a937e6670928a9beb35749f54cf9931e33e26f7c2bd2cae16cc0714ded893a345a6cbd1bd21f6365a6f4c1ed03f606026f3cd970521379605082bc9ba3012c0c14dab905a20349084da38b3e168c9708f089b3333cc75b4d978b6626ba435c15110d52c7635d96a48bd30bf414845418bd2153c2a08b1c9b2b1db43af86f29b231c5438c88ee9b1b16c4b2e4d39874e157c2b1c5631a71362e3b881fd09e936262fe88e89b031d946c04d879de20fc477d4c878e12321a377c8db0ddd1afe3c886bf0abd126673c900d201e401488c88630931360e4e386209b0317f46704d7f8086026c4768705130e13ca16cc2d91e023bcc77e4d7d88a61164217855c8eb3184c67043858336081409483848d7f16d41f686bf0eb135d688f93169ae710b487749078f2a241a346c75b0d1935b608483ec9ad7165c6394d6983da27b487d4d6599c2157a6b1c06904d131ee00c8c7a9ab304241f44d578d7a01e26aac78f134d353e31d82ef03be0eac3ca88db0abd35363bb826899af335c85e4d47899e274a6a1c9d309a6472a69dc5ed1a731c542c74c7b801e31ea696d2d70d86163a694c709275d34965228a93293e2aaa554ca9315520d74544497d92fa14fc2a08aaa9a3b23ec4824d138e32163a54ec4811539343e29294609a07261c8d14c2b9856114a67cc67d026533de26984d120d933ce26484cb098a41d2678ce7d203612fc8084ce18d8a1b042c74cdd8bee157a66cc9590671335e26984d120e53356b8f8302999b17c42c74cc9848a014401191d723e216cc47f87950d7a269c65a833708c617e447586830e3931966328cc91bce0fc46f24cc987fa102480f4b1388f62c4a662c307197307b40fd89ed02f932d6011870b191d32ce31f87d31dc20af2658cdab1c8a0fdc723410f83de08040874c1f813a03b2584cb09071a307a64ecc9d19624104369903a99631b4436a903c995f08540e74cad8ec61dd433143ff995a40941ff901e995b0fcc205902c98e3112c222818d18e132ae4f695d90301329e46d86f0994b05c40bb82049947053c4944c9f87720eec0f692c8993b40047fe86cf1ff12a36546838f1535326e647876500f1325e04b80ca992b24149d94c6f80461e4445f8662939331bc4e4434f848e33944c7834f138e163a647c6a5191b1e3c3a14c8783360812641c2b5135b008c4d64c7b8036238a63cc47b152131de0fa81ed03a531d63b2875b0de131c6b308ce28397072c0e282049307008c06f898311f92906520839507262c6a4c1c63b249e4c344c194ae832707b40c94c6f872a5cba520cc3507322c12036c09900da4c8a4e4ca4107322a6a396c63b1ac2010c47183ab004652bc4e4819b0e5a04a429a83810eb619a2636d32107260e54560433b9362263c19d406d8132234c0e3806d0fbd31ae10a882698d3197c2f885b30b1e263c29a828d23f61772633c0df020a46cc471819b13e531968148de907ee4082630c8db0e5d317e18e833498af1ce44d84c4f8046313a58ac65d16290c860218065117202642bd8321056d313e3e58382989727ec9cb4c1591b650e2606c17b02e6081258ac0230ba6197c4c1858e8643008c015826b03360c8428d4b0f91c208123a9c1250055148659e8b5b05e62d7a26ec7210e4e3e6a0f0c87f10f621b443884db09ba1d4c0f08520960f0184a514afb91d6284a552c3a70636298e4d9802a94af1c248944a4794ce298c1ae8a6e946f560c7e34a359f8e3b447e18e3320be06bc00587e494674ce45dc4a319da238cc1678f8e945f07bc100810c945b174c4b14a2b8eba1db4333400b806e200c3da800a94531f941194a27a99e0ce200bc01706ae28962d785d894473d147dc4a218b4245fa50fc59d225e44ec11b4a1d845e0ce20ffc2d303fd286e3b887630de52866051809f1329285e879875d0d8228564cd858e92170aec485965a933718d44cd490b90020aeca93857b0dba176a418c8310ccd007600d801d003217444854a138bee10e24d1d7030bba16bc87947f58bca1fd23e0c4892a911ece04881af006e1eca1bdc37b057d118e1d384630abd117608d81af006e268c3e0814283ff02440ff442588ba1092508c10d1b3a04cc4064a0f843653cc0c04a0d8bca0f1a505c19f1413066c0154a078c725432502c48914ad280eabd95f32b492806ad1959a93ff18ac75249fd842a01fc410820501b6040c3ff81d093f71114b8c49f98912089a4fbc3872ae527d60f6929a93e70ea40b0820493e3510caad48518f0a084403d885093db05240a8836c93d3086c06f820493cb5a44b0549e391d21b7a4f0c4330e2e5a7423c4565862a) (ReplayFast.packedGroup 6 0x27ee136806f1dd24f14041807f0f2a05142e885192ca65c4c92789e9134e17e4471490f93f65982091c26d278a020c03f826904c615ec92788e313d101be77e812300de4bb46ae8105121e2e5c6f78ec2921f09b44d18efc80df4bb4136890f07ae47cc041807f043604146cf925d143a5ab427485b102f2138c037834b22862e5c7138f1298470f5c6834a1d921e0384b8c8d9f24ba5ab4939875d0ec635fa4fdd25d13f61992091c1230c6a18dcb9c8c2307ae341c0b981791aba086c50e4d079d8a370c7294c23920a308ca964a1d9d76060250acd39065125d65c98ba32d9a2e22091c1451aba1e5433381230ee21dac6728cbf04de341a091c795043649dc0a28a1d016a040c6ae85d10f2a020c10d81051d8625d450a8709105a263c1028123066528760a287950ba2086c08680db1b3a53cc51786671aba020c78081790dd6287475e4f01843606040a48ec780462032725cfa519f63b5250ac975142937be1eb93971c963dd2591c79504565bbc927863b2c8e2c8c90e8ec71bdd3bf613694fd2a592e6e1c88b9a833f067c413424b8a0e092a5e2cad5072e2f1266fc38919bd3bee3888ea09d771bac19e4d898eca362274fc151029200aa73dc987095128ce27c8a329cb319ec3a64c8793e6028c4164b97ab9a2e9c1ad8b9698d30e9c77d4c4b89f2140cb6c8b32930710141fc900291bb237435c80788e5b091c132846b99ca1dda125c50d17650416160824b29fa0412190cc1d071a2c12082c46b0c32041210bcc610bb90416634846b020a112cacd846b18d21cb408289831b420c84087930d25da16c4ad18c4f042e0fea4c1c65f23e616cc4c14321820a3734634846b08963a7c7c441058e5a31a49768023020a040c1908c4b1cf2030405a83fb00fe010c643802a989731a4235844b1f123e3c72d846b189631a2396cc6908d6112cad28c6925da008c23580430d1a0c84225872d018202d41fd957b0706019c504472d98d211ac190844b0e5a56aa190cc69020a11ac1608da1064247ca634c10b08d605542f88e410046092c1608c691d7611ac0aa85f11c820b0451894f31b3a39ec72c4ebb88d605542f88e410046092c1608efd18d3197c32e8c6923e65c7c7638eba9dfb3e5c160815508d617c46ce94f31f1e39042088f931cf739ec6064efb941630320eac02303aa075c02288e088bb12e422e4ef5a7162aea1bcc379025a0ca2779c32906652846a798a109de3280c3344eef8a9a152c5604eed89f2457c5bc4c3793621a9a60cc50d0a0230641ad8c36936f26dcb2e858e8d871b0c2df4eeba34614ea774c63b2bd5280e31c8a029d8f236c2314ec59f623e841f98fc09d873b4478d826f1ef53af630788db12c620b42af86830d0204ca6e8c65d0cbe5d0cacd4dc3880a0fe47ce446b88d6199266bc50f2a711eae01987aa963f133c66b4ab5957e2ad41ae8ab887df14fc58f406f9c120d5c46c806f01365c641f74c2384522562511c37f034922e62be86a68dbb10e4296845888d7092c1608ebd22d222e4b23846b14461b7431c91cf1a1657cc76d829f001e56e487584092b2d2c066e888c4944711ac45c96470582092c75e91690dba473c767829f07fa0fc46dc83d71601242e01893e088d73af44858dc31446308c21f86dd08d6377c2048faa8dbb1b7445c4c23858222e4b238dc32e32308c8ce800f272e288c485824b1d7a45a46ef840921d62c02611d19d00321e54a938c229b87242c5118dc31f720ff46ef4dc387ae3ee41f88faa94473f1c485c8b92c8e092c5118dc30f2a441c4854dc39172591c7618ebd0136370a761ca231172591c12597191d86242e8ce8019001e4e5c16382c11216372487584091e853b0e45c919d0032591c75e8dc384960b048b4890b053d288e1638dc311721e54160824b1d7a45a43339647239e288c6e483fd053d370e45c87950582092c75e916907ae199cb2391cf1446370c14f4c6793d2486a45cc8b918cd370e1f88b0098cf3af4160824b22d23d3245cc24b2cb60b0475e8099117232dc31d80df23e616cc908804318cd361e384802b02420602611c22d0ba23aa41f386bb08c52c366c383f9080a3bb257bcdc31ddd0fee61183fb15ee0e3c5864ec18752163c670898f29f13afe2fc855e9d7b0b040858d5d11853aeeb2d94b527113ade7c48eb1881a373274cc79511e621bc33186f11b5718d44ac4b6598fe34bc1698cbe969f2d3c5b2835d17012c4e2078dde96074304aca918c9603565c7d54a01843621ac8ef48e381420af415d819b0c76238a071c0e305710fee1c383951601092e817824b0896021c08795a52b36174cb4d424b810e4c3474c902f009a4bb411483fb0cca4d6414591f30496030405a8a01087e5c645818381063636aa581c2c127b62c0cac98fc69607308c23d8b029403021c500866496072c4c1ca8b0298470e4c1cc838d18453ab612d8e2a9d530ae415b857b2a293a863c887429d3b33ac1658d2e87f70fec74e810b1d423e24225843f0cca5c642e9948f24213a8674e8dcd1d3f10247c74e9d9d320b046ae93e71d010fee7c78f8b07f60ff46e643fb9f1e3a641608d5d07f63e5a74cce990cca021cad6902e9d373e5c6e684031f153a6674c902f010e112c500c5d3021e280274cd02f2b5e0b047a68087205e174c9f48a018436280274bcdb90812))) (q (ReplayFast.packedGroup 6 0x134c5cf405f80be16ac3f4825084bf0aac12f4f378bf212c2799d22f23221d2a798c6bd1009367e2bd8d9e9e5b15ec2ed4f2b92b23652794cf75080a3dea793ce6709a23f22792cf9b1cc6134c7c44f1f92564332687c4531a1e116278cc4b521613c4e591948506f93c467c48f9307e63e2a5bacb5316ba0e2c5ba4f0f96ba2dd41cb8aba9643019cabd41238f1e048a57ccaf916360e2c5824b1183de073a4bfc97f1642173455e46cfabfa55dc7c186cf1f0d2926588848314913c3655e8b7f121e2d525b4d45d16d21234a2e4f0b90ba11da784c7d3060d3c1671680371cc914be297852708a13c069a4880e9dfb172c2e38b628fef1fdc2354ec59efe3dd42058f8284bf097c2c74e4d99c223621a2cf5d068a3932760ced51c6e0b3c7c94ebd83d6073a036d40b00d9118e3ca8462925f0e4c497490b897e242a233c48108cd0efe0f683be91fb008c47e48e78046239a67bc4cb19ed27fe24589fe90a312244284a2d804628b208bc037022d108e3c384228d631e0c35848f1a77223c2282c47d0a09223e363888e9017008c405473180461cc20ddc1bb1a092c8e38a8b2296a32d44682460b85b6182a75dc20d2289278631e89e09d5b0b74a3b496d82c255524b1c78512d91a0e0118962890b121492543798d060de2746c60d1d0b008c2c7446b848e11aa4c9c3c513251ff624587fc9ca712fc9f04e478eda5a82715c19b2c851dee314877a9c4f1e0c91d48b585a622d2702c391264d380eada945a911308bc4444805a9ca201245fc023117d38067428f92974f2f145d34d999d9a3eac1698e2c9157405480b8ff91fd222ac7aa4d7d89823662679c45918561a1c6be858e981330246799726981341b483784d11d190ef61de8c0906be30ca6ccc4c71b31367e2c189de803f122400f46dd8dba114a57bc20320b525ee008897a8eef2bdc77f406f8f0a1dfc61e400d80de030c00645159c0208ac1a8400d80de4a443bb8515001a53cc6cf8a2b06b20ea42d98d9d1041370e1ba82e49b3f0034117806f062e02ca6a3c4b91a8e41aa6bfc795045e197470148f38cba197c2d98ec08a2b01bc30e851491b3539446c451580de030c006866511e614526a2c67d09e5350e5b9949316b934b615882e6995b23ec3794949825a0812006c00d018601ba1f8cb0122be25240ef41bb99ca09d463141059fe63fdc1f88ff4801b06ec082806f0a6a47cc011877705da0ba41eb804708a64d646ce80a5001a006c4164c1998322de264acd0d07e635125acd37725b644ba4b3c5d10f2a236c4b34b5199ca09bc65f4b4996de2d9c5a482a11681260e4c1900507e6402a576c7950de12b06585835f15d92ae678a82771f2d2ade0a4818092af2ae455b495396a22d141ae8b56929325244a982a112ad2ae6996839707122d6255bcac1156e2ae2638c31b06f92c8e18e837e837b4bec0de4a1d9ab60cea4fece050032548a4f4c70509e51bbe3779180928b20ac750479fa396350c8f589d283e3141c28681f08eef187403743478e0a138c03941bbaa6601ba082d29100df32b4037810503762cec3cf8647128a27a472385b3134506ee082806f25da2cb43cf8a1d167205844a281bb2cb6380418a8b2b0e0e2cc20ddc06f020a4bb459687810f3e287459c894507520584286821b0cca5c842ff928b06ae0c543bb8b2b0ebe0e2c0dd834718e214f44fe8ab2943b0414037894504361e54b8191fb0eef28743bb863b04be0d3c8a0479f80de04149768b2d0f3e2ca41ae8b390f2a34b459191f32e6e3254593479f8f3e32b604389fbaa0a086c90880db01ba21ac4fa479f8f3e0414037821b13f6370a3cfc10500de2cec6568b3925da2cb46cf85c10a1a084c6bf93bb28221e7c599838b165252b45954d9f9b3e021ca20829904364844a7a8a1d01b628026cfc06f020a367c6e1cb2f08f63dea6cfc66504365c64222925c995b04140378d9f0bae1e5410d9737165e370c23d8517286a402a64ac10525da01bc2eb8b2d04261e3410d8b2f1b860bcc28b8b3291e7094c8f948dd8bae510446e94410f2232b443788f3192a1c3447d4515821653cc28c835706a21db42d78a2b045e14526f7c8eb0e9a157a6e1d19d272e4a1a638cc710215367e03781051a5935fe08292ed00de2cb423d949f165e49945594d2d8f2a19a44a694411289319e3c8824719ca08ac7564a639a5a157a519c79511e528761238ce500ca4c344ed4777848e339490d92750d1a1dda4fdc79124ed1e7e109879f166127a61d487911c56199a487c391068d2086b89821b18cd14561d4865f0c1e258c670898f06b101be410806f0436042c90880dd017e14548ce90eb2b3520860378cfd04da53f2377c7651a59048e46d86ef0e66157a037c08300fe086c136806f13f6048c28c965b2ca6493c06f88e313e5048e136806f278a08ac041807f024605844878a1d249e037c4f480a1106a31a441081a528f204b44378354943b048c037822b04da49e42bd8df902c2086c03f8083278a28744f99389025a298a50ec26d24f21b1411580db1009243e091816104da01bc9e2822b010601fc10d890f249e037c4f480a11b0d243e136806f043601fc04193c5024605840c0822b24f215ec6fc8125101a00ac4f989b31b39048e136806f043601fc48789fb25da04141348b97024616ec0b98a331efd) (q (ReplayFast.packedGroup 6 0x1e5c10e9171276a0df4b06821d030a057c8b080a70d3a3bb41f68dfa86fb060c0a794eb06f9119e4798107004602d4580437d86fa1e5c23380230306029c37a83310d3a135464d8fa889ab3d3433988c286fb119c053869d0306435c9d084d506fa2ce45598b2d0a063ea48ca8b2b166214247534503814e060c28183310d9d140e34e91a102c2058c281437da7422c0c7a680a906620cac367837d16e62d8c55f8b570a9a062c66144d5a742008c23380a70d3a060c09a900f0ce6214c59c8ab32bae1e143678689166214242a684d51fae103c6ec4853a742230c19886ef8d9e29745b98b63157e2df42a68393212d19ce479818311a6026410d8b008cb31434244835d044d119e053866487e3058c6c2965d04d1029e47992110dde3d141f884670f2e312c34e818321ae008c42986590ce608540a68185014e10b446246738046214c2ff96c90b82055459b8a4d15663ea491b85431be62cd232cc8f3088a405a233c3f11e8a1bbc0c196c9189623cc34e90d70cb21e5c083802316d2214c233821518d606140af899d1f6209c4a1a44678046214c5b485ff2d9217041388b37149a2cbc5968467156648dc0d9867290a717c4a3b88db0f1e1bcc7ac899111f5196652883f19e8a1bbc0c196c90b8223cc34e90d71fe61e5c1f8922f0cb2041c8668b37149a2cb4593848d042218ac3179451114e22a429e87bd1082439492f81b326062aca32cc8f324223d141f88183004640a4991950d2cf50fc637787971fe63d140c196c90b8223cc34e83f1020e43345b48b37149a2cbc59687890c5203444298659113a229c441840103210fc634e90252986086c05a83f0a053085405c8b00a04b1a747a28b6901523fcc0c196c90b820a7c233cb37149a119c597501187da589c9734ff3830623cc80788d31e8a3fcc34e9011204a24ac4cc9332a04b060c34e8f451fe6403c47988d32022405ea8685db0b6211e2808d6c916d25a9c51b94351f613fbe1168fee96df14042838b6e9fe73d140b18d8d0bb53ea65968b37149a2accb368b3a9e8b1bbc7a280230c1e259a7a2cdef0ddd38de3ca8f449bdf1e5433380231b2a1a843a64c4b83de07f40c249eb80461e540c1816322be1aecb9289d503de19e46f793c68ddf177c0068ff313d6060cb64869d0dde29447d48b7913cd29462258e028ddf27ac32e865f02c6457c6c681ef00461a0c30786ee93d7177c7f981832d9223cc34e86492462294480890cd1672312c7a48fd91daa27ac71b501191e629448648183202e28ac8794a5194a23fcc0c196c90d3a404428149eb8bca22d2281c9eb16722cb45948b3306ba140c7bf49eb96f227aa808c1631b1a17727f9cff30bbd403e11688f30306041c8d0804b01321c227f9c1832d9223cc34e800d11a617742d785b126722de47608fa891a708b4025809927d21c244694fa996722ccc526850319d11bbe33e86ee94a30874b6548f383da4882410ca5114b91a760c18ff30d3a3fcc0c196c900ee08ac2d99713030a07b441096090bb61e547d492311fee26dc4794fa98be2259a410c1832d9201dc2d985db03065b2403b85b32e2606140f68ff30f2a208491882651e8b47ec35e832f0de5208686b81bb03065b2403b85b3104240a48128ff32052060cb6480770f2a06ec3cb8f4511fe003c03887fb134e43ac7d495912022403a814c1832d9201dc2d99713030a08540f690171185409631c8a6920053d163ca96531e8a47ec19787faa03f16c46b64ff3a03e3fcc67e50218a0e0ef280fc1832d92475c03b501b9186092a80bc00d01ae01b480ad23124e94046914827b1dba131c766500f97260d6c5d146318c623aea806cf7f1bb209d478e4fa99f523dfa805cb37165e2acca298b30a00b11dc0749274a0073b446ea827b1ef53ff64c8858e9a9738241f38d4b0b720d5a184c64506113fe635d83ec861303ac1844ff78b665c327fac05308a53fce3fc95989fe300640d289da9fdf3fa44ac4fed9bbe36e41698da89fd71b8437386a51b053fa62fa85f90edd1a7634e86f49f7304a4194469d866233f234bc69d0ae21a5a7adc6b91eb53ea66ec827b1da93e764ed92749ecf44443f684ef09e216eca1d4f5f8d7650e27aec6010ca93d6e35b86829e7721742384a0986fe0e041598a089b03255c57e8f3b0b9230821f7c54d0a960fba610cd8118420e4461e4d7d9b3628241be4c1d9afa3022509d19108e914ae22c84530a56284a57cc5830c412a8e5518af9186a0e4460e4f3b92ae2bf42e48afe9d7b1dfc6734aa395f20e5c1c48c2684e709cc11a4483890612042468aa28b1315ec8d98588948329045da8ba3072e2b326c0caff1615351e39c87331ac9311e0f98ebc9563068429d49498eda3602241cab10906311a094c12912912c26a2c8b09292d274e31b85be8f3f1e7c4e984d11a8d3bf677e8f3a9eb3271c39986209eaf399425a8e689eab1e3c3784e239c4654ba66ec5f319b9291658b848d14893d4eb7c843886b3121c5b84325864a0d6278fc2c11e3d149629284a49e0b3c1401f803b1c293d463e996e49e8f511ca00864103193d164d38d4c9c473d147118fa09e8b101479ec40b1f8926de1d486bd138d196e32d89b69dfb173477e8c389e773bf45b04ea38f1e329a727c78f0e8935961d48d64973f40cc72781ad1d4516aeba8935e84a3) (ReplayFast.packedGroup 6 0x1b0e1f086c2839311ac47a41c38392070c1024b3fa14a42a4266905a8fef1c2c3a242678fee099a210c42107bf0f7c69084cd167d34861ef8f1920dd33ce0b184f318831d746204cd7a886556c7894421a15e108483a84af2169328e2e4865498d7089c5ae4c418eca1db45314c33825e56f228ac4a32a021452610c7650eda1dc45314309a6be1fb4184477b9866314c3bd8c40967f12dc83249f193e24fc24dec31502721d941bf41b79d7241a475584bb1d2106160db81851357008c4a681448db317e41bb89ab137906160c2861d0db106160db85d7167e061236cc1b70bae029c28786d9048a003c9e9959a8db306dc2eb8c210cba029c372802308c65c7c28784f90ba25c0c03b861918d63484011865d08c617442eb87950abe23ac0aa86d898d711141be959a984306dc2eb80a7167f1e54333910719ae566a29dc8eb0a752b062f0865a956b2b0455a43bd877a350a57ac01928f12b06560836106b62bd24a0c211128106de0db95a4942f02bc698858e8daf1e149ba87850dad27ae6108ca291531c2c3a141b7836e32d411e88a893bf0424102822501ca00aa454c9eb196a174c0db88a906620cac0a4814f0046566c701817713be348450b851103ea197c32e802309d2271c3b08d390b1e1c4c0d28b3f014643ba50bc177194a089408480e510d5277e0118a2b26b23a8467948a9830646f44fa93eb115231ac28848a9996a174c9f58d3f13d622a48de8183276a008cacd8edf02fa081c7498a1713bd34fe3c88c9d0cba22747464c9d8f2222fc33349df89f217040068c9d13be0fec81c8785091215b47198e6710fe06b445b8ac919870b1456249df8ba6313c4d694df13bd32764e48a4693d732d44f5823d036d27ae0db8cb5004632742e9959b001a035c8ce863913d532d62ee85b12b3501ce38480729843053c610481799c243ca0dbccb50c3a0bb440b814f052232d430e818502ee04d427c8a2b21e60034011888d00ee4ed405480bb10d622a44108ab5169e350c10485511a42566c0848189036e1f3443e94a0902f32d430e82ed13ea44041488cb50c3a061427c8a2b21e60034011888d00ee4ed406488a910422ad45a78ebb0a9e122444090e101523f0c40b84432d2932d6148800d014e330c0bb8171029e05240a885031a422d5c65a4d219a1a346c2048c6299870a444fa9101198632d66e8829100ee32d44544cc3852200340118c9d01ae374414893b5014e01dc51590f31152566c2d883ed0696138c8a18d42996b4ed4515845321e63c7caef4c9d97025552607c95715460c841b0835f181d308606280b70e1246b24e7c54d237d027604e89ce926715bc89d8932972f004c9e8436588b20d942294b81818e02e43844b7982e22d5e4d99322966b0fb459a8d6c967f348411283eb166b00640d241bf899a1c840df4b3391be44f2580c74d0ccd1b665948b3b16562cc459a86d916652bfe35c8ff8957f521c80e872520312a6e1138b2c951b3e6c7cc87211f29297e2f2865a94a338ec2078da893d75a1c06b967b07d506fe0df88bc933b385407a8e66921f28e452f890f14a524ee7148f3f05923dca47cc0231bda1d32454cf751b9610247bd489d931e26c419b485398ae1ccc2da8e8c870f2a341ca8a9b070e2a3a0dfd125037d06160c29598902f24ec97c80cf167d1bbe011870b1e711ace6c6858f11d2351232dc59d284a08ea28ac67d0945061632d85150306014c0c246758d663dca0c2c1830292054432d93b5014e061437786750fb2117a377c7ed1a7e1b26810974c8ceb18ec780465b8306014c0c280230cea28cc4f581830d964ed486b814912ce053c2c191a30cb62dbc364833106561bba364c183004619d451989eb21ae4ed471b818512ce053c2c181492346196c5b786350f2a1b2c62580a70d921fec98989bd0ddf3c747ed8f6b1f4a3f2c1a088168d933fbc172465b814e403403b865b06620cacb888cb50d922a8c75846c9898e12bc7e946758306014c33a46b395461424190469d8e12243233ad22b08bd19ce19a941f0679196e6e782751e2d14560118a330f2a591c5158667233253e472c86f28a0718ec47844178bc623e21bed5ff2d4d0d96214855c86432bfc61042c3972e577a0dcc5cb178106166e58f75081a3dfa091c365005208e2083d6611a95029e0c181350d3a029c1be85ff030a041c37a868902462cb43c682132dd22cec0a78ab3072e153c35981b9166a0cbcb5a8b2a8247060c0a7837d014e041cb94818518961a740918c6d05863e4a091c0230c26048a161c0a7030a1a746368f97082e3732083c107037b053c0c14107820e1a7459c8185165a060c09a90d715662cc42a6896310fa221c3e6884123de2cac8a78dff06ba2ceca4d8b28820f1a740de91a102c62de41be88f3020e403c7c991c11e920b0c76a41bd8306053c0de818506fa029c34e81830642058428186ef065e184c28a4321830a029c34e83210dde140e0de861906f90c8601181bd030a0df4625869d0306435c39c87330e7e0cbc1c0861309aa2de47bf8fd51f262ad42a68393064113560b18a630cb61db4b549380837b06141be8c4b037a00348d08af92c1a1e6c0b081630d92360a0dec185014e1a740c18135029e31b40de8c9d27ee1a9c33a918116f23e4a0decc6d157e29745b18b81015a153c0de9352830b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143c10d820103ea356408180df010e020c00690eb2af63cb45094879809e021ca7e81298436043405481dd009e05e40b9887907ae1bac6ad89b3067208bc094882c90f3013c0bc821b021a0774ad7850f010e020c03f88ed2af500a60148878841b5744adb41dd801a013c04385df02e6144441a8f4713ee06e45b392e522da1d7cb8d81dd041a57eca96420da0a22ce45598b2916760834357902a83bb07742438bb0906b021c041821b045620d406f880d2d8a4f0caa09040906b021c9e2822b00fe20d45b682690fda15f42dd8b5309ed2db604393c50456086c88f810f0252320448c49f7809e021ca7e821f001a013c04385df2a5a3d1c4fb8d1b1a0a121c4b049f7801a013c04385df010627dc06f80e1020643acabd948f0af6284ea5a815493ef008c0278c0d02e6003404385df2a5a086c08689b31e8e05e4041807f09f231a4416812f07ae27dc7e78efd23ee25fa4fbc5df06b227da184ca1306112d4e10d88351cf527de1de89f716da3e0a4fbcb5d13ee2d4a5b3c00d03723d1c1618f82821f5b9c88f404f8436042c027850f021e4c34a7a8d59157756bcacd49fb9bce0a6a027c9fb001a177c02795a481b32d9c5b98abb16e2083406c4a01aa0a28020eec1dd166141462a6854b15ad368e294844e830f368c0c3504f845601c4015504d96c247d455e5049a98a2172823c74923ba4f3a822c6eb0bbd07765c48b9303ba2eca7a3ce092e061442727c0230e16393a61ccc2109ed23b608180a911da09146ad8129066502fe87e8c38816b02d405f87089d6f3adc7c948eda8023d1c2c088eca0874c5c671501da03a51da820c35106aa16ec90d503f8bbe55ea81ec5df1f6d40ee15c857b1dbd06e6985942903713d669c38f84986730cc22b4997825e265a5e2c7650eb63d624cbc0a30a62265a4a4c94925152c965e2839507262c9281ad39f23220af438b853298732c8c2c74b6d8b9a172c61c419fa7e6067c9f8447b88f62db2099c1fb0266249a819c77f0ad940be7d0902f1f8136263ca90329acf39e46844d4584a64cca533cd45091a359a532c0230056362406540e7860e039c81a465394e2299c3298a64a06f15547274d63899a12d47e94303a462358c181503594123352819d53b0cd140c65328a6714e21c1c537502f8992399a22ece331f76399c22e8fc29f533ea440b502d9f8a3b4413e8f7a9a431d74690426184c22012814c9ed246138e671c8fc29f530d3c6fc4f0995463e3a773cfcd09763f8273bc53b0ab9397617d8c1e93db07b40fd89ed0301365e773833c9493292454e4d8991c204ca627c6150e7a329a60ec519189d2c361168b0c8b2f13e460e41c984560722139c59704e534a60118f0892cb008c4b24ccd80d23ea2664c7812c952d967208b649467160451942ff8bea0bfa3a9c22f0ea532ce1168ccc946b28dc51a4c87a81633220abc78902ad085eb0482168b17162c6944347801e0d1a641c76d1b11320610d8c86989f4fac6cb4b0d9966549a552c22f1549248e6418c4e869f08bc1a745a78b4e248a3bbcb0d0eed2ae655c8f7287df0fbca224b3f863a2822313c6250c4e15e257bcb3f15ed2a76640848d15390ee61dd83b90ebe4e920dbce77036e09dc72e4e17a94e4e3a524ca430aa2120a521ca49091a290a0d9ce43036606c470b4a4394862922812d60d15f223f2811c5ef0c4139d60d88f8e973f424c7df43cb87962e7a721ce751ff606bc721502195922b4c3018a3aa03b17c4a7b92b28db31b642af42ff85fe52d280cc2531c11405e2be86c129f123661b687d3060909769a4825d0eda2362234c4691f1d30e61138c3898431d746104b19a4121a5a582c211296d2bc67e08f7b0da63f22547caf116320d745824a4b82c222ce67088b286bf0d841af8a86947f559451f8a8f0712292a807c389162d4036100877521dd3fe687784730c820fb27f9c6850262395a793c06508c93ae67938fc29afb2c8c6be82610b1d38a623a87d91c51117622e8fbe9caf249c42e90ee9c433f243928fc29c33386401b803d1c41386672b80391c310f2e75c83ca9c73376c07a8e389fb73f3473684bf1fc13ea617d82629f330954407467f901e09aa08fcf491f263ef47b5811f1f950ffe1ff902280c719fc0314f45924e11da79ecf3d1cce3efc25e8fa09e7b3e844b98ed08a77068429d4af795ee3bfa6b9c02b124e35ca711ce231e7935166a28a969e7b3f0479e8fa09ab3336c6ac4a5194a238b203ec03300f93c666f6940c9e2f13341014f139caa33ec7324f01ac4e039c07583e8864f1cc419383009deb11141714eefabba3f72230c3a708c2255a776c8e926713ae60d881b31c313ac63998739136901ce039802a9d57134c7d04ea19dde3bd2180c36d06013a4e106856c9d2337b43ec4e599f463eb425b8fa69c6f567c25c9610926b02dc062893483931ccc39c86a3039124d610a87ff126938a6239847101d257126fdc4e3094d37b691796610e62584c1804dd999ae1e7a6e8c1f503da073a192d77506493636181873106021db43b3836d024a44b213fced11f8a09fc6ea4d8586da0c126a5ced71fba09fc6ed43258e620c040fd832506d93516240848d1521350e244848714b534fe2e39636924f03944934d3180d211da361c85d0d8500963af80249a431d7c2df43738eba0dca521c4811485) (ReplayFast.packedGroup 6 0x2b241ae8ac5073a45943c4804f147617043668965158618ac8bb836b0fb5106e3c9821c86e3087415a8ad5009e28ec1089495110e210455996ed0f262b2210ec41b158a2b5c0278a3b04225254443884110f645943c486b1159e1b1c7048505048e087424293ab0eae2304561421d95ae106c56286b1159e52b456386ff0f12013c51d8211292a221c42086c70a0a087488f830b07520ad456a8881114621ec4148ab322b2328c2e4963716a62b0c3918acb01d60dc40c488268d63106c5628ad7056a2b540278a3b0422525444088a310fe22dc4ff90ad0d622b0c56586910d161a3c6a282b515aa013c51d8211292a2204870887f109e24544888ab300f64a8c07d92710c4e21122b2c04f1476084448a891102ae219c1298ac2890b159498d8ac7164a4efa20dc2b515aa013c51d8211292a2b5c43f88b7159a1a4421193a115910ad60278a3b04225254443884110f621c442c887f10da213c32489151222244c42f8ac50f2e2b24810835b1566229c56b8633158e055c5618485159e058c35d850f0a2e4cfc1ec8cd719820ad4565880d12b21bd42e088ef0836537c03a90d6890b2b348288ad7009e28ec35a811d091e2b44929841f090a2ca456548a7809e28ec1089495110e210443d887110be2b14566887f10da1e3c35289d5159e0474568870f206d217e35e863d0f2e141231ed1fb07323554388870f159a2b1c568955b0a7e478c99f8ace8a0b2b240278a3b15ae18cc09c8ac688fb1bc47ad8660873318f456a850d08fa2b4c31d8ac30c722b2c0068a3b073218f456a86230eda1e149c88ce710fe21ec45b916510b2230484393b5048e100c56490f3198511f61cc863d15aa188c3b68ea5114e220c42f804f14762ce42828cc1159e0f6499c84f903210e6623e8acb0c720e6231ecb0b0c7911f623f847d162518f6489863d0a7a23545698b670c6e18d43b3875f11f658e432e8ca691ab013c51d82110ebe188c3b6891316da2b34283953d0b821bdc378850f11aa2b3c8568aca96db18f45b3d051159918f60278a3b0ebe188c3b6891316ce2b4ca2885c12e521bc42878acf215a2b2c320863d12b12d9e5b3878d0f2e2b225b3c04f147618e456580d10c762b0c10886230eda0bcc6af8acf07b252f25a9c789090248fc7134b39959618e4569862304224a8a585c39909122c2a594c41f08522b4437e92fe964b18ac5614b1395a62c2e0068a3a854b179415248639382114226cc4d910c6364a4f7c9ef1bfd2ade3c7895d0c2632b2517c4d30405286e1a08d76868b0d1477f4a138f224d643a14a11a1c603ea507c019002202260278088940331842ec46db8d221b6ca5049f78bae07c24bac28b051e0612476c039046d01b617d806c90f3156c0eb4835a81a34c4135482d8026006c04440ed80c203b2406c3e109e91c0e0fa81328b2346fc5b0457fa2a23eaa297c55b0e9113765898faa88f717e415d44678b8e2c221ccc48715a5087e22584490e91086e22595c883ab2c9461e8399161506de6ea84031f6104a6010831b28f10436ab98ac881bb53745d240db89ce340a06cc72509ba3f9a060cfdf0e463f8205acb9b1751020e2cc85911fc901fe2d4824e809f013c0608a2f009e030406c808300fe013c10d80db02de051c05a81d481b7036403f821b009e020c47340d9a6c2013a05acec70385021e3af87670e85013e10d800d009e02d40fe8ce51a46036c06c808707ae177c50d8181066251ec28b8b6f192a09bc3bb40b581b202d400680db010e1c0c041804f0436042c06e40b581b6036400680870e06013c10d8181016a013c507410b82ba2ada06ec80d105a15fc4ca40db81b20f5c0278e2281b3086c0278466816725d4598404f809e086c0619173145e013c06180dd0436003408594f31b3a043403f808302f2336c06d80d90166143c3cb8d5907ae21e447681b702525c0cabd86eb043e5434303852f2285087e6178e5106b6304c2408c108253086c08680db0216020c03f8128841b0c6c71541b7836e1bac37286ed2a1a181c0ec852f22863c220dbc10302533cc49e141039ef63f1413b8f1a8167036402780c3043653cc6ce8cdb001a03742ef804f0186086c08680db021605e404194f30a2220d4704952d04524f9c0598879093e284419681b7043e083206cc04f0186086c08680db29e6367466d810b01ba13e400680d90f2e04a49bf8c2f07ae21e4476847b072e040a094c04f01ba030c085808329e6086c6ce8cdb021a036c06c90eb10f223b42878d590f2e01fc0068f3109f221e4abd86e50dda04a4a8681d891db155492340d9804623b406e800d207e23b402780c3043604340858179010603740069447291e138c50880d9228622e419696bc91db013c061810b010643aa43cd7310c3e114ca3082e88a431e34179437ba7ce0ce2106c5df041a0ef47c141dd8e7e313a094cb4912ae575c82695730f121482081d37f185e47d41ac40e18142195c2fc837a81bf089c77e40dd81be037406d81fb010e280206fd44d009f013c0438083048a040c0ee850f009e05e4043821b001a04a40fa820101be038443c85c107ae1bac7ce900b1d862eac8a184a7067121e6027812903ba05cc287821b040207d46ac83d72af5040e0ee850f009e05cc043821b10f207d41008d59020635743fc957a82070774027887902e6)) (q (ReplayFast.packedGroup 6 0x35b4238844508820742099c14f041a008c23d904902661bc4b9d85f708e104ce0a7820d004611ec824850f074e1b8c4d883d703b2128c2fb8132818f031c53245f7832e0854baf8443241d04ce0cb8453018e249c18d813288f70f3410680e501d6053c99e850f032e0e9c10a80230dda407c60e89f524165c0c23d876705fe4d9a23dcd5d07ae1b9437686eb074e181c0ec84710bee1c4423d8d912ea618844f29143018e433405943cd841a008c31c86290799235637686e51b0508360a781fb0a1e065c10a81cf018e2354106836c91ab08540a78197039e02e402780ed13e922864c68b81241d18a6372846283430684254403980720b4c9f6905e890318a424089788f970c6480b41e189f6124429f81e123f113be3378c5c87f3008c3528944868b18bc64d4327a2421f943da87dd21ee00e42f18091084e49a4058851328f905ae0f681fb064d002630e800881cf111c4ba400987f20024036d3e712e900263e583f90012197c32e8023145a183c33e806d188205ac277406d8cba0fe43e585d306fa01b422389f72bf101b63e583f90ba619741be97590bae09b4006806d03e2341c22583d713ce33a4534834480db0fe43e580230ba6183c0368d3b057a32dc00888a080db1f2c036801101322282036c7cb07f2197432f8009145a26c44c7800d0046200446a833900da012c07348d587f2197432f8009145a26c44c7845100a60ce23e5c3f90ba6002432f865d004617bc2c7867d11aa464449580a50f96298c780935f088240d421c48d587f2002432e865f001a008c2e985ef0b1e19f44d8843d0bae09b422084450842235467981f091ab279c535848915ed0fe6004860f0ec2197c32e802307f2232c4d887fa87f30fe432f865d2e86341a3b0c65f00461d844c888db0bb9233e30e87f88d67594c57a8ff687f30f5c467400991aa346c691800d07f21acc20280091a190fe668d83f91a21235669185d70c3a4f9412588d512ea359a46acd230496112c9f38b64919f187405346b398c6104c68d416b8b620df40b586b29183174c14d48a985162662453c27b027d21d62d8942a90bf06b40174845898a262a421c5a1006609ec11c4353ae820d4a406c04f2be12026137917e8fb70a343d3c0650ef7010c044477380ca022239dc1770e751d5e0278147172d1cee0278b788e6b028c606473193b6594a394c6ff0722481a36bc6eb090a1a9a366c09121fe4b6c96246b1901245da325c0231242311a31ec2fb05c918be011878f0baa22a22b2c147119d14161728d5b1fd113863ae84e0892707dc58844858e761cd44d88ffc81ef083c07b441b87521cb40c243c981b608121d0ce591ac63b9a1ccc03927fa23b21b8c039006636a21a3c155079e00ba193c04503010c1652a86d50da63c1a16bd1a308410b1639f8c3685671e44399860d0cba315c7fe421d8abe237c61b4207809e011c14795f082534cccb2a408d8252335431d808d00461f4c35187670ebe1d142ad8555088e14f42f5876d2666009411883ab0bfe327c10e805106563634343829d1bca0bfca248ca513aa209c10382b32e3a290c5338e1715420e4c3c390d124ae0b5a159ca9d15e21dea10ec71f0d460cdc3429143153a064e7d08fc9173e38ca094c129008e01444fa91bd29be34a2094c023048a0c9c15981290eda1d9c3e9808d05fe1a8c18e8687234a2824b5a8337289202041a390d682530c9c12288f102520c9c2f888f103364694756830703f607b400d80231412248c58a87650b7e32ac780402580464704026821d004a52bc2f880990e220ad48e19687089a2c340c942b584aa095c59f858e843b01348e0808d1ac208740069687089a064c14482570d063b84a578e1a832723c40c98306843b47048128af928ee1cc41448cb8811b18eca734025a4b21134011808d0fa61a8c012408d809a35841828d8503265a1a017cacd1616141c0278a3b04222454488810d15a6087456b877f206621fc43d8881110e21b48708841058a2b1415a8ac3019e0dc49da8ac91086192c872863306ba2b543ca85d7159a00bc56786bb0a1e1bda017c02f0742056c35a9293023a1e9c249805b01190dc60278a3b1586033c9378ab2856b043456982b507560b14562804f1476084410e8ad72066221c420887d115a1dfc0868ad3073221d41138ab306ba2b549d985ff1eb61e5456b83990abe022c37d868916ce1ca2162c04f1476084410e8ad72066221c42082c506e22b5435e850486e30b14564804f1476084410e8ad72066221c420887b22ca043456996ed15660dc456180cf0c662b1c4de8867053a091c17a437184a60f240b28d6906d702141b642c5821a4ed4569421d821a2b4c10e82b5a76a2b2210ec2b5043a2acc2a2822710f60d84438863d15a90ad610e8ab3158a1e4c564835b044d08760868ad3276a2b2411385451102438443f88b70f22013c51d82110732244c46e8ad506ba2b141d48ef9043a2b0c4218075056a198c6338298856b1e442e085d312063a3445486a90d121b5a10ec8dd15aa4ed4564821d0b820d744b28ac4843b4ed45648913058a2b1412993ab07921b040b28d69010a1dca086c371043a0ad456a804f14760844a4a8881114621ec324891308362b24810810d06ba2b142b2816106d618bcb1b865515861a242ff93b70eba1b14454436b958e) (q (ReplayFast.packedGroup 6 0xb1617682ba81cf0a4c2359216818f075c1a3405780ae11340634057818e039c00480570a16197432f837f0bae197432f80c7058a039c19a4057818e039c2238057145a031c220865d0cbe008c19d90ef201a07d40fd8cf9124d0cee30e80c701ce003419d8e4114d2346a19dc65f0cba031c073833b14590eee7d082031da1031e063801121d60024063801900460084008865d1ae6467451685d70cbe09b44ba83bb0cfa5d5c13680c712ea0eec30785d70cba197c004802314c614421ddc02300420064008865d1ae6186430e876b1a1a4f942188d67001a29a47e18cd11302080a063c0c70c3a175c2e9865d0cbe002400680230c1e1864516851102c623a41dd800f01ae10dc87584512e622bec1e3434f9f4e080c76b40c78c1e18742eb85d30cba197c00480230a2201b410a8163142e23a40638d39001e006c0408437057a43ac6c2962f29da0704001834f13f50f7e0fa81ed03a10eee30e80c7801a008c2e9858f0cba197c1dd80a9089625d406393231439031e225800d0046163c3ff89370cfa263c06343bb8776008c2e9858f0cba197c03682150ffe07440fb833a80af021402b43bb8046174c2c785d70cba197c00483bb11d6144447483c7893a195c29b43bb8046174c00485d70cba197c28888e91a720af403686190cbe00241dd84f90bfe00340aa93790ca638e40bc8346869f447c1a78e088737075c017437f931e28b2190c0710b7a0fb427483eb281e08ac37489c70b1e19dc33d92d70c8a274206cc7051871020e0018083029e1cec06c421f8bae1bb42ea87f7114103669f38083029e4c8c04a804b192e000c4ca8e0281832a3406c80c082d305a41a84083847a020a10dcf931f12047e2058f96821343f46be886681070cac08f80830292086c08493e70bb616c422f41098046000c025805302e205dc2ed89b30b62243449380bf953e5672041c21b0662047c16d82e1010631d41bf8c8d27ce4e846f5814f12ae2bf451f85cb00f63772041c33101520b8416d811f2742086c24182c1004604241b391dd017e26f466b85a5043e0ef41908f711e9e3f9c7e985e501060f1a190c39b0e460c845a78dc905023d2a1cdcfd1097612dc7d584491fbd0c86041872319ea2d3c44c883307360d841ad8c1a843f3d847c38f3f1f0a3df42cc8a0c8213000c1ef814f043605dc0118171136621ac0a480a905c20b6c08f83312742120c10f81091f0e59dc79f8f851f06166439187f51b023de42218748843f25248e98df9085e3fc2084c33105b60b8400185bf0642087c823810919c516fe198811f05b60b844ee85bf0b921b444a98f7106d23d3a2dfc3bd00063f947b68fe31e9637743488599181e0da43a4904712a61fd422189db04ea3cd2241cdcd1ee63e5c7cd82810da22df45b18a5d218a1e2c92293bd168648bc5b543df84364f9cacc421b98fa0cac8e98003017603240ba817900ea4e84198811f05b60b84011804b015220b44d495f103ea411c10d81f90bbe3cb41eb89e30ff60dfc6818f1115462bf451f83df108d086e37a86cf04360c841bf87650ece16fc05f421b95723d8c7b98f1506822d3208fc2e10cca012c08f90eb12e9047e19582db0096052408f85b30ef248c413291fb23ad047e198832b05b60b849f3814914560614025880d02f2474c9da82c126720804b7b91a703e2047c22182d7077a22aa100c7950de5000e0548201090632fc10d8443197615cc6868003089a34246998d0119d634bc68a859f06d21c8c3fa4483846202a4100857300060cd210dc2011a1a000c10d8483197e34cc78b8d268907349c05482010ae6000c3b587630e8a341465d8ce5074e0ea46998d0119d634241a083690e4a301210dc26d015208042b9800319ca1dac3b183a90ee22d448e08741037605e469186f31a6634046938d2f1a0a0d0439086d3183508060278915000610fc69983d10ed61dd4100876304361124a188d1b21de349c3908482922b1dd43b186690eea1d8c20d86938012199a20dcce5048e05e4029818480070cc4682800308361a4c0a7832f122733941d383a9074a340468483412bc22d1a20dc41b1896106c0258003101a362c6918b5116dd106e001876b0ec60eac0bc80530dd6106c2ef40038006142e672824727b1000e48a891327d209b419780230a1617544ac85e1197e33946828ceb1a0234241b483411cf2000a285cd23122609b41d383a52792053c6868cbf0406142c81c8d08922b33941238292922733941238293287e05e4040802300a6343413682c1197e15a43f18823065e1dd41008771122659ec23b81011229244e691804f19ca1dc44894915a3025ab2489d397267207c44fb86cb153e34f46a98d4892232afc8008ffb0e423ffa476d415057d237e12d8816836306c4267803f199d0ace1598eb09143583446a85d89003538433c874c8ebf1dd43af876d0cba360a23dc21508f60602314c023126917de2fb84cf09923f522fbce6b098239b2251c0850bb511ee0118b811add031610a8023241e409c062870882670854099814f0302483c0118b80888b008c3df88c4879b3c049af420d88e20bfc2394133842a008c0a788a1029e27d423d83cd041a0394075814f267a143c0cb83a7042a008c824844502661d6c25184711ada15ec15d93668947053c2fb4445832e0e9c40092df2c1a) (ReplayFast.packedGroup 6 0x42616d824304520c5408442618b760982366c33310e60c6c476434780060d1a2b1c7650ac51a6e00181750f7d18be008802104a5166e3cc86528ae7000c04e8d868927000c10a8b0e88c30b74046436b8006060c0428d8684a73e644784165a756094c3b68497060e05941b5445d82c206521d1c54f0745109e3a08d9b1d3d0ade11e82b68737230c1e7839a88370dd44b88aa484ef09dca9643c186c24b1a1d5c04721d509de13b83d704da09dc023804f2be255ea1d4c9ed220109e610a88e684ef09dc13c828104ea3c8213bcdc71bba09dc13c43a780061b9c37085d5138e23ec6c143a58b06259cb7b420da6be24ac10643058c724d7c8024301899a39ca178c48714d90b2e011878f1aae18bc4db88ee856f008c35e88672ece546412d86a11a2505f6040817c83fb18e41be975883ef38cc7338fc30b4208c40fe884d226a3e840fb8fc7087a3eec51887b283ef1c840fb42a3a7ce3b447338689089643ac2238e33087a004c7e18eb91f76117404881fd10ae0a8c2bb866d084e144c25442a391621684344869b1c423e3a0fec1af0f9107de2d08689224249a43f185770bc6226c34d8fbb08763ae20f7c82f120906ee1828f031dc506c60408085141502c612a8300815709b4774952c81271f8c44d84ee811f02ac3ce403b87ae0a42001d3c91a1a000c2038d1a8007023c6868ce5074e0ea41d58d2b1a1233aca098d1500064acc9f482b9056e34bc63f858300420ca4680803b0682341201dc2d5074e0ea41d28b8f17220e241c586cc80070eac1d394131a2a34246868ce50582024c0018c7f007602440d881a701621ebc3db87b5022243dc44c87e503760caca118d011a0a34bc1a085e32ce241e4b3a85131a664f1c68f41bb9a1a2d441e041b19a12024c0018d05036206ec0f7832b28464d3c48941ef99ca091c14882ed0c3e11820d8c09302f2348c68684051a35024e9f582c103fa07bc0d88093030106c606484928127013c6848093036231fc3058d5a8127341465083ab074e504c68a8d0d0126356c65f8b510b460e62049c04f07560e9ca098d1507520e94a11860b051e34bc63f8ab505961bac699408f874e07bc0fb83a50126023c1518d2b1a1234bc6fa82e1039e013c30f861d15fa0bc451f42a3811e0a740f781f71ab6359c05481cf05c615ca047c093053a34341d383a500060a8c5a88d6705c634ac6848cbf18fe34bc20d85a30ad225dc04787e50f6a4b140d38b0905e3122c68d42a381260cac0018ce5074e0ea41d583a51a56342463f8d011a5e013c1648369083634141a08b8f178e2a146008c03047a0bc410787fd1689024e14e85ff0126000c58182a306620cac6848d3311f23402151c093000604d45a885ff053a2c0c6868cbf054631fa049c5ff053a07bc0fb809305ca356c7a680a9039e15ce01781b1921a3282049cca11a1234140498d0127e615cc1968d1f190a34ca049c29d0bfe342474e8d0d0b3633941d383a906d20d0408c8b8f061a06c417488111a4e439c22180931a291546040808500550f062b48cbe8547168c01d82370fca212c1e087e1112a1ed43ee90f512ee0a8c3eb441b88360022151c20922560a8c8c387d719ea15443be90070f9e4e9a37bc9910ded24d6271942e925b38f407a8fc6924730844f44921835e3842061c0c301050b2e16a85e3012241e496d93ca854b3f2407a8e3e81270b2c1b4809305491f263e48004912f002c44b476b8ed6554a48ac20b19dd243e6048cf70b2e133c85c43ffabe20ffa486c1ad1a1123e639185990bca33d444990f5022219c46a048e993da0c1a46cc57d1df209a2469ce29153d1d1e0278c7c8e17163c38589c70e8d22ae00d8013011121ae13d910a90c7002460a47458d4a0d122f3c5e70e891cee001873a8a7314e45254385874e0e12360c6c12a8d1f7e02788d28acb000c3ef456180061582012c2e1004905760ae856490a70bf44fe419b833631c2423c0691cb9071e02580cb038e000c4eb48338426013c58247f78516321a0abc21102ad11861d284608feb194cba1478b804623623bac22f1fe51dc60018b568ed718e447c47638f22214a1bec5b106f9097e116825e8e8b1af443947298a9e37dc3948c2d10fa17fc14e87cd2eee0b9a3a0c23d2f05194e33485bf80ae199a2dcc9b513222ada274c4e91e01148e1018fa08a1757d414d41b38366390c72481ad1cf912de2d9849688cb00bc828854f17690f967b98f9704fa3b2a0ecc21512590636320847107ca16c42de818d03b20a4c23241d98a1616fc329864121de03940fa847107c216e41f285b10b7a0634806857d0af61d043a2861f096e076463a84510aba120c77541d98c8211c487780e507ca07ec0f685811d3e060428585bf0e8215ec320900d031a11c42dc90ef01ca194c3a2861f0b7a16c41f284b708a215742c08e9f058217fc1f084f909621ba429181d9052654b479e8f0d0916243a3a2d34710c618823a0c50b0c8211c41f083e50b623622329c64108e20f9487780e50b6216f425b85810ffe37422dfc64108e20f942d885bd096e14da2d2c489147d142e32090ef03f607b40fa847107c216c42de818d201a0a4c285453787ae114a285c9a9008a14440c044b780860a4c0444483852620b221bce9f06790f1e0278a4c86ff013c53043478c0e029a19dcc7b0111)))) (q (q (ReplayFast.packedGroup 6 0x261a1fdc0030f7d0f9600189708793000c39742fd80061dba090c00302410b7e001855e840b000c10242bb891a55ca150c0030791092600187910e1e26420acc2bb0f2a441c33296470bae0a840ac82a10cca591c2eb82df04922cf216fc2a10cca1e54333910726b2092410885d716b6170416f8b5f07b6334c28082f310b621643a8874f109e21ec26d84190ace12d45ae42df8006008c31a87950a1e135449e424980f637520acd3970a32145cb81824918160564603424984922f7c7598bda84930b7c1248eb316b50b7e5af824984923c6a150c00d2c8e008c3ca86670e9a441c5488a770d423be44ea8a8705422a5215dc00d0f2a441c133c48918f10996033877a845b000c17e88fe81c3099c16d83e50576012c116809901c23a7c16f8265054e0fec9d08053073e33f420d43fba742013c0bc806500a60e7ca96895707fd099616f82bb045a02640708e9f04ca05e403380531a0d0e7eb7b86a684cb012c45c870900a60e7c13292970d4d0e7e0c289cb2b490b7e15d822d01323a7c1338081092e01c455d40e18576099c16d80e105be0a6c04084a285bf000c1168fe90d4223ba070c0030576012c1978099045a0b7c3758fe90dce1b840a4896712b226642d688e901c2111434d81ed0d390b7e277809904ce0b6c15d804b05be0e7c1f293a107f6255cb5a855d1d42014c77743fb87f611246f544efa3f6026413382db0576012c16f839f07ca4e84116817927865ca425180670d42014c24a858f055e255c10d44a3813208b474f439f84ee33f403282630ea647ea16fc3e50576099c16d82df054e0e7c19791fb094609dc67e8ccd00ca05d42b244a3826a4e8402780a912ae0fec221847529d22da455e948316fd0fee7508f9485770fec15d818304ce0b6c375829b19fa56bc28782df0582013c11684a3094e3a646a18f3c8947099c16d83328577099c16d82bb06650dd62ae844315610aee001822d0132010c38483fb04ce0b6c02784ef03021ba437186eb06ea128c0fa8061057626a401580eb0d9a0a4a1bac003009e0a9c1ba837712e226a444480e689df0fec13381ed02f6128c15783770636000c0218099045a00acb3e806512b2236c37b86e71a41128e33d804307f6026411684a300560ca4032970289470f5c1fd8267009e20b400d867b05b60b7c04c80a9062e202ca0c88ed0a0a0a4a20dc2a712ae37aa1fdc26705b6365a1f7c00308350f9606482668577000c0fa8847052626a2133c04f0132378c133804f0576182c6cb430187de150c2a6854f18a10aee1338ccb196e3b843534267800602641168267042a2e04099814f161a060479b82bc84cf00a40278099264a182c9a381830dd21b8c00182670bea3afa133c0030d42026411682bb0fa61b6419941a9899e0c0205ac1fb2ab1022e00181a880531e5c00186bd1df25c0c8fd804f004600a43ca80b504ce31f419689f50de2022c46582450e9a271c00787f72029099e00180b50d7a00a43ca8ef902c25c0c0278023067a1a943a689a704ce50e40c1800911ae259c89480651e4e1dec66e871729ad099e05a833d00521e5477c80230dd6239205ac0030d7a00a43ca91fb062e3be4b818023065e05440a786f10de6022c90287791196014c39d8ca50e9a1c3466e89c70cae23aca6b4029a3f60c5c77c970309de00a42d985191aba02d4afb8ef923f60c5cb8184ef005216cc28c80b51aba01940b0802313da0cf46ca815102ea15cc6c240b58006008c4ac84a31fd21e2a014c6bd027205848fd833f0d9601e405a86f5065a0cbc894810d1ee63e5c73183e51d960d8c01e8028821b0fec3be40b580061af403c970309de0194086804f02723be48fd802309f2143c0bc8f270ef625ec63e9317094e10dc3748d83073613f405a855704ce3ccc3e9852b134d13f67c88e631f120f9409f8eca89df043402797030d7a04e44b680a709f2143c98b84ef00f202d474d44ef821a0b2e4cc9702821b5c0c8fd810d065e0b2c14686eb03050b2e00180232e06096c086895923f60cbc19686a50d7a33fcb1a83170272058414d808507ae179c16584ef09fa5d2498489bf285e1ba40638cdd1ced13f602786bd19fe47ec086832d05360f5c04285e702c20cbc16584ef0d4a0c5c09c817b2e5213f4518877d1f1d13f60118d73153d13be0018161136605ec71142cb800608544d98278821b47ec35e826d009e5c0c09c8ef902c20cfc36582cb09fa1bd427c850f262e129c27780b5029e25b4a9f833c816b16941fd8b09016a0432277cf731f363e5c7c58f9106c6164c3d488b1080613bc6e681791cc513f677c82cb2e061af409c828d051625b419e805309fa14841fd8eb68a4300bc05a8eb689fb000cb81828b067a0544146896d00463be447782cb04b61af467f850f11aa1bb439d91a71186337427e853b0aba030227ec0030d7a04e45d097030b6605848fd898909fa1bcc1978959030644a466e89c70f2e0f5c0178465175202d40c5878d1bfa35c227ecbb50d7a04e45d08ef90b82013c53882112e0647ec19f898909f2143c98b84fd1776129c2448baf19522efc4f088cb17865b8c5c684290e9513f65cc8bbb0f2e2ea410784fd167658d42908b8c89fb11fc2c390e111022ed427e85448f5f0a24046479d829e35ba3bec02f016b337c05a463f8e22323a2ddc63f1e55) (ReplayFast.packedGroup 6 0xccc10a82f10d461cb4011873f236e31dc99891b90fae3d443098d46829b1cb4a9882f1066245a443c4147a37246dc63b814a807b00f47128ecc807b010401e8e64812b07040a68147042a02541b687ff07f614ba396c55b10c914be67f87b685e3156c432852e83a31224178417f9a6a08540bf81d103ea052a395c14f10f114be0a7852f10f11c4e30c8a9e8a5f053c19e91c10a5d1bee71b8f572b3d165e3d795fa8353165c604890f03523aba314c63b202e578c0c2461b85123b422d3c6eb00110e561ca82668793112c1e487951de10f26004865d0a761e5437285670046174447583c908c61c7436694af0bae470422580a923f60c0cb77818502f228722c3c4db0b1d151608d84b92215128e6ba8f188903008c74f4373905e17641b9858e812f025404b865688ff1e9c13b43b78e72184c2d6858e871f1cfc004865f0cba1bac3d943738bda0bf21a4c26f04050d0e0278082854314a415041dd80ae1d8204fc09f0e6902de05b8a5680f30774352837300f10a1e0bc8cb4850b0fb423684a2844f08f417241c58086071425a414b8046021404084928217053cb5d815f22fa085431481ce817b052c0278a79015e2d0403d80bd09f212240858bdd044e1514ab9835b11022f2c87086bd027203ec5e990b701520e2c0a7887917e9042e3cb814a817b052c3cb8343017a02bc5ee8b4102960d6c2d38bcb0a325c0a05ec3430b822f7405e8bf50f02013c53c820f015e2d0403d814b03be0edc41d883f10721fcc3de88ad050e0a142c38231048e2fa4b81896906921a2435082fd0df60e3c5708133042a053c0858ef2871f1e041cb854f0e550d265ee804f017a2fd41a18349029629e4100954f17e259b457043498b821e040278a79041e02bc5a0807b02961af435d86e117962fb41ad83b710761fcc40d8287069208c41858334868702bc5a0814b230a0e3c3ae8342871f02bc5ee8b41029650e45f885cb10b23f5a05ec0af1682052c3c780bd187646141a1c6bd08fd02f605e814b015e1a94b5287fb1e721ae42ed40bd815e2f745a0814b0052029c5e5835b1efe0f5c7ba83f31eee5cecb5240af817a2fc430d8b89015e2f7442c8342815f1e4c0574343809e29e40c888871082052c7039085068502f605788dd029502be5fa861b1712052c0278a790e5a2fc405e8ae102662f4c057879717b902be0278a7904222fd41c78489017a2b84300928d17de02bc0a581df0902381c6f884f90e2623bc8c2472d809e29e4244861b1712052c2eb93b517ba0e54ab984f90a0250e435d8bec8c37186c5e5814b009e29e40ef872d17e21e542eb896f2872143c5f68eb32de22fa2396c14b0f2e013c53c848b17ba077c439819105762204451872d02662b84b368bf50f1e1d1435285ff0c2a329c2e0865490e72f7442cc14b0a022fb435d816309f2013c53c96a517ea59b4570814f2251186e0a5804f14f200a435e879717ba186c5f882b70e5a425c15d853d09f25a945fa966d10ca2b82396cbd302961e5c5ee838b216e2fd435290608c37052c014879717ba1e340278a7909125c0c12d91fb0d7a077c2eb88d715da13e4287867b27222fb4463887b27662164311863917d2034492145a782960d6c5e586bd23f6432409c96a506162b845e989ef17e911fe396827686872b840998bd2855f3be42d389bc82a71f24080414b82962fa45f98153276a2f740278a7908fe1e1428680d103be27e4ab98ce706ba01d45e5896d15c242dc49789bd02722e241578ce082a72fcc2868152832f186c64e414b97e614345f9814b02a74e845f885c7009e29e43c29391110e210444088a310fe22dc2448bdd2ae658dc32a96ed06861a242ff872316822f2c5fa84e102722f4c85b964520c22e220a5c639009e29e45f9814b0f32194c5a0885107b25dc423b414b809e29e42448bdd2ae6013c53c8bf30f0a4e44443884117ba5bb45a0863902961e44329414b97e65bb45a0863903be2fd41da839707162e245708bd3047a065c77086531b2e4c542c78f2f0296054c3ff88c100ce3d12240cbf517d20e54300848090b71a8c40548579a3a17d2423c83322050ace01182b28ffb3f6c3fe96311cd1209e51a8e66902336dc4908db08ffb3f6c25c84d11fa51fde31c96b68def37547e48e671da23efc2d0890a8007000c37b45b9800616e2385c0030e151f5e0018fb8888b000c22247cf80062282159c0030565087e001821e8f93000c50c473580061cd204ec0030139121600184848daf000c36b476180061d8210ec00304391cc600187308f7f000c50040db8006036a28ac0030a291ede00189fa8f67000c61b41c38006070a3d4c00319e51d8e00187628f17000c59a41cb8006072a3bec00313bd1dbe001889c8ea3000c7f5474b80063e72397c0031fdd1c5e0018fe88e1b000c6c1470980062f12378c0031a051b660018cdc8d9b000c6bf46bf8006298a10bc003042d1a760018d6c8cfb000c652465780063032305c0030d7d181e0018d4c8beb000c63045b58006276a112c003044916b600185b48ae7000c48144b1800612c22b3c003138d159600189c48abf000c4e0453b8006181a295c003137d148600189b88a0b000c4da44fd800626ca277c0030cf9136e00189b089ab000c4d744b5800626a2251c003104d106e00189908833000c4c743ff8006)) (q (ReplayFast.packedGroup 6 0x8c32480111fb23b5470092bf0bc2178c2f28fbd1e920294148804513c6248c03381008023004404a809b00324674072969481370044005881b016a049c029809b00ae008c015804b08a502d62e98011012a02d4005881b00ae13cc3ae910701360faa05ac1f303d607ecb4a8224812b058c008800b0bae015c01184f51906308404a80990562406a04ac0230016206c278809501370204148409582020a42008c00b00ae008c008804b0136025451586de812b004404d802300961c140058057012a0f8c515940700550256008843f272e56d2008c00b1036175c02b809502523c7c008800b103604a402b8196812b002c01180950bf63bb204ac5d700ae4334008c2e70495002e10e8057001628ac00880b5038e09b437d820302d9004604a85d700462004008416d801625d40b687b6812b02d4005897500ae08dc04a8ed71fbe06fe1688f94812b071c05a800b12ea09b40df8203012a57a20dfc057038e002c4ba816d0c9236e476d8edd006a06fc2bb87a0846f192402b816d001625d40e3823704d636e476d8edd006a1aac892872c84d7002c4ba8237016a3b5a11bc1c704da25cc10e823700ae002c4ba8187038e02d42e9879f04da15a43f088950c9209ac302423780ae002c4ba80b5046e0a1404a8eb4850b09b40e385690fca212c020872d046e002c4ba80b5012a39ca11bc26d038e02d40058057163e25ca0e3c00b00ae071c7d5421d801625d405a8095812a4f620e3c0b5001625d40b6826d0c923e9c7668dcf0b3a00cc0e382370fc222542b787271f11071e00589751d9a06ce1688f88816b002c02b81b3220e1e442eb851102c605b40c280b5235a27d4900855c8367002c0b687ae801756bc0d981c7001605b46ed800b038e08746a8919c843b3f0c1fe8fb4838f071c029816d00ae09b4324844908764f9c875800f233a08741428417146e03d41fe8e2e882f109407a8fbb082e3b42212ce31082e3872142cdd30bc636a445a8db8843b05b4709805704da192410e8fed084a178c1428dbf116a36b2212c16d1ba50a1650f8da7084a370210ec16d1c2609b4324821c84d71784513421d843a3b3c7178faf05a616745ac421d843a0ff47dd421d8bc60ff471988b51da1071e0b6805721d6003c8ce8e8a8023175c011821d0f224fda005d5af00ae008c29e85d70ba611540d9800b21d600440098f53085e163c24e8510801709ac02b8285001624b424d81c7023619bc268803127c623420e3c64904da015c005849b006209ac26881c727ce3b4a24dc00b050a014cad7899c84d714f4029849b1ce61394135449b80160a1429e80572b5e0a94272849b1c7a01b41368e351c3a16742a2426ba1d6003c2eb8057145609ac2df449b8a7a56bc272806d00160a14029805704da03d4b0f8826801756bc0b680571bbe4f9c324816d001636a4029805704da3fb46f086ab09362264b478db2893719240b68da9035e015c7f684d1112e1aaa005c53d00a605b402b826d0c9256bc87584e500da00b47f6800b09fa36946d78da70972046c2ce82371266196c64487dd0aee152424d44fd9b6a06bc6eb84b902364aec6dc400b8a7a20447068db71b62371425c800b145110ae2158984850b0a142eb95af21d6003c27e875d036616fe8ce958c89fb0a14875800f0b7e175c3b686391a165632142c53d00a6015c01184e52b5e2ccc142853d0bae015c2e9802308aa1444180842f093a163a272d0eb0026175c2e98023285e4fdc33c84e50f221c2a215c54f0a862ab2142c53d001a52ec4be41c794421f8444a81c71c6a3f4416986aa838f28843f288030fba218462d96c70a9244520d9c63900a605b42eb81b30a22138c4fa84768367015c029816d0bae174c13581c7245e441c3c887990c724d640068023050a11543fb842b0b1e1b0441a84971606075c0179379036638e452342858876070a135c057220e1e4402987d6838f015c88387910f324d64515805302da175c2e9800d038e35149338475235610ec343831d265e49ac1808e3904d61ff4554426b89f20c046788d24838f015c029816d27ce065c0e1c9f52d29065e176892a82db15cc14795f682433dd47648f87145e398206cced1027e399a05ac0b500a60a343d74095812a014c02b8458816b025440d80530bae015c2e9812108b205c406c81f5038602d206cc17700460362090c057012a10a47fa40d98cfa16d407280eb0ffe09ac28880b5021e0a1422b40b5a20e1e442ae40958bae206c029828b051a015c2e981770a2205b40b884fd001a008c51580b50e7602540e340b5945614440b8817709fa012c06480d91d2a09544078127024203ac05a40d9804618d43a686392cc203640cb849d0ed505b6025825902da447c27e87529037014c1468e0281db03b432b4573801a1bac2b9834b105a0e7c2d785b104925cacac64573905e206c2b9482f851e35e437593d91b2d15ce2e980230dd61e442b9821d0cf25ce4ac6481b80ae28aa3ebc5d7197a01b419947d3800e1eaa3dbce971da11ebe74781848e6b1baca1b96db2b7e1b5a396c59f2ba51cae04c93468a5f002464e43fb829655521b6c0230e99077e17781df0fa50d5e0dc81d11f890bc65c08180829b1cac17886a3029a053c199836d0ab6053c10a92dd236e31dc99891b909fa1f5c021880500ca0d5a1b6c14d029e) (q (ReplayFast.packedGroup 6 0x3dca167c3030e7e0c1c6ca9609059e0a3c0bc9604859f0c1c32e85eb0e7e008c0f78d95088e1cf439b841b0c3e1554220844d0ab60b3c323850f13ea3dec0e88a9f08e6404449d42cf8c8e36543b6850f02ee5124343812506560b3c18e878a859f041440c8cb103a20b3c6dd4307888e1cf439b841b0046157c29d85f50d763dfc2f7837d13050c0e011873f12ba3d52169c0090cba0a02163c0471dc905fe0a7817e854b01944cc801124e9079e2ef84b7032d04de2d98196824716cc1a540efa8e630c4629836116e203bc51293aa81df51cc6298c3102c20d845b88aa7041e1e1c05e80cf144a04e48798c25048e0a34aaa8b170712062cb0e80ef106e1d5498f41178af6065a08ac53b01e7106c0cb40f18442016c03a83c304da45fc1fe87ab0fba0fdc20080f1022a023c0798c72811f00dc09b808e822b21ac079c1191ed103c6365826d22fe1f8c41183630fca200c01b8123073a1eac07880f30522091c18582a510d6045c002811503ce06b440e883f069a1d3c86842a585a60b1c15242d39f4a450c3428131082d0b1e268826d1c72111c21d892d146e3eec1698137132508b6a06822d1e31075626588450e4a2c62097c12f297d05661638a5e817f07545d3406d98da4bda02ac22900aa1e5403685a70d422c02036c0550f2a01b46ca869280db02fc4d18055001a20b46ae87950ba208a40bc86e500da1dbc503815880db1e5403688c7082e20c20acc0bf008e0224030865702f2081c28b8055001a20b41eb87950ede58240ac84a5132e368a0acc055001a02fc023882d0a0635740bc84f9040e145c4d18229111a4e841eb80752c12056413ad1431ca22d241ad8c1115123af460b40bf80aa4f9c0c240558d9608a40fc85db0b62013c13a80bf0026054402a89f503063c2c3758417153e3f247df8fa11baa399c2cf890a84eb176c2d883d704ea05e46834275809e5434023960b153e0f5c2ed85b11cce09d43758d0684eb0f5c027950d008e582c54f8fa1007e20b42ed85b103f21b2c7e4859f1ca63efc20b8c22817f176c2d885171346013c0fc950d0452331405f89f503063c2c3758a9f21d63e847bd8dd51e363f24733827509a62d2205fc04f0bb616c4a8682290292014c7a280be85c7233c0c2427390420d7c1cc41978bba002c2ec403b809e56bc0cb803b00164ed413987f923ae268c46182c300a60e6c00591d724561fe41eb843b032a29a4125915d153500ee2ef85d90b664f9c01d4197ab5e0c0c2ef85d9047a16cc19e819705c50c0ead7861d27ce0bb2139d54b2b5e002c32f85dd0ff2475c22380530836031c19b83772e3d08060278a9e838f4c5c1484195940e11c202cc7e90222221402c416b8086011c1764011801605ac3ae81c7014e00440b184f5272e4cbc09c85aa802318ec00581c7014e31ec1398009001a008c1d485b32e26065400888c30e563d32008c1c7060600445dc41c7860605ac3ae800b002218ec01183a90b665c4c100934908ba0c1c19d8043038d0a9e76e8cfb1f59071e1eb800903e2071c2794201801605ac3ae8799087e0ea42d9971306061e44008863b04023fdc3f695551066060c14e82a726722ad409a83bd0a1213ec2a68c291c0a316221fc30302d61e443cc800b002218ec21f820111e6435c88092830e62085433a443f86060c1c212c3d71e510cee31d800b06750c1e31d9349004623cc0c1923105523a7a181c16b0f221e643ae863b00460c0c63d83a90a6a0c1c22e8f9302720432183c9ed0c760c0c63d800b24620aac01185b311b2163a181c00b002223cc8eb9100840314d41d4416b80124502008c4250ba2004435e82010e5e40a2008c4250ba2002c31d802306061cbc3fd8d4f0556004429a833b02d60c1a212c63b0289105e28791a287d70e5c3dc439994ba2a641ad8a8a85a71674169839887c7013c55543c98b620d2a1e2c73905bd0d3e011857b11bd0d2ea15800b06950d1e1ec885080231e542e883470606158c2fc80108627142436d430f80521aca15ec26d030a1fe403b416984b205a2158c00b0cc90a166c89184850320ac29d41e983d233b205bc04704521e740a780b684e73574053426b8c26215a111c5e3078a164c2d482230af21f7413942379f8a0a046ea422580ca09da10ec04f0046058c8af91810302019c4bd810083e73dec6ea8e671f42229c7df416daae62e92071ca1122e902561e4890700460f2451987951b56198a036c0230e9a2852008c0e30579002e005816d0021015e08985508023004403680950016015c2eb80230c9209b401e8fd91daa39ac7d281f3270a12f42fb8fcb0fae20042428e01158107ce1018ed4802301b400841c788b2199c3c88c2a832f008c24b808102de05d404e8e9e82db014c04dc3d70305025604a83d7012a014c04d409592ea174c00580570bae09b44fb8163012a0204008818103da08540b683eb14564ce20b6d10724021d743c8918127ee15741809385069d04a60118d72816b02ec696409592ea002c04a809b8016060a008c0110016025640d829080230044005881b00ae174c1368023008a50044fb8fd91e3a3dfc7d980950aee17842f185e50b1e3ef47a487c90136006c281941306ce0c747b583410f461fac187409b808a1d4c0808f6b06263f2a04ac6491fb23b5470092be8023002c40d805704da) (ReplayFast.packedGroup 6 0x40c73380530221040e06a8dd5006201fc08187c5028204647b481431f8a100c6fd8fb0828701fc06a8dd50062040c3e28143026a050408c8f690d0a08bc08984f9049a129c27390030a2e443463591d71c120ef2126c5b109c651ec2c784ab2d4e10cc0fe41038286040a0f9c4491c65040e3f1807f01aa375476881f31f9219e40818c451f8a1bac87585df0d4e004c1a582492e5507ce76887e301aa400c5104143a7ce044603f80d504523f14acd851d030a51ea03fcfbf01aa375403f8fc902223b4401981431cce32440888ed100fe3f2406a8dd510863dea0a1cfbf00fe3f240298fa109760444091c0d520060eea088c07f1f9203549f38fbf1f4212ec1148fc51baa19bcacd859f006a16c43b4819680ff3efc126807f0662050c733407f9ef63efc06a8ed1200607cc733807f00a63e841978f6913761f7408896750682048c78d407f80fe093e0298fa083e703547689003049a3efc09a811b097207cc7e1823708923f147198d6b035a3e3a126c24d1cce014c081424d9f7e046c06a8dd5006205043e287e3046e3f142078c451f424f9c76842378dd60d2c2d885af2b19040e06a95a70792566a06ac3d71f4205e473380d51f8a01fc023803f035609b43b9810280ff0f4403f817907a2569203fd02d00fe399a09fc24d2b3608dc09f424d81aa43b209fc5b1069608e409f90ec8473138c8b594cf27e20f9c21996b2846f380cacd8017046716c476f42299f4237542e080351ef608dc0d5cfa10b2a17041198e672b4a103c711957b00ce08e47e48f7b00fe1b441148231008e022430d8f1b035600047298fbf0d0a04c427193f1095600aca2384352d6508e62e082331cce5694abd80671ef601fc1188047065a022430d80011e3508ce2e095a5045b05e471141ab9baa3e841fa84ad1f61050e25e93e71f4104fe09f8fbe81b316c40cb40d5826a03547df80d9027f3f246458fa081b33e8437585730bbe09b414780d881ab3dec011813501aa0d2c37585730af64fdc39a85df029a1e4c7e196150a7239d454740d59ef6013c7d08fc909a603541478c7d274201544d183bc81ab3e847e484d30b3e3dec027803f01aa09b43e38ec3105a3da42d98685082e065a06aced11f4228bc7e4407f9f423f142058fc12b4e01fc7688fa11f8a102c7e08523097a3efca01957a80ff3b447d089bb0fca212c03f91191f9101fe7688fa12af6019c2de82930112004c09f89351f7d01760008f1b1ed2046409a826d00ba0a6c768800b0b6601fc7d085a3221640bc269942b1f9101fe0008f1b00ba0a6c2d9800b1da2375409a807f2c520d2c3658fc90dee56bc2d0851d1c6603c47d8407f80ba0a6c0008f1b0b66002c7688dd504563da408c826d1f8201fc19f80d52216132c7e484011f6208b4b1440d59ed2000478d822b1baa017414d85b31f82002c7688031023209b42ce85a11f8e3f2406a87e504660b041d385d881ab3b4440193f5098a111c7e1407f80163b44018811904da35dc7e4807f047208ccad0857105823f1c18882cf102a3f0c40184c527e901fe005826d0fc6208ca13836280bb000478d828b00b34f9cad240019ed2046413682470682000414c8dd50522002c02c881f06c61b2c9f3907680033da4123826d00ba0a4c76883d70682046409a8fa113761f743f287e90222200c3d1967506223ec47df8575198e093c817800080bb0a3c7e28135066e17041238299052601747c785a91ed20d0408c826d07ae3e842ca803f07ea3ec41a9823d172601fc12682ef01aa2054186836708d2544475440d5807e4ffa03fc1190fe21fbc401881302860e34186405d85123c6c7bd828f1f8a09b411483d71f4212f47df86791f1e017436593f7029a1e4c48f8e45047a119a02ecf8f1f4200fc7e285951ed234641a081190b520d8c40f882510461fa40888803112201fc126830d0276173c02e80d50c56062c1b481ab0faa201c17b42cf8e7e0e9cb0d42c7abd246d41d0427f8e721ccc30980230d46163c79d841b042f10f4abd419389b6022a0aac733078903ce011933d092502be13b88d304fd0286309873700461cf40508d65089a11042aa86190c3e013c39f80af2c123a8c1ab80f30a2207c40538ec1058e205a079c10f12323822057c6130142223c38f873f009e187c30c85550882113422380a10046184c39b873d1aca02bc3ac8cff01e63fe40fd88b281e72a7c28a8192815f351480c9319299a2a7c17f8521032502863c98447089a155430c86130c3e013c011873d0e6e1cfc38f8307015e106c3df85050a1e03cc16781d10142055417f90110419028630f861300461cf439b841b042e18643df858f0ab6111c14780a11d0e0ae62438b0881e738cc7e48fa121263efcaad9449066d02be30f80230e7a184c39b83070e7e3a8c28886bf0f26156c223844d0aaa1c7c0578c991c663f247d090931f7e0284aad891c815f187c011873d0c261cdc183873f1d46144435f84f90f26111c22684410c32013c07981d1153e11d442e864101420ae40aa95a52af605e4a0195fb228602bc55490e928e50c1e223861900461cf439b85b91c450286309861f009e1cfc59194df063a0284a7b833529120232167c619040103ce39e8737059e03cc18384471d890c1e39e87370e7e111c4aa95d50b5a5004a0184d702f2580424c43038726))))) (q (q (q (ReplayFast.packedGroup 6 0x58020f9c57307ae2c820aacb4116ba007c52c40c7892a143c1f4401582aa019406380150dd2088200ac155018e019404482210dc600a400a870c82ab1874032822303e608a437486e302aa35e4258856706420f5c124844107ae35e40278e29153e42fa124c04f0f4e1d1c032958508a2092454f902d1d424172124c42926be1c7409c8262845f10ac24585408453187c0328220844708ac2be822304d1031e03281790f4e1d1c39987390c0e11ac011873f044632cc06342238b0619ec6fc422191b21a9a0f1c9411bee078c49c887c843b123400041ff8d8a0aba0fec00103fa00342438b7c83fb122452e41f7897e130a07bc07501ed07ce0ef95c483ab0f2c0eb8271005d070604c95288173032405c8a57042a07043ab8444836f2a7c00041ab9aea21520a9cecd1b72103c76c40ed80160a6a00ac015001e26ac4a896528167008c416897b0d350166076815301660162076c00b009e054c28786eb01661e540768639220e582c0fe85ef0d9a011c19c40ed80161e5c2e8804f02a6143ca0086eb09f202cc4bd83d70f2a008c03a82671336232c07687612c123ea430e82d30e2a1a0429a965704e903b63ca899b2c8e1b7407641678e8e01520a9c0091bdd02ce027800b105a25ec022808902ea0f940a9816700ca5c0c03081792be205bcb01800907ae1e54011814f12ce0e9400e85fb0be610bc2c482fd0f2e20b43a190cd05d6157416b80b282cf05e401183310656053c4b387fb0bf610bc511415382f2002429b41438d7217444e941418f1e257416f40a3924e00ac05190ee827f1f2474f412b8f2a11f2091c8690147028c10241118fb2578c23b40d581aa3e4a078c48904e503567b986d51f2d024e0498a20813715cc822406b82c6087427a40058306008c6b7804314ad0006002806b0002026a01bc28d054900160888ed1006e3f2407880d500d6399c7d0803f000240bc7e081230f8a05042598005022604647df8f691f1e21140d68fc31c665c2c0218775272e341a091c7e3137609b41528ec2822303c406a8001024500de03580370d120cf201bc06b1cce00047e08f7b0da6044401f80371f4238cc7c781d508923f0a088c1111baa011c000812b04da2034611412b80023f040358e671ef61b4c7c781d51f8604446ea84cb025600140d68e33089206ac0918fc4825700047e0806b1cce3dec36981d51f8604446ea84cb100622bc34b87231f8e111c7118123840e341a088c06b1cce00047e08f7b0da6132c03a8f8f03aa3f0c08888af0d2e1c8c7e384471c0504460358e6700ea00044018005035a07cc701406b80a60354029806b01e30004711406b80d600047e0820707ae3ec41f98fa080d700040298e2300023f040358fbf01e212bc12740f180d63efc76880011f823dec0888fc90cde168436980f10d3237544588045009e0f5c3f38fa11376341c13695f082233b440358fbf00023f041978f6900a63e8426c8fb10b6210346ea96ad02074cfc0cb40f18b421b4c9e6884280ff010445e406b80d63f0c0008fc100fe1304127407f9da201fc7c792f519f6093a06ac0011c0501fe02980011f42008c06a80011f8201ac7e184c100123b4433c83730b663b0c101406b800201ac03f844701ab008c7018d0700ce4e5c72383bf02a643ba03fc24f00d63f24768812700023f04263820319f609b48018ec3058228dc14f80450b661de43ef406b824e000433c8c931f7601fc0358fc71da211247198a37064d01fe9e385270cf250741c786e70dc21d44011800311ed01ae7018d07008a4e5c0118e568003000406a805900a6566a000c07f00b2000406a805300ba569202dc05900fe00049f3805b0286017627194490a524f54035867c80b74f9c095405980b24f9c03f8e67004e03547bd805d011e129a02cc0d500fe399c0138f7b00ba129c271959b01aa009c14d82910b66002c768807f0002399c7bd805d094e138c7d88dd52b5e111c1a58e332c52387c078400180024f9c02d400180b60164733802701aa08a47e2800b05163c6c7bd813f0001016e01380d500b63f24048c29b0016044202dc0911f86016473384d11da256bc0fb405980b60164013807f01aa0a5428e81b680b7009c06a800b00b6040c7e481118dd658a2081c05b00a602467d08fc3099a048a047c4e32b35016e06a802700161c046ea80531f4200d403f8fc311520cc47e4959b0b624f5c0cb866d0f423f1c24b821e804f03546ea807f0206088c1178fb100b60f0c01380311f92044402995af27ce399c75c82a31c66386421d8ed11f8e28dc4528fbb044207fc3ee87e50122023c9fd412b81aa566a018c6eb06960e7cb9582490bbd009e03f812b09ce040c111822f0026044c013801b024e04c40b38e670062045c8758fa12c2a134c7e488010dad04ae03f84a70512044c00d812b024e1444018c0d51baa399c0188f6904461bacb6a8fc9049a3decb298ed12006286c78d428980fe129c11180d5285e468c34096f703f214ec314805306f508be2d884e327aa0f9c00d91a30d025bdc503853a8447040c03f8fc5045e399c0db84e3094e3da402c8ed105123f2475c84d30ce23e8428e8447089210ec78d8fc7146e088c7dd428981aa01fc49a801321d6569a126ce6702063f249f38eaa80b3035402c41b79f8a03540db422f80a6050e06a95a68207) (ReplayFast.packedGroup 6 0x42404080852e92409cb1f823d11c23c042c58d3727f255ea079c01f004605944f58215029e09a40b08015204e05ac0af80f2803f463c0278aa7017a30c401189eb04d201d427c801e854704346ec8a40853f12244e442958be224aca5a969481b715f412d80da81e3053c10a80f11252021447342638b0e1b9c0cb4111a3ae46643ca87cb06da269a034c26300d20442145cba317660d845984289809e06da0cad47b032909d6adf80d91e7509c60bd809d0aa10866005802304e2175410c88b884e3065c350837284d3053c10a90270009071eb5681c68433002c159861f03ff008c1d3410996e2086455e826916f614fc0278a5b042208540a793a116c207fc5bf86fd04e207f43dd85090e0e2494348887f16aa4cec45b920f166e108c0848b4a84e3086455e813316aa09a45bd804f14b6084410a814f16e2350c654974916ed07fe10c81fe84d3086455e81990aae5d7a10ccb71009e296c4af895b041208645bb827103fa13fc13a8b550a9a1eec43e87cd04d20a2a13ac21916ee09c40fe8b7109fe0a2413a8b7e85131e4c5b08b7104322ddc13881fd09fe15348fb8b3703ae25842c8427184322ddc5b8854d09f60a243cb96ff16c22d2c8fc887f10da047435a8b7b091e09c40d1866b16fd0a265aa8b7104322ddc27d804f14b6257c4ad828905172dfc3c98ea716c10a261048ebb22c609a210cc21916fe2dc41448509027207f2144c21916fe1e4c5b08b710a9a47e4443884102720a244b0914e851308645bf879316c22dc48fb8b3703ae3a9c5aa4219843209d69d0827196e215345b08397238908662838b7083c7153c0f1420b809e350a0ffc14d157907be10585431af50796ae18ddc83c3013c55484890001042e011810b029e08540408de9204e0daa0d0c6b70d0d05b68f7916323f1056e011817302f60214040852b1416307c32b4157862e23b2048c3d7012104be091845281ff08141ff81a081c71bd40fe40dd809e074406e802f02ae0374017812f176e2ec427d80ff174a05b410a814f009e29b42a5838b173a04cc9078bc1015207840718b9500ea43ea07fc12f176e2ec406e802f09f6013c536879717821ab48ba887f10f621b443880ff0aae2ef40ad855b1785056e24884fb0a960f7207fc7971782053c5d8812f176e0864baf8b9d033244145de40dd81fe2f0c5d88793025e2edc27d81a7174a05b406e970081ff013c5368209025e2edc6fb887f1102221c43690e1108237fc5d281ff178207bc0f2815b01fe2e5403a8511229507fe6fb8887108237fc3cb8ba483df04bc5db8bb10b1a2ef427d86ad0d22137c4e6848f173a494c2149433175904be0f7802f176204bc2a681ff04e22e9413a8bc10a1207847538b952a362e7213ac50f2d4909c63c9812e83ff153409786c70d762e545e081e10f262e920f0c35d03c107be0a6812f97622f0c097802f0efe013c536821103a2141c2b68887108237fc9d08ba4825f08540a7804f14da08440b18181235a2ec427c850f00ea52845e081d101c6220405490e101fe03340a58b370c5a04bc5ca41e1a37e141c5d84157829a2f0a06ecb0901ba00bc0ab8711174a008ca4d94df172a0d6c1ae8b3717821d1435281ef0281055e5d2878d009e07440fa81a3177a150cb8a88cd10fe21ec436887102ae2edc5d8850703c2147c08e83d9083e2e54a8d876d07b611e45d64157a95a2e541ae8bc102731e3c35289d4825f2ec46238dd1166e085477c802913e6270c5e08199025e2e745de9105176e0d1c891406d83fe04e429e93a1165a49342aa806c82730f1c2ae802f1286251c29e8275166e1e248b7848d1102221c4518841051209c459683b124c22cac3888157191e2c9c1618139062a232402d42898bfe11049e09227164e11d459742759662157429e861904e22cb42e18b2d005e0e2459588bf0e223bec37c8c8f0d121aa40fe88470b8231ba138c7930ab909a62a78631015a5bf2084c1092f05097607082e4849f053c10a802305e109368b4809b067905a618a87411b3605a40258a0b2dbe2012124c6cf26a104ae482812a845709dc36781fc84532a9428d4223953607fe24483c6838b4cc40e2920e83e7008c49381b683bb0b5442f406faab60cda026c78d00dd01065c28b8d07162e1a012c1f303ba0104026800d0cca4abc3468669004a1e446d081ff192e0e0c110c10d1d0107fe0208665001a020c8e0844d028d07ce020950883bb0104a848a030083002c8b44035806a01046dc41d783fe04e20c9c739032502d630b80b482fb18e4094415f801e09720aac00b060903c60af817c8163003c05840038d72000a06dc5810d8500ae0fd802a815708ac15a405b80463382015c1eb01b5009e18a8350802b009cafd8014804f009c00ac179002a0cf2013c3ab009e05ec02384b52be2008c4bd882d005605e400a83370e8e470402d80270c2239341bc81dd2af5009e0bc8015004e08042208b06804f013caf481d7079e291200ac09b0156005402782771a86009a055c61d2bf615cc00680f10c7202ac502802681e315cc0a2861927ee03c4220800d0046183c00a881702e605e42b983d700ea13e428887b3117230e43cc935504ee1bec2d5815481e3008c3078015102e1874afd857307ae07cc3bd845101e21a0ca0e818d018d03c6006867709b612c43cc802701e2)) (q (ReplayFast.packedGroup 6 0x36c05395f1008a5ce4afd9401032a1d8c19e4195804615ec4318d9682fb0e5453440db81b64c5c0e440db82fa041c004802301b6444488f86850b1e17bc1df969482fb18740be85bd262e5984a068f1901d617c4b4a932f014a0024b90868d2302008c34194cf09420e042a890d682fb187400482930532011cb9c81c91ebe05f42f8971f11c626b41f0800d0d1a5ae40ca417d8c1e002414981c9001a008c3d48f5f0c3a0a64b9c8067008e1a3430581ef033612840be41efa7ee06520e4c0090532019c006861d052602341f483ed0afa0a540cdc009004a1e7402393b500464f9c722817d0336043410d419584920002057c7670eb6194a055c0ab258101260248713088e10f40578023032a09d42ea82191c9d02be21e93e707ae0a6c0578d42809307bc21e844727ce014c87583d70666003c54f80490c2e07c43b38641299e14cc0e4933f13ea3fe20e4d6290a1607220f8ca9f13ea43ba024d3e7009207420f7c1ef088e014ca8741ef888e539c225843d00a60f7c8778a9e809310f416084470092112c31094e700462a7c877836f01d21ffc1ef40498582008c0f18049153e111c57c957529ce10f479d90ef26560df406c81fb2ab61f3cb9240498582111caba94e7087a0124180932b1491012687584470092352c14d8d4283c7014c19941d5acc20a4a0e9c277053206146a1407780aa01da0e4cd43045e352a0dac487003d024e2d08092835308f442d81c90c79067606480f081631754477831f19b1006e00d808104a617a4058419983e214447bf418f905a105a0c4cf0f249a2d720b2d123054212a20afc5c70b9607f209cc29b03f9043e0098182813740ec295407386361c4415685508063008c0078019003602044798072800701140bc809b0062026c0bc86f50ff61e3c00185da8063022403285df0061026e022804f2be205e402986a52079009e3c7802680631bd41154013802608da015cf951ee6063c0f040138062002c3758013047a00ac0bc962880571bac0098679006208f4015800b0432008c11381e7066604c413840138cf200ac37593f70062013c011809b002656bc087972b0aaa1c3c21896a3116627c4432873b2d0e0cca087c14d172d004e04d86eb27ee00c410c800b0046043cb95801321d61cd422c410f80620864005804f0aaa115422c842900a64f9c54f81d481371bac9fb8031001621d4011820d013617ec052843923221554387853112625ae424f85512c51026e37593f700620864027809b2e5615542ac870f0862113ca948454813700c40058875041a1bac9fb8219009e004c8758d0f089e156c5cb40318062026c3758cb481ef19f40a481a4806343ac11b8013006103ce4cc807681a70b5c2108127035101e603c85b301e6034cb4440f380460b4c0cb40ef8fb6016203cc023001601e429780d305021e4433387f5002a112cacd40d38a5e197431b834b142501e630c80230f22199c31a863700f223ec0cb40798f22199c883800b121201e41eb93e70f22441c0068077015b28140004079801a0614229897b1a2d016e0878510804f365437987fb0282472200fd3a1004e315400f8b17015a30c2013c079004e016c62980270212013c3168aa680f301e43cb8c3080f3007c58b807918aa02b607783ea80f3013c0138109154e04e4624815f06b6016e0698c12804f009c06e805b18621e3400f8b170726013c553961d107e220c0568c5500f204e40b28c4880b7016c056c01f162e013c5538027015a037203cc02700f2007c58b80dd009e2a9c056c0ef03c501e6629801f162e013c553802701ba02b4104802318aa1e4c61883930f0e587441f88830fa21ef407b92f9189a30fc38780790a7a37cc2188189033a15440da8135237901e60278aa7003e2c5c10480ef0ad5016e3c98c54804f01e400f8b17009e2a9c079802700b6312409c8c55072e1e040cc883f2c39066609c8c551106007c58b80ef1bed016e0278aa70f1a016c41f888302cb14049c8405b81e6009c00f8b17009e2a9c011961d1bfe0e2462a8c250e8a1a9402d823d0c2a317c47740f381e631240278aa702bf14044fc40f381e604e462a801f162e03bc1d140f398a603cc41f8c530f0e220c00f8b1701de143474940f79106013c553801f162e12240f740f3803e245458b401f809e2a9c8c78c31041e053462a878101de03cc29e856b110e21046648bb1003e453a079c0f3231e30c2079c14f042a053407780f3189a06640e940f398aa013c5538211272a221c42083b52a1e2ec2013c04f004d03be0278489154d034e3c980ef03ae3094618810901a60d8462982cb1aad03be618810900520374629814d06c20c0c58b40d3829a403c7b94079a74230c202dc0791935009e00f8b17075a314c07794730f0e25940b08aa7017a016c62a80d323a6009c18580f281a731546ff883722ca033c1a7823d048e096417a829d18aa3be401189bd184a27bc185970711ee3a7c05d82ea80b708f40678ef9069e083c01181d711ea30941c4818b2c3a20fc41b87d10f7a459441480f7187e016c12382f505f20a743aa82eb263e02a496e853d01a5016e1a790f31c12474c4ec829700b60c2ca0089e12292313207bc0cf12d648b414e824705d60a5c05480f681e727bc612401f804605348c78c31003e03cc0f08c1306b627ac10a814f04d2) (q (ReplayFast.packedGroup 6 0x8c0ec84cf148a000204bc04f013a1184b39408d808e031c04093e70202008c04181d9012e3e9c0418e65011a04641968f64811b020c0638e651c5a06bc0268f0502e605ec3a3804f1f1204ec3e187b10d2a3d0c04e823d03ba3eac04696728203031c0268083008e051c065c23d020100fe01f813d0f8a21241ea88bd1fc5025e026804f023e025c04180c7008e08f40a380ca823f020c9f380c72bd21d1c02693a1008e013c011808103b2116400f84f9015a02f4315801f0bfe20cc0da92a08203013c04b80ca818f4f9c02780c7016e55ea071c4f91e8e0ef463540bf9d42062205bc04d008e0a3c1eb8d5d016e004c2ef81970c6e013cb0580ec809b02fc14780b70bbe14bc02640b7851e059a026c083009e011c05f828f1aba02dc4bd874713460f5c10393a1004601d408b89e301c609cc55a8f110912013460c8e6b1d2606b450840e393063dfa05fd3e71c45020e041804f020208f40638331008e02fca8689e5036d020e3a3804f02de0cac1a88101047a25ec06393e702920cc407181792742053c04180470046002405f850305d2016408b96f713c60afc0cc96b503c2040e2ae82c681c7038c080c3311aba02fa071c1790e8e013c198823d018e000c37780090a5e13844e940bf8e8e09dc0bc80bf0d9e038a05fc28f02f21bd4367808102ea053c9d0810102de120411e832b013a02fc8ee903882030f5c7c481791f26011c044828f023d019e02780c7051e4f9c1168747009e031c14780ab015a0004033804727424f9c0118e7f01fe09e410a8b8111c2032411481d109120e1a07fc23d053e074205cd6ad262e0a4a01bc06709f2008c10393970b625ab407f8197017200dc57f86e71c12040433c858f10ba1c5c36c85670bfa1c649f8833282035ab42d8810281ff5ab42d8820709f2013c01180ff008a05bcaf8817500160a3470481012e4a56fc0a4867303621df2080c04f008a57c4b56828d1c12019c0ba9397040e008c08083bf033e0cd207fc207067902e69cb8067008a05bc05c8175077e19e407f40b98b625ab4b92819681370cc40c14095a8f6319203cc0ab021100b6027802c80c701e4055400d82c20034aaa40498012441a016c009009100360008063001a035453486390256025423b84ad00590256039806103ea053c3bd8cae805b025410a806301aa092c05c8f7f02e600040068a690c720024324814b08ee270cb058309018e026c0168ec91f0a056479f40b98002018c00680d514d218e410a814f012a4b3c01180b903d237a498483e521de0b0c216836a81730354031800d00020254967812b09123d1c52340958f2a008c00480950016253c3304095829e018c011812d008602e41268094825b008c00480591d3104ae0318215029e04ac90780d5001a00040558a69265e1462095c7db0155018e00480630e8e553c0a6825d05d9018e095800d105a053c10a8269038a018c4d1812d01920162031c12b042a0034134814f038a018c01180091d321442095c00b2a85018e28781791c120024006806300260514199823d018e21bc0a6812a828b003433d832d09060ca2031d061067a0cdc416804706524fc403180888257192c27b93f1025504b600996f72ec504ae9fb8336820f29cc1ad8a76820b1e4448440ef880e000206ac0ab01aa0b046ae800911850356006800b12f60b0402180d50196093400240ed801a4ed40008267140a00240768795025603bc02c9703228227549cb85d101921bbc3e08781020a0d6c0838397075e2bcc56c82f315dd041e72d8f88820b2444221855d2d66169408240ed815600349da800104ce28149a88361272e3942035c17902ea01aa06dc0110a3103560a78561268d031e02395f0815f002433340ada66606da055c0090cc9028e43382590046109a039c0090561008601181b100e64692004c0ab0012028c01082172eb1028e000800d0c3a02ac004972128724d4438993a101460352055c61d01560084abd80ab0002008421e975907ae003405693e7053502b63fc8cfd140902ae307800b0cba197c0098115002a02ac3fc81e30d9a00ea055c765001619740118185196a118c187402b8e6611aa010c61d00425984015800d057a02b400582988057008408396610c32036c0068023272e019c00a81792be64d54a2384e307ae02ac01285970482056c06393b5117203c401584410aba02bc558402b854600aa055c02101b600549cb81d4814705f43e040218c7202ac06d80150042002c0a2874702f218646cb402181b602ac00a800b052618e406d80ab002a002c0a2802109c61442010c0ed01564ccc02380db002a002c03381730c72008c0bd80a3004259cc34693e70b3605e430c870302ba0e1430e822081db02ac02380db002a019c0b98639004605ec05193e702f218640968639065a044c2cd823d063600940e7810d1cc63e242a38f9a8157065400582990c3a0654076931700e216f4005863900461a34120860f0d0635cc447831f281a02ac99740ed81da065631c819501b6197c08a80d90bda1b340d587ed030a0b8c0f14195832a1f640c28053087a070a0cac0db09d23c0499984eb07c21fb41aa9291265e0c8c34140db8c3a002400680db014e57ecaf88045032a3d7c6cb81950c3a036c053800d105a5ce403380230f221834305870f0aca1ea20cac00d0c3a) (ReplayFast.packedGroup 6 0xa1a038c04307dd01ae132918a80d3392c36982a68063123485d81908057123404b402780620024013960d00561f3c3af9023032e0a2403480952c0e07ec0ad972480d3009c018800900560a243e78af90496067a015c069005600c400480272c1a0a24a3b922f00e200fcb9d9401010a00a490b806a810b01a40188009004e0214a73870909620a246f4809480d300ac01880270012583404581f503da523c236869d01d601a40b284d50d8e1c341dc879a811700ac04581652cc200c4013809580121884a738e0a811700c4013800915f2583447e8069801200ac3ec824c805705acabd4027804e01a4018800900560364aa58219051211dc07480e5011635740f1408b80620024013802b2a960364144847703ea065c2d980ad0c2652d48ca8793029a000401682b918c900ae034816500560216000802d1c4603dc038c001005a5692015c0310012022c0c9867b0512191413f901d0945009e034878f004e0594309821b00560762013c069006200240ff80a103c2009a034c14d00120a2405080690f1e07540388f55004e582400a81150f2e1c440048031000200b415c809480e31a7c399820f04fd01a600485df000200b471180152b4900c630f93a1006201a404280b300e200242ef82770212057c7cb803100d20214059800901ce03cc19a812502a207cc03885df04ee082c0a780e30cfa255c8758c5f0346040a079c0e7006201a404280b300e200242ef82770212082c27c85ff0d4e053c9d095d70f36057c26d86230ca1039e30f806900e2365a059c29102ca05e410c833c810b021400480e700d201c4004850b006205e430f8d96816337b4abd4085810a02c412d8617028e0c6412340b180d201c401880090bbe005467e81c2810b43cc77c80b080d30b7411e824300d2021419287cb21e602c63628146810b01a40048243047a0b7474882890c2e48bc12387cb062e07240cf4069847a0b740428009051248bc0344085801208f4038803f03ce0932038c00900e20a240188015000200b4105808505ba090c917805503a638a4034842d04c21f2c0a3405591520152042c00901e633f2038c03100120a2430b823d00e20594114829b07ae05e40008085088206d40aa95e8810b11d40c6961708e2223ca06407180120a240188219047a185c0a28c5f0dda58fc19a815102f20c6418f8419092e09240e4885300e23bd423940318062185c0b8803f034a02cc10c8085010236540048289016204a20d2c17107ae388a0b8c18300a6380a018c1a5001200c42ef800902e2093613b81c3841600020b8c00901cf1fb4144935f00d100c6073816501b200c400495bf049a05c2073c1a50012187c9d0879b038605c49af82530ece538411e80e684a7002430f93a10f3606940e18477049703a412541c38c2e598498b80710b7a070c12484ef028d09360cf824b9bd2039424042498c8a548a0d2c1a502d6388a0d2c009032e0d3c2ef4177ad1a0802059c00928f607e414480b3033d008e3218022816707d46f480b311e505c6004828881630524058416b805a00020b2c293007e0a620aac29301220c84abd4123834a14a461940f7807e57da061c16b0ee50236063814d01e1012e244808c803b19f40bb8171029e114c22c81230a5a03da005c14f0e764ed403180bb0186012c00e800b02f2014c0c285b302ee004c00081490902413c3bc85b502aa0cd46e1800b2dee004c288822b02fa08bc0f8836112220594339401d801605e4029818502ee053c37691410e9649d400e8110820f0bec4054023804616ea027c04f020d02c601180b0831f013c0c74247804637e2056c04f0159074e02781d2846f008c2a8422f809e1f02116c02304c5009e0118026838b013c0e241f3809e07ca0b4c02302d108ae02793508283008c0a0413f804604fa059c04f016508a601190488383013c0e0422180460a1210fc04f0e55086e011826a842f013c1ab420f80460eda106c02319b1074602781d0840f008c1ba41f1809e099a0f7c04f0b49078e011843683c3008c10f41dd804636420ecc0231d450756011895c839f013c81841c98046249a0e1c0230f5106de02787708363013c13941af804627aa0d5c04f2649035e02780d6833f008c785419b809e29120ccc04f15390656011894c8313013c534417d809e28120b3c02312b10576011896882b7008c1df4147804623da0a2c02311dd04f601188c48277013c9a3412d809e29d2095c04f149d047e0278a388233013c5374101809e294a07fc04f14f903c60278a3c8197013c53940c7809e2a0a05bc04f14ed027e0278a58812f013c549408d809e2a5a041c04f14f5019e0278a8080af013c557404d809e29fa023cf751d9a09ec6e7403f809e031c02b803f008e4f9c9d080b7000203c407f8e7e807f00fc050874727ce015c02380830002013c0db933303a2114c4958b02808f0134063804700ce05340654067a7ce02dc033957a810708f40634057816e02aa01fc0b7015600fc05b8fdd01de023201fc08d009a031c9f38101016e020c01180970232133c1e78457007e027c02b4119818e020c08080971ce238540238081004607641e78e6305aa047a04bc047009a05ec0b980c701020404011808303b21d1c1e780970232398c70a8e5f0592047e11e802e8233031c0418101079e013c0238081011a)))) (q (q (ReplayFast.packedGroup 6 0x39206ac009036902b600480ac803f002400f40d180120422067c0090a15030600480dc8097002402540af801251ea045c009011502ae00481d0814f002445440a18012037a04bc00912fd024e00481b8811f00241054087801207e2042c0091e5901fe004835880fb0024a70407780120802039c0090f3501be0048be280db00245fd40578012015a026c009009901ae0048bd480c70024573405d80122f3202dc0091349016600489a080ab00245fe405184620cf2023c001008e00b4005864d07ae01e2024ccfd0271011e9f38ed88077104400040358012177a001c009000500ce00e82e480570024144401d803a00ac009803f2b6100ae1a1803f03050076170801d00561d2404380090686110c000819921de00fc4fa402b803a032417082db058202a401980c1088600aa019c009003a007c3c480c905b602a458d83e30412123401980fd113e4384180883d2886309c93093a1186900ce1f180cf01a202f49178c42803b0d0c00e93e72bd100761a182db019200cc00e84491e4a00049d081ee80670b841a180328057002400f800b0002193c29e855d0332510c1dc80090332116c0cd801f00562a8caab8f8d0f4a3d02019c7490892450c2aa806e803b335c8a184490ff9005e76c84151b71001e0098053004e005c00387b6802f009c1a1805308a6014c013834300a2005c195824500661b9437686d9028a004c2ea959b2d06116402e81a103ba0072019c0d92b35005e0428009047a0152003c00102f2001c6f084091f59003600995a4800f002c0068dcf0066001c7d38721002e3e7c0d99408802f002c00680071f4e1c846e782310d1200047c48749227e1f8c44d96931f465b74214822e800f002c0068dcf002e38b489087e50f6a1eb41188d99000203d489b8007008e01f200bc033001616640e684430e763e7c16085e304761f8444a96811f11003600b800d039a000439d82c119f612ecacd95a5081201746eb400d802e002c01a84bb009201640068dd70076374a02cd0090001012671a8da907ee294402e8e2e8077049c0478524806b002c118820319f63fb413d937a802f08c400b8035118633ea00bc017006b13340068dda802f002411880350016007c00b803b037e33ea01dc07f0f421c8467d88490cda0b0443b91b50e76144c0d38552802f08c401a800b002e1e8467d866f05a23e4200bc00b1f9a376c67d8601133e3e02005c0171bbe002c0bc80171bbe3f6401d83d71f5500ee00b8ddf001601647f38049095e13047e88fdf00764f1ca0d80370aaa145c9fb404980123e140248edb002e377c01d805b04de076c791405b8092080c76d40599f0a016479184c700920d2476d40598016005c6ef804500ca102c044828d1fc5012600b803f1bbd005e005800d00a63eaa006c4090001002e0058ddf001a3f642098000801b00349f3800b1bbe005c7f184150001005e004800b1bbe3e1476d827b001a39c40098fe72c521b2c0498fd121d6003c9ea8e88801b3e140058ddf1f5613747f180130afe003476d827b040500360048e71001613747f180131fce4dac11985b11f5622a42a38251002e046c7b782391fa1002e1eb800b001a3f62005c009001609b401f8edb07ae3eac73884c91f0a3d6413785df1e4614d467d82c1005100ee2058fe2801700fc76d83d71f5639c40058fd90992080a005c3d71f5600fc76d85a31ce245fc3f2884b00150036005884d0fce39c47d5803f1db6168c00680131fce3e14a4088091e461f6c461400d807e3b6c7388fe307663e12005cfab1ce244647f3801301de3f8a004c00927ce002401f804900e606148eb80aa801302ac0358009030a018c024803a8013002c00488c30012002c176806b009201cc05384f9001a4ed41618058801b4ed4039806b014e13e4024800d00b3088c09b8cfc801b01cc0358049001a029c031807700da24fc02c85b700b501b62328511051652b40e7810d00f601b47ca407780d6018c00580090c92377c6dc837102b2196c6e485e31ba60cf4052892b090252249a4406b812e01ac0bc8063067901ae03580db015501ae9da90f300d601dc212409b880a000203bc04900e61b22035d3b501aa0124005807300123dfc17682c280c701240058073001202ac0cb80130b6216cc2d7806300d603549da90f326720bb45dc82c31efd01ae02480ab032e16cc009818500a6060a031c0ab002600fc04d405980120412024c795009202840ca80498092018c039800102fa18ec3b3800b00b2044403b40638f2a02ba024c795009100962d881170459002e03580630002002c039807501d24ed401280e707a203b4005807500e601ac0008063276a009407383d104ca02ac0098d0680d701cc00582650f4e1e540a1899b02ce002c0318073000203a41eb80ec80c7002c039804301120184035402582fa08ac1b081f0801701cc00595af030a1f64acd400b80c632e491880e100160044012833c80230b6c19e400b801202ac005801081cf039c7ba40e981aa0622073c3d71b9501e614d8cfd00f1021611e808481cb0aec00f40c5818a1a940138344818b03143528c75120a050464d40c58d4a0314707947b051201546c78477067a03a42404005829e0012071c14f08f5031600483f88167053c06240a18012198a04bc0091455025601383648117177c10b408580a6) (q (ReplayFast.packedGroup 6 0x1407b805b002203fc026c1a30e3608f4a2182ad262a0bb4b5a91e1028a03e418d8236802300bc02d8011004e015431f800501ee08f415b805f15ca1c6c0d196b523c20ab498a831b046e051414b940d0a2e0134571405f80aa00bc00280f7056e08f400880270c7e59b45fc871b03465ad48f082ad262a0c6c11b8145052e503428b8bf7009b5acc8568429009900be008800d06fe00bc062966d1719016e1098011090e59ac43e88ad0f9a21ec4388055004e001407b863f047a0adc05e805f018e03c402d81f72ad1017e05e8507000a03dc289887f10da01540318ad9023a017c5714063802202f4283800501ee144c43f886d2cda2f3c08e8bf700bf4cfc287955b2dba07a4110838080b7031ca9080f080ab00340628016809b004456f966d17d5004600880550033009c00280f70e8a01740414011802200640364011801a1c7c02c8063072e001407b80d5009a009c244823d044e0bb40549483026a038400840598266005a00cc71f0d9600c200bd3a100d6001407b80170032031c02a8be700b20334575405980aa031c1c490970083153405e4019802e01ac0208019009a016402d894b00c500669d0883300d61bfc00280f7011a123402f8add0722153c6fb887b10fa08f441487cd115a0064344918280bf017c051c54b017902369d0883300d6001407b80f1090e08f4394405f8716425a020c08d002f4e8400280f701aa01045c6837f002e043415d924d00be13e429e802f049e05fa018c031014501ae035805d17ad01ae0628bd9016601ac096800501ee4e840668bd12cda2b6a059c00d1709028e0278bfe81070314033c79317ca0534574806d00ce02f42a6909701660e245eb800501ee008411e80ce80bb017404180cb01a901769d08031019601bc06a805d0a1202f202ec00501ee053403180272c7e1d2409a853d02da01ac0eb805d06ba00e47bf40838062001407b823d029a4e843c280270d1202f428480a300c601bc4b1887f116e108c02e81d700d6020c05482ec814702f428480a28197087403340a380ce1a2469f4031a742019c027800501ee2f9c02a850d0c060aec1ae8bcf01462bac0a7803101f5028e00280f707260e245c680a317b1019e033804f018e14343c980b7029a03c40268783004e001407b800d06fe4d3c0548083025a05a406586af06ba02f42e3810281070e240c5973f0179013e041804f001a0dfa027c083000a03dc027819d01e1013e04193a1016e153c1cb804f24990236002819d01ed020e046806d0106001407b80b3019b053c0858031035e05cc1fd40b3801a2e2a046c08d0106084400280f7029e0334246850d0062064444088871146210407d810519de18cc1da835d17062f1c05983fa820b001407b83fb020a06bc086c00d170d041600280f702e6042c2e38f5d170d03ee0a7821502c2052c87d40cd80de053c10a8211000a03dc286865900ba058487d8075029603349c9848923cd00c60668de913ea13e403a8030811b463c041c08315d2018c48b891b000a03dc24682110efe14342e39391254658dc440868f0d16228c3138f5d0caa1f740178723046a08f47654083a742020c037848907d5020e9d0871f2cda2f9428685c7296258da02fc00d018259b45c3404f890e0132002c26d2742012c07b804f009a12241e0806d018a01541f58063000a55cc1c5813300d5013e013800b0096003407b80bd011a020c2c2805f00ce013c2438507018a5bfc1f58ea717b1017e2c2835b0a9a084c246966d22de21fc440884f0fe6438403d85cb0a0e043420e80fb289e0f4c31292690c120a0c02f8892810703dc02580bd011a04142c2804b0116053405e814f042a04ccba4821d018e04b4041848707162402082c0f115d212242838585018a55cc1ad8aeb07162b64b7f8ada811b084c2e483610a120c4c30189cf011903de00080f7025503a600680e4811700340458269004e041407480c31e8d001627c81bd141e0012088c02708b1043603d936e81f701ec07d404b80960002084c4fb02390416006896d035e0b0a081c50928de258a025c487009503a610a814f035e00fc45581c52c1e03a207ec225011103de24580d081eb1ac40c840f3a98a077a075c6cb01d503b6243848900ad003e0078480806700cc17440eb8b9a0372074c03f0679038eaad972b0671036605d812e81ab003406040a7aaf6004c3bb409987ae001a006c0a7001a060c03c8027001a230c7a680990582038c09d400d804e01e40068f4d1186038403c80a70679003603c80271e9a230c05382c1029a070410f800d0679029e0a7802700f20b0446181ab1e9901e601f8006807305e40034019a096401c1859550801f003c00c8081027900b6917802a802f0304246837e800f001c00095a5005a005c0f293e700f1005e00395a52b5e0004016800b082a38ec07a93e7002e167467e87d30071001e0b88007002603a406c80d5014e57a206ac0d5000103a69f380eb01d25692075c00100a6060c06b8cfd0536023a074ce0301b3001c06bc0130679029e0008027014e02b49f38e032b3603a405580d71256110c89c84090599035e057802b27ce090406c80c50b62009c22980d70a1e585a06bc2330ece11bc0e580d727aa081a074c0a72b36125c05740e58156000206fc08f000103760af80d0801300240bb40db8012) (ReplayFast.packedGroup 5 0xe406b400780fe02fa001c10f06790006003800100a600040bc80450006203468340038006009c000816f02ea053c0db8081027e114a001c00102ea05bc02282310012002c0138003011200d404380652e060bb401980e1066a01c4339400b800205e40ba816f0462003c2b0809d004e0b9a004c009000205e4022880d1f6d0026000817902ea05bc118800f02ca02d404e957b262e223c78c4001801a03941eb800100120144005801702ca06a400840178f4e02b2008c00b00a2000400480e10161002e0008009274202ec0648027001608c4002802b00520ccc019829d0042023cba68011002d00860b28081046e00840ab4029801201440138028805701440138009018a00a6070803280330aa40b28237063e041a004c231004e0bb2000c0990016037c00480270baa014437080130dce1a940b38de90db20064000845300ee093c2ae815d21a9006601396ae801308c400580df001a026401380010156002419c8187005205cc0bd80d9046e044c0988018805308c40069385024201a40764009802637a40044019a28600ba005c019001608c413680410056283c01683d7006208540bd8029006a0f3458e8094805300c40bd81eb008201941368089274208c4005801911b2283c016804511564c141eb804d1ece3bdc1f880e309da04442aa852705be01cc12f802880630104032826d01124e84118800b004e006401588d9141e00b417d804511560f5c03a8043006205cc0b1804da62e3eda021c0352e920f32018c18109f20814136800d0462010c287804d04fa022c0189485024501360738f83080e0282021d3170de208c4018827d12a900c67e795a8805b09b401392790af60b12005c027008209b49d0804b001a006411882e70016010c0188029005a4f0a018c0c100623d2c7c18e3b06c222ec2e28118808709b41738535005200d2020c00d07ae00641188ec3004e010417380aa8083367c7618453014a0b149998076806309b4049402f846200f4006823b11163c4a00cc26d08fe09b4021880d0ef601840438001033e01da00bc1fd0096047c04f97010a123a9c0d881d70201004607a80d0800b006402787970062004408680c90032004405b806f091a2b746fb887f10da001407b804f0062043400e871f002e009c05e802f01c20134b1f8c5f066a556c2ae805300724cfc069402f800a03dc008810d017a0adc5e4944319ae2f8499f802e802f003400b40318032013c3cb800501ee009c008934f021900be0848bde803300449d0801917cd0046008805d00ce00c2008c011001a053402c4011804e015431f8011005e028c575402f808200460138055005e))) (q (ReplayFast.packedGroup 4 0x164729840b0172002c27180288007001400180070662054401c8053001200ac014880d07e60032003c0050006001c04c8087010a004c74285b11a0d001e03c8003000a1a843cb86a50042010400d8027000e007cad782ec803f0154015818f097a002a003c01f0b96001a00dc0410052060c00cc40b07ae00aa003c09f009613e406d800702662dd2004c0390052005c029840d00550016002803900061bd404c8009007e02bc22f4009813200e4014809b0055001603c833c800708f4001804d000a175402d8291006200240a881490072008c33f40098006001402d80990306143c0e38042800b000c11f81650536001400d802f07ae014402e8481003200b41064003847a018404c800900660a44001804502a2017cb424033818a020401382ed2e4600cc07081e280c3059414d83d7047e017cb42805880bf14e405a85e680b70a3402d400581e6001202ec0b10009006600c80048003000405340478002011a011c0230009016e05680048037006c002405980020b6202ac00102a501463178004809f00040dd404dac6a0012022c0011b79010e0008e828083000476c403184aa0012017c257000900b6155800480570004766402980023b52010c0011ca9005e0008db880230004764400f80023b72006c0011d9d002e0008ed28013) (q (ReplayFast.packedGroup 3 0x401a800700823e5c01f801d06620cb471d8e6f1f0606b400493a1156a4f9cb87904323a5001e0028001000603740af80eb00ae01ec003803f003a37346d48dcb00120cc46da81ad012d00260008003231e022a003c00300020374075815f00ae01ec01a8277002e030c00a8003000200d402080190051001603c8003000200d419e81510072013c0fe80fd0091000611e8001007200a40028099005610341f98017006e0032002c041000200e4014840b00a600aa000c23d0006001404c833d00fa0094000400580820014003803b0051001e020809101de00aa002c29b00220104010800f008e404c368802b007a) (ReplayFast.packedGroup 0 0x7480050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35031 : (runProg 6 (evenMask 217) (s35031,get4 s35031 0) p35031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h48 h76 h88 h90 h92 h94 h100 h102 h104 h106 h112 h114
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R (R Z7642 u92 92) u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4628,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1827 36),Z5587,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2768,Z6855,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z175 76),Z3761,(R Z7777 u104 104),(R u76 Z175 76)⟩,⟨Z990,Z4811,Z990,Z990⟩,⟨(R u48 Z2038 48),(R (R Z6048 u24 24) u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2955 113),(R (R Z7121 u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4028,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1176 u88 88),Z5137,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u48 (R u36 Z2247 36) 48),(R (R Z6350 u24 24) u88 88),(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,⟨(R u63 Z3136 63),(R Z7275 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4302,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1496 u94 94),Z5312,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),Z6580,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,(R (R Z7690 u94 94) u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4684,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,Z5661,Z1885,Z1885⟩,⟨(R Z2801 u114 114),(R Z6910 u104 104),(R Z2801 u114 114),(R Z2801 u114 114)⟩⟩,⟨⟨(R u65 Z237 65),Z3828,(R Z7819 u104 104),(R u65 Z237 65)⟩,⟨Z1038,Z4881,Z1038,Z1038⟩,⟨Z2125,(R (R Z6114 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u90 Z2995 90),(R Z7152 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1273,Z5190,Z1273,Z1273⟩,⟨(R Z2318 u47 47),(R (R Z6380 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3194,(R (R Z7317 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),Z4357,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5362,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),Z6700,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7731 u94 94),(R u1 Z45 1)⟩,⟨(R u90 Z904 90),Z4757,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1958 102),(R Z5821 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2849 127),(R Z6960 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3874,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1076,Z5072,Z1076,Z1076⟩,⟨Z2147,(R (R Z6180 u24 24) u88 88),Z2147,Z2147⟩,⟨(R u127 Z3057 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4188,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1343,(R Z5215 u106 106),Z1343,Z1343⟩,⟨(R u48 Z2351 48),(R Z6454 u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3224,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z702,Z4458,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5415,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R Z6757 u104 104),Z2647,Z2647⟩,⟨Z3412,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R Z7752 u104 104),(R u65 Z115 65)⟩,⟨Z963,Z4784,Z963,Z963⟩,⟨Z1990,Z5964,Z1990,Z1990⟩,⟨(R Z2906 u104 104),(R (R (R Z7083 u24 24) u88 88) u92 92),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3970,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1121,(R Z5095 u106 106),Z1121,Z1121⟩,⟨(R Z2214 u47 47),Z6228,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3099,(R Z7229 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4246,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1412,Z5265,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6532 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4510,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1808,Z5459,Z1808,Z1808⟩,⟨Z2700,(R (R Z6805 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3491,(R (R Z7563 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R Z7651 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4640,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1831 36),(R Z5601 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2778 u38 38),(R Z6866 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3765,(R Z7781 u104 104),(R Z190 u100 100)⟩,⟨Z999,(R Z4831 u106 106),Z999,Z999⟩,⟨(R u48 (R u36 Z2048 36) 48),(R Z6060 u94 94),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z2965,(R Z7130 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z401 u104 104),Z4044,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1181,Z5145,Z1181,Z1181⟩,⟨(R u48 Z2254 48),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3140 63),Z7292,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨Z1503,(R Z5320 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R Z6632 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R (R Z7698 u94 94) u104 104),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4700,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1899 102),Z5696,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3832,(R Z7826 u104 104),Z247⟩,⟨Z1052,(R Z4887 u106 106),Z1052,Z1052⟩,⟨(R Z2134 u106 106),(R Z6128 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z7159,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,Z5195,Z1287,Z1287⟩,⟨Z2328,(R (R Z6388 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3198,(R (R Z7346 u94 94) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z676,Z4364,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5372,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R (R Z7528 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7737,(R u65 Z65 65)⟩,⟨Z922,Z4765,Z922,Z922⟩,⟨(R u102 Z1968 102),(R Z5840 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2859,(R Z6978 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z293 102),Z3880,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1084,Z5077,Z1084,Z1084⟩,⟨Z2151,Z6196,Z2151,Z2151⟩,⟨Z3068,(R (R (R Z7203 u24 24) u88 88) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4202,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1364,(R Z5240 u106 106),Z1364,Z1364⟩,⟨Z2358,(R (R Z6466 u92 92) u104 104),Z2358,Z2358⟩,⟨(R Z3228 u94 94),(R (R Z7406 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z710,Z4468,Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R (R Z6779 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3420,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7756,(R u65 Z126 65)⟩,⟨Z967,Z4791,Z967,Z967⟩,⟨(R Z2002 u47 47),Z5992,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7089 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3986,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5100,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2223,Z6276,Z2223,Z2223⟩,⟨Z3109,(R Z7238 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z555 79),Z4254,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5289,Z1452,Z1452⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6548,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3255 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4526 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R Z5481 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6832 u94 94) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z7573 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R Z7674 u92 92),(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4652 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u36 Z1835 36),(R Z5625 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2783,Z6879,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z201 1),Z3797,Z7788,(R u1 Z201 1)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4851,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2084,Z6078,Z2084,Z2084⟩,⟨Z2977,Z7134,Z2977,Z2977⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4125,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),Z5169,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z6366 u24 24) u88 88),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z643,Z4326,Z643,Z643⟩,⟨Z1510,Z5341,Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z6652 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7710 u94 94),(R u1 Z37 1)⟩,⟨Z864,Z4724,Z864,Z864⟩,⟨(R u102 Z1906 102),(R Z5735 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2824 63),(R (R Z6951 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3849,Z7836,(R Z272 u38 38)⟩,⟨Z1059,Z4902,Z1059,Z1059⟩,⟨Z2139,Z6140,Z2139,Z2139⟩,⟨(R u63 Z3031 63),Z7166,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4164 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1334 90),(R Z5201 u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2339,(R (R Z6396 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3203,Z7360,Z3203,Z3203⟩⟩,⟨⟨Z690,Z4426,Z690,Z690⟩,⟨(R Z1627 u24 24),(R Z5400 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z6729,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R Z7741 u104 104),(R u65 Z69 65)⟩,⟨Z943,Z4771,Z943,Z943⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5846 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2880,(R Z7019 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1094,Z5083,Z1094,Z1094⟩,⟨Z2155,(R Z6206 u104 104),Z2155,Z2155⟩,⟨Z3086,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4212,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R Z1388 u92 92),Z5247,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2367,(R Z6490 u92 92),Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z7412 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z719,Z4484,Z719,Z719⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨Z2678,(R (R Z6797 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3456,(R (R Z7555 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7763,(R u65 Z130 65)⟩,⟨Z973,Z4798,Z973,Z973⟩,⟨(R Z2024 u104 104),Z6012,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,Z4000,Z354,Z354⟩,⟨Z1141,(R Z5120 u106 106),Z1141,Z1141⟩,⟨Z2237,(R Z6304 u92 92),Z2237,Z2237⟩,⟨(R Z3119 u92 92),Z7252,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u76 Z595 76),Z4270,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1470,(R Z5295 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6554,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4534,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1819 36),(R Z5491 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2733 113),Z6843,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,Z7629,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7683 u92 92),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R Z4668 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1839 36),Z5641,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u102 Z2793 102),(R Z6894 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R Z7797 u104 104),(R u65 Z226 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4857,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2107,Z6102,Z2107,Z2107⟩,⟨(R Z2989 u26 26),Z7141,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),(R Z5176 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2304,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4344 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1520,Z5351,Z1520,Z1520⟩,⟨(R u49 Z2546 49),Z6684,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7722 u94 94),(R u1 Z41 1)⟩,⟨(R Z888 u26 26),Z4751,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,Z5750,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R (R Z6955 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3861,Z7845,(R u102 Z282 102)⟩,⟨Z1071,Z5062,Z1071,Z1071⟩,⟨Z2143,Z6168,Z2143,Z2143⟩,⟨(R u127 Z3049 127),Z7171,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z477,Z4178,Z477,Z477⟩,⟨(R (R u90 Z1338 90) u92 92),Z5206,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2345,Z6412,Z2345,Z2345⟩,⟨Z3214,Z7387,Z3214,Z3214⟩⟩,⟨⟨Z694,(R Z4444 u106 106),Z694,Z694⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5406,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2634 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R (R Z7537 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7748 u104 104),(R u1 Z91 1)⟩,⟨Z951,(R Z4777 u106 106),Z951,Z951⟩,⟨(R (R u102 Z1976 102) u104 104),Z5862,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2884 u24 24),Z7058,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3946 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1100 u24 24),Z5089,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2191,Z6216,Z2191,Z2191⟩,⟨Z3094,(R (R Z7212 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z525 15),Z4234,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1393,Z5257,Z1393,Z1393⟩,⟨Z2384,(R Z6512 u94 94),Z2384,Z2384⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7440 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4496,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨(R (R Z2694 u100 100) u114 114),(R (R Z6801 u24 24) u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3465,(R (R Z7559 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3756,Z7768,(R u36 Z154 36)⟩,⟨Z980,(R Z4806 u106 106),Z980,Z980⟩,⟨Z2029,Z6034,Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R (R Z7111 u92 92) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z375,Z4008,Z375,Z375⟩,⟨(R Z1154 u24 24),(R Z5131 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2242,Z6328,Z2242,Z2242⟩,⟨(R Z3123 u92 92),(R Z7258 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4288 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1492,Z5301,Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6564,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),Z4548,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1823 36),Z5502,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2744 113),Z6850,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,(R (R Z7638 u92 92) u94 94),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z7643 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4630,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1828 36),Z5595,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2774 u38 38),(R Z6863 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u76 Z178 76),Z3762,(R Z7778 u104 104),(R u76 Z178 76)⟩,⟨(R Z993 u24 24),Z4812,(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R u48 Z2039 48),Z6052,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2956 113),(R Z7127 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z380,Z4032,Z380,Z380⟩,⟨(R Z1177 u88 88),Z5140,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u48 Z2248 48),(R (R Z6352 u24 24) u88 88),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3137 63),Z7284,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4304,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1497 u94 94),Z5314,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),Z6584,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R Z7692 u94 94),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4688,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,Z5662,Z1886,Z1886⟩,⟨Z2806,(R Z6921 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R Z7822 u104 104),(R u65 Z238 65)⟩,⟨Z1046,Z4882,Z1046,Z1046⟩,⟨(R Z2130 u106 106),(R (R Z6116 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u90 Z2998 90),(R Z7154 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1274,Z5191,Z1274,Z1274⟩,⟨(R Z2319 u47 47),(R (R Z6382 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3195,(R (R Z7318 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),Z4358,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5366 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),Z6712,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R (R Z7525 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7734 u104 104),(R u65 Z62 65)⟩,⟨(R u90 Z907 90),Z4760,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1959 102),(R Z5822 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2850 127),(R (R Z6971 u92 92) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3875,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1081,Z5073,Z1081,Z1081⟩,⟨Z2148,Z6184,Z2148,Z2148⟩,⟨(R u127 Z3061 127),(R Z7191 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4189,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1355,Z5220,Z1355,Z1355⟩,⟨(R u48 Z2352 48),(R Z6456 u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3225 u94 94),(R (R Z7401 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z704,Z4460,Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5416,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z6759,Z2652,Z2652⟩,⟨Z3415,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R Z7753 u104 104),(R u65 Z116 65)⟩,⟨Z964,Z4786,Z964,Z964⟩,⟨Z1993,(R (R Z5974 u24 24) u88 88),Z1993,Z1993⟩,⟨(R Z2907 u88 88),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5096,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2217,Z6232,Z2217,Z2217⟩,⟨Z3100,(R Z7233 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4248,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5266,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6536,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4512,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,Z5461,Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R (R Z7564 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R (R Z7653 u92 92) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4644,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1832 36),Z5602,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2779 u38 38),(R Z6867 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,Z7782,(R u1 Z195 1)⟩,⟨Z1000,Z4836,Z1000,Z1000⟩,⟨(R u36 Z2049 36),Z6062,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2966,Z7131,Z2966,Z2966⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4046,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨(R u36 Z2256 36),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3151 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4312,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z5325,Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R Z6636 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7700 u94 94),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4704,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1900 102),Z5706,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3842,(R Z7827 u104 104),Z249⟩,⟨Z1053,(R Z4888 u106 106),Z1053,Z1053⟩,⟨Z2135,Z6130,Z2135,Z2135⟩,⟨(R u63 Z3023 63),Z7160,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1322 90),Z5196,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2329,(R (R Z6390 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3200,(R Z7349 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z683,Z4366,Z683,Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5390 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6719 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R (R Z7529 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7738,(R u65 Z66 65)⟩,⟨Z937,Z4767,Z937,Z937⟩,⟨(R u102 Z1969 102),(R Z5841 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2860,(R (R Z6985 u94 94) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨Z1085,Z5080,Z1085,Z1085⟩,⟨Z2152,Z6198,Z2152,Z2152⟩,⟨Z3071,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z491 90),Z4204,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1366,Z5244,Z1366,Z1366⟩,⟨(R u48 Z2360 48),(R (R Z6468 u92 92) u104 104),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3229 u94 94),(R (R Z7408 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z712,Z4470,Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2666 36),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3445,(R (R Z7552 u24 24) u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7758,(R u65 Z127 65)⟩,⟨Z969,(R Z4792 u106 106),Z969,Z969⟩,⟨Z2015,Z5996,Z2015,Z2015⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7090 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3990,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1127 u94 94),Z5101,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,(R (R Z6294 u24 24) u88 88),Z2224,Z2224⟩,⟨Z3111,(R Z7244 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),Z4262,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1456,Z5290,Z1456,Z1456⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6550,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3256 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4528 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),Z5487,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),(R Z6836 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,(R (R Z7581 u94 94) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z7677 u92 92),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4656 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u36 Z1836 36),(R Z5635 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u102 Z2787 102),Z6884,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,Z7790,(R u1 Z213 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4852 u106 106),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2087,Z6088,Z2087,Z2087⟩,⟨Z2979,Z7136,Z2979,Z2979⟩⟩,⟨⟨Z406,Z4126,Z406,Z406⟩,⟨(R Z1260 u26 26),Z5171,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R (R Z6368 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4328,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R Z5345 u106 106),Z1514,Z1514⟩,⟨(R u49 Z2543 49),Z6654,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3604,(R (R Z7714 u94 94) u104 104),(R u1 Z38 1)⟩,⟨(R Z885 u26 26),Z4726,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1911,(R Z5736 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z276,Z3854,Z7837,Z276⟩,⟨Z1063,Z5057,Z1063,Z1063⟩,⟨Z2140,(R Z6144 u104 104),Z2140,Z2140⟩,⟨(R u63 Z3036 63),Z7167,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,Z4168,Z455,Z455⟩,⟨(R (R (R u90 Z1335 90) u92 92) u94 94),Z5202,(R (R (R u90 Z1335 90) u92 92) u94 94),(R (R (R u90 Z1335 90) u92 92) u94 94)⟩,⟨Z2342,(R (R Z6398 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3208,Z7361,Z3208,Z3208⟩⟩,⟨⟨Z691,Z4428,Z691,Z691⟩,⟨(R Z1628 u24 24),(R Z5401 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2624 113),Z6731,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,(R (R Z7534 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,Z7742,(R u65 Z70 65)⟩,⟨Z948,Z4772,Z948,Z948⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5850 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2881 u24 24),(R Z7021 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1095,Z5085,Z1095,Z1095⟩,⟨Z2156,(R Z6208 u104 104),Z2156,Z2156⟩,⟨Z3087,(R (R Z7209 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u90 Z502 90),Z4222,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1389 u92 92),(R Z5251 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2373 u38 38),(R Z6494 u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3237 63),(R (R Z7423 u92 92) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4486 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u36 Z1726 36),(R Z5447 u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2680,(R (R Z6798 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3458,(R (R Z7556 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7764,Z139⟩,⟨Z974,Z4800,Z974,Z974⟩,⟨(R Z2025 u104 104),Z6024,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z364,Z4002,Z364,Z364⟩,⟨Z1142,Z5121,Z1142,Z1142⟩,⟨Z2238,(R Z6308 u94 94),Z2238,Z2238⟩,⟨(R Z3120 u92 92),Z7254,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u76 Z600 76),Z4272,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1471,(R Z5296 u106 106),Z1471,Z1471⟩,⟨(R u49 Z2512 49),Z6556,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3260 127),(R (R (R (R Z7501 u24 24) u88 88) u92 92) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4536,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1820 36),(R Z5492 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2738 113),Z6845,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3510,(R (R Z7633 u92 92) u94 94),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7684 u92 92),(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4672 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1843 36),Z5652,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2794,Z6902,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7799 u104 104),(R u65 Z227 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4858,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2108,Z6104,Z2108,Z2108⟩,⟨(R Z2990 u26 26),Z7144,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z4131,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1267 90),(R Z5177 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2312,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4348,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1522 u26 26),Z5352,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2547 49),Z6686,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3316 u112 112),(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R Z7724 u94 94),(R u1 Z42 1)⟩,⟨(R Z889 u26 26),Z4752,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1955 102),Z5751,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2841 127),(R (R Z6956 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3866,Z7850,(R u102 Z283 102)⟩,⟨Z1072,(R Z5066 u106 106),Z1072,Z1072⟩,⟨Z2144,Z6174,Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4180,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R u90 Z1339 90) u94 94),Z5207,(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨Z3215,Z7393,Z3215,Z3215⟩⟩,⟨⟨Z695,Z4448,Z695,Z695⟩,⟨(R (R Z1655 u92 92) u94 94),Z5407,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2635 113),(R Z6752 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,(R Z7749 u104 104),(R u1 Z92 1)⟩,⟨Z952,Z4781,Z952,Z952⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R Z2885 u24 24),Z7062,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3950,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1108,Z5090,Z1108,Z1108⟩,⟨(R Z2210 u47 47),Z6220,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3095,(R (R Z7213 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z531 15),Z4241,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,Z5260,Z1399,Z1399⟩,⟨(R u102 Z2394 102),(R Z6514 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),(R Z7442 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4502,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1770 36),Z5456,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2696 u100 100) u114 114),(R (R Z6802 u24 24) u88 88),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3467,(R (R Z7560 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3758,Z7770,(R u36 Z160 36)⟩,⟨Z984,Z4807,Z984,Z984⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6036,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨(R u113 Z2947 113),(R Z7112 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z376 u24 24),Z4018,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1167,Z5133,Z1167,Z1167⟩,⟨(R u48 Z2243 48),Z6330,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3124,Z7260,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z609 76),Z4290,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1493,Z5304,Z1493,Z1493⟩,⟨(R u113 Z2530 113),Z6566,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4550,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1824 36),Z5506,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2745 113),Z6851,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R (R Z7639 u92 92) u94 94),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R (R Z7645 u92 92) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4632,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1829 36),Z5597,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2776 u38 38),(R Z6864 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u76 Z181 76),Z3763,(R Z7779 u104 104),(R u76 Z181 76)⟩,⟨(R Z995 u24 24),Z4826,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2040,(R Z6054 u92 92),Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z7128,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,Z4038,Z390,Z390⟩,⟨(R Z1179 u88 88),(R Z5141 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2250 36),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3138 63),Z7286,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4306,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1499,Z5315,Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6596,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,(R Z7694 u94 94),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4692,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5690 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2808 63),(R (R Z6932 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R Z7823 u104 104),(R u65 Z239 65)⟩,⟨Z1048,(R Z4884 u106 106),Z1048,Z1048⟩,⟨(R Z2131 u106 106),Z6120,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u90 Z3004 90),(R Z7155 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1277,Z5192,Z1277,Z1277⟩,⟨Z2326,(R (R Z6384 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3196,(R Z7343 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z669,Z4359,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5370,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6713,Z2594,Z2594⟩,⟨Z3326,(R (R Z7526 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7735,(R u65 Z63 65)⟩,⟨(R Z913 u114 114),(R Z4761 u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u102 Z1960 102),Z5835,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2852 127),(R Z6972 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1082,Z5075,Z1082,Z1082⟩,⟨Z2149,(R Z6186 u92 92),Z2149,Z2149⟩,⟨(R u127 Z3062 127),(R Z7195 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4190,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1356,Z5235,Z1356,Z1356⟩,⟨Z2354,(R Z6458 u92 92),Z2354,Z2354⟩,⟨(R Z3226 u94 94),(R (R Z7402 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z706,Z4464,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5417,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,Z6762,Z2658,Z2658⟩,⟨Z3417,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3704,Z7754,(R u65 Z117 65)⟩,⟨Z965,Z4787,Z965,Z965⟩,⟨(R Z1999 u47 47),(R Z5982 u92 92),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7085 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3980,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5097,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2218,(R (R Z6238 u24 24) u88 88),Z2218,Z2218⟩,⟨Z3105,(R Z7235 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z550 79),Z4250,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5267,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6544 u104 104),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3253 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4522,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,Z5462,Z1810,Z1810⟩,⟨(R u49 Z2707 49),(R Z6829 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R (R Z7565 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R (R Z7667 u92 92) u104 104),(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4646,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u36 Z1833 36),Z5605,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2781,Z6872,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z199 1),Z3773,Z7783,(R u1 Z199 1)⟩,⟨Z1006,Z4838,Z1006,Z1006⟩,⟨(R u48 Z2050 48),Z6064,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2968,Z7132,Z2968,Z2968⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4048,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),Z5147,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 (R u36 Z2259 36) 48),(R (R Z6362 u24 24) u88 88),(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,⟨(R u127 Z3152 127),(R Z7296 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4320,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,Z5326,Z1508,Z1508⟩,⟨(R u113 Z2539 113),(R Z6637 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3594,(R Z7702 u94 94),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4708,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5707,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2820 63),(R (R Z6949 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z261,Z3847,(R Z7831 u104 104),Z261⟩,⟨Z1057,Z4897,Z1057,Z1057⟩,⟨Z2137,Z6132,Z2137,Z2137⟩,⟨(R u63 Z3024 63),Z7162,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1323 90),Z5197,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2330,(R (R Z6392 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3201,(R Z7351 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z688,Z4368,Z688,Z688⟩,⟨Z1606,Z5394,Z1606,Z1606⟩,⟨(R u113 Z2621 113),Z6722,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,(R (R Z7530 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7739,(R u65 Z67 65)⟩,⟨Z939,Z4768,Z939,Z939⟩,⟨(R u102 Z1970 102),(R Z5844 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2871,(R Z7017 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1086,(R Z5081 u106 106),Z1086,Z1086⟩,⟨Z2153,Z6200,Z2153,Z2153⟩,⟨Z3080,(R (R Z7205 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z496 76),Z4206,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1367,Z5245,Z1367,Z1367⟩,⟨(R u48 Z2361 48),(R Z6470 u92 92),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3232 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,Z4472,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5440,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2667 36),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3452,(R (R Z7553 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7759,(R u65 Z128 65)⟩,⟨Z970,Z4796,Z970,Z970⟩,⟨Z2016,(R Z6004 u104 104),Z2016,Z2016⟩,⟨Z2912,(R (R Z7091 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z349,Z3992,Z349,Z349⟩,⟨(R (R Z1128 u88 88) u94 94),Z5116,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2229,(R (R Z6296 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3114,Z7248,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z557 79),Z4264,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,Z5291,Z1464,Z1464⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6552,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3257 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4530,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R Z5488 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z6839,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3501,(R Z7584 u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R Z7680 u92 92),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4662 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1837 36),(R Z5636 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2788,(R (R Z6887 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z221 65),Z3813,Z7793,(R u65 Z221 65)⟩,⟨(R Z1019 u88 88),Z4853,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2089,Z6098,Z2089,Z2089⟩,⟨Z2986,(R Z7138 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),(R Z5173 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,(R (R Z6370 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4340,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,Z5349,Z1515,Z1515⟩,⟨(R u49 Z2544 49),Z6656,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7715 u94 94) u104 104),(R u1 Z39 1)⟩,⟨(R Z886 u26 26),Z4728,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1912,(R Z5737 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R (R Z6953 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3858,Z7839,(R u102 Z277 102)⟩,⟨Z1064,Z5060,Z1064,Z1064⟩,⟨Z2141,Z6148,Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z7168,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨(R (R (R u90 Z1336 90) u92 92) u94 94),Z5203,(R (R (R u90 Z1336 90) u92 92) u94 94),(R (R (R u90 Z1336 90) u92 92) u94 94)⟩,⟨Z2343,(R (R Z6400 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3209,Z7374,Z3209,Z3209⟩⟩,⟨⟨Z692,Z4438,Z692,Z692⟩,⟨(R Z1630 u24 24),(R Z5402 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R (R Z7535 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,Z7744,(R u65 Z71 65)⟩,⟨Z949,Z4773,Z949,Z949⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5851 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2882 u24 24),(R (R Z7039 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z317 15),Z3922,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1096,Z5086,Z1096,Z1096⟩,⟨Z2162,Z6210,Z2162,Z2162⟩,⟨Z3091,(R (R Z7210 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z512,(R Z4226 u106 106),Z512,Z512⟩,⟨(R Z1390 u92 92),Z5255,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2382 102),(R Z6496 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R Z7429 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4488 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1737 u38 38),Z5451,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2682,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2682,Z2682⟩,⟨Z3460,(R (R Z7557 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7765,Z141⟩,⟨Z978,Z4801,Z978,Z978⟩,⟨(R Z2027 u104 104),Z6028,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z7107 u92 92) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,Z4004,Z366,Z366⟩,⟨(R Z1150 u24 24),Z5125,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2240,Z6310,Z2240,Z2240⟩,⟨(R Z3121 u92 92),Z7255,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u76 Z602 76),Z4282,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1490,(R Z5297 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2515 49),Z6558,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4542,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1821 36),(R Z5493 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2739 113),Z6847,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R (R Z7634 u92 92) u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R Z7687 u92 92),(R u65 Z26 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4676,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 Z1844 36),(R Z5656 u106 106),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u102 Z2795 102),(R (R Z6903 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,Z7804,(R u65 Z232 65)⟩,⟨Z1023,(R Z4876 u106 106),Z1023,Z1023⟩,⟨Z2121,Z6108,Z2121,Z2121⟩,⟨(R Z2991 u26 26),Z7146,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z4132,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1268 90),Z5184,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2316 u47 47),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3175,(R (R Z7315 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4350,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5360,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),Z6688,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,(R (R Z7522 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7726 u94 94),(R u1 Z43 1)⟩,⟨(R u90 Z901 90),Z4753,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1956 102),Z5752,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2846 127),(R (R Z6957 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z285,Z3868,Z7851,Z285⟩,⟨Z1074,Z5070,Z1074,Z1074⟩,⟨Z2145,Z6176,Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R Z7177 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4184,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u94 94),Z5211,(R (R (R u90 Z1340 90) u92 92) u94 94),(R (R (R u90 Z1340 90) u92 92) u94 94)⟩,⟨Z2348,(R Z6422 u104 104),Z2348,Z2348⟩,⟨Z3217,(R (R Z7398 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z696,Z4450,Z696,Z696⟩,⟨(R (R Z1656 u88 88) u94 94),Z5409,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2636 113),Z6754,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R (R Z7541 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R Z7750 u104 104),(R u1 Z102 1)⟩,⟨Z960,Z4782,Z960,Z960⟩,⟨Z1978,Z5868,Z1978,Z1978⟩,⟨Z2886,Z7067,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z331 79),Z3954,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1109,Z5091,Z1109,Z1109⟩,⟨(R Z2211 u47 47),Z6222,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3096,(R (R Z7214 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4242,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,(R Z5261 u106 106),Z1401,Z1401⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6520 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7469 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4504,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1772 36),(R Z5457 u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R (R Z2697 u100 100) u114 114),(R (R Z6803 u24 24) u88 88),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3488,(R (R Z7561 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3759,Z7775,(R Z162 u12 12)⟩,⟨Z985,Z4808,Z985,Z985⟩,⟨(R u36 Z2036 36),Z6044,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2952 113),(R Z7114 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4020,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1168,Z5135,Z1168,Z1168⟩,⟨(R u36 Z2244 36),Z6344,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3127 63),Z7262,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4294,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R Z1494 u94 94),Z5310,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),Z6568,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4552,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1825 36),Z5507,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2750,Z6852,Z2750,Z2750⟩,⟨Z3527,(R (R Z7640 u92 92) u94 94),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R Z7646 u92 92),(R u1 Z8 1)⟩,⟨Z758,Z4638,Z758,Z758⟩,⟨(R u36 Z1830 36),Z5600,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2777 u38 38),(R Z6865 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u76 Z184 76),Z3764,(R Z7780 u104 104),(R u76 Z184 76)⟩,⟨(R Z996 u24 24),Z4827,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z6056 u92 92),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z2961,Z7129,Z2961,Z2961⟩⟩,⟨⟨(R Z400 u88 88),Z4040,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1180 u88 88),Z5143,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u48 (R u36 Z2253 36) 48),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,⟨(R u63 Z3139 63),Z7291,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4308,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1502,Z5316,Z1502,Z1502⟩,⟨(R u113 Z2536 113),Z6600,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3587,(R Z7696 u94 94),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4698,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5692 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),(R Z6935 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3831,(R Z7824 u104 104),Z244⟩,⟨Z1051,(R Z4886 u106 106),Z1051,Z1051⟩,⟨(R Z2133 u106 106),(R Z6124 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3012 u106 106) u114 114),Z7158,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1280,Z5193,Z1280,Z1280⟩,⟨Z2327,(R (R Z6386 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3197,(R Z7345 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z671,Z4360,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5371,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),Z6714,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R (R Z7527 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7736,(R u65 Z64 65)⟩,⟨Z917,Z4763,Z917,Z917⟩,⟨(R u102 Z1967 102),Z5836,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2855,(R Z6973 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z291 102),Z3879,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1083,Z5076,Z1083,Z1083⟩,⟨Z2150,Z6194,Z2150,Z2150⟩,⟨(R u127 Z3063 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4191,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1357,Z5236,Z1357,Z1357⟩,⟨Z2355,(R Z6460 u92 92),Z2355,Z2355⟩,⟨(R Z3227 u94 94),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z708,Z4466,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2664 36),(R (R Z6765 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3418,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7755,(R u65 Z118 65)⟩,⟨Z966,Z4788,Z966,Z966⟩,⟨(R Z2001 u47 47),(R Z5984 u92 92),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3982,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1125 u88 88),Z5099,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨Z3108,(R Z7237 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4252,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,(R Z5285 u106 106),Z1447,Z1447⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6546,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3254 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4524,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1812 u100 100),Z5463,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2712 49),(R Z6830 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3496,(R (R Z7566 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R (R Z7672 u92 92) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z4648,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1834 36),Z5607,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2782 102),Z6875,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,Z7786,(R u1 Z200 1)⟩,⟨Z1012,Z4848,Z1012,Z1012⟩,⟨Z2083,(R Z6076 u104 104),Z2083,Z2083⟩,⟨Z2976,Z7133,Z2976,Z2976⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4122,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1257 u26 26),Z5167,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u76 Z2278 76),(R (R Z6364 u24 24) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3153 127),Z7305,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4322,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,Z5340,Z1509,Z1509⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z6640 u104 104),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨(R u127 Z3291 127),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R Z7703 u94 94),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4722,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z5729,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2823 63),(R (R Z6950 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3848,Z7833,(R Z270 u38 38)⟩,⟨Z1058,Z4901,Z1058,Z1058⟩,⟨Z2138,Z6136,Z2138,Z2138⟩,⟨(R u63 Z3025 63),Z7163,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4162 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1324 90),Z5200,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,(R (R Z6394 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3202,Z7356,Z3202,Z3202⟩⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨Z1618,Z5396,Z1618,Z1618⟩,⟨(R u113 Z2622 113),Z6725,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R (R Z7531 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,Z7740,(R u65 Z68 65)⟩,⟨Z941,Z4769,Z941,Z941⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5845 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2873,(R Z7018 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u15 Z308 15),Z3883,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1093,Z5082,Z1093,Z1093⟩,⟨Z2154,Z6202,Z2154,Z2154⟩,⟨Z3085,(R (R Z7206 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4210,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1382,Z5246,Z1382,Z1382⟩,⟨(R u48 Z2364 48),(R Z6482 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3233 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4482,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,(R (R Z6796 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3455,(R (R Z7554 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,Z7762,(R u65 Z129 65)⟩,⟨Z972,Z4797,Z972,Z972⟩,⟨Z2022,Z6008,Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,⟨Z1129,Z5119,Z1129,Z1129⟩,⟨Z2236,(R Z6302 u92 92),Z2236,Z2236⟩,⟨Z3118,(R Z7250 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z593 76),Z4266,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1465,(R Z5292 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2510 49),Z6553,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4532,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z5489 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R Z6841 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3503,(R Z7612 u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,(R Z7681 u92 92),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R Z4664 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1838 36),(R Z5637 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2789 102),(R Z6889 u92 92),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3816,Z7795,(R u65 Z225 65)⟩,⟨(R Z1020 u92 92),Z4856,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2095,Z6100,Z2095,Z2095⟩,⟨(R Z2988 u26 26),Z7139,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4129,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1264 90),(R Z5175 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2303,(R (R Z6372 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4342 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,Z5350,Z1516,Z1516⟩,⟨(R u49 Z2545 49),Z6670,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7716 u94 94) u104 104),(R u1 Z40 1)⟩,⟨Z887,Z4732,Z887,Z887⟩,⟨Z1913,Z5741,Z1913,Z1913⟩,⟨(R u127 Z2837 127),(R (R Z6954 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z281,Z3860,Z7841,Z281⟩,⟨Z1070,Z5061,Z1070,Z1070⟩,⟨Z2142,Z6164,Z2142,Z2142⟩,⟨(R u127 Z3045 127),Z7169,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z466,Z4172,Z466,Z466⟩,⟨(R (R (R u90 Z1337 90) u92 92) u94 94),Z5205,(R (R (R u90 Z1337 90) u92 92) u94 94),(R (R (R u90 Z1337 90) u92 92) u94 94)⟩,⟨Z2344,(R Z6402 u92 92),Z2344,Z2344⟩,⟨Z3211,Z7375,Z3211,Z3211⟩⟩,⟨⟨Z693,Z4440,Z693,Z693⟩,⟨(R Z1631 u24 24),Z5405,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),Z6746,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,(R (R Z7536 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z87,Z3670,Z7747,Z87⟩,⟨Z950,Z4776,Z950,Z950⟩,⟨(R u102 Z1975 102),(R Z5852 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2883 u24 24),(R Z7046 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3930,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1098 u24 24),Z5087,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2189,Z6212,Z2189,Z2189⟩,⟨Z3092,(R (R Z7211 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),Z4230,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1392 u92 92),Z5256,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2383 102),(R (R Z6508 u94 94) u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3241 63),(R (R Z7437 u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4494,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5452,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2691,(R (R Z6800 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3464,(R (R Z7558 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3746,Z7767,(R u36 Z148 36)⟩,⟨Z979,Z4802,Z979,Z979⟩,⟨(R Z2028 u104 104),Z6032,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),(R Z7108 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4006,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1153 u24 24),Z5127,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z6312,Z2241,Z2241⟩,⟨(R Z3122 u92 92),Z7256,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4286 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1491,Z5300,Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6562,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4544,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1822 36),Z5498,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2743 113),(R Z6849 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,(R (R (R Z7636 u92 92) u94 94) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R Z7688 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),Z4682,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨(R u102 Z2799 102),(R Z6906 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,Z7814,(R u65 Z233 65)⟩,⟨Z1025,Z4880,Z1025,Z1025⟩,⟨Z2122,Z6112,Z2122,Z2122⟩,⟨Z2992,Z7151,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1271 90),Z5186,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2317 u47 47),(R (R Z6378 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3177,(R (R Z7316 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4352,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5361,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6696,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,(R (R Z7523 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7729 u94 94),(R u1 Z44 1)⟩,⟨Z902,Z4756,Z902,Z902⟩,⟨(R u102 Z1957 102),(R Z5820 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2847 127),(R (R Z6958 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3873,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1075,Z5071,Z1075,Z1075⟩,⟨Z2146,(R (R Z6178 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z7186,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4186,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1341,Z5214,Z1341,Z1341⟩,⟨(R u48 Z2349 48),(R (R Z6450 u92 92) u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3220,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3220,Z3220⟩⟩,⟨⟨Z697,Z4452,Z697,Z697⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨Z2645,Z6755,Z2645,Z2645⟩,⟨Z3399,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R Z7751 u104 104),(R u1 Z104 1)⟩,⟨Z961,Z4783,Z961,Z961⟩,⟨Z1989,Z5960,Z1989,Z1989⟩,⟨Z2896,(R (R Z7068 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z334 79),Z3966,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1112,Z5094,Z1112,Z1112⟩,⟨(R Z2212 u47 47),Z6226,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3097,(R Z7228 u92 92),Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4243,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z5262,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6528 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7485,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4508,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1782,Z5458,Z1782,Z1782⟩,⟨(R (R Z2699 u100 100) u114 114),(R (R Z6804 u24 24) u88 88),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3489,(R (R Z7562 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3760,(R Z7776 u104 104),(R u76 Z172 76)⟩,⟨Z986,Z4810,Z986,Z986⟩,⟨(R u36 Z2037 36),(R (R Z6046 u24 24) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2953 113),(R Z7117 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4024 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1171,Z5136,Z1171,Z1171⟩,⟨Z2245,Z6348,Z2245,Z2245⟩,⟨(R u63 Z3128 63),(R Z7273 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4296,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1495 u94 94),Z5311,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6576 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4624 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1826 36),Z5508,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2753,Z6853,Z2753,Z2753⟩,⟨Z3528,(R (R Z7641 u92 92) u94 94),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35031 ok35031)
