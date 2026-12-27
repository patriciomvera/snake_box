import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s19395 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543085080) (lf 90117) (lf 90117)) (node (lf 1053944578930204810) (lf 1099000917242314812) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 990909030104334484) (lf 129757942218856) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513900345000124)) (node (node (lf 11476770955) (lf 1008892085954936860) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 129751499767816) (lf 101717107957927) (lf 101717107957927)) (lf 106390194929471084095471648) (lf 3440927)) (node (node (lf 46731190542357) (lf 13422362676) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663171) (lf 8117513229723985657876) (lf 1663171) (lf 1663171)) (lf 1941613) (lf 3244381)) (node (node (lf 8117414157133615890572) (lf 14362214486) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8191291231262545068174) (lf 9003074058645175894072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712130791) (lf 15033983072))) (node (node (node (lf 872488965) (lf 1116992771199516696) (lf 872488965) (lf 872488965)) (node (lf 15906349229) (lf 14966997074) (lf 15906349229) (lf 15906349229)) (lf 104576584825608357357961242) (lf 2056415)) (node (node (lf 95118293082253) (lf 7822239236948668891180) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639513) (lf 7305739392490930634764) (lf 8120639513) (lf 8120639513)) (lf 1990851) (lf 3195187)) (node (node (lf 14429642899) (lf 102266795671606) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821732469624815622) (lf 108862791794726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1958123) (lf 3178861)) (node (node (lf 999887088542466190) (lf 963886876006727764) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 114912791167120) (lf 8560226102284798001212) (lf 114912791167120) (lf 114912791167120)) (lf 136905775554793) (lf 1116971880478343184))) (node (node (node (lf 1006706695) (lf 136347495825432) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 81372987424776) (lf 1466419) (lf 1466419)) (lf 53332555767837) (lf 17249018081)) (node (node (lf 1140973581) (lf 9298059827641410191404) (lf 1140973581) (lf 1140973581)) (node (lf 1126002723126591642) (lf 127552744914956) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16040911015) (lf 3440961)) (node (node (lf 10537361547) (lf 116560715481146) (lf 10537361547) (lf 10537361547)) (node (lf 44535120437257) (lf 103366038880306) (lf 44535120437257) (lf 44535120437257)) (lf 16846332147) (lf 3539321)) (node (node (lf 417827) (lf 1099000913752653832) (lf 417827) (lf 417827)) (node (lf 120410819158163) (lf 8707755023276515573828) (lf 120410819158163) (lf 120410819158163)) (lf 16980599027) (lf 819734300642934800))) (node (node (node (lf 40133852274697) (lf 100066027552796) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325524299827) (lf 8560136001704948105224) (lf 64325524299827) (lf 64325524299827)) (lf 1008927827197329564) (lf 3260685)) (node (node (lf 1204243) (lf 8265105209906579554348) (lf 1204243) (lf 1204243)) (node (lf 103916399599773) (lf 8560117993903508357140) (lf 103916399599773) (lf 103916399599773)) (lf 136355080093896) (lf 3342667)) (node (node (lf 85837127663781805736230924) (lf 954873079682203720) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12175328519692063694914) (lf 7674737348549831868472) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 112434676543674628493180980) (lf 107212853608476)) (node (node (lf 15637733513) (lf 1062972119015325738) (lf 15637733513) (lf 15637733513)) (node (lf 64327135158293) (lf 8560226107782356140102) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658288700) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 1008900880973791256) (lf 1106053) (lf 1106053)) (node (lf 7315234859) (lf 1004423676336767044) (lf 7315234859) (lf 7315234859)) (lf 1098999269653250196) (lf 1056891)) (node (node (lf 13624500363) (lf 900814488306352172) (lf 13624500363) (lf 13624500363)) (node (lf 1107986675685179542) (lf 7231790286609372577804) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1153045214564843680) (lf 3211559)) (node (node (lf 83418980840616371454885892) (lf 14227767348) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11953868501719538221060) (lf 134150351650836) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13429788193594314407980) (lf 3408225)) (node (node (lf 188431) (lf 14630649946) (lf 188431) (lf 188431)) (node (lf 62128917192783) (lf 8117450201319434911804) (lf 62128917192783) (lf 62128917192783)) (lf 16577880247) (lf 113262784806990))) (node (node (node (lf 4630618117) (lf 1117002666804314136) (lf 4630618117) (lf 4630618117)) (node (lf 16040419495) (lf 15839518828) (lf 16040419495) (lf 16040419495)) (lf 8191345281055680184474) (lf 1153058960071049438)) (node (node (lf 774698310208405636) (lf 9297978762848117375020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33539064487979) (lf 8707691942095406694412) (lf 33539064487979) (lf 33539064487979)) (lf 7047258181) (lf 3359031)) (node (node (lf 18143619751945) (lf 116560447045686) (lf 18143619751945) (lf 18143619751945)) (node (lf 7896134315035445444742) (lf 6936804527508742930474) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584194665) (lf 3342701)) (node (node (lf 6509830173) (lf 9298276022413756923988) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 8117513251714218213436) (lf 1728595) (lf 1728595)) (lf 141303956283577) (lf 7822122127965194256400))) (node (node (node (lf 4765048839) (lf 7379472334386467536924) (lf 4765048839) (lf 4765048839)) (node (lf 102816619585683) (lf 6936741458422261956616) (lf 102816619585683) (lf 102816619585683)) (lf 12839492374438441811996) (lf 3219847)) (node (node (lf 5435957261) (lf 119858310889516) (lf 5435957261) (lf 5435957261)) (node (lf 4094124061) (lf 8707610881700160389140) (lf 4094124061) (lf 4094124061)) (lf 1908841) (lf 3178821)) (node (node (lf 14698111123) (lf 12483166266) (lf 14698111123) (lf 14698111123)) (node (lf 114912455614661) (lf 7231970454783723536440) (lf 114912455614661) (lf 114912455614661)) (lf 16577880243) (lf 3416479)) (node (node (lf 1324114369164140578) (lf 1004423672578670604) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 133605361344659) (lf 8707800059272789360708) (lf 133605361344659) (lf 133605361344659)) (lf 16846315739) (lf 954842291477315600))) (node (node (node (lf 110510650499207) (lf 9297996768450533867548) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864341) (lf 107761266884616) (lf 64325255864341) (lf 64325255864341)) (lf 1135030266232471708) (lf 3293461)) (node (node (lf 10134659219) (lf 1116987273641852972) (lf 10134659219) (lf 10134659219)) (node (lf 103916332482716) (lf 103364025614356) (lf 103916332482716) (lf 103916332482716)) (lf 8255266891) (lf 3227987)) (node (node (lf 121506572230797) (lf 119860592590926) (lf 121506572230797) (lf 121506572230797)) (node (lf 981897982089117834) (lf 114361557975096) (lf 981897982089117834) (lf 981897982089117834)) (lf 139104933028053) (lf 13087637548)) (node (node (lf 15637880969) (lf 1062972119552196658) (lf 15637880969) (lf 15637880969)) (node (lf 64327135043605) (lf 129755660517446) (lf 64327135043605) (lf 64327135043605)) (lf 139105067180253) (lf 954842293356625936)))) (node (node (node (node (lf 1138823) (lf 102258474123288) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 14966898758) (lf 7315234829) (lf 7315234829)) (lf 12618104422856248672278) (lf 1007727)) (node (node (lf 9887652997286160605194) (lf 963864884029063212) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 31339772813337) (lf 6936723446222775697420) (lf 31339772813337) (lf 31339772813337)) (lf 876647) (lf 3326247)) (node (node (lf 116558702747794) (lf 917556) (lf 116558702747794) (lf 116558702747794)) (node (lf 116561655931074) (lf 7674674288259443916838) (lf 116561655931074) (lf 116561655931074)) (lf 16913375466) (lf 3514795)) (node (node (lf 1319055) (lf 136354475212896) (lf 1319055) (lf 1319055)) (node (lf 53331750363153) (lf 108864268189756) (lf 53331750363153) (lf 53331750363153)) (lf 2039929) (lf 138551552344176))) (node (node (node (lf 13221568645) (lf 14630469656) (lf 13221568645) (lf 13221568645)) (node (lf 15973302438) (lf 6272523563778688778248) (lf 15973302438) (lf 15973302438)) (lf 1810525) (lf 8658034801)) (node (node (lf 9731956875) (lf 9297996777246626889772) (lf 9731956875) (lf 9731956875)) (node (lf 11585104750433446281242) (lf 103363488743436) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 7047274567) (lf 3522871)) (node (node (lf 10330428896601853558792) (lf 12214730806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1646665) (lf 7231970447087142141994) (lf 1646665) (lf 1646665)) (lf 1990771) (lf 3277173)) (node (node (lf 270353) (lf 1135026961187209306) (lf 270353) (lf 270353)) (node (lf 50033618214931) (lf 134153036005436) (lf 50033618214931) (lf 50033618214931)) (lf 1153058410315284664) (lf 7379472327789397770256))) (node (node (node (lf 11208351879) (lf 7895981168451274506268) (lf 11208351879) (lf 11208351879)) (node (lf 102266796662930) (lf 7674674271766769500168) (lf 102266796662930) (lf 102266796662930)) (lf 139103053766869) (lf 3326211)) (node (node (lf 114908697043081) (lf 138550008840236) (lf 114908697043081) (lf 114908697043081)) (node (lf 68723570860061) (lf 6936777493816350752788) (lf 68723570860061) (lf 68723570860061)) (lf 66528037642313) (lf 3293509)) (node (node (lf 1286173) (lf 1135009369001164858) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 103366441533496) (lf 128106595147913) (lf 128106595147913)) (lf 9224480056519836713138) (lf 3408255)) (node (node (lf 1368199) (lf 1004423673115541524) (lf 1368199) (lf 1368199)) (node (lf 8929206032956583854226) (lf 9002956971651933814852) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16846119099) (lf 7379535378184181071888))) (node (node (node (lf 900799099506311300) (lf 119857237147676) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93091568025198314593337364) (lf 8560181037701221892104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 778327) (lf 3490073)) (node (node (lf 14161207443) (lf 12214255668) (lf 14161207443) (lf 14161207443)) (node (lf 1441222253529727008) (lf 7674728321559367811092) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 15906726091) (lf 3359063)) (node (node (lf 121506572181645) (lf 117661971955796) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535523139655) (lf 115461069619256) (lf 44535523139655) (lf 44535523139655)) (lf 138555110105300) (lf 1116999921515298860)) (node (node (lf 90068884532266470469812234) (lf 12348809272) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319301) (lf 115462680232016) (lf 134704470319301) (lf 134704470319301)) (lf 141304224653501) (lf 1116971880479064080)))) (node (node (node (node (lf 1597579) (lf 136347495333912) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 1004423676739420234) (lf 103915460059277) (lf 103915460059277)) (lf 1108007568553853078) (lf 2105583)) (node (node (lf 95117487743115) (lf 6863008545114027376684) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524279136281) (lf 7305676342096147333132) (lf 66524279136281) (lf 66524279136281)) (lf 1925351) (lf 3309867)) (node (node (lf 3691192343) (lf 1135023662652096564) (lf 3691192343) (lf 3691192343)) (node (lf 47834058006599) (lf 103365233573926) (lf 47834058006599) (lf 47834058006599)) (lf 16913375404) (lf 3342691)) (node (node (lf 1826971) (lf 138555109113976) (lf 1826971) (lf 1826971)) (node (lf 123709085573265) (lf 111063291478076) (lf 123709085573265) (lf 123709085573265)) (lf 13872528070710259515448) (lf 819734300642705424))) (node (node (node (lf 1220741) (lf 16912449560) (lf 1220741) (lf 1220741)) (node (lf 925741) (lf 76974940848136) (lf 925741) (lf 925741)) (lf 68725718605909) (lf 1056881)) (node (node (lf 1171595) (lf 7896107278036934131756) (lf 1171595) (lf 1171595)) (node (lf 846779546229620890) (lf 107761535320076) (lf 846779546229620890) (lf 846779546229620890)) (lf 16577798375) (lf 3522875)) (node (node (lf 3959660571) (lf 1008906379606097974) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874311) (lf 6936804531906789441586) (lf 57729796874311) (lf 57729796874311)) (lf 8255332435) (lf 3375481)) (node (node (lf 15100813469) (lf 666607518017028104) (lf 15100813469) (lf 15100813469)) (node (lf 120410953392339) (lf 8707908141265799938108) (lf 120410953392339) (lf 120410953392339)) (lf 2056315) (lf 7895981161854204739600))) (node (node (node (lf 13356032135) (lf 10469408796) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286643) (lf 7305757404690416893960) (lf 33538930286643) (lf 33538930286643)) (lf 123709890928797) (lf 3260681)) (node (node (lf 7674566190327676371080) (lf 9150512896649229615148) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094009373) (lf 7674674278363839266836) (lf 4094009373) (lf 4094009373)) (lf 136904835915977) (lf 3424585)) (node (node (lf 51131384569869) (lf 13422690376) (lf 51131384569869) (lf 51131384569869)) (node (lf 128107132035209) (lf 9002857885863061717048) (lf 128107132035209) (lf 128107132035209)) (lf 66528305913909) (lf 878296495001272336)) (node (node (lf 1368201) (lf 14966636582) (lf 1368201) (lf 1368201)) (node (lf 64327672045651) (lf 9003002007648207601732) (lf 64327672045651) (lf 64327672045651)) (lf 68727329366077) (lf 113259361976336))) (node (node (node (lf 2885804043) (lf 138548935098396) (lf 2885804043) (lf 2885804043)) (node (lf 11437233557518980268054) (lf 8707800026287440527368) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1827031) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 12482723892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 8707745989688981749780) (lf 614467) (lf 614467)) (lf 16846250187) (lf 3391835)) (node (node (lf 8117288054694580748428) (lf 136353669906516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 100949364644900102929465358) (lf 134152767569976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121147479) (lf 927851487487967304)) (node (node (lf 102815948431499) (lf 1004418178241675324) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510330671253) (lf 134154378182736) (lf 121510330671253) (lf 121510330671253)) (lf 139104664395965) (lf 85769423388696))))) (node (node (node (node (node (lf 90119) (lf 927836086473162776) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 1004413780731969604) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 134155988795496) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513899808129212)) (node (node (lf 13624254603) (lf 1116978477548830748) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669491) (lf 6124985642184786214924) (lf 135802102669491) (lf 135802102669491)) (lf 12987084341976450596896) (lf 3490079)) (node (node (lf 46732801155093) (lf 109958679560244) (lf 46732801155093) (lf 46732801155093)) (node (lf 1728707) (lf 9002956945263654748180) (lf 1728707) (lf 1728707)) (lf 68727060930605) (lf 3277149)) (node (node (lf 270359) (lf 136353804124246) (lf 270359) (lf 270359)) (node (lf 1712209) (lf 7305793462074738245692) (lf 1712209) (lf 1712209)) (lf 16712130775) (lf 917539))) (node (node (node (lf 1409359877) (lf 12482723864) (lf 1409359877) (lf 1409359877)) (node (lf 15906218125) (lf 1062972121699680338) (lf 15906218125) (lf 15906218125)) (lf 104576584825608357357895706) (lf 2023663)) (node (node (lf 95118293049477) (lf 7896026213243641315372) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 7674674273965792755724) (lf 16711622839) (lf 16711622839)) (lf 133056612319426) (lf 3277107)) (node (node (lf 12282159239) (lf 837769593765707830) (lf 12282159239) (lf 12282159239)) (node (lf 127008023060679) (lf 111061815083046) (lf 127008023060679) (lf 127008023060679)) (lf 1958119) (lf 3195245)) (node (node (lf 2214830105) (lf 9150566961834990714964) (lf 2214830105) (lf 2214830105)) (node (lf 123159329751184) (lf 8707800054874742849596) (lf 123159329751184) (lf 123159329751184)) (lf 136905775554745) (lf 6346382602065745772560))) (node (node (node (lf 2617319431) (lf 774704901304713244) (lf 2617319431) (lf 2617319431)) (node (lf 32439284441139) (lf 8707529810309797806088) (lf 32439284441139) (lf 32439284441139)) (lf 68725987057693) (lf 141304157634784)) (node (node (lf 1140973577) (lf 113261241024556) (lf 1140973577) (lf 1140973577)) (node (lf 1548349) (lf 8707908114877520871436) (lf 1548349) (lf 1548349)) (lf 16577781927) (lf 3506497)) (node (node (lf 12550643867) (lf 117660227125306) (lf 12550643867) (lf 12550643867)) (node (lf 57729259970569) (lf 9002857882564526833714) (lf 57729259970569) (lf 57729259970569)) (lf 16443662547) (lf 3187075)) (node (node (lf 1417349) (lf 1004384090159480844) (lf 1417349) (lf 1417349)) (node (lf 133604958691475) (lf 111063828348996) (lf 133604958691475) (lf 133604958691475)) (lf 16980599019) (lf 837748699420852240))) (node (node (node (lf 9740205138888510980100) (lf 819740901605031964) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987412501) (lf 8707709954294892953608) (lf 64324987412501) (lf 64324987412501)) (lf 9298167940976811344028) (lf 3293453)) (node (node (lf 3422724115) (lf 9150548925446248644652) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021037) (lf 8707691946493453205524) (lf 139100906021037) (lf 139100906021037)) (lf 1925227) (lf 3359055)) (node (node (lf 86322065875085) (lf 963880278936961096) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328513094792527882) (lf 108863999754296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 139104933028083) (lf 107213926858796)) (node (node (lf 1515657) (lf 1004410480989077554) (lf 1515657) (lf 1515657)) (node (lf 64327672045637) (lf 8707800060372300988486) (lf 64327672045637) (lf 64327672045637)) (lf 114852675792889672121417788) (lf 9664593936)))) (node (node (node (node (lf 1138821) (lf 1116987273641295896) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 1062972120760156228) (lf 59926403964941) (lf 59926403964941)) (lf 1761367) (lf 1056887)) (node (node (lf 7453250302387237781643) (lf 11543150636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107986125593821334) (lf 7674512144379207122956) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 843877) (lf 3227943)) (node (node (lf 117108525670547) (lf 14362001460) (lf 117108525670547) (lf 117108525670547)) (node (lf 11953940559313576148996) (lf 9003001981259928535060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13429788191944845590572) (lf 3440993)) (node (node (lf 10551960966120767406094) (lf 136354072559706) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 53331750412305) (lf 8560172059089269456956) (lf 53331750412305) (lf 53331750412305)) (lf 16577781975) (lf 116555749425187))) (node (node (node (lf 4630683653) (lf 13825064984) (lf 4630683653) (lf 4630683653)) (node (lf 16040419471) (lf 16376389748) (lf 16040419471) (lf 16040419471)) (lf 9224371956933029675162) (lf 8658067577)) (node (node (lf 774704907278172292) (lf 7379535393577343860780) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 67624059232307) (lf 9002839847275296391180) (lf 67624059232307) (lf 67624059232307)) (lf 7852630117) (lf 3408183)) (node (node (lf 31337759285257) (lf 117659958689846) (lf 31337759285257) (lf 31337759285257)) (node (lf 8486430125394151096454) (lf 7674674290458467172394) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194641) (lf 3285391)) (node (node (lf 2214797329) (lf 8265123247394833252438) (lf 2214797329) (lf 2214797329)) (node (lf 50033618231379) (lf 120958896275516) (lf 50033618231379) (lf 50033618231379)) (lf 136905641238713) (lf 774698304234946576))) (node (node (node (lf 9597689991) (lf 94568469331996) (lf 9597689991) (lf 9597689991)) (node (lf 133603213631667) (lf 93467615510536) (lf 133603213631667) (lf 133603213631667)) (lf 123709890978005) (lf 3285391)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (node (lf 8389107771) (lf 7674611227969055965204) (lf 8389107771) (lf 8389107771)) (lf 66528037642343) (lf 3195205)) (node (node (lf 12550627467) (lf 136351925076026) (lf 12550627467) (lf 12550627467)) (node (lf 110514274869385) (lf 7453331383668640809016) (lf 110514274869385) (lf 110514274869385)) (lf 16846315731) (lf 3539325)) (node (node (lf 1324114368157466630) (lf 1062972117002059788) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8929206034056162730178) (lf 9002947964452679057476) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846315707) (lf 79172353818640))) (node (node (node (lf 9731907717) (lf 113260167282716) (lf 9731907717) (lf 9731907717)) (node (lf 64325524299797) (lf 8560172030501967134728) (lf 64325524299797) (lf 64325524299797)) (lf 1826911) (lf 3326229)) (node (node (lf 10403094675) (lf 9298276000423524368428) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198940) (lf 8117414150532183326740) (lf 138551150198940) (lf 138551150198940)) (lf 7181262891) (lf 3277139)) (node (node (lf 88521223348365) (lf 123159127523406) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053955576127045770) (lf 8560226100085774745656) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 138555110105330) (lf 927848737165393964)) (node (node (lf 127555698213000) (lf 846777891391242296) (lf 127555698213000) (lf 127555698213000)) (node (lf 121510330785989) (lf 114362765934666) (lf 121510330785989) (lf 121510330785989)) (lf 139105067049149) (lf 9150539902853831098384)))) (node (node (node (node (lf 1204359) (lf 109955995041816) (lf 1204359) (lf 1204359)) (node (lf 12684992683) (lf 1062972120894373958) (lf 12684992683) (lf 12684992683)) (lf 12618104422856248573974) (lf 14093889000144529899614)) (node (node (lf 9887652997285959254020) (lf 1008900880973856812) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524279136309) (lf 91268860657676) (lf 66524279136309) (lf 66524279136309)) (lf 942187) (lf 3162411)) (node (node (lf 116558232961156) (lf 16643981364) (lf 116558232961156) (lf 116558232961156)) (node (lf 109964384813188) (lf 101166210285606) (lf 109964384813188) (lf 109964384813188)) (lf 138554371817644) (lf 3539297)) (node (node (lf 1826977) (lf 138553498501216) (lf 1826977) (lf 1826977)) (node (lf 62127843385361) (lf 8117459208518689669180) (lf 62127843385361) (lf 62127843385361)) (lf 70926621122665) (lf 702640708586242064))) (node (node (node (lf 10000375941) (lf 15033171992) (lf 10000375941) (lf 10000375941)) (node (lf 15973302414) (lf 6789032397843495747592) (lf 15973302414) (lf 15973302414)) (lf 53332555817045) (lf 8658034785)) (node (node (lf 9731956871) (lf 109962706092076) (lf 9731956871) (lf 9731956871)) (node (lf 11585104750433446215706) (lf 8117414146134136815628) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 7047274535) (lf 3359035)) (node (node (lf 10330428900450345598984) (lf 136351656640566) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 44535120453701) (lf 103365502009386) (lf 44535120453701) (lf 44535120453701)) (lf 8255348851) (lf 3309941)) (node (node (lf 6509830161) (lf 1117015860944175200) (lf 6509830161) (lf 6509830161)) (node (lf 102157552558725185994768402) (lf 8560280145480326545468) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1121531563521933496) (lf 94567664025616))) (node (node (node (lf 13355835527) (lf 8264916049926136627228) (lf 13355835527) (lf 13355835527)) (node (lf 133053390700723) (lf 101164197019656) (lf 133053390700723) (lf 133053390700723)) (lf 121510733455517) (lf 3350935)) (node (node (lf 114909770817677) (lf 7822347323339725979692) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094074925) (lf 6936804515414115024916) (lf 4094074925) (lf 4094074925)) (lf 13282196226605860044900) (lf 3342661)) (node (node (lf 33537050976269) (lf 113263120072776) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107132035269) (lf 8117414170323392626744) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 3506559)) (node (node (lf 1892519) (lf 1062972117538930708) (lf 1892519) (lf 1892519)) (node (lf 8929206034056095482002) (lf 127556503011396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072701) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 11363716799950966136852) (lf 111059801817096) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 778319) (lf 3522841)) (node (node (lf 12013756563) (lf 100063074762804) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 7748515297854340235284) (lf 1597507) (lf 1597507)) (lf 15906726059) (lf 3408215)) (node (node (lf 121508719730837) (lf 119860995244116) (lf 121508719730837) (lf 121508719730837)) (node (lf 61028197556295) (lf 120958627840056) (lf 61028197556295) (lf 61028197556295)) (lf 2023543) (lf 107214597963828)) (node (node (lf 12550774955) (lf 14966784056) (lf 12550774955) (lf 12550774955)) (node (lf 117112149942421) (lf 120960238452816) (lf 117112149942421) (lf 117112149942421)) (lf 141304224522429) (lf 9298275985030361579536)))) (node (node (node (node (lf 1597587) (lf 900819985864507416) (lf 1597587) (lf 1597587)) (node (lf 130304812884139) (lf 1062972121162809418) (lf 130304812884139) (lf 130304812884139)) (lf 9076798001593970114710) (lf 2105567)) (node (node (lf 95118293049483) (lf 7379517379178834346028) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825639449) (lf 8560054939110678544396) (lf 3825639449) (lf 3825639449)) (lf 1990887) (lf 3326251)) (node (node (lf 5838675991) (lf 117655261069364) (lf 5838675991) (lf 5838675991)) (node (lf 56630151028807) (lf 8117414160427787976742) (lf 56630151028807) (lf 56630151028807)) (lf 1957999) (lf 3178857)) (node (node (lf 1237135) (lf 954876378217087054) (lf 1237135) (lf 1237135)) (node (lf 123709085524113) (lf 8117477222917199183932) (lf 123709085524113) (lf 123709085524113)) (lf 13872496543863466164280) (lf 9663873040))) (node (node (node (lf 13221666949) (lf 113257214492696) (lf 13221666949) (lf 13221666949)) (node (lf 7583670289) (lf 8707493781512778776584) (lf 7583670289) (lf 7583670289)) (lf 51133398294557) (lf 1056865)) (node (node (lf 1171591) (lf 8265042159511796252716) (lf 1171591) (lf 1171591)) (node (lf 1126003273486450858) (lf 8707745985290935238668) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 15638257863) (lf 3350935)) (node (node (lf 6107144219) (lf 1116992771199991862) (lf 6107144219) (lf 6107144219)) (node (lf 44535120453641) (lf 7674674294856513683506) (lf 44535120453641) (lf 44535120453641)) (lf 8255332403) (lf 3424633)) (node (node (lf 15100813457) (lf 1004410478170505224) (lf 15100813457) (lf 15100813457)) (node (lf 133605092925651) (lf 7674737355146901635140) (lf 133605092925651) (lf 133605092925651)) (lf 8389615707) (lf 8264916043329066860560))) (node (node (node (lf 7305658333200028598407) (lf 954848888547082268) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 7674692286165279014920) (lf 31339638579221) (lf 31339638579221)) (lf 139103322218653) (lf 3293449)) (node (node (lf 936828446616682632) (lf 8265096202707324796972) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389107757) (lf 7748461254658811691028) (lf 8389107757) (lf 8389107757)) (lf 16712016103) (lf 3162443)) (node (node (lf 85835946946058649289785356) (lf 136352864600136) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 936859236700815496) (lf 7674728341350577111096) (lf 936859236700815496) (lf 936859236700815496)) (lf 68727329169461) (lf 13087408144)) (node (node (lf 1908903) (lf 1062972118746890278) (lf 1908903) (lf 1908903)) (node (lf 51132995624981) (lf 9003056050843736145988) (lf 51132995624981) (lf 51132995624981)) (lf 68727329235005) (lf 116557896908816))) (node (node (node (lf 5033385995) (lf 954848890426392604) (lf 5033385995) (lf 5033385995)) (node (lf 11437512781245968695334) (lf 9002947931467330224136) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1827023) (lf 3490077)) (node (node (lf 1220629) (lf 1008908577555300404) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 9002893894868871446548) (lf 680003) (lf 680003)) (lf 16846250155) (lf 3440987)) (node (node (lf 8117414157133615939732) (lf 138552693194836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 100949364644900102929432590) (lf 8707854095871248138296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121147447) (lf 109964249923656)) (node (node (lf 129205167038635) (lf 14966816828) (lf 129205167038635) (lf 129205167038635)) (node (lf 134705007206549) (lf 127557442535506) (lf 134705007206549) (lf 134705007206549)) (lf 139104127525053) (lf 94561490010136))))) (node (node (node (node (node (lf 155659) (lf 954857684640038936) (lf 155659) (lf 155659)) (node (lf 4094009387) (lf 1004418178778546244) (lf 4094009387) (lf 4094009387)) (node (lf 1098995421161226388) (lf 9003074085033454960744) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9335178535360133824700)) (node (node (lf 11476787339) (lf 819749693805723692) (lf 11476787339) (lf 11476787339)) (node (lf 1107986675685277862) (lf 6789068428839538032652) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1153045214564941984) (lf 3522847)) (node (node (lf 46732801187861) (lf 1135017065582231604) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 127553281785876) (lf 1613893) (lf 1613893)) (lf 13429788193594314408036) (lf 3318163)) (node (node (lf 221207) (lf 138552827412566) (lf 221207) (lf 221207)) (node (lf 53331750412361) (lf 7674728343549600366652) (lf 53331750412361) (lf 53331750412361)) (lf 16712130743) (lf 1597552))) (node (node (node (lf 4630585349) (lf 13422362648) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 14967079004) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 121510733439131) (lf 2023647)) (node (node (lf 6346382602072256233604) (lf 8264961094718503436332) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16644513974) (lf 101164465455116) (lf 16644513974) (lf 16644513974)) (lf 7315726437) (lf 3391797)) (node (node (lf 14429642887) (lf 109963377180726) (lf 14429642887) (lf 14429642887)) (node (lf 118210990497927) (lf 127554489745446) (lf 118210990497927) (lf 118210990497927)) (lf 1958095) (lf 3244397)) (node (node (lf 2214830097) (lf 9150593983432754987092) (lf 2214830097) (lf 2214830097)) (node (lf 1008921229322158224) (lf 9002947960054632546364) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 136905775456441) (lf 702640710196887568))) (node (node (node (lf 4764803079) (lf 6715389547731715719196) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 6936723444023752441864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 68725718556701) (lf 3162371)) (node (node (lf 1140957193) (lf 116559775957036) (lf 1140957193) (lf 1140957193)) (node (lf 4094124085) (lf 6936723450620822208532) (lf 4094124085) (lf 4094124085)) (lf 15503777959) (lf 3522881)) (node (node (lf 14698127515) (lf 119859250413626) (lf 14698127515) (lf 14698127515)) (node (lf 57729796874249) (lf 108863597101106) (lf 57729796874249) (lf 57729796874249)) (lf 16443662515) (lf 3219847)) (node (node (lf 1409156) (lf 1004406080392364044) (lf 1409156) (lf 1409156)) (node (lf 133605361377491) (lf 114362363281476) (lf 133605361377491) (lf 133605361377491)) (lf 16980599003) (lf 900799095143563280))) (node (node (node (lf 9740205143286557491204) (lf 102265050841116) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538930286613) (lf 7305793433487435923464) (lf 33538930286613) (lf 33538930286613)) (lf 1135030266232520860) (lf 3326221)) (node (node (lf 5570207763) (lf 9298122878036193493036) (lf 5570207763) (lf 5570207763)) (node (lf 139100906021021) (lf 9002839851673342902292) (lf 139100906021021) (lf 139100906021021)) (lf 7315742795) (lf 3490127)) (node (node (lf 121506572230805) (lf 1135017065582559304) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519691862294538) (lf 7674755362948341383224) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 136905641320661) (lf 878301994438541356)) (node (node (lf 1908921) (lf 1004418177570586674) (lf 1908921) (lf 1908921)) (node (lf 51132995510293) (lf 9002947965552190685254) (lf 51132995510293) (lf 51132995510293)) (lf 139105067245805) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 1135001672419213336) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 1099000917779185732) (lf 4094009357) (lf 4094009357)) (lf 65426781003847) (lf 1056863)) (node (node (lf 1155085) (lf 927836086473228332) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 81373255860236) (lf 1515577) (lf 1515577)) (lf 876645) (lf 3260711)) (node (node (lf 117108525670533) (lf 14630469684) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681115941660810297348) (lf 8707908119275567382548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13429788193594314358828) (lf 3473761)) (node (node (lf 1319067) (lf 138553095848026) (lf 1319067) (lf 1319067)) (node (lf 62127843434513) (lf 8707746011679214305340) (lf 62127843434513) (lf 62127843434513)) (lf 16577781943) (lf 117660831318102))) (node (node (node (lf 10000343173) (lf 14227767320) (lf 10000343173) (lf 10000343173)) (node (lf 16040386703) (lf 1062972122370768988) (lf 16040386703) (lf 16040386703)) (lf 9224371956933029609626) (lf 8658067553)) (node (node (lf 1171471) (lf 102266124582956) (lf 1171471) (lf 1171471)) (node (lf 11584825526706189451290) (lf 7231970430594467725324) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7315693637) (lf 3424567)) (node (node (lf 84626873552489231146975240) (lf 119858981978166) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466154191170060422) (lf 101166478721066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584161873) (lf 3457393)) (node (node (lf 270361) (lf 1135024762163953750) (lf 270361) (lf 270361)) (node (lf 63228026200147) (lf 127555966140476) (lf 63228026200147) (lf 63228026200147)) (lf 1153058410315284712) (lf 6715389541134645952528))) (node (node (node (lf 11208302727) (lf 7600833263271384809500) (lf 11208302727) (lf 11208302727)) (node (lf 133602945163411) (lf 97865662087176) (lf 133602945163411) (lf 133602945163411)) (lf 139103322218715) (lf 3293443)) (node (node (lf 114908697059469) (lf 11543642156) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064504349) (lf 93468420816916) (lf 33539064504349) (lf 33539064504349)) (lf 66528037642341) (lf 3227973)) (node (node (lf 14698111115) (lf 138550948364346) (lf 14698111115) (lf 14698111115)) (node (lf 128107132035271) (lf 7674692312553558081592) (lf 128107132035271) (lf 128107132035271)) (lf 16846315699) (lf 3359103)) (node (node (lf 10847144912192639614982) (lf 801722103908155412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8043744303020015894674) (lf 115461874925636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846250203) (lf 100065222246416))) (node (node (node (lf 13490004101) (lf 116558702215196) (lf 13490004101) (lf 13490004101)) (node (lf 11363464596172608782356) (lf 7674737322161552801800) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 794719) (lf 3375385)) (node (node (lf 12013707411) (lf 837769590141796404) (lf 12013707411) (lf 12013707411)) (node (lf 138551150084252) (lf 8560136008302017871892) (lf 138551150084252) (lf 138551150084252)) (lf 16040960235) (lf 3293523)) (node (node (lf 103914654638229) (lf 13825343566) (lf 103914654638229) (lf 103914654638229)) (node (lf 1053962173196812426) (lf 8707800052675719594040) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 136355885498580) (lf 963877534184423468)) (node (node (lf 1400875) (lf 1004410481391730744) (lf 1400875) (lf 1400875)) (node (lf 134705007206611) (lf 127556905664586) (lf 134705007206611) (lf 134705007206611)) (lf 141304224719085) (lf 963849492611383312)))) (node (node (node (node (lf 1597575) (lf 426008) (lf 1597575) (lf 1597575)) (node (lf 11611234445) (lf 1004418179181199434) (lf 11611234445) (lf 11611234445)) (lf 1108007568553951430) (lf 2105595)) (node (node (lf 9887652997286160605188) (lf 94565516607532) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3825655833) (lf 8707610877302113878028) (lf 3825655833) (lf 3825655833)) (lf 942115) (lf 3195179)) (node (node (lf 116558702747780) (lf 16912449588) (lf 116558702747780) (lf 116558702747780)) (node (lf 116561454579844) (lf 9002839861568947552294) (lf 116561454579844) (lf 116561454579844)) (lf 15906717868) (lf 3162467)) (node (node (lf 1269911) (lf 16643981424) (lf 1269911) (lf 1269911)) (node (lf 62128917192721) (lf 8707755018878469062716) (lf 62128917192721) (lf 62128917192721)) (lf 66528306077753) (lf 774698303697911824))) (node (node (node (lf 1155205) (lf 917528) (lf 1155205) (lf 1155205)) (node (lf 15973269646) (lf 6936606350433440595976) (lf 15973269646) (lf 15973269646)) (lf 68725987057755) (lf 1056889)) (node (node (lf 1187983) (lf 7600959372857044434988) (lf 1187983) (lf 1187983)) (node (lf 103916399648939) (lf 8560136003903971360780) (lf 103916399648939) (lf 103916399648939)) (lf 6912794663) (lf 3391803)) (node (node (lf 10330428900450345582600) (lf 138550679928886) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 57729259987013) (lf 107763548586026) (lf 57729259987013) (lf 57729259987013)) (lf 7852679251) (lf 3342709)) (node (node (lf 794657) (lf 1135030259722092640) (lf 794657) (lf 794657)) (node (lf 102158438002440724053245970) (lf 8707854098070271393852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1153058410315186360) (lf 7600833256674315042832))) (node (node (node (lf 11208417415) (lf 9150359765465805717532) (lf 11208417415) (lf 11208417415)) (node (lf 133053122240658) (lf 9002839845076273135624) (lf 133053122240658) (lf 133053122240658)) (lf 139103053766813) (lf 3178761)) (node (node (lf 114909770817673) (lf 7896134299634698403884) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094074909) (lf 7231952420594004721684) (lf 4094074909) (lf 4094074909)) (lf 13282160193960349040712) (lf 3162439)) (node (node (lf 51129237020685) (lf 119860189937736) (lf 51129237020685) (lf 51129237020685)) (node (lf 114912455598217) (lf 8560136028093227171896) (lf 114912455598217) (lf 114912455598217)) (lf 68727597867093) (lf 3539327)) (node (node (lf 12282290311) (lf 1099000914557960212) (lf 12282290311) (lf 12282290311)) (node (lf 1744981) (lf 129755526299716) (lf 1744981) (lf 1744981)) (lf 68727732084797) (lf 109960827043856))) (node (node (node (lf 2885787659) (lf 10469900316) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 114358336749576) (lf 1499191) (lf 1499191)) (lf 1843423) (lf 3375389)) (node (node (lf 14161240211) (lf 1116992771199516724) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 107762072190996) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3424599)) (node (node (lf 121508719730829) (lf 123159530176596) (lf 121508719730829) (lf 121508719730829)) (node (lf 43435743043599) (lf 127555697705016) (lf 43435743043599) (lf 43435743043599)) (lf 8121147507) (lf 1597492)) (node (node (lf 11611234443) (lf 1099000916973879352) (lf 11611234443) (lf 11611234443)) (node (lf 134704470319253) (lf 127557308317776) (lf 134704470319253) (lf 134704470319253)) (lf 139104664527069) (lf 774704900767711256)))) (node (node (node (node (lf 873778601320824964) (lf 12214255640) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 130303739125901) (lf 1099000918181838922) (lf 130303739125901) (lf 130303739125901)) (lf 51133398278219) (lf 2056439)) (node (node (lf 86321394720901) (lf 100067101294636) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639541) (lf 6936804511016068513804) (lf 8120639541) (lf 8120639541)) (lf 1892547) (lf 3244337)) (node (node (lf 5838921751) (lf 123152819290164) (lf 5838921751) (lf 5838921751)) (node (lf 47834057990151) (lf 8707709970787567370278) (lf 47834057990151) (lf 47834057990151)) (lf 7584211051) (lf 3211625)) (node (node (lf 1826967) (lf 1117005965339525198) (lf 1826967) (lf 1826967)) (node (lf 123159329751240) (lf 114361826410556) (lf 123159329751240) (lf 123159329751240)) (lf 13872528070710259417144) (lf 954842291477086224))) (node (node (node (lf 1613957) (lf 116555749425176) (lf 1613957) (lf 1613957)) (node (lf 925713) (lf 6789068426640514777096) (lf 925713) (lf 925713)) (lf 68725718605853) (lf 17249050873)) (node (node (lf 1695887) (lf 900814490990870572) (lf 1695887) (lf 1695887)) (node (lf 1126003273486450842) (lf 108861046964236) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15638257831) (lf 3375425)) (node (node (lf 6107389979) (lf 109963645616186) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 9002839868166017318962) (lf 57729259986953) (lf 57729259986953)) (lf 7718199347) (lf 3449251)) (node (node (lf 319523) (lf 1004413776705437704) (lf 319523) (lf 319523)) (node (lf 118211795902611) (lf 108864805060676) (lf 118211795902611) (lf 118211795902611)) (lf 8389615675) (lf 9150359758868735950864))) (node (node (node (lf 1122313) (lf 85769423585308) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 103363220307976) (lf 64325255864371) (lf 64325255864371)) (lf 139103053717661) (lf 3326217)) (node (node (lf 936836693155233932) (lf 954857686519414828) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8389107741) (lf 101165002326036) (lf 8389107741) (lf 8389107741)) (lf 15638257865) (lf 3260747)) (node (node (lf 85837127663781805736280084) (lf 138551887888456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1044945627757707400) (lf 107764488110136) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 112434676557187077582389332) (lf 107213926793240)) (node (node (lf 12416508041) (lf 1004413778987139114) (lf 12416508041) (lf 12416508041)) (node (lf 64327135158341) (lf 111063962566726) (lf 64327135158341) (lf 64327135158341)) (lf 68726792364093) (lf 117657408552976))) (node (node (node (lf 5033517067) (lf 9150539909450900865052) (lf 5033517067) (lf 5033517067)) (node (lf 11437512781245968695318) (lf 115457848393736) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1843297) (lf 3522845)) (node (node (lf 46730922074131) (lf 102262098051124) (lf 46730922074131) (lf 46730922074131)) (node (lf 1614019) (lf 108861583835156) (lf 1614019) (lf 1614019)) (lf 15772246187) (lf 3490139)) (node (node (lf 8117414157133615939724) (lf 119861129461846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912858300615) (lf 9003002001051137835064) (lf 114912858300615) (lf 114912858300615)) (lf 7986667575) (lf 14362894422)) (node (node (lf 12550758539) (lf 1004423675799896124) (lf 12550758539) (lf 12550758539)) (node (lf 134704470204565) (lf 134154512400466) (lf 134704470204565) (lf 134704470204565)) (lf 9445872513900345131228) (lf 819749693805658136))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963864884028997656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251149) (lf 14966882372) (lf 3020251149) (lf 3020251149)) (lf 9003002017000365523092) (lf 9445872510601273245884)) (node (node (lf 11476885643) (lf 837764092583641132) (lf 11476885643) (lf 11476885643)) (node (lf 1107986675685277846) (lf 6936642381429482881036) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 9445746397716005126304) (lf 3162407)) (node (node (lf 83418980840614172431630340) (lf 13825065012) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11953940565910847266882) (lf 129752305074196) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 13429734148749317144620) (lf 3375457)) (node (node (lf 221199) (lf 123159932829786) (lf 221199) (lf 221199)) (node (lf 62127843434569) (lf 107764756545596) (lf 62127843434569) (lf 62127843434569)) (lf 16577880279) (lf 16644595832))) (node (node (node (lf 1409392645) (lf 109958679560216) (lf 1409392645) (lf 1409392645)) (node (lf 11476983951) (lf 15571083368) (lf 11476983951) (lf 11476983951)) (lf 9224371956933029675210) (lf 1958111)) (node (node (lf 702640716170477700) (lf 9150404810258172526636) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1531963) (lf 8560117989505461846028) (lf 1531963) (lf 1531963)) (lf 7852597349) (lf 3424565)) (node (node (lf 14429905047) (lf 900819988549009462) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489772093634) (lf 129753513033766) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 62129722695761) (lf 3309933)) (node (node (lf 270365) (lf 1117009263874408532) (lf 270365) (lf 270365)) (node (lf 123159329702032) (lf 115461338054716) (lf 123159329702032) (lf 123159329702032)) (lf 141303956283625) (lf 85771570872336))) (node (node (node (lf 2617368583) (lf 6862963500321660567580) (lf 2617368583) (lf 2617368583)) (node (lf 92487031319405306755432466) (lf 91268592222216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 12839492372788973043740) (lf 3187075)) (node (node (lf 44531361882121) (lf 117659287601196) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124077) (lf 91269397528596) (lf 4094124077) (lf 4094124077)) (lf 9076870068535266164902) (lf 3547567)) (node (node (lf 12550627475) (lf 123157785346106) (lf 12550627475) (lf 12550627475)) (node (lf 12101532530700077023240) (lf 9002947954557074407474) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16577880275) (lf 3391869)) (node (node (lf 1368103) (lf 14966423564) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 8560226106682844512324) (lf 133605092909203) (lf 133605092909203)) (lf 16980598971) (lf 9664102416))) (node (node (node (lf 9731907719) (lf 837755300114546716) (lf 9731907719) (lf 9731907719)) (node (lf 64325524332597) (lf 7674728314962298044424) (lf 64325524332597) (lf 64325524332597)) (lf 1135028616763703452) (lf 3277077)) (node (node (lf 5570453523) (lf 9150593961442522431532) (lf 5570453523) (lf 5570453523)) (node (lf 139100905906333) (lf 7231970434992514236436) (lf 139100905906333) (lf 139100905906333)) (lf 7315742763) (lf 3162451)) (node (node (lf 103914386186381) (lf 117661569302606) (lf 103914386186381) (lf 103914386186381)) (node (lf 1053962173398212802) (lf 111063023042616) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 139104664576213) (lf 900827139401121836)) (node (node (lf 1908873) (lf 14966734898) (lf 1908873) (lf 1908873)) (node (lf 64327672045589) (lf 127556637229126) (lf 64327672045589) (lf 64327672045589)) (lf 139105067245757) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 100059182432280) (lf 1597573) (lf 1597573)) (node (lf 7315365933) (lf 1004413780866187334) (lf 7315365933) (lf 7315365933)) (lf 47834326425623) (lf 1007735)) (node (node (lf 9887652990688889487364) (lf 954857684640104492) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825655861) (lf 8559955859918876213260) (lf 3825655861) (lf 3825655861)) (lf 942181) (lf 3309863)) (node (node (lf 85771907383428) (lf 15033172020) (lf 85771907383428) (lf 85771907383428)) (node (lf 11953940565910645915652) (lf 6936804525309719674918) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104127639725) (lf 3490145)) (node (node (lf 1319063) (lf 15033303136) (lf 1319063) (lf 1319063)) (node (lf 62128917192777) (lf 7674737350748855124028) (lf 62128917192777) (lf 62128917192777)) (lf 16577650871) (lf 136352529055856))) (node (node (node (lf 1122437) (lf 14362001432) (lf 1122437) (lf 1122437)) (node (lf 11409866894) (lf 5460866824533992112136) (lf 11409866894) (lf 11409866894)) (lf 9224371956382669815962) (lf 1056893)) (node (node (lf 5301739535) (lf 9150422824656682041388) (lf 5301739535) (lf 5301739535)) (node (lf 11585104750433446281258) (lf 7305757406889440149516) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 7852564549) (lf 3506487)) (node (node (lf 10330428900450345598996) (lf 123157516910646) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489704943750) (lf 9002839863767970807850) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 111225898279995991999184976) (lf 3482023)) (node (node (lf 6509830169) (lf 1008926170815397978) (lf 6509830169) (lf 6509830169)) (node (lf 50033483997203) (lf 129754989428796) (lf 50033483997203) (lf 50033483997203)) (lf 9445854497302812360888) (lf 6862963493724590800912))) (node (node (node (lf 13355786375) (lf 7822194192156302082076) (lf 13355786375) (lf 13355786375)) (node (lf 133603213598867) (lf 6936804508817045258248) (lf 133603213598867) (lf 133603213598867)) (lf 123709890977949) (lf 3318163)) (node (node (lf 114908697059465) (lf 136350985551916) (lf 114908697059465) (lf 114908697059465)) (node (lf 68723570860085) (lf 6789203541226405904404) (lf 68723570860085) (lf 68723570860085)) (lf 66527500738633) (lf 3260741)) (node (node (lf 14698373275) (lf 9298113878533520130106) (lf 14698373275) (lf 14698373275)) (node (lf 114912455614601) (lf 7748479288848530505784) (lf 114912455614601) (lf 114912455614601)) (lf 16309182643) (lf 3383707)) (node (node (lf 1499303) (lf 14966489108) (lf 1499303) (lf 1499303)) (node (lf 8929188018558074372242) (lf 8117513256112264724548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16846250171) (lf 9150404794865009737744))) (node (node (node (lf 13490069641) (lf 117658213859356) (lf 13490069641) (lf 13490069641)) (node (lf 11363716799950966136882) (lf 108860778528776) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 778331) (lf 3424537)) (node (node (lf 14161191059) (lf 900819985864507444) (lf 14161191059) (lf 14161191059)) (node (lf 499769) (lf 9002857866071852417044) (lf 499769) (lf 499769)) (lf 16846266603) (lf 3342675)) (node (node (lf 121506840682645) (lf 138552290541646) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478159274122) (lf 9002947957855609290808) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 138554908754132) (lf 1008913530458210348)) (node (node (lf 10994736873683535806474) (lf 1004413779926663224) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510330785941) (lf 129755928952906) (lf 121510330785941) (lf 121510330785941)) (lf 141304224653533) (lf 981863891120898064)))) (node (node (node (node (lf 1204363) (lf 7516618776) (lf 1204363) (lf 1204363)) (node (lf 15906218155) (lf 14966931530) (lf 15906218155) (lf 15906218155)) (lf 1108007568553951382) (lf 2105591)) (node (node (lf 86321394720907) (lf 1135001672419278892) (lf 86321394720907) (lf 86321394720907)) (node (lf 8120639543) (lf 6789167508031340363788) (lf 8120639543) (lf 8120639543)) (lf 106994141370981130044981282) (lf 3244331)) (node (node (lf 1237015) (lf 116555749425204) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 7231970444888118886438) (lf 1630279) (lf 1630279)) (lf 138554371817644) (lf 3309923)) (node (node (lf 1269903) (lf 16912449648) (lf 1269903) (lf 1269903)) (node (lf 114912858284177) (lf 7674755365147364638780) (lf 114912858284177) (lf 114912858284177)) (lf 113643749955258445950943288) (lf 79168327057424))) (node (node (node (lf 13221601413) (lf 16643981336) (lf 13221601413) (lf 13221601413)) (node (lf 368657) (lf 7674476113383164837896) (lf 368657) (lf 368657)) (lf 53332555816989) (lf 8657969249)) (node (node (lf 13892722831) (lf 7822320301741961707564) (lf 13892722831) (lf 13892722831)) (node (lf 103916399583387) (lf 7674728317161321299980) (lf 103916399583387) (lf 103916399583387)) (lf 16040927463) (lf 3440955)) (node (node (lf 1269787) (lf 954863184077553718) (lf 1269787) (lf 1269787)) (node (lf 40136939708425) (lf 108863060230186) (lf 40136939708425) (lf 40136939708425)) (lf 7852679219) (lf 3252619)) (node (node (lf 10805813393) (lf 1135043453861691504) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020455122562727954) (lf 9003002003250161090620) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1153058410180968632) (lf 7822194185559232315408))) (node (node (node (lf 13355901063) (lf 837755296490618908) (lf 13355901063) (lf 13355901063)) (node (lf 133053390676114) (lf 7231970428395444469768) (lf 133053390676114) (lf 133053390676114)) (lf 139103322218709) (lf 3211529)) (node (node (lf 720655664502898824) (lf 8265069181109560524844) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8389107765) (lf 7453313349478921994260) (lf 8389107765) (lf 8389107765)) (lf 13282196222757368004680) (lf 3293511)) (node (node (lf 51131384569877) (lf 123158724870216) (lf 51131384569877) (lf 51131384569877)) (node (lf 128106595131529) (lf 8707709980683172020280) (lf 128106595131529) (lf 128106595131529)) (lf 68727597867061) (lf 774698305241579536)) (node (node (lf 1515687) (lf 1004413778718703654) (lf 1515687) (lf 1515687)) (node (lf 51132995625029) (lf 134153572876356) (lf 51132995625029) (lf 51132995625029)) (lf 68727329366109) (lf 900799097828081680))) (node (node (node (lf 5033271307) (lf 136349911810076) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 8560226073697495678984) (lf 31339772796967) (lf 31339772796967)) (lf 1827035) (lf 3391773)) (node (node (lf 14161436819) (lf 900822184887795764) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 8117450179329202356244) (lf 581699) (lf 581699)) (lf 16040943787) (lf 3539287)) (node (node (lf 6936696433977169445004) (lf 14227996756) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 100949364644900102929465414) (lf 129754720993336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121147495) (lf 13423370312)) (node (node (lf 15772000427) (lf 1004413780195098684) (lf 15772000427) (lf 15772000427)) (node (lf 134705007206597) (lf 129756331606096) (lf 134705007206597) (lf 134705007206597)) (lf 139104664527037) (lf 10469212184)))) (node (node (node (node (lf 1089541) (lf 100063074762776) (lf 1089541) (lf 1089541)) (node (lf 12684992653) (lf 14966980688) (lf 12684992653) (lf 12684992653)) (lf 67626206978131) (lf 2056431)) (node (node (lf 95117487743109) (lf 7600878308063751618604) (lf 95117487743109) (lf 95117487743109)) (node (lf 66524279119897) (lf 7231952416195958210572) (lf 66524279119897) (lf 66524279119897)) (lf 1990891) (lf 3162419)) (node (node (lf 12282159251) (lf 138546787516468) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 107763280150566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211023) (lf 3309929)) (node (node (lf 1826959) (lf 1135020364117442638) (lf 1826959) (lf 1826959)) (node (lf 1008921229322158224) (lf 8117504244514963456060) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 13872528070710125199416) (lf 79172353589264))) (node (node (node (lf 1105927) (lf 119854284357656) (lf 1105927) (lf 1105927)) (node (lf 167133283975184) (lf 6936642379230459625480) (lf 167133283975184) (lf 167133283975184)) (lf 68725987057749) (lf 17249050849)) (node (node (lf 1187857) (lf 9150485875051465343020) (lf 1187857) (lf 1187857)) (node (lf 1126003273486385306) (lf 8707800028486463782924) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16040911047) (lf 3408193)) (node (node (lf 10537361555) (lf 9298059835337991585850) (lf 10537361555) (lf 10537361555)) (node (lf 57729796874309) (lf 7674692309255023198258) (lf 57729796874309) (lf 57729796874309)) (lf 16577896691) (lf 3506553)) (node (node (lf 352291) (lf 14966390792) (lf 352291) (lf 352291)) (node (lf 133605361361107) (lf 8560181070686570725444) (lf 133605361361107) (lf 133605361361107)) (lf 8255135803) (lf 9297933711458680799248))) (node (node (node (lf 40133852209159) (lf 1134992876326256668) (lf 40133852209159) (lf 40133852209159)) (node (lf 33538661834773) (lf 8117414143935113560072) (lf 33538661834773) (lf 33538661834773)) (lf 1135030266232520916) (lf 3178765)) (node (node (lf 936836693155233928) (lf 9150539918246993887276) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570810909) (lf 8117396136133673811988) (lf 68723570810909) (lf 68723570810909)) (lf 16712016073) (lf 3293515)) (node (node (lf 85837127663781805736280076) (lf 8265096218100487585864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1044949476249731208) (lf 9002893914660080746552) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 112434528969722038816768052) (lf 1597464)) (node (node (lf 15637880999) (lf 14966669354) (lf 15637880999) (lf 15637880999)) (node (lf 46734814781461) (lf 114362497499206) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658419772) (lf 119856431841296))) (node (node (node (lf 10403029131) (lf 9298113862040845713436) (lf 10403029131) (lf 10403029131)) (node (lf 11437512781245968597014) (lf 127552476479496) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 12987084341976450695200) (lf 3359007)) (node (node (lf 29139004497941) (lf 1135009369000722484) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630403) (lf 115458653700116) (lf 1630403) (lf 1630403)) (lf 9224444023324234301610) (lf 3539291)) (node (node (lf 8117414155484147122316) (lf 123159664394326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405666967751) (lf 8707908139066776682552) (lf 131405666967751) (lf 131405666967751)) (lf 16712130803) (lf 14630469667)) (node (node (lf 15772115115) (lf 1062972120223285308) (lf 15772115115) (lf 15772115115)) (node (lf 1098999269653364932) (lf 9003002015344788996178) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345131196) (lf 900814488306286616))))))
set_option maxRecDepth 524288 in
private def p19395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4437e46718e2219c2003c6bb000d199635d86648cbb1aec32e464d8e0a1932331c7050cc51bb638286ec8e5b1cbc39646a78e7a1a9a37ac73d0de91b6639e86d88e631d243a346f98e921be235ac7490d691a963a486a48e2b1d3c38a46518e9e1942378c74f0de11b8e3a786e28d671d3c35946a98e9e1aa2395c72b0e611c0e39587028e031cdc380469d8e6e1a7224bc743092d19163a186448dcf1d0c37346138eaa184a38cc7510c251c5e3a986128e2b1d3430944978e2a125a342c719092d1a0e38b849683171a0c0c546818d0a062a33fc6810315194633f818a800f1944003464d8c9a001a322c645000d00ee01d83f9062910862378420882311c4208441388e2104a1bbc47306ed0dee239837a86cb0be41b2436185f20d821dbc2fb076d11fe236847e829b11dc0a64cb7836a32da08ac4770229302617e8c08995b0bf46564c8d89d6323263ac30118e931ee2a78c7a98cf0c046334c4185ea310262ec1b918b931ae1808c6a86430bdc1904c5985fa316261bc2fd186d319623b8c6498431154610431385fa0c4a213c477084d0c5617e831486230bf4188436f86020dba1b4c30106d10d9e1808366870311ec1c043cb86060f2a1e9c30307a50f3618183cc865b0bfc196441b88f2106a20cc4790831105e23c8416865f0bfc197432b85fe0caa193c2ff064d0ca617f832886d70c041b5436d86020db21e8c30307a1105623c8414890b11d4242442f88ee10ba215c477085510a623b8428885b11dc216448788ea121a65ec2ff1979130e18184c2987b11e461e46df80761b7a663c12f198b1c2c337c73d0cdd330e015830c8d5b1cf43564cc18abe0c343688732997f038c642414d829a045265ec059098a0cba65dc0bb0172007265ccc6f17fd0c3617a830c996f11b431d847e979b115c2424aff95fe0f841ee8af495ff2bfc1f48bcc879f0c0c1e74cb5834e0b2409c815c979f0f845e7467d8d8e19f2659c13d0b7e0eac210448388da120a658c70b0e771cf439d4bff88da06a4220847e97b32c2c5ec83df17fd321617a802b020e321418643cf8a9e0f3a657c141013605da1e7c0f7079d1a6e35d869a995b00f418a44c388ee11e41e544c1898613043144cab83e60aea122c1c1048932a62e382bc994f0c0c1e7471f8e3e196e382865a994b171c15f4ca38c56155c2f040dd836e028406e44d78952135a650c231193f148c29084a286130bd418441f1837e01d40f84c9d993a2f4c19e8bbc8d27082c3494c9d86860cdc5f34c9b954a04ac5464c99868612a418648f58dd6197a40cc0c9019628ca407c821101e0a5415088f4901f208440c8297101d325e01c810e992b187430a85b4992726244cb8435131d32462a085450581323e0148c88991b06fc03e81f09917087c6434c89895a0c3a349c4ad09ce0bd40df8075005207c4349830e8da31c1436846698e0a19a2643c03503893216369866b8d7619aa641c10502b9015631782f080a3028404d805500a20072640c5c10c7a18a2636c1bb18d91a7e3a1869e98ff232c281899298fb128c2b1851098f703dc1e946578cae1b2a55bc02500422ada63cc025061531de17f8053017a0cba63ac08306d131ce23c8c25003a04fc0d04c71872a0e243ec4c6f8e1219de3a486768b83170c2e084a298db02d406f4c6b81060daa634c5c508aa180a633c08306d931962e483bf0855318e22a82e70c09036e05a80da98c31b0c387c7110e1d317e2df813d0561317623a84590909316e23b85d10c51316601d831298af15a430047458a9e03dc12a41818a7e128c2c0856c82ff05fc0c681808213098c1f480e302110c8625a80490641195e3a2865698ab00cc08745b7837a12cc02181ca8b6716dc30b85b298a71bc43a7866c8bf717ec28c4c51892e1c843a18714989f01f40f74c4d89ca141a625c30b0a16312636687258e6e1c92622c5d90ac11a4e62286928c97192c3988560988f163c09382868db71b6c622c7430d91310e2948506988312bc01583e9061d30fe1f080e5021130f62c78127082d199e395866698771b6c3a1865e987316842d38628986f00dc1894c35823615e4099859d186719c4388873e986306440c782350c460a22617c1190af609fc2ce86a90e9e1ce208ac5c50855044608a800d02211c6e04080a4891311d4244450d86021c6a284c50d091a1422616c687021d1c76272850a8e3713f4044836a8d23173c15d468781d603a40d046078e361a1a02ac16302d6026c0d080e900a9181630286150c0d0156053801d02c605ac02a46538ca61a4236bc7050dad1b563a186da8c8f191c36a471b8e861c6a36fc2fd0dbd1bae3a186928d47192c37546498c921c72350c64b0d451a2634487450d4130ae327869898531d1434446df87fa0c52327c64f0dbd309e3a186868d2f1cdc34b4c258242049400e4c238246047c00e4c218b8a05142154c1f81da095260ec06700d6007260dc1f50465208614e828f0536208260ccb5d07ae2dc25bfc52d0a562dfa5d2c0ed0a8a09525a3c18f032a05f259fcb3f168e2cec1308b6e968f099c12c8b46967f2cfc5a6825d1749305e0c8819702f9305619a834314dd304e0a182bc982314ac2968bb89817302c6068c0f92ae0e543ea4c0d871e0e1c4b54c0b931e1f8c1c8895880ab01540d04c09806e0c52603c1b505e1) (ReplayFast.packedGroup 6 0x37fe173860299f333e42f04dfd866211e423d8a27137e0d0c19e8a0714220ca400483129bf703bc1e94df988f211dc6f94df781da325a261c543098537d60bb84609be703bc1e64df1860631ea6f7c2211a1537b623b847b09e313c41b34deb809e0ca26f4c5d1029e0afa6e5c4e5095a372a29dc53b0b7a070269bcd3709a9379e02481ca9b8f01dc6e3466789760caa330c6670cc1109e1d48431084e379620e89729bc713cc28a4de189e20daa6efc4fd06d937762938506988b01dc047473388be11a40a2842e848f01dc2728246863f12c419e8045063d19a61358c4502a61ccc3348c3e9bb712cc6ad4dd987320caa6b5c58f1ad51a760fc814b057108fe0e5823f0d3a1a2a6ebc63505e201e42cc4dd581ce14f41db40798d8a1d02023c1bd00f2011c0034dd3883a0eda6e8c6530da5373e61381ca9b9b139c28340a7801a005c0534dcb861e37266248506988b0f8429a8c449b8f10741b24dc5868a12c402284d500c60e3418f4dc3812610f438e471f80c61c7c26a4dc18a5a13526dfc4b109a936f6012830d0cae018a342c4eb0d0a32326ddc0250da61b2c32e864900ca0a6426b4db9893214426dbc49f0a2130ce619812e997f0fa465f4db5893e15aa6d9c54301de0fd46534db18012004c0894daf808a04ac0324dad80ea023a6d5c4e7092d333600683148d5f33343574799852e1e626d4c07d09d60d92604c3f7181100c601883129b4f0a544534da5894a310a6d1c223190d23fe16488fe9b4301d40494d9f802e044a42fc8570596217a6cec3f51b3703bc08948ef91de0a54409435780620d5c1894d9980620c526cbc2d700a936562de871491ef0b5c16588f69b270b2c08e857d04860a3c13e80551b231aa435e454d89360cac20dc3c7083515262a685489b1f15ec121829304f5306e00e8cbb183536362b38c9e9b1708cc11a81f703a6128a6c4c4f30a21361e0a785d10855361632085b09b0702c4059801c9b0311643208c4a9aff0b8c6524d7d8b1a0a2a6bdc57d023a09fa6bcc11b0af210426bbc389100535d621a898a9ae7120c6b786b10e2535c6612841898df06a409d843718de11fa07ac29901e935be14c81190af609fa63fcc7f131d35b62de851f0e2935ae093841a9ad315e42cc4d678232046c45140f582323582078c0f501e206826b2c3c108c9358e08c811b125535863198cf7835e33da6afc1ad05ae18bc14d82f09abb050c0d04d4782860afa68cc11d1a8d05b60b686869a2b0b9468a467f932a0e3c4ad4679827610ec641467582863462328c11d0afa062c357827c83ab02ec0ea823481870ee420b40c182720694061815b0182031433f866f0259030e33c86750cde1944061812c9ab335640a482509ab7010c0e64d498a4a35226acc74504a615342154d57805a01c26aac623046904fe09f810b02f1317e1218c5e8c2704743094d5381da09426a8c1270831184e238857d048609f435886129a9f074411a4d4d997608d26a5c51b19a1352605e82349a8f15f413e4d458026043a6a1c6170c3234fa6a0c1c703da08c269ec1cf046208bc3118d3c9a7f073c11a8d3d83360a225e6c0bd179934ee33286d29a73193434c4d378c921b2a69ac05d1a67071c698c4c903d501a60bf8c1702fa036401680691a2d34be2e781fb057d34b65d88ae907d22e1a695c19701bd34a607681129a4f127c2b6424983f20922692c02f0389348e33d86c29a43187c66e4d1f8de21c1c24142498492007268ec1d9045d332631f8cc89a3704fc0a08c1c9a3307cc6524c73813a31ca67ec13919f9345e09f8141003933f61688cfc9a2b050c6524d13827e042c0bd4cc58906331409a4d118c2e18743014d0f8cca1ca2686c5cb057a15262a486289a1700e40e24d038286340a684c0290125341e2e782be9a0b07cc66e81971949340e0f98cdd1a03187c15f4cff827233f62de82b299f706d431d848299f31cc435f4cd1815a061c6684cf78906331409947238c921c8a67ac22f046a14841004cf3889a1212678c1f709fd33be035809f01b533b61788c4f026533ae611828899d3027c04c801c99cf0c642be811d08253396006825499c700cc0534ce18b96051c12782c099bf02d466ec1f304651d2e337812e8cfb19f43a54cdb827a16fc1594cd9816a037266bc1b90911108e2dd842299ab053c2e8842c99a704040ae4cd1856607b41194ccf8d8633363878482999702d41194cc988b6312a637cc6f02bd330663083629967147c18c837a9933012432286c8991306ec2424c798736315e0dd8488989f19c43614c4b83721212617c319068d2f3629282328d3716ec21046858d361a123aac11b025d1d4e32686828e2f062c38b4751895e33023a7c44308fd1c6e38d80a50e9b02e4117474981ee153c12b4747811a036a028c03300a11d0e17a8c4a8e7b0a64617473788ea2f32397c46f19651c460128c988e0b0bd464446fd85ea31e2363c4eb189d04260158108890318f462b41ef837e07ba1b1c46d090107360de81cc839306f40e441cb837a072a123c2f906c507060e0824686170bd4185430785ea0c1a187c2f5061d0ed617d83b4863f0bdc18f43b385f60eca211c46f08450de623983788d031b1c34046c58d8e1b1235cc6c70d711ac636386b08ce71b1c339418b8e22062a33dc7110cf51b9638886e48d77)) (q (ReplayFast.packedGroup 6 0xc32323c4f304650c5e1ce8a1e861b17dc18b84c906ba281c34c8645095200ac18686cb0c921b4c32e86c90c8e00ac34c84a90bee26fc3408dc5143d1a663f78699140e0fa4515469992a20f5434c49518fde0f7c503491f83b2276243ec0231b5d1fbe1ea8cac8fdb0f7c187478b984e19523aac1bf040a1b1a38bc627033e08d2382c3d71bc91bfe1fa8df88d0b11dc23d808306dd130e4e783f98986368c1fc84c302e211d423b846107f2130c1fd861b02e2188423a8477191617fc2324645866a281a053c0a7192d130e06389c687ff06fc2528daa87f3031c310861b09860fe43018c8b138d0fe632284c3018e189c0cf83f90d0a0ffc68546858c4e067c4e489cb0bba27146858663842608ca1fcc6450986031c51386210332342c33183f9139228b410f82150a5227f415f8951058a247a331c627033e11dc4d8852913960ffe10a823287f3080c23c84770dfe14a44e583f9043e08541b989ff13c2286c33181bf05f20c0c63d8e0f07fe27a45058531055212a434246ff88ea11dc64946fb85361b760978693989e0bc2331ca1b083a288a322c9d10986274c06389c3144e188430d847508ee321c10f86030a52324a261c0c71b46271a1f6c3ed0985164e25984b10bed0fe623c847b096612c4322410f802e043a063c0c71c160e7e313819f04650bee076810e818f031c4e782fb00520e7a17dc2fb07f228a2213c1d304690fe64e78d0b0c4e067c10b8232873f00ec50342fb939e031c51382fb073e0f541fc83fb143a283429482111b950e7e1cf84e500ee12941088c430e4e198c2138092873f117c046819f08f2064c23b8a15143a14a42c989f705de27bc0f180d7137a031434942fb944e129406389cf08be1b7410886fb142a0e7c17d8535007214a418a8a0307ba2374187878b0d921b3424b872509ce14244ee85d9042627da37dca27094a139437d86650e52310a37dc07708ea11dc049815108c11b7637d82110db91bee2728a168dbb031c4e783f907aa289c252845f0dba285450182fb0a52372464746dd818e273c1fc83d5144e1bfc50346b982a2174c23146a386861bf2349c7e90fde0eac3f64645942632f44ed459382e611d423b83fb0e2d15761a18dba8a0b13cc100445f87de37e2213c15102210b9669d830a83e311d423b83f708be1412063c0c7139d036643b84371321031e0f88a2505ca285c0638e0f0c3618942d68477144210744c540c7944a07c41728a171c1e289c23c8477076228ac2c98a21083a109c06c80c712fa157424140c788ee11ec4b48371070a284406389548abb11dc06c828d0e1619bc3aa883081b306bc41840c7811a067c0c9847706960d244df8a1f01b2031c3ef442788ea11dc4c343b1945616544f9439f88f211ec25984b113ae32f4507431f87620c7432242e5940e18940f8861b0b5a2894513847508f612a4014855d061e1b243238a2b05ca16544f9831f03c626fc02184271bfa36f405f80c7073e287a213c9bf144e12a4198842706bd0c7e513847908f6276465e831f03ba0d7218fc5f713b2285c0ee89bf063e0dc450f8681808a0cd4254847508f60e7c05f8dbc8bef11e423d89d9197a28422aec3e314550b961728a2a87ff11e423b8dfa85cb00a425486210c3611d423b83e3061e1b3c39585f707fe268c4d28435086e15744d4887d0a6214dc29a860105ca33344f245f787c612a423c847701de0f4c298855d0bae176c68589fb044228a2213c47508f636f405f83a283e307c44e786df144a17dc3108693084e1a6221dc47508ee10ec340469989862882213c3d7084d1a4e261808d0c4211d40c9819908ee281420e8427130e10fc220898d10e205f41738d0a8bef130c0468a151432280c1eb8693143611d40c9819908ee25cc4ba8435086e25ec2fb886c8d27130c50a8a1914060f5c310861b08ea11dc28086fb12e625d44628435086e25ec6ff886c8bef17dc0be46818882261a0f8c1f1139d13ae20e8dd483e30f5451383fd07ea1a044ef84eb1452082c27386a319fe0a9c0f886930d3228145018a090c9e371a351c4e7094a0fd41fe83d50e0a285c35c8a05083a371c36e86a31baa278a35cc029061e1b2436986cd0daa199439286b88e0b082c50c8a0900521bfe2948dca89d7289451383d507fa0fd434089df142e18840cc84eb0e0a281420e8dc70dba1a8c6ea89e30dfe33fa382c4eb095200a418786c90dd61b546e3870519fe27946858def040627e41548c8c99ff1514666c0ed04ad1c1631081990dff37bc15f468187fa0f543408a29140e289417a8c8f0d9a1c9436986650d921b540148a27094a285c35cc07709ca0d9435c86fb8406342a35cc0771b851a0610b8d0a8abf368469d870486e711dc23d8c7485a306bc16883728a0b302423a8193033211dc36f8df488bf17e422f42d18c6e18b428240478a6e19ac25782f504c6042407185610abe068c09d853b0382091421e842105a2046437d86ff0d5a1ae43408d6f008e33fa1b0c4e5083a0d821e6cccd0799384e1f884c2869711e423d834a9c23243c42c843712190d2e027834b065100c61aa80309c1f0fcc6fc4e0d84420712705c47708f6382604484fd06dd1c5e2fc8462881f151412b4373881e10341ba83730e2d381e23c84771be1381621b88309c070a2c1524e0188f211dc4be84351309) (q (ReplayFast.packedGroup 6 0x362e31b84829adf113421646af8d5e35ea44cc885058a22626a8c88505aa21126a7c2d514053276452889f0712280a5f0cc9d17c133162688cc497932f2453c452f8c6e14bc2414ccf8712230a1bdc4830e161c1c35686e306f6333c46c4a7f94fe14a454046938c7633da098c1ad01fe0b5434981309a7703cc0d04d1f8c6e0e3c67b4d0385360a544424b7d871203d22eec5dd0bb22df267fcbdf066e2f121c3ccff070e0e3c29288d699ff22ec54dc3890a4a22d20a7c14f028e0f4254cc127051128c65188a99067a2a6a676c6eb0dd1333e6b7889e998b18c439e4be3802601c23dac23d0f692f265e4833717c5330e25a8de68f5b08f43d6478b8f1616da659c1a705ba0152536c0d714da036a647c6f90d7d060e5408bd5066e2fa209ac0ff025904c609a8183026131ee0c2815c98ef32f463b822e8f9f051c60e47c18c6a310a3ccc7cf0f320a6414f87c08f9f1f3c48982910f413186630891311e60a6440b4c6198c20a7c149881e98c324ec148884096d72dfc5b6852916d5310e0d68cec984301240e547d784721f5a60ac2370fe1301e0a782c0810302e40404607896616dc30384d4943318d40d68a1897ef08dc3f149e98c3e18644f44be194fe30545344087832e021c11747cb846e1f2a3ebc2370fad2f1e0d7857b023218cc241870b177f19bc356873b177d272e01189ca977f1a0409782630b312eee292839c94ef2fd42948bf6856f149415b4a71836e0e7406f4273820615641394a6d83760e72535c6190c4616d2533c62b0aae1662532c1ad070a27ba516c633144706bc24146d7872e037a1bfc1cf05490ade25f8327002202ec24a8cf5056e08ba190c68f0dae0c820b3c525074102ae1bf8059065501fe03f81670155287611e87b094370a8445f4a199ade364417848f591ea36b2043c2b7010e33d250ac1ad13dd284e36282f0941f05cc0884081810208ba505c1b70376214a504ccc70905281618c84128f2b08f43ca4a03836a27ba3d5c23d0f5527fe11e87b693fb066c06b42b5816a1c3406f8201056a063c70149fb996e318437749ef8c76333c37749e988ae17f24f2c52507451ef611e87bc93c711641d147bf847a1efa4f0c6190c4616b24eec1cf0511213e081884e8dfb02d406b4095847a1eca048c57b0b39000604a80010121195e01280630cae1bf2396ccb109051c3605a822e8a5f1c34396852e9163155c4ca4897912e0b5c16288b093b702d40db80de93af020405449d3831a065c06b4897912e0b2c44349d1804a0d0c4e5c0430b6e1e2c03149c9836e05da4e2c11b19ed270e2488da4809f013c19549bd8d3e07024d8cd37061526a60db80d68253038c09449a5993e362a328c4710ca1268e0d78cc492ab02ec6a74743895a1d0a1d9c3d707651fb601587ec8cd312ac3344951894a377248fc029061d01ce25480728e3b12b438e47ef85c2340a3ddc38719651dfe319873c8dd3082c374441b8b0e106a33ac2e30ce91cde31f87368e230bd4647470185ea1c42363c1bf0d8d1bbe31d8c0687f303ec1fc46ed88ee3082351c4a90d451ba603a84e703dd1b862198cb680d306dc03446858b1e3542341c4b7097218a2340c57b04f9193e0f98de8828b0514215449d893a13822a6c54d06820cec5de454d94de0ccc534453d832a063c0bc4539802604842a644eb89ea0dba25fc4bf065512563118479024a10641c9c05303410e461c98391071e1f8a1c9c7e10726263a247c539091e13ac19e8494891f14e42478a67067229aa29cc53d09d614e424a453d891e299229cc4eb068a2eea24ac495178d13ae1a084ea839712cc0e544eb86860cdc5f04495868a0cec5df448f891e29dc19a8a6c891f0cfc1998a70879b11ec05b81a0876f06b409741b1834e06c40d687928767107427584470e021ba21bac24304e10db627e808908aa0db21b0c0af071a147c1bd42018102080218fc6190c3e17f2186c63d0b590b4611c823d0f750a063198d68848b0dc44b6415588f211dc51283eb079904a629b8244818f18cc0d78d1f1af101ce19a8cc2800f17dc17b8193033211dc23d84c9061a384c00389c71442031c01380fb03e205e45128155006e04a450b8e0b06d237b44ef8073145206fc105809310e221ac18f865e82531074438407b88f211dc21b897c806f11e44374007861a00dc18a830d181228941b98a171c26288420e89d90bee0f541fe89cf01ca30dc1b08331143e00c44df8023000e123c1db86ef03ae19746d789f2800f0c342fb8c09144a0dcc50b8e131442107414082f70b2611dc003853909d21dfc3414007861a0ff44e785f7181228947098a21050227642c980071b4628a2003c72706e6285c20e82f708ee1a043bf86830a7a0dcc50b80e5083a0bdc23a847908d611dc23d836112fa261c4b48a1f02520c7401886e1137e20c401182d100f6001a1b0c47708f60d82140c30d1c2628841fe89cf01ca0f546048a2506e6285c20e89d90bee11dc23d86ed0c9e1a1427583b3092612540948a29186e0cc41408a1f06c30dc44b442818cb60dcc50b803705ee00c44df804500461934031807300fa02fc4ef821d015104a64f38373142e1074235847706c20d941b8837500f6287c01889bf106204a4095865113e60a04496468581ca374a186c4c9061a130a340c4e309ca1a1450b430d923e) (ReplayFast.packedGroup 6 0x38bc3fd82d50fe90106020806d013a0c7415a8383070e01bc1bbcc8701b50ad66b381af0c6e362c38586ad056a226c45c82951a322824501825f11110ad6356866f09be0ddc64f8d031ace06bc30f8a0914060b0c15a89e0892f0b0c07d88851aa222640818d5f036e050c0bd88a108ba22a21bbcd670eda1d9414a8a03076e346412f8762863b01b46b387ad063a0a443d5431d835e14943da83891b161c2c3568637141208f450187b91a32097c3d541258776038e20b8415024a0caa04ec04100da0c7429280e3199e0272071c5250f6a0e24071431d851a388c14a889a813b06bc6c587130d8a18dc2908523013a0464504831d0ece280c25182c31112187c30c8d5f01fe040c4608849116e0d462b18dd2863b187c30c862309be16b450182c302ae128c15ac5450ac6159444b8c13109d055e18182ff0829027644d8a0300de0272071c06d035e18dc29085230c32188c50e87ad09be388c08c828d0b5a28243d5810313fe1594063c23d0eb101b629085230c46073c151828500da1d9c54d88890536128c12588ab058a280a036c4df03d601b40e24041835e18dc29282b509d20d446b38041070614b41c4859f0f6a236444f805d016a024406f873f0e8206dc38786710d8a213465b812f02ae1bba020c351056a359c27481af0c6e11b429085230a4a146c6c58a090e161c1c35680c70f7a238c4538771047a280c2be8d190a620104253871501c60aac4de8654818f0d440d78d8b0e161cec15a8d670c6e13a467b85210a46149428d80c7017e010432a8a03184e0c746c885b701210c760d78765113e228c71584a2818f06bc6c5870b0e761ab437a87070c6e13a4504846d0f5a0c746c8857b178e024434080c71ad223542098715099a308407185350d1a1cac350853b0ac10d4615a837706a218dc291889b1536138445f8d9101ea071c02e81ea86a3146c29282b508160c7405a837709d218dc29085230c4601bc24b83830a5a0e2406f88d9113e1dac0db8d61023221340e38bff03d60d4446944e98542369a24bc1af0a36149415a840b063a18dc24b88a71406046450484cb9226129e07d82c305ae0b14422810311d622bc0db814302f6117446f4497835e362c385873b0a36149415a840b063a01bc1bb8637142a02746c88d330821027616180b50c3e189c3b28d51113206dc6ae8d4703fa035c04e8c24863b1ef43d6829906390dde15a82a486c3272c048431d835e18dc23687bd0f6a1eb42bd8b7d071204646c58d9114121c2c38381bd0642010c011873b0dc61c541b0837700c602442cc853309d21d5c32a84cd0996125a15ac1af0c6e148429185250a36188c0e782b50ece22d450d8a9b047a22fc50a84a31bda14c4385873b063a38a445c431d824e0a2c1258889058a22aa15ac1cf0c460ad469e8a99186208ac18e806f10a90c763de8df91c590ad60e785210a46149430f8623051a389c71680b500de1c3418e83830712037c06d876b031a080415a84a6863b02fc14681af0c6e149428d8d8b0e161cec717831d109a353c4464e2f80de02d40db8855990e035a18ec1af10a2046c504884f07aa0c7407f8855140609ac6b4431d835e244c0638d69140614d418e485190a2353c4484e2d835e18dc29085230a4a146c3de87b50712362c385873b047a280c3ac87b91c5714c4714c8d50639389e0e785210a46188c712c127051630f41bdc3030a9e128a020c1af1ace33dc504802300c60104022804306f5388e30c86231c43137c2da4d618c620e24401873d113d34d66c880f51a6a0242663c75d09451dc63b884a28ed71dac25146598ede128a2eac5450b5d104614b8090823b15f408e861f0c461bd43568410894f092c15e43519c420eec1a683511ac2105a18ecded0e161cec383846d023615e418e8d691412167438a8659094e1754135864a97ff06bc0808cc717fd35860c780de91ab046c0638d6907c22822378c4150ed9182e2bc86f10e7216722cfc1af0c6e14b41c488d9186a235218ec1af1bda1c2c37a866f0af2046c2098d61025e0c7401180628823104468c83a9048215422cdc59f0c16166a3acc759094538861dd84149c3f148428a4e1d877630f270dc70b0e121cec39885991c33183c6514e178536244a5fac9990ab224525efcbf5178a0cd45ef484581fe21545e388449c2b16ec09d85e10cfa0572709c55b1225383e2de82ae9bff1cec39885de989f0b6c50ac2a11429177e2ab85de892b22dc4448103189e357a03fc04f064e0cac0048053092a01fc06b4dfd8c5a33da6fdc59517e937e6150829d0ff5284e1618a129beb19bc16186c105e130ce61985989bdb18cc2414de7824e0a2a447c11d082121ee447887b10b9223e07f8101122d21ee081887a909f223c4278842911f03fc080888e9397272c50449c591ce238c31b89c48bbf177c307859886430c846614de5846e1e7a6eec1191885246e150829512751a4e1508a150d260b4c08d891a92470a8450a869301ea0b1c08b8dab124606dc6ae4dd5823636b462981329ba711743004dcb8c3231e26e4c45708112a6e1c78a9a9b8f13445fa4dad823636b26e2c1950515370e08c86808a5f13440da852e927323cc49c8dbb85a6280a660c63b19821bba6d7c6331b21313e62783b69b5b0c642bc84129b57207c49c886305b228526c8c1af1ae5)))) (q (q (ReplayFast.packedGroup 6 0x46424a83b70aa60b42253c101035a0b74222805502eb1b04361866f0cf605d224bc15d0cfa328a24ac1190af630ca23fcc531af1105620a88430592221a20ac2d5058a211a0f4c62d01fe07a2208c19b01bd0e1e30f862304960e1c145440b835e37b465886331a6905a631581a902d10f1602e8a70877f04e41668c82877704445744387832a0b020f4c44303d10c86276851282d30b7c0b442018e9230f20f4c1a308fe1c2c384866f0cee05d663d812e82d3110c2ab8e1b08fd047625b84e0813b186431184df0b5901fe31585550b3101064668041013a01fc30c86230ed2327c2b28d8503ca16b203fc801008202540c3809d0a46149430c862306220474664807f064e22cc1c385631b0a16b4088884f03d22bd457e8337148101fe66481870c3206ec18885210a2a148c292861f0c46102c0ab80e3193e150c2ff8d850b5a0444427807f03d2077c57a8afd14822b1c19b8320823b061c30c81bb090a148c2928169064e047446388c502ea0c6446141759116040c4688afd05ae283c5c8411d823a22e20b4c619037612140c380b50a42148c292861f0c46055c64f80e30a9e0f142a184671b0a16b40f481df01ae1c340ba8169057a08021c3c5210a461da4251437b8536049a08ec11b1182222414d849481572c1c2948b04813b010404e811d119e02ac40042b7877e0512055c6190a46061c27081bb068e317426886310a42145429185250c32188c461876910960a8464f82b5018e234446382dd0776122420a8bad01560ada08ec11d119d0d8e2948bd4823b20043188523008202740c385210a4a188c1a384d1118a230c3b481ad0542031c64f88c7009e22742bd8119023a222a1a3c18711650b466fa85fe856b36344f44187873601bc63640c78c1636b204ec7950082186411e86390f7a0a8404e87b90236031c4ff8c5d0f461eac093c1ad0569031e2bc811b054206b431c811d0f5502762918521018e0104311809d0f7a1eb42bd8119054206b431c823d0c32188c15287ab023a27fc62e83bb0f46105c16a818f16a21cdc176411d82061564619409d839e049c61e854f05150106020809d05a220240c386390a46148432c8331068e238408e835180d6071208ec11b035a149446b8351114a0a542be8a050dee1ac436286731a320bc408e83b6868f18e43b785230a4a188c1b181250a72229408c8295068e01740358c1d18860b0c44981130262214c5058496868f236c0d680b50a4a29c44298101025e19bc36082f105aa224a0c3c80911ce134429183310c72149429086590c4606b41508187009e0704470805d1869061e15081ad0c72229408c831d0e7e1ce43a086710d521b141db868105e2047612f8892813b061c0208331070e148429185250c46027408e81b51b161c2c37a8347082201ac3ae8803198e339c40381250a7230743fd8113051e0dec50187f5058606dc24bc097028205da208c525068e02d41988a710fea1fec1bdc28f1a9d0d1e0da8d8b0e161b6429085230a4a18643118cc7068e0dec02e88030ffa201c0e782a3185e0a1426485d486f71ff41a8c0b5039e0a8c6188854868f0d8c3fe411d813a061c05a863700820cc41c385210a46149431181af1b161c2c33786f5068e04641a8829519ee0edc02e8a7106f6213c428856502390dee29280b514e2148c3118125109d0d463b584a319ce0c0c17f86f0868f06bc6c587130d8a1c2c36c80b50c6e0cc42928267193e0d1c1bd835114e10dee6818d5114050d4602e8d031406125c4d14347816a148429286190c46073c15183630e1a0a246188285022e151412585af0402132406b805d068e33dc14d889106322232133c00f038902760c3863700820cc41c385210a46149431181b51b161c2c36c873b013a099c18e880a84cf331c3fe83310382013c401880b00ba201c2688c2e813b01041988387036a362c385873b030e18dc292826709d2027450181191412132c18ec4d10821099e29285230a42010431b818706620e1c0da8d8b0e161bd439d82670c460704027805d063a385c4e2431d836a362c385873b0c6e187c30c851b09a214bc1508a15186a166c28082c30aa617642ff88e4813b06d46c5870b0e76187c30c851b09d2229c64e84d10a5e0b0c2cd85010aa6176404e42678ed61dc42518dad09a2104418182ff0eda35ac3b2404f839e0704093804f05160dec6b541878f2a149411e804106620e1c0da8d8b0c46148c1d28521018e1c1c35986e3063a061c3d687130d8a1ed431b82950232299450487ab058608f430f86191b2e040c16a87bf13fe0d443d141878f6a0cc40e782a306c60a1469e83270f7209042a2824b03da0c643dd8be50f5e1eac5b0818704ce0ab21b1c1cf05462a6218ec5250082148c19883a5070e13846e387bc856b03fc16a86dc8557073c145870d049608020e0c0b5039e321c0e280d70016063c67a824b0515010602088ca81fb15ec08c82a1035a1c2c38387130cde1ab439d87150d8a04bc099827f04fa1044178810301fa010c15581cb0d120702036c1cf1c49010603680410c6e148429186190c460ad466381b50ffe0c7426f86c30b5a1c3c2b2856306c6201421f880c863b186431187ff09be388c2d6828d0ff6158c6cb880c80db010403682b58a4a35da036c7ff00da1e5204ec5ff115101b64058df91406) (ReplayFast.packedGroup 6 0x1fa411c87b68ed308e43e540538936014a3b3c2d70c5e33e46af46d78d821af435686b30dae09f23b2c5690ec7117430247618c2a18742d6471f800e289a244c641091112c648b823d0f910cf60228529094a12c419e871e8ebb26bc4da843d110119a601386688eb317146b745878532370a29cc5870a710ade2e482b68eaf163c54c441b8242106a3a9cc49060d1d4606c898a8e9f230c4658389119913d627a836681fb1d3c60680fc8e9f30344c7474194660d0c54f46f78dee25620a6c14d1bc11cfe02487528bbf03941ef8c8488a311442ef45618a6a158239ac73514c2295c19f8a5a8e6b1cd41a2834317091cd65c5834117411cb601583e90ea1194e2a786528e2710dc4b9470996020f7457b470186e21de237bc38912a51bd65d8859517590d6e17f82fd06b51bc607b8404828707cc0a182e1057d0aae05a8cd90556132a371c0ef0aa114ce0a485328dbb0b9c634463394aa031455542818c661cb414046d98d021b5e0c282b08d8b11442fe46b1889e312a03cc5571abe01e42cd46a180f2299a349caa3018a29420e6c04903991a362228cd28d1318ac3a7467f88ae180203fc2df00fd058607f81608cfb386453346778ae22c22339cb691bf62fe2338c4ed0a2119660da84828ca703dc1e8464b889a17f2316c2c50fa1182e305829b053a1e82305c91305421e5a243cbcb17ca0cdc53d418d831a121a2efc3d308090fce1f985508bb314b43bf45d596de2b641358b4c8b6f2d8c5ba833516b9167e0a587ce8b3318e4178454d8c6a0bc213cc11904f114ee5d18529174114ce299842e870302dc1c04533885a0f0423445318166016a297cb770a522dd2289c02100462a32280c04500862c820b4c29f02d113a653b852d0a563002267cbad170e0d0c52e44cd8a9a33fc53a44cb836e028406b449799120e72236c18f13f9097e12f8b3c88a72d6456982631671104e35286be8823055c6b8440b858a0b5416b8868878b063c20841278236049a1e1c2a1053a204a1d2cbeb178a2fc43828bf282c30b5425b8d2302c10e1659f891286ef1acc1564361895a195a0adc1a705aa12dc691815a86a3187c31184a10aa20f0c00e4327864e217416488fc864f0b54162886685b70b0417542d189ea0daa15ac0b70739014e029832a83830f7c3804125831a34aa063c4010812150c2b54091816e01bc36b407f8b7610f409d849680db10d4486404f809e144c41a404f8a4a187c30c86230a2601fc0278e1f018e01b415a84570f1e0ddc30181ad0c6a0a8450986f680db144c4ca8513018e13a403f804f1c3e148429185250082188c092806d0382332404841c1823a188c0e081e306a10246150809110c621ec168409185420404168893080db174c4b0806d05a6245a036c99b0a620a8431a81ad05e21b0437a873b1b5a268403689370af6046450c8501012216643e084cf0ac216dc3298734824b1e1464f40c789d2372c027c513009e263a03fc513132a0104289832106c213a40d680b50a46149430c86230c6a0a8463c807f05b6132c4cf8965193e049419389ad1b5a0c646ea80c70dee01741a186c514da0bc461b820f17810b6e15081ad0a46149431182db00aa1b0437a8377193e049415082db035a0154360873b0dea18d44ac89810af2046c209859d067a310a1bbc77b0f1236b40ab878c80ff01042898997054218d40d685210a46188c16d80550d821cec4bb855500fe35a42bd893100da26021b0c513009e01044d989b50c560b6c15081ad05e21b0435f873118fe1cec31585df12390aae037839c80bf11cc6ca404f8082013c02f82391081017e0278377023a14940208513104e20ec1c282370f3e14bc1a8828d08a5013e1bb811d0082013c33f8513182a0aac48d805e85570d44146805f9b76244a027c3770a4a01041d28513009e017c4ac80fd870a25b202fc2a1016a1494313851b0a66017c2988c9e80bf02fc07e847d00bd03f6493829906c1013e2058513074a0ddc08e85210a4a0104311835101fa013c1c28789193e078c155404f86a20a3429085230a4a188c3bd8903193e0b4c155804f00ba258c08d87c081fb0ddc1d2840b0a26148429185250082188c26682ab009e0174349405f80be36ac1e2892280bf06bc6f6870b0e7618cc236857b178e03d46c880910b32017c0e584cf0d1a313c07e864a86c30d84493453388fa285449182d900ba29c43b04351839e0d440f5440b86ee11f45dd43a586ee047423e85250082302c1d287d71b8e1f2c14f8dba86ef14840208623099a13a405a851306ee2104319806f08160aac06f80db103e06340db808d052e1fe416c8c6f13f620fc218844118ca20f2205c383081514be40f829708a736ec40b440b902e0a746dd43778a2613a405a84cd0a420104311837700de102c49d891b0232244c31d82d30dde1b0c387845301be06dc093888288a706bc1c18482881701bc0d782ab12260e0c14d82d313dd0d860d78ded0e161cec31981191ae60d8407a437789d201bc28984e9099a0104205838306ed102e23e845318c20a94205893888a7188c0e042b788a60ada155c0b501be036c0c782aa89d313a4289c2390081140608c857b177d13a65fb8040899b099c64f44cb84721e4225bc1a705aa0bc224ac1b30716120a0bac0ff05aa068c0ba82f085a306b431a861f0c32)) (q (ReplayFast.packedGroup 6 0x79c0ec801b17222eb458c833511520c2a00dc0d10092079c0f180a9003201dc014801b03061b4c332809302a2325a0c1c02905fa0bfc18582ef0b6d034600a800f038a085c02481d903c63834054801905fa0c0c0688183123e0bbc409418380ee1b2436986eb0cca201c3aa8acc81a301dc01482f305fe0c0c5d38b9115d22c643f680e5037a3262054c049002a003c25481e703c62dd470682ef175900560248015095a12a405440158092005400780d103060cc40f381d903de02fc03841ef89ca006403b802905e60bfc181808f0f22197c33286d50da61ca41b2891f1b4a2fec5f38b25075a0ebc18d873883070064014830b0d921b346138725189a012417f81e703b214a45f38cc31649034600c802900920bfc5f480d106161b2461381d919862c9a068c2ff17d2012419a80a983ce300203ec33306e207bc36d82468033012400c82fd001e079c0f1818315722f4c5ae80d10152087c03e40d185fa0c045e182ff177a012403780d1178a0e0419c87008307060c12c801b002a0064007875f05361dd212cc04903c62a9402481e703c62dd425482ff16c6003c0e28da3042a2ddc2978b2d1b7e1c8c6e641838092079c00a800f066201c402482fd05fe1314068815797be0ccc19f8be681cf2234205407d85fa1962024c2fd02ae0bfc0248be10eed012617e804914d20c045e1800f03ca2d741778b87038a322c101822104262ae45ea8b35004203144278c44809301240ab877680930bfc024833705fa2f8400781e516c60bbc5c88e0d03060bfc012800f038a080c6458213157a2cdc06288888093100417f82fd17c2055c0078a6f009200a451c81e503b6294c52381cd0d161a5c24e81c50942322c25a8a4d04b22972024c2ff05fa2f840ed840105fe29bc52381cd0d161a5c3478049037a0c04539830314fa0bf45f0815705e6003c24e81e514a6071425a84a1149a039c12c864d14ba01f41098a4a8943003c0e28203060229cc250801b04ae0a9c64681f3149512d6250801b0ee61614142825703e634f2200c4a104ea006c12a82ff05fa2f840ed81e505fe100419b8b4516c609dc5904401949a294c13b8a4686b710142fc840082af0d6c3c2815709691d6e5ae865985de2e1a2cecb6705de2e6225ac781073608f43ad41578f0a0bfc17e835d09be13241ad83830036005400c800f0c6e1e1c0ab84b50e161cec2ce82a10ebd12d631b865882af15cc2bc81570ef9073625a81cc9153374466148a795fe2f5c58483df17f922962d788518c3a17fa207c623046104560ca818f02f503ce207874901e60452205c851081623fa2a3c5ef0bd218a21e8c54707a112260dd8488914713b42778628902f150c2b74647993e191c25147f990f61fe40828816914318542a8489f8bda17bc204489b8b0a226631e85b4912f13b42798cca912b3524168850d0461224e3208cd690bf0ef4090c12110bd207e2b184a28f7b207c14a828f102d1db63b682390f7922466a4850c911b0b74428453b982214ea440c3bd0809207e479829b103d1356014830b0d96192426a84b3164e08444404307860e12cc69b44e7840607120e5c209039507be014830a8397139c0e5800303dd1d4e3a98508911323d437448879aca11a2442c53308c9134e24f84d2910700ac18548818d961b34324872513861352434c5f50a21219e32085830b69218e05a823490bf160c20b46958b1e379a269c1f719410a5e29484b3094a1ba434a8c290c92072414b84d290ab0cac5e6836890a7073c11a48518816217a427cced0cbd21361218b3890931c7c2a042af83da0aba423c149078210a2422c3f70629210e0db817a9083183c15847b783da0ab2167c4a9068636f2149c2cf052515563db855517e91d7e3af801c907f20fc70b8836907f0a7415088149077136c2514827895a12a42578c0490272d745b883df15b9203624c84e090170a7416b855704e1047e08f8d3b101316141434807804e054c04948058d0e00b4089480389ce142a39fc86d12f6110c4ba4661807a0c4a083c661020d1ce60de873e8e5f18bc14e80550d8237fc35f46d996f22dc41ee83e116ba00ec56e42938526090c2bd85bd0db21ce453346d98d521acc36c46f988721cba379c6f90de51ffe08181af025d1ff62b284a28ff7148c31447f5836e02840be47f1893e15ba0b0c29b02c1043e005810e8fd3348c178418d8c7e11340c687588b9b17242e684a28fa302dc06e40a5806a02923e7c4990a290d9627283648abb12cc02186c90aba309c6ad47cb807a07123dfc1b519811eee2b9862304fe071c11a432b8112377a02cc0590655131655c8abd066a2b02195c4c506551ee62a482528aab155470945478a96151c31447b792f624242ab89788f6b02e411945418a8214fc31447b18b8e0b0227ecc670b9e13f415f47af8216043465d47ad93e606823d5c5810afe128a3d1c50f09451e8610b8d3c8f3f2dc45bc83dd16b91e562c185ac8f23311461d824689b313642e044838ad20c320d9c63703650e5631e85fc836706cc1ca84828f1f158c186478d879210ba309c28f0c2504c614d81308f131a0c270477b91ee1dea3bfc6410909013600e8cbb009a08d23bdc2c5127d1de63d588948797150c1e54771893613823b5c76b047a08dc46e476f8fae1ec411e88bc8edb1fc411b88e88ed7) (q (ReplayFast.packedGroup 6 0x8c032887d0e2503664fa89d50256270203dc4a900560c3a036c1ad079100de23b8287006e1df414f806d0c42037c30d84310c06189c0cf8193033205f410e8232806f188406f861b086201b43018193033200dc03d8da302f900de218828701be01b4310861b0c02154c301847708f613c423a81930332120409786ff02f610ec01b86fb0bc20a0406c412f88f211dc23d897d12d224344c483890f0101b606f8287053e10c40c9819908ee11ec2218e0100da1fd40bd80fb0ebe06bc08d81d5025e19bc360870b1abe33ec4b7838b0fcd037e143829f033e064c23b847b0586086c1738e01036a18ec09f896904320bc4361870f0ebe046c6218a03092a01741c180de84330a7c10d82e703ab01b423b828705361d7a09fc29f04360b9c23b847519260a7c10d82e105ce0a1c21a894d0b7e11ec4b7863b00da380421984310a3e184c49a8627033e064c0cc823303aa08640bc813f021a197a10dc2b3053e10c43138621033e186c03d821b0ee90ace161847508ee0acc3a882870df610ec23b829d0bc2280a159c2c3050e0a7c0cf847708f60b9c700806d086e06d42bc829d0c8e280c4b78383071603743f342878566107423a890f0796251c162828708ee261c2188193033211ec0be89f918ea1e12159c41d08ea0f2c4a3890f053e0e7c23a82e713260b1423b8987027a16fc0f682b30d6620cc35e8d5e883b11d41e58947121e0a7c21886270c42067c30d807b0eea21cc0d3841d08d6086c4c8446b858a11e423a897f0af20a7431a854d08d61af220ec475121e0f2c4a382c5050e11dc4c384310c42186c23d89f90c06107427889f68f0b10744fb43cb853e18840cc814303e635fc3ba428788ea381c3c28947121e11e44bf8287058a0f2c4c885790c6a11ac35e82f10bfb06b4419446b88ea11dc4c385bf08f625ac23587150a3e263a1e5ce0708ea1e144a3890f0862188430d847908ee1e1c4c985fd0c0212041e545fd88ea0a7c4878e070f0a251c3c389930862189c310819f0c360b9c03d821b8ad217f410d82328f0f0b1423a8477130e04f42df847912fe189c2358833023606b46af86c30d7a062c3598cd08f0b0a7c3108199057a0b8c1708774850f067423a8625051a0a1c497828f121d1e062a985690502262a06fc0df0fbd1df670287f68dff1bfc50b841d14411dde0cf819d032606643d64713808617da21bcd75133110ce23a84770866261c4c9843912e90a7e685829e886710dc21f8433131910de4bd843512e50a7e21881930332321c0bc8437109608e443a4281835e0a7c1404437886206640c98c8702f211dc3bb8437139e1c4c37d4777939e10c40cc8193190e05e423a88730df603fc419477588ea11dc3b9c4431326261c21e88728887110c43c843510e11d7e41c84351061110e21b8443131901b623a847700da2452389c0ff10611bee23a84771c2117861c48875086e262203dc47700f6178422087128bc321c4219886c893f127c28a443b88ea11dc23d896912d610dc4354045808601142fb407b88ea21cc23a843b12e900de03d8036888b156c22285e080f30a7c03c469b8bf21be2036c06d121d0f2608d86fa872710f434d41458b920f240a2405780ae0e4a3adc69702f11a6e09d869b191e32ca02dc4bd0976016c00e47558b8a17fa39cc6230c3216ba242c44b090a063c061472985ce05fa350c4bd0b4e30e42a084fb0945191e14e86a11b2d003e00786468e47003c40f4701801e1e8a37cc00f1a99134e00784d28de7003c41d46db801e1ff22e6c00f0b990136007804c8dab003c3d746c5801e31ca34bc00f1a2d1a3600787aa8d17003c6754249801e09222cfc00f0b3d1a260078d1a80d3003c034465f801e306a32cc00f1b05193600789a48bf3003c64f45c1801e33a22dbc00f1941014600780508b3b003c640457f801e31f20c0c00f030115f600785c08a5f003c61144f5801e309226cc00f18390076007801c8947003c25143658d821af435686b306c90a5e286885509ea1ed200ac2dd002906a60d4829680fb12b403e44d585c63412262c5c50d89049e31a8126829305243c644b58afe1e3a237c00f1975011e2378046894310f470a41278542049a24ec1a30d1905860d68160863b18d418e4175853605d20f4c2df03d109ce14f827288170a843e0440183461a221dfc29514310ebe5e68c76875b0a7c5e343ab858a0a3c4264381805236820c1c57d0305005621e801486cb210413e431b837211640bc430391221c32168c52505a109de19b84af004a09dc0e6868f0da20c2a11fc00f0ad2187426c830c810705c40418ce28413082411f430185ae21e217fc42f0852171423442fd85fa0b5c16a887e85fb246416e885a85e7003c2b289a4852f11041df426789be07aa12cc6411c41091e2c2828883df1874300418383061bcc37c41838756223a0aec1b701421bf2068c0b510a502a60f682411c1d01261508cb28037154c2f04019834e04ec0ae40158b7618bc2f0400f801e080c133400f802a0bf402481d9163e078c5ae81e717a60064007801b1c1a07145ea8213052e2cd200dc2fd002a01240f1875a802b0054180801b1732003c70682ff060200545ee804903ce2fb419a84a903b200645f7852909a9006e00a804906020b0c0f1859c802b02a40248015003200a400782ff1c1a) (ReplayFast.packedGroup 6 0x80c69283f1079608141e483d103d508161f8802f0796080c3e5809d03ae078c6a483e30762081405a8a6c840b02743eb402f8796081401782ef079100be107809d0406071400481db1a92199c102802f041a0f2c3e583350ede0f641ab819b048e0e3a107c20504060714017820d07961f2c10782ef046d083e101809d066a1dba102c20d041e0f2c10187cb03ca075c0f1820515762b0c1ef83431475081610181c50012078c0eb81e5041a08141e5809d086610d46a484bf146208ac1ab44358406075c6f182308867080c3e583cb041e08340f281d703c610cc04e876e886702fc05a835715762b0c54a89d1147510765ca8211155d0fe65c6821115590f665198a9f066e2a821d8c3b104222ad41a18aac87632ee41a18b8c861f1a342d742378e822a9a04ec3cb013a0c3c1d88203083a079c26f8d0b07f20f6411b83c8883b0c3c1d882031a4a07aa1ffc6f516a10c3e04e83b1040607940f187cb07960c3c1ecc3d906ad06660cf81990a2d0fe64e989c8861f0ec4198830e87ef33940e2409d8762080c04e81e509be013c1fb83f9046208dc6f183c8846f08dc30543f78406027426f804f0762218a04ec2031a4a02741f882030f960ec419883f9061f0f7c1ee83e3061e0f5c1fb43e394c6084451a430f87c60c3c0108aac87f300d438d43f7956a08ec55643f184060ec41b883ed8406378a1f1c043061e018c3c58b8a87bf083c1068a3b15862a5411d8aba813b01bc10183b110c602d430f804f0bf2321c0e289d3001633d415e854501390d9e11b836687bb2a441088b1c8643148c19043b18796075c1d883d107910f660cb81911a1605da1ebc211018a298a1d8c20303ae0f2c1d883d1839e0e3a1d8cde307610f261e4820f041a2aa21d8c3b1040a083454b43cb8406321a11cc2391bc904ae0958b0687932a741088b5687632a741038b28873f32f41ae438f84721ef21b9c63d0bfd0136009804c86e3387c118417b832e06440bd436b8c3a18542d743698b1e067a187c02500860c3a1b3c2390fc50c863118619009e13b419087230b5d0d5e70f8234861f018c32b86550916373a11dc30f04762742127c24f09450d565c78a5b066e2e121a7c68d01b10d2e2f68132866b225c28a4317895226c2187c4a90c0d0c26076801c860b0fc440b4287850e0c143cb81050f250c1608081030f490a1e3ce87c901fe1ea2123c247051212e427041bd837a0a1a17bc0f9057e094a159c58301c50a7e36d802a825304a412a42998b9a10b2143c4e505f212ac29a828198a23132132c74919aa37c2083c027020e3112122c1470039086e14a82a1126508661c78cfa83fb0a44426414b83fa052c6808232841718fc67941f1842a321a0eac3ef1be507360e681d516060f8c57941d587ae0f6457d41cd8e122c2a0e0c4df0ccd04d60d3829b0269015e1b5836909f210aa003c00700ad06fe00386a08343001c3dc419f800e228a0cec00707a1066600385468327001c3fd416d800e201208fc007023d055600387888267001c2a0412f800e1a0a094c0070a910426003816c81e3001c07840f5800e343206fc00709810146003805081b3001c2ce4073800e30b2032c0070d0d011e0038628808b001c0d04037834e0b243f48cb480571a342d8400781be130c003804700ca00ac1848c4107be00dc5128a2b07da2882003c00703ce1b2c3248047008a0194513859309523702022c045008f0194182847b08f2001c1988deb142219140f38a26808b019400380d9033e06740c98199025e287c1a783591422289c2c984a9008a288426185df07be01cc36486cb184e1924023871f03c61eb426b82990399011e515806507ba12a403986d30d9e19ac3958154808b04bc0038a1f06b2289c1a78a1100ca017406c8037144a11d423c847707520fb422f8e071456273c4f3802b07d201cc02285370d921b4c367872d0d3e19ac3958595008e04a408480f50232068c4d5847f0265055603283e9005603ec18280d9006e289423a8477075230fc2b084050d7101160328037144a0fb47038a2b008a279a097c47508f60c5a032ca07037e287c30d80650c4a281c003812f06ae16b4513847b08ee13c41a58a11142e0dc40f1852d07622672097ca07000e0d5c5138593037e0d2c032803708ee11ec0aa8a2b142228845148a1f05ee14d42938245142e382c1b9836713be271c271820b025d06fe003847508f60d541ce412f87fe1c844a840658432281a022c4af025d001e0df8777000e06fc06c819d0c3618942d88913101e0ec414481db144d001e00380df144d008e0ed8234800f06fc26484c30382086c0df84c90986070401b8a25000e07c44f64007837e132426181c10046075426480070985008e1988311140d001e0958007008a008c3c5806483ab06fc26484c3038200dc0ea8a248383001c01b8a2507da26fc0cf819d032606643d68a210aba0702131c5290411086e01b8a2507ee281a0eac1f11375036606c81bf8c4e067c0eb823480eb01d40df804303a9036606c8776843300dc0f88a2483ab34e437441af8012351206cc0d901bf076c38b40d98c4e067c51383f9098609a413281af0e3e276434c85f71402198c3e58a0d066a01cc369865d03b20a3406c80df138106be1468625033a071c144861b0b6a208209fc20b0abd04be1318cbe81bf))))) (q (q (q (ReplayFast.packedGroup 6 0x85c207404f93a6013c4e4447f821a11fa27dc911047a1f1a27cc0a3003913de0198c5505f603ac15c43df9b6e36e41ef843a80b32b9c5768a3f13a22b12029cbcd00b216dc029822e85fb00e40eb80ec82530bf4073814f025113c622e872889db37dc64b80e9051503e61178197033603e2273c00f02ef065c0c88176881f0a940e181d7049b103c12644e38ce208c2027c10b021a013a26bcb1b14be2e244e88bb281db08c42db822f0c46187c23780ed0dc51326107846f046509362db822f0336093423744c3886e0a2a1efc3df0ad50e461c88c0f12b1130630c84c683df185c0f74497892e0e820a6c14d09e1037e06f870082cb05bc0b28044897f002c6cf44af8afa1802253c9a7047a1faa250c52f05150aee16b82c5129d053e6f4865305760ae42a5814e892b25dc11e87da86170c2c283425d949e031454e425b84b609a412e8ad084b72bbc12d8b4288f315f42ff40f581ea11e20c1c7e70fb61f4c3e687dd03061f7a18bc343062d0f5e2ee8b810bb62dea1e1c3c307ae244a245c17119c506f625981bc86173124185426184c209ac56744838c3a131a240c0a301361a2a23fc10b0cbd11f640c869288f708ac14444799a0e128a23bc22b050911d62d385a101b211ae099856e88d30b1416b894c88bf23dc3bd890487630ec4419444595962bc409f8a8a85bb25ec16b8908820b041408187f6832b065442c82dd12290c063378134832b0b54180418f832a063a1e9c40907a610121f3c04110c50d060a3834086ab085411741cd8c460d520bcc20f10c504a609481cd07ce05e2221c5e501be15fa21ac4350db511060328112884b217c48543d3884a0f4a219c1ad08650e361c5838c849b093414541e9906a263c4cb81e910e90fde6da8510871731c43f1838b12d903f607e83f6887f241c4888389121d0fa61f4890888771fc42884367896a17e41b3443781da1bc221ac4fb09ee0812219c0ff09410f7e2d483de883b18f418744158c8216b2205c63d0c010fe631e802a871b1f844b5838d131d0fde37b895686cf18f41b342358bf208d21f8c61d0c3e131a1f6c22b0d150f96311828a87c71b1c6158da887bf168c0cf86da831f063c0bb42d385be1112163c41505a60b1a09fc029027d0cde10a8336829702e40a541498b920522020c01f008107ee0a381fa87bb2d6c56c83e916dd01fe0d1807e87b710bc21683eb08d105e61ed817917a105d631a8174837f06fc501840b10650f6621783eb05310d6e171874906b50f5e14d882887a3090c09c8364878f0f1c1d642db84260b6a11bc237106d0f2e477828f0536206a0fdc1fb057d01f65ae8b63154a2ddc5b4807d16cd082602184b304110f26128853904a50ec64c98873094e25d2127c62b0aae165a0fdc1fb049e0af21d6c4f5082d04a65ec8129179e07320cec47d075903c6078819c875b1cfc21f844110f103562c18898819f03540678044871f0b5c39743718d1a120a1b3c68d06ae1794023434f91a20b7450143458c3e180a19cca5d175a0d145ce42d982fa05fc0168696858f0b1c16c885682af2f7c0ab8bbd06722f4a052c58b01490c8e39185fe84731d5423442379072208c149881c837f20dc4c88dfd1331013e32c89a8803f06fc027801f03b6080c1b841bf87da013a095c1bf0b61013e00f81e5003e080c0f38d0b009e08e41e5812b046d0846480832312ad04ae1a7821102550cee16085cb0675013e1e58203003e02d40f381db1a92218c53684df009d0d7e18f80d886ab18741aa43578d1a16b204bc0970d890d5627f822a86531744603407f81fe01fa191c925104a0eb44ad432190f61fe441e4247826615aa11dc4430eb9081e2f58320809b004402641ff98ba0e8a003c007065105e61f281cc825307341f48bd8809b002402640a58646131a043c7e50f360efc3e6401f83fe007c69e83cb071e081a00fc2030f9607fc69280a5179a04a40eb870d046208bc64380bb1a1608e400f876f097e2f8200fc01f0406021c117819102f21c343b48bcd06620d7c4f1876b02060d5c108823a814b080c0ff8129003e0ba417685c706aa34f40f581d306ce332c1198769032e02e416080a5076216cc12343b199220fda123c203048d0d9e02785210e461ce21aac01f04060bb40ff81d706aa08c21a0cce105820cee2e784a284770d0419d8a4304762be21abc341151e28bc11d8a88825704ac540434f993628e219dca8f04222c3219bc03513ad091e3b6829d048d07fe0ff836686670e8426641ff803e080c05a8d2506660cdc1018d250252007c17481ff09ce00d41ab81eb03a6073c114834f06750d5e10180b503ae08d41aac04f096a17e21a0ca8304222b2219dc80f048d0cde1018d25016a007c10182ed0667322c4d443218be6011a11bc237193628ca123caa5046f08445bb4207965a081c55241298406007c6f78c8b038a00341f68237064234f41198197032204a42fd8178846f0fb410181d706e104a617482ed0be204a43d8422b8b1a1624251420f8a46148436d89e0841b18f42d181930e4508162d185a9008d03e607c846e813b17646d7402f86aa00bc52c833314ad00be19d83411705007e1e582030f96027401783f107f208140f381db03ca071468583e31a920f741e48009003e199c021841d066e330c347865b10fa018c1eb8a86840b) (ReplayFast.packedGroup 6 0x14b4218804f07aa036c1c1828d017e08e40ca839f099e07a400f833b015629fc4138883004a36f43698003008619940478a92800f03dc00340d7804e0cf2003c1d7000e0f4c3e540638a02018c32a8c271bb62c8419e8b26800f002423689d301b6075c0ba81bb1b920e6c06b82ed05d602c405981c30426007421b888106820b6c00383f082eb00240eb8179001210240eb82a5033a10c40ba419d88da218c311804106b60a2a004c00901ef06dc37e4009995a03dc1b381c5001a00240cf851901b60c3425a85830b02329c0ce832d114e2f841d5419f81ee0d9c0e2800b033e075c15285190e1a13cc2828863049617e20cec39706ba1f3c19740f783ae081c0eb83e7033e14b414681d7047203dc0ca819d175503de11281c3054a036c656838308da274c0eb828d08c603dc12b864f01cd095e267853506c508e61de886281ef0e5c1ae823908c2143430b82ff0516153c1e780f704ae0c94124419f83ae067c103c9e110c5067e10389d306ce0a9417682e90be21f3c0cf420787be075c1768207063e218a103c2ed07ee010410343f78c46218a1efc1d707a7084c38642f7877a0bda11cc23908c10ef630c861f0bfd09de5d88b9114ba2d045a88b8704ee2c621d9c5f904090eae00f88b686e71dc42b6435583ae0d5218bc5f5062d0d8e501895e869713442cd4047885e187c0234305904e12942558bda859f15f42054263860a098c6de82cf095a2ee2131ca4514c2292453184b304c50c161828b8c80eb2ccc5d78a5d163201d45d6433b86c62f4a182cb8b14ae2c5c03a8b30847f08fc1b9400793a6001a15ac2b501b50b2e28c87cf095d0ad615a80d682eb0654165890f10e626440ba883285ef17fc2418478850f005c1de83ac833f378c28a819f067508360e78d488327015c21441598b1a064a0a9c0df0a31053627d829b07b9037e110800f801e054c06f8cad041a003c0a9850f0bca17b4182858f01be15b42a185f5069614940a6854519561e842e9821704460a1c17b83a302b2332408842878386076468e80f9182e04420acc17f02b20a1c12e823d064d05665428ad315be2b3c56a8adb15ae05641d940df81be159c10b85b6860b1c8c3468192841b054c00785e50a1e083420742f788fa1f1c3e683ab0fa5054e0078153060a0f7c1e987a1042e070c21d84df05e6159426483fd032e066c64a82f682a70f7c1e9800f042e070c5e684df1b6e10ec2db815303b2217c12a43df87ee003a1eec835047a1e6a1ecc61709810f4e1ef800e876316f42dd8944848b0ae434e8244833b06741d84047808e131c2e6439f8f7e243a191c55516b1003e007836706450da628783f88647137c2d940df8ace17942f680de8253044409443178a1e17bc18742cb907e27ea104c5cd07b101d629482088043008403a42c78c7a0c8a15dc025062d09561cf81ea83df03dc00e414f821a042c00e4095812a2332007c14f1a16053c15d81ef029e14540e2800d1bc6003c24f82cb101e0a9412a84530d220b1a165c1c5001a378c70f849f05960bee0eb823085971f2c0e78757194e229c2c541ef829e0aec0f7880f054a09aa0f7c14f1bc6127c0f781d70b6d07be0a78519038a00346f187cb093e0b2c6528257188e073c142845103dd0b2e0a785190a2a071400687cb093e227c1b483d2801f368c00742bb803e1de2007c14f1a16003a154c1cf0ead003e0a7849f02ee145424c800e84a7073c117415388de17e4119414f86ce053c10b81530a2213bc6a382231b6e36e4273803904a6244c2c7800f01da1b540ed8cad1b360aa2129c1531b6e053c10b851109de351c6dc822309ce00e42c7800f01da1b540ed8cad1b36094c154c79f05760ffa129c4e3094e0b5c2ad8b5882fb245416588f882a70d9c10b8bcd0446053c33a858f02a600e43d080ed1aa607640e8869704a606e422d817c84a70e8c1c6847d169a2cac59d8b3f05521f0a0a9c17f09e2116c6568252829f0d9c3d0814f06ce088c10b81c3101e2f341d1838d1546054c59f8df70ba9054e4078b4d12260bec56c81530f4a08f442e42fb96562d3417d8c9701da2cec07581c705520ae429b425387460e341ee85d50961053e1b3814f1b6e36e410b851109de34f4129425b84b6114a129c80f04a61a442af425384aa07ec129455f81ce2d421f0c55f0fc9053e0a7859306ce0f8439b85890322109e24d864c87c30444135cb7916a209ac56e414f8b260d9c0a787370b1206442918426829f04442588b7915ba16541f081f3029e2dc22cac11116a22b74193823d050d164e1b3858f8f42203a2c5c97712f220b443689710c62046c1bd428384ca100a0a0cc5909e1022e0a0808a833f0a0c0cf43a98fce08f44cb439387520e4a2c4c63f0afa19fa2bfc3490d0915860e8865e85770aec258455f847a26522aec10b00a115460068be289b307d426c42d19a920b4228bc1f50a710b4628b82d0880b221c202454b83ba3522003c3cd000d13de27b80e68a9318fc6444547999a1a522a0c5b719c214e21f7c3ef0aa1092e115824b1b8a32a21b3c1e506cd106e2db841b0a7311bc117453791da20446d788fa813b071c04e413d827a090c32844e3936e08f43f9436783ae0d9c6c484e28a6b0f540888d2c86af19041ab452d83761bf228bc50d0e99141e3ea823d12b10d9e2878367081f)) (q (ReplayFast.packedGroup 6 0x1b2436986cf0d9a2cb45b486e70cca1c0c3928e090126000422384490a1614241be80050366107c31b84930a3a2d8c38383b5081a1c52052c0a1004600ec5ae802b16ee003c5ba82030ba614a428487210e4e1bac61386d10d46294c19b81d9165a072c589408f895a02c2044c02316ba2ddc256800f16ea080c2e980d5014a028c04d8089011e2da41ea80b1867e149c3a940a5801e03540118b5d16ee12b41738203154a01dc6888b4702fe105c2a183f50ad9022600780d505ce332405080a30136023c22e8d1108220a1c044408f9a4e15b40c085430759022600e8325074d021600782e7005618143b1803b00462ddc1828b7900462d74173820300ee2a940b8826b07d22b7203bc5d302a201c45b3836d024a2cb2038c0770e3a343c684406984b6098412f8ae4807700ac00782e70076203c31e88a50076203c01585630c9a02e417385f90eca18f436e800f10aa012c0c088988097170c678403b801e226c41f402b85ce3324015803b00960e741d380b7036e0284344806705b2272422e816c809701a4015803b038601c402582171a3901a6664802b00d200ec00783670a1e0b9c050868919de019c06e87f5139202c44348317061219cc1c24069870603f43e883908077088c0158cc900760e9c1c88023001e0b9c10b8d15042e0d9c28781eb00d20214029848e810b0f0c5a6847d0c5a1f12034c63d0886107201dc02b199206dc05082b48057037c037815d01bd008e1738023025e037c050802b007601a43fa803113a500ae011812f01be0284173817709e23664265402385ce00ac0118085181205ec0ba85670c99021601584f1195900ae36f802385ce1d8c656400f85ce003c015802301420ef40ed83370461008e173800f0056008c03ec63d09b611e202dc1e70995008e00782e700560ef402d81770045016e173800f00561814112836d18c61d8c664815100b602f411280850336181401d819f0ba601f41d1839d069a0d6400180b309ba10640ed81c3003a0c242be81d504ee0a240fd880f0db204a203ec03b0406076c0f281e70512036c1c68089066201f2044c03b0ee2138460f84bb167e05e202dc2e7001e00ac302816f0ec601940e181128057016c173802b182e003c01c802280570b9c007805b044a115419581c3108a00ac22e805b05ce003c1018cc90ba605440ed81e503ce057426f856d0a7e137469380a50662352403ec3a3071a01f40478089170a0bbc5ad408981121d0c55b8029146d023e55f8b6d14f203143cc4089891a13940478abe80fb2d941778b9680b7076c173800f00b600e40f8823080b705c422e80a30056137c0ed81f10ada150c2a280f8805700ac0d781db09a500ae173802b02aa0502015c4e1097612f4406800f05ce332401581550e52305c5a38373021604341fe81e503ce11ec02d8225101e02241d3807c82ab11741b9402b83ca33241c883a7186e138425d84bd0972120401584e1097a028c08e85510df100ae2668210801f0b9c287802b0bea17b42f28141001e05540d7c5630de5050605081e7182e132a015c02b03ce0572015c367005504be0a08310805706bc05182e7001e00ac60b8427059e1382015c2e70bd217bc097800f0bde143c01584e0835f0b9c0d781db042e08bc0768176835f0b9c007821d035e138408e84bd046106be1b38368833f185c428419d858a317a0bcc4cd1201050661b814082eb028c18a412992820b14484408f80ee023a092c3811a1e200a07bc7451b0e356207acb4b169e2d4c3828b4881cf080434a40d79c3a151a066c5851a7d02ae08c82910ffd029614285450945023e01482e51a1101d60da85fc80c70a5414d88f080b318bc2f1404f98322dca01cc6190689000e01c8d0b000500e60ae8003022206bc08781d7007237dc023c0b510c60d4411a403d8c2e228201ac1cd0515000e0f28002804f27ec45d4009918a232421c88d0800f0e6c6ec40038006368c0eb83e7004e04940048007000600d40eb80a101320854023804f062600f46f484fd05720afc30a861f18f203d423280a50505013e092805901ce013a02ccde9057e18542048c5708c9013e1e2812507aa02fc39a8263007e007429d804f037612241e682a50812112c63a81cd0985013e05f8405080e135c1e0823a808f075c10a80a1024a35fc05f84e9064e01d201ec0e70006085400381d7017e01d2004c0070006075c013800907ce04944218605042a32b4094803c8013009c003800303ae00241f380a1042a119c6568de901ce00f605f853b06420162013c00303ae0f9c06683548013001c0eb8238800f000c10f81d707cd000e00183670669000e001803d0012001c0eb87cb004e1982021c01f17662edc58d8bb51736010c5d44027844a013c23689d301b60e6c1cb83490a1a14c40138063008e039c20181f903de023a031c46d01b60d242988331044a013c05f8605047e0bdc1f582a50c2e09d41458249064e02ac53f851300c630045608bfb0cd2300a013c0db06920e6c027846d13a602fc0138047080603dc3b0842d0ee62bac5d98b9314be2ed406b8ab281ef0e6c152857f04ca35f410487731755011e23283eb04120f6c1ec861d008d009e06d8349066202fc11f82a504ea2ac45748a5d175a009c031408f857a18743b08e02808714a40de400380121024004800703ae) (q (ReplayFast.packedGroup 6 0x1400980ff001d004e43a823d0f4d003e0a68adc800b057400083a9003a00440e984fb029a004c00784950ab60012007c15d07ba040c0098494800b28f4584843b0ae22b8c0028ad900422b84656800f15a9008626f816708e9004e0ae814d0042004c008802103a2007422c81b9043e070c3ad40218042057400881cf029a13ec0e881c7003a00041d48029004a0b5c5278b4d0196021a014c1b908b232bc68984f902fd00960a684fb0c860e8c4f28bcd03e60684123806880430574008814d09f6074c0e8801d0002360401081c303b61a5c019802500520e8a019c38d005302f417985b2804b2d342ea80b71a5e1b6a010c15d029a004e008815d03b6087c1098221179a0e8c23e8b6b0fc5004600e800102ba05446a481eb09a613ec0e1851100b202dc008869700260f5401284df09b6360436d81c10a0e19841d0838d1792121c0178c8b042600841348444804b004c0e180110d2e000402c80b709a614440f58d49003a057441f8021149e2d5c0028b4d13c600a40634021838635240ae8c8b04260c6c118853913ca0e3416880e116ca2cac5888aa314a22db417c8020802700040e18059016e134c2888cad002620fc2b88555006a29545c08b1516be322c10982f5155614e459780e10041004e65680110002070c02c80b709a607ac6a4815d09be1bcc0e08507074200bc64582131a7a08c429c841b05a205240c1847d047a1ef2008c0010386016405b815d09f6134c0f58d49003a0044009889507da0494128869b0a72187c19b821302fe096c2a18025006a1ccc26f83a11125009600081c300b202dc269801107da004c128801d02ba13ec29c821304b602ec179883f16a10076000815d003a35240f584d3038600942888059016e00cc0fa821307da354c01e803f002636c4092869b0c46186430f852300ca0a7c41f811d04ba293c5ab8b4906620d8201ec14f195a00d426f81c10a0e0e840174035907e0502019cd4901da08bc36f80bb0daa15c426f81c10666141a00ec15d011600740e880010386076c6568025097e04941848d9b01d200cc03880b7006a089c3268165028a21540a680f4806b00040ae822502a602c4283403382ba022c00e81c3024a366c0e88697097e0c240128cad03b6074c0e781c700020b0c0848def02e6084c05e8057053200cc27f87f106d600d2019c4a3006600f41878035907e021c2aa8632806715c40998641006900760e8800102ba08b411481c3006612fc338801d02120892045c1d10daa11fc0a7855d0a4a08a40458297056e17e20aac2371029052e4a3887319fa264a0a0c5710645005e00b8516827f22c4488412f85aa0b1443a8675129104962b086f882432024498410582a2044408085550ced04060a88101105a041440a410181fe0404484411381fe0b541bd81311406061402e83830e8e056a086c11b0c760dea085c63d0ad202562c180950f29041e00f83350f65037607f80dc81fb02d40f9825281cb02d40f982330c3e03e202cc1f30a81006621e85bb0276069c36186bf0cf61aec398801902be108c210805919460394281810680e307cc15c819700e103e60f9814b057e051c0e1801d03a214e206ec29b15a501f63b98195173d009e06e81e3004e03e422b833900060e9a013c0270c7a067c03e85ac804f18f414683670f9e0b2c2c4802681f318f43b08600804f10c400f802681bb18f42d2807d09b60b3c1b38e1f0331036e254830681ab0e24516400d801a0a1a04dc63f0135031616f8432812f06dc04b40b788d205f2059c1bb04150296218867c8137171432540958b62079c0014083842e378a040c01f0129014606f806f000617942f685690ace0a940ac8700809f02d432640398c7218bc4cb40058a560012019cd0b006600940eb82150446087c1aa8bcd05fa134c2db82310102065c0c88543093601441b7848b007215c43bf811102ea00d61d1838d074900ce01281d7042a088c10f803306aa2f3417e824d0b6e08c4040804f032e0fec5d2856518ca13ac01a404b8a42012a032c6df07e501462e6842f010610aa012c025014e00041d4404f82d605c4019855d016d009601280a70066367410a85d3179a087c0b881630136064c36f805700a201942ae804e80cb1b7c29c810b009f03d402782dc80a3085469e85d3101e01440ec81e714d608c2028c2151a7a203c36f8171179a01440f582670b4e014c24b84cd0795014610a8d3d0f7a203c36f816b0066087c5d280b31b3a2f3411181c703b6074c2ae8051088215bc11688490c8204841d18255075e055c22f853a804b174c10a8223043e00cc07681db004a13dc0b882ef0149009601980ed1a7a2f34053817102c605ac04d855d00a202940328d9b101e1ef4116805706d614ec27f83a107461a3412c400f804a003a05bcd130a7102ce12280bb00e102c60298be0806b325c15280e9006902961eb8b5916a6175c5ab409383ea08a431181c30d15023e250828b013e11b2023c00d0026011a044c06f0005021665c81a880ef0ee42258d8680e33484655403b80762194162885880770b2416a88f880530d4c330400f868614a4252801f05761244185400581961f8a000c085007600ac011800f05ce080c2e9815113e22ddc5ae8b75095a02240528aa5005201c403b8b6716e605fc6d986ed16e2013c388813f011e) (ReplayFast.packedGroup 6 0x8f438787dd01aa15244bf4035834e20fc1668139103a20dc0e7854d0d7a1acc1ee870d10c607b40fa8623055a0904047806b094100be01781a7051e00cc0188243059a04e400f8035007a1f942bd86810a9a363c36b81890d861af40e386110b7e1b943598d490fbe0ab43ec81ed07c60de41188383071a0b440c6403d82720b3401a8243003e02fc01e86c30d7a0d9437286b303120ab462f82b103da0f8c3078611179a09ec0e38231045e0b440cb823d131225b43ac838d06f100f616680330a9a20da01ac2430d561aa435a86bd05621824178403384860b3409c8032805f090c1668139005e00140188033834603fc08c8291006609f430782b10e961ada019c243059a1aac352826c8063090c1668139106a069c14785990d821af435686b3055a0ac40f6860f0e1a071c13d402f84860b3409c828d005e069c018883507ba166400186bd03ba1acc3db870c8063158c02783dc805f0a341218275059a04e415380ff02320d94013802f0062179c2b183b28063068c1468139006600c4001805d03ba04b4386866d03da0dda018c1a3054e141c0188061018226e44e6855104a100ce0d1828d011200c4060860d05e100c62cc87e2805f354c1b381110ad2043c31e84c510aa012c01784db0de616941af857d07dd00be08781110ad218f4262885500960dc2013cae9022215a40138051047d00961668139004a26640168935051e090c41c811906ca00e425b402d854600440024025834e0a9c17582cd0b2218d414e82f10d821ab40128935039e20e408280ff024e2ba406b8984804b164415382750486161c0aa4007803e00bc04083e7016a077c0e881d303ba009401689db1352061c0038c3717c222ca012c01f004900be161801f000a000401d80e5004b212c16a888a802334f40e7809310c5000600280b500020044012802d09960aac0ec8d48805b01d40db80b5003e233440088cb07ce227431b81c703a20a5401688b300de024437e874f012e1abc463402d82320a540db80b5003e347c10c805d0e161bf435680971af6231a012c0050002004405a80bf003e061c0128041119a20041f38107113a07440e98295005a31b40f38b6a805b06dc1cc8007118622cc3208d810d622d8c07883190566231a012ccc9000219046c08005016a016c2d98a6b08d500460db80b51a7a073c08f83e709b20042000c005016a00040c38cc9007200942658cd90fde01740358689019e045c0168d3d03ea14ba016ccc9016e20fc6218154804b007c4668801119e22cc1f384d1038e073c39e889c80030014000804101a20082000c0b50002132c66c87ef00ba1a240678383022e20fc05b81be8043007c02088cd1002227446588cf013a218a002c00509f5003e11e8930800b00840128081000a0b8c1d482e1002606c401a814d005a1484291861905860f7411e8599005e1f34360866f0e7604d402e800f02220a7c04387e5038e15ec698824e80430094040800505c600e41708013006a05341ee87e31262008425b811900ba0c043604005806a00b430c8623004a0b0c1ee80050066071c0f0803112620efc2da8994806308f4002803303c2071c01a802d0c32188c01282c30b6a021a002c035010200140108030806700f411780b9015a00b41688623010201740e185f908de05241e38035029a009416183dd1ac600cc3f18931129226244c081ab027900f60128213010100d60128035010100b60128081005a00d61098d3c805b009416183dd01020534016803500020ea402687e30f9a1f4c0d6803d0b310136040803500020ea4016814d004a0b0c1ee81ab047a00fe49889491b2e00f612186c10d7a1ab435982791a82383a01ac02d029a009416183dd002603fc018823d1262252408c8139048603041b2860d096d00c600981b1029a009416183dd0fc600bc3e687d307a21662016c14d004a0b0c1ee808103e60b8466e8bcd046206c400980ad038e076401087e3005e1f343ec859908e61b04361818b0d5a04ec13c87df00530904194402587ba020401280210052004c07f802d009a0534018819509aa00ea018cae9014e04446ab8a9d07aa0cc406f80c916ae07645a681e700622c3c5aa8b490a52036a016c0810c4600b40e1803e805b187c0a683dd0052004c07f8025010208f416a893113d6046406080f9129100a6040802500420f740d58001075200f411e80290c46187c2928143129200b44988d9303fa0a4c4c089951c460f22016c1cf13ba120401f802d031d00a61ee829b010200041d480250356365c360866f047a00f401c802100ba013401a8ae9020612540148ddd126208346a1838d03fe2d3201ac04d0002017407d802d08fe04b46948035022e0464090403f839e34f40fa868a807b020400082d707510096040802505ae0b543f380010f4d00961ee802f004a017414d87e3006718e4621402f8232046c3e682a90fb900961ee829b0fc618e4040800500260b5425b80dd0d7a029c3598025179a089406f850718b20e84029802e804b07b40f981f70fa604e4156824104861f340e784768043001400983dd05360b5401080dd014e0972010c213000a004c16a83dd053608f407f81b1179a34f44b6893108e602bc08c80c112920b8c01c800f096e029c08886c308fa062c1d1813b13120ca422580f6803b171c07c400f87ba)))) (q (q (ReplayFast.packedGroup 6 0x33f401a4037807221d443c886110ee21bc0d6820d05421534238857910d635b435e4033801a003c019886501fa2182019c0310032003c01981cf0e1a07cc4a58943024e23e2019c03100320034499892b024e23c2018c019001a004c0078037006600c40f9870d039e218449988f1020a05a403f892f00ee24b2018c03110ca252c4908cb3039e1a5436082410d4e23e407f880a806700dc00c8031001a00740078013007200cc0d682f110c21af40e786950d6602a43864033806e0064018800d003a00cc0074037802600d60278914806704e465986c30d7a1c3c33d86b3093a33f40f68bcd19961c3431186190a46073c4998929080224bc0c38485125a0e4c0714031851a0aa410d4019801a003c00980390fee20d440e8839041a073c016882b0e1a20dc239851f03da07cc41185bd19fa1acc35a86bd0e3232cc2bc828d055220ba006c01d001e004c01c80bf001a1fdc41a8839034e205414784b700621b0436188230d4e1ab433d81f319be1c343118619038e35ec417803307aa005441b857b003209fc4188117018500ce40a8101105a156c33c8271005220c200ac0b505e60252006c11904ea00740078013007202d40d6829505e2003436086bd0cde1ab43598025006607b40fa801505d600d4179803701fe04d4574805d000616cc64b8d5303b6011a01bc8f919fa245201ac101077500ce0078295002600e40d6801d05e21b0435680251996148401982eb0a220892019c295001e004c01c81ad003a0bc436086ad0e1a0744012809f013217040198bcd19961484635808d052a00e40d682f10d821ab438681c71af6187c05a801505d600d40dd80d30a66221403e877302c210fa01ac073008a2ba427a80ff121500ce14a800f002600e40d6801d05e21b04356870d038e35ec012800d01d60bac574801501fe1094080402583e6337c386861f038e074413c82410582167c0a385c113a5007600782c301ca00ea006c295035a003c009803905e21b0436186bd0e761c3c359800d1a921c3443181ed03e6146c00e857b004a00cc432805f10d500ce2008cfd128e25240c3831d127900964b7899701aa0c740a5818712b9007643b899919fa252a006c295001e02d408c8013007206b417886c10d5a1eec33781c703a20efc13c8d7b10ee09044c18913020a00cc09a894b00ba00340f98cdf0b82187c4e982c08027004c13a800f00a200ec2e98015003a244440a81a70c72018c08c82f10d8219bc3568025038e0efc6bd89131216042c08083b6804b09d440a8063034e244431c82f10d7a1acc361870f0d821cec02888f91a921c34431890703da020c30c861f19b624340128913063a03544808c79121d00960258395098a10c40808036802b09d401d87f710ea219442c81ad00c604642cc82430d821af435686b304f209f40e3860f055e1c32009c00f00a200ec009820d039e00b43868863060620fc0f680830c4600543fb887510ee219443581ad0b321b0c35e870f0d66035466d887310e21d6404d844d01e6371200ac00f0026073c38681ed005a20fc10680510076174c00e89111226205448388f9034e166436186bd0e1e1acc06a8cdb121e02cc4864013801e01444908861103a00f4478400f8026003c2e9801d09f5003e01a8059002606940ca84fb00ae00e41d48005051a32cc11e86bf0e62003c02183dd0b72187c169803f092a014c2e781d30db61d82007c013000a0a341d48cb30d7e1cc402c823d006a003c27d8027132a00541498989004a252202cc05907b900962e8802480b3004c002828d075232cc36086a7006a1f340ca84fb00ae00e407f82a500861d842a980c506ea1f7c2e887d280af07940024053802607cc118861f0086009201ac013000a0f7427d819501fe073c269803504560bac2768ae8809f007443c4043803a0b7c2e9800507ba0d9c07f804f00a60bac5748111014e08940eb81f71122079464b835701de221442387730085014e01a8004809f0f7407f801d0ba6001416f85ab040a083c0888ae905d600d60eb81c300b1009600e85d3004a001401a82a503e6073c1c3856a806b00740f9804f045e065c1608df70069013e1bf8004806b009c58480ff07b9009e2ab813f047a1f92012c00503e60bea00ec035004a0b8c00e4025804e0094026c04d0fa5009e01a8027107e0094028803b1296252441181a70a9a1b0439d804f128e061c0dd8737127a25042ac834a809f18d40894035804a06544a681f307521c3402781cf1269009e0128035004e06544a683a9009f07cc14781a719be1c344cb80391072187c0e3859901fe0464360866f0d5a04d413c805d04820b0409b89d3011a056a013c63d004e012c027805185c60392027c0b50076252441181a7051e166408c86c10cde1ab409a87bb00ba000c2d8404b8ac6013a013c005004e012c026c23d1291012e17184d50b8e148c2908367058d009e00283dd01fe1f4c17182d5004d00d60168921126a0b8c072802f801e1f32012c025005e00d4016881d007b00d4016800f0f9a24c431c80ff00c600dc2188549125e02140868929021624aa01ac139107e00d407f803d12660a9431a815b011a001431a813102260174296892e807b20fc153820d039e039c07f82cd007a26544c1863900d900f607f81a3059a18d4093854d006e26044b386c30862) (ReplayFast.packedGroup 5 0x22cc46284df02162dfc1a7400f8c8204ac433400d803e002c4008041119e00144668863038e073c44e8021198a0d1a005c00d0002003c15281cf0016225400884fb002600541f083dd035a007c58c8b2305ce0be41d48647071e01e42bb85750a52129427287830501005600a800f001a000400883e107ba06b414684fb002600ec360873b0b3601e42a985590752103c24a82e70ec50056006800f000200440e38015092a12cc00583e107ba06b414682a509f609d400981c900761a3c36086bf0da21a9c39d87310032005c17383a9004e09bc12080a5003615cc6eb401b85161284051853c80330a3407d814f04da2554091824107c9005e006800100223524574807b002e0ea4664802307460e345c24017801a0004008828d004e09bc12080a5022a05ec6aa828a8017002c00b4015801e0034000801107c20f740d684fb002609cc209803a802700340008011058a0b5c1d486750031003e00680130022004c146800f001a0f7427d81ad1abe0ea46648675002a0b1400cc12f047a1f4a00ac5990dde263a009c0010019003e007800d00020f74008c0b503c6132a007c00f0d7e1cc436086ad0d4e003408c8011002618bc00c8001003a02d40db84cb0142016c01280150f76019c035816d016e1d6c218844f082a0ec400d401d892a13ec16b81030ab600741384019801a360400080150032263c11e87e080331b04356800f001a3604000801509f6007413c81c7002618bc361870f003100760068241048601341708070803300340008d81002a35241c58a228027003c00881ad0d8219bc006801300020ea400ac0b50996152c1554013823200346c0897b001a0ea405a84cb122a0174081812c80231af4359800d19920b9c33a802b0c7a1b743b28011128e243c0ce898680231b043378011121a02ac4b940118d7a1acc361870f0dc204a44a08c5f1211003e016802f001a02d426581e300010036009800d002200b44308935002a32cc35e86b3001d0056008802d00c60062007c019001a004401688610346004c49a801d001e1b0436186a70cf600c449081f319be186403188f101fe00cc00a89290ab619e41388029125900ce0068011005a23c44308019002600e46b1837a806319ec009800d002200b449a800f10c2006400e8039027233f424e81ed1252332c30c80151ac60dec47840118032003400e8013007200c40198037034604e400889351266358c49585bd009211c42bc86c30d7a062c6ca86b31a95004600c800f002600740068031006600dc0d18039006a1acc35e82f1051a004201dc2a10a9900d600781cf0e1a07b40198013003a003400c8031006e)) (q (ReplayFast.packedGroup 2 0x332c0d68055038e074c0ee86c100061ab42a985a30b52081421a82790b72090c3b388ad18b60022002c00b039e0f9c04040018016010400680cd003e002c400889d023200340208001000a2334003884b017e02d44318ccb0346041c0e38639052a166436086c30d5a1c3c3dd8d7b118e003c465821917fe) (q (ReplayFast.packedGroup 1 0x2040d68599016a218c36081c703a61ab41df87bb01b2233a001c003000a0a940004003803e002c4688005113a0004146804101022004003888b10c6) (ReplayFast.packedGroup 0 0x2c00f8005113a200408c8003000e2334000828d0082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19395 : (runProg 6 (evenMask 217) (s19395,get4 s19395 0) p19395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h76 h82 h84 h87 h88 h90 h96 h102 h108 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s19395 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u81 81),Z6532,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2184 u108 108),(R (R Z7846 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3226⟩,⟨⟨(R u65 Z226 65),(R Z5187 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,(R (R Z6876 u44 44) u108 108),Z1369,Z1369⟩,Z2478,Z3463⟩,⟨⟨Z472,(R (R (R Z5542 u38 38) u90 90) u102 102),Z472,Z472⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7159,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2753,Z3745⟩,⟨⟨Z723,(R (R (R Z5804 u38 38) u102 102) u120 120),Z723,Z723⟩,⟨Z2025,Z7687,Z2025,Z2025⟩,(R u127 Z3049 127),(R (R Z4608 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4989 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1120 82),(R (R Z6656 u44 44) u108 108),(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z2318,(R u127 Z3255 127)⟩,⟨⟨Z287,Z5345,Z287,Z287⟩,⟨(R u32 Z1413 32),Z6973,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u113 Z2537 113),Z3555⟩,⟨⟨(R u79 Z551 79),(R (R Z5589 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1789,(R (R Z7365 u44 44) u108 108),Z1789,Z1789⟩,(R u127 (R u87 Z2847 87) 127),Z3810⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5840 u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z2079 u102 102) u120 120),Z7715,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3099,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5054 u76 76) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1235,(R (R Z6743 u44 44) u108 108),Z1235,Z1235⟩,Z2361,(R u127 Z3296 127)⟩,⟨⟨(R u24 Z356 24),Z5381,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1499 u95 95),(R (R Z7028 u44 44) u108 108),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2633 113),Z3616⟩,⟨⟨(R u79 Z646 79),(R (R Z5673 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1831,(R (R Z7583 u44 44) u108 108),Z1831,Z1831⟩,(R u113 Z2943 113),Z3864⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6028,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2116,Z7739,Z2116,Z2116⟩,(R u127 Z3151 127),(R Z4813 u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z5118 u38 38) u102 102),Z159,Z159⟩,⟨Z1295,Z6836,Z1295,Z1295⟩,(R Z2396 u102 102),Z3376⟩,⟨⟨Z406,Z5404,Z406,Z406⟩,⟨Z1534,Z7115,Z1534,Z1534⟩,(R (R Z2694 u114 114) u120 120),Z3670⟩,⟨⟨Z697,(R Z5771 u120 120),Z697,Z697⟩,⟨(R Z1892 u38 38),Z7653,(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2990,(R Z4180 u120 120)⟩,⟨⟨(R u84 Z1006 84),Z6344,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2146,Z7779,Z2146,Z2146⟩,Z3200,(R (R Z4872 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4948 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1080 24),Z6556,(R u24 Z1080 24),(R u24 Z1080 24)⟩,(R Z2188 u108 108),(R u63 Z3232 63)⟩,⟨⟨(R u65 Z239 65),(R Z5330 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1392 u95 95),Z6891,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R Z2505 u108 108),Z3500⟩,⟨⟨Z484,(R (R (R Z5552 u38 38) u90 90) u102 102),Z484,Z484⟩,⟨(R Z1734 u38 38),(R (R Z7166 u44 44) u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2777 u38 38),Z3759⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5808 u38 38) u102 102) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2038,Z7693,Z2038,Z2038⟩,(R u127 Z3057 127),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5019 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1168 87),(R (R Z6684 u44 44) u108 108),(R u87 Z1168 87),(R u87 Z1168 87)⟩,Z2343,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R Z296 u102 102),Z5351,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1452,Z6980,Z1452,Z1452⟩,(R u49 Z2544 49),Z3572⟩,⟨⟨Z576,(R (R Z5618 u38 38) u102 102),Z576,Z576⟩,⟨Z1813,Z7423,Z1813,Z1813⟩,(R u24 Z2872 24),Z3817⟩,⟨⟨(R u15 Z762 15),Z5852,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,Z7719,Z2083,Z2083⟩,Z3110,Z4761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5078,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1273,Z6782,Z1273,Z1273⟩,(R Z2374 u38 38),Z3320⟩,⟨⟨(R u24 Z369 24),(R (R Z5385 u38 38) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u32 Z1503 32),Z7066,(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2647,Z3632⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1845,Z7633,Z1845,Z1845⟩,(R u113 Z2953 113),Z3875⟩,⟨⟨(R (R Z939 u20 20) u23 23),Z6088,(R (R Z939 u20 20) u23 23),(R (R Z939 u20 20) u23 23)⟩,⟨Z2128,Z7752,Z2128,Z2128⟩,(R u127 Z3162 127),(R Z4819 u90 90)⟩⟩,⟨⟨⟨Z174,Z5137,Z174,Z174⟩,⟨Z1304,(R (R Z6843 u44 44) u108 108),Z1304,Z1304⟩,(R Z2400 u102 102),Z3418⟩,⟨⟨(R u65 Z434 65),(R Z5415 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7123 u44 44) u108 108),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u49 Z2717 49),Z3701⟩,⟨⟨Z706,(R (R Z5791 u38 38) u102 102),Z706,Z706⟩,⟨(R Z1919 u102 102),(R (R Z7668 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3003,(R (R Z4280 u38 38) u102 102)⟩,⟨⟨(R u84 Z1016 84),Z6444,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2156,(R (R Z7789 u44 44) u108 108),Z2156,Z2156⟩,Z3211,(R Z4886 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4967 u76 76) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1092 24),(R (R Z6584 u44 44) u108 108),(R u24 Z1092 24),(R u24 Z1092 24)⟩,(R Z2212 u44 44),(R u63 Z3238 63)⟩,⟨⟨(R Z271 u38 38),(R Z5334 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1397,Z6921,Z1397,Z1397⟩,(R u49 Z2514 49),Z3506⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1759 u102 102) u114 114),Z7336,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R (R (R Z2800 u102 102) u114 114) u120 120),Z3763⟩,⟨⟨(R u79 Z744 79),(R (R Z5812 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2048,(R (R Z7700 u44 44) u108 108),Z2048,Z2048⟩,Z3071,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z6716,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,Z2348,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z328 79),Z5362,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1470 u31 31),(R (R Z6987 u44 44) u108 108),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u49 Z2597 49),Z3579⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5622 u38 38) u102 102) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1818,Z7434,Z1818,Z1818⟩,Z2912,Z3847⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5867 u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2096,(R (R Z7726 u44 44) u108 108),Z2096,Z2096⟩,(R Z3120 u108 108),Z4789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5082,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6822,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,Z2380,Z3327⟩,⟨⟨Z392,(R (R Z5389 u38 38) u102 102),Z392,Z392⟩,⟨Z1510,Z7096,Z1510,Z1510⟩,Z2664,Z3639⟩,⟨⟨Z671,(R Z5706 u120 120),Z671,Z671⟩,⟨Z1854,(R (R Z7638 u44 44) u108 108),Z1854,Z1854⟩,Z2961,Z3882⟩,⟨⟨(R u87 (R u84 Z949 84) 87),Z6156,(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨Z2134,Z7758,Z2134,Z2134⟩,(R u127 Z3166 127),Z4839⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5160 u38 38) u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1311,Z6853,Z1311,Z1311⟩,(R u63 (R u15 Z2420 15) 63),Z3437⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z7130,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u113 Z2732 113),Z3716⟩,⟨⟨Z715,(R (R Z5796 u38 38) u102 102),Z715,Z715⟩,⟨Z1978,(R (R Z7673 u44 44) u108 108),Z1978,Z1978⟩,(R (R Z3017 u90 90) u114 114),Z4308⟩,⟨⟨Z1048,(R (R Z6475 u44 44) u108 108),Z1048,Z1048⟩,⟨Z2170,(R (R Z7818 u44 44) u108 108),Z2170,Z2170⟩,Z3218,(R Z4901 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4977 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z6616,Z1110,Z1110⟩,(R Z2240 u108 108),(R u127 Z3250 127)⟩,⟨⟨Z276,Z5340,Z276,Z276⟩,⟨Z1404,Z6937,Z1404,Z1404⟩,(R u113 Z2530 113),Z3524⟩,⟨⟨(R u15 Z518 15),(R Z5571 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1770,(R (R Z7348 u44 44) u108 108),Z1770,Z1770⟩,(R (R (R Z2805 u102 102) u114 114) u120 120),Z3774⟩,⟨⟨(R u79 Z750 79),(R (R Z5816 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2065,(R (R Z7707 u44 44) u108 108),Z2065,Z2065⟩,(R Z3094 u44 44),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z6726 u44 44) u108 108),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,Z2354,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z5376,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z1494 u95 95),(R (R Z6996 u44 44) u108 108),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2622 113),Z3596⟩,⟨⟨(R u15 Z621 15),(R Z5647 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1824,Z7567,Z1824,Z1824⟩,(R u49 Z2929 49),Z3858⟩,⟨⟨(R u79 Z788 79),Z5959,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2110,Z7730,Z2110,Z2110⟩,Z3124,Z4793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1289,Z6830,Z1289,Z1289⟩,Z2387,Z3355⟩,⟨⟨Z401,Z5395,Z401,Z401⟩,⟨(R u32 Z1514 32),Z7111,(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2681,Z3654⟩,⟨⟨Z691,(R (R (R Z5758 u38 38) u102 102) u120 120),Z691,Z691⟩,⟨Z1863,Z7642,Z1863,Z1863⟩,Z2981,Z3988⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R (R Z6276 u44 44) u108 108),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2142,Z7765,Z2142,Z2142⟩,Z3195,(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5164 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1362 u31 31),Z6867,(R Z1362 u31 31),(R Z1362 u31 31)⟩,(R u127 (R u79 Z2446 79) 127),Z3454⟩,⟨⟨Z455,(R (R (R Z5523 u38 38) u90 90) u102 102),Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7135,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2743 113),Z3735⟩,⟨⟨Z719,(R (R Z5800 u38 38) u102 102),Z719,Z719⟩,⟨Z2001,(R (R Z7681 u44 44) u108 108),Z2001,Z2001⟩,(R u63 Z3024 63),Z4560⟩,⟨⟨Z1057,Z6512,Z1057,Z1057⟩,⟨Z2180,(R (R Z7826 u44 44) u108 108),Z2180,Z2180⟩,Z3222,(R (R Z4918 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4944 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,Z6540,Z1076,Z1076⟩,⟨(R Z2185 u108 108),(R (R Z7847 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3227⟩,⟨⟨(R u65 Z227 65),(R Z5190 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1371,Z6885,Z1371,Z1371⟩,(R Z2479 u44 44),Z3465⟩,⟨⟨Z475,(R (R Z5548 u90 90) u120 120),Z475,Z475⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7162,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2768,Z3746⟩,⟨⟨(R u15 Z727 15),(R (R Z5805 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2030,Z7688,Z2030,Z2030⟩,(R u127 Z3050 127),(R (R (R Z4609 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1121 82),Z6668,(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z2319,(R u127 Z3257 127)⟩,⟨⟨Z290,Z5346,Z290,Z290⟩,⟨(R u84 Z1429 84),Z6975,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R u113 (R Z2540 u81 81) 113) u114 114),Z3559⟩,⟨⟨(R u79 Z555 79),(R Z5595 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1799,(R (R Z7372 u44 44) u108 108),Z1799,Z1799⟩,(R u127 (R u87 Z2850 87) 127),Z3811⟩,⟨⟨(R u15 Z759 15),Z5845,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2080 u102 102) u120 120),Z7716,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3101,Z4752⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5074 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1236,Z6746,Z1236,Z1236⟩,Z2364,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u24 Z359 24),(R (R Z5382 u38 38) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1500,Z7034,Z1500,Z1500⟩,(R u113 Z2635 113),Z3618⟩,⟨⟨(R u79 Z647 79),(R (R Z5674 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1834,Z7587,Z1834,Z1834⟩,(R u113 Z2946 113),Z3866⟩,⟨⟨(R u84 (R u82 Z902 82) 84),Z6032,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z2119,(R (R Z7743 u44 44) u108 108),Z2119,Z2119⟩,(R u127 Z3152 127),(R Z4814 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5124 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1298,Z6837,Z1298,Z1298⟩,Z2397,Z3378⟩,⟨⟨(R u1 Z414 1),Z5406,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1535,Z7116,Z1535,Z1535⟩,Z2700,Z3680⟩,⟨⟨Z702,(R Z5776 u120 120),Z702,Z702⟩,⟨(R Z1894 u38 38),(R (R Z7655 u44 44) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2992,(R Z4260 u90 90)⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),Z6412,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2153,Z7780,Z2153,Z2153⟩,Z3201,(R (R (R Z4873 u38 38) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4950 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,Z6564,Z1086,Z1086⟩,Z2189,(R u63 Z3233 63)⟩,⟨⟨Z244,(R (R (R Z5331 u38 38) u90 90) u102 102),Z244,Z244⟩,⟨(R Z1393 u95 95),Z6894,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u49 Z2509 49),Z3501⟩,⟨⟨Z492,(R (R (R Z5553 u38 38) u90 90) u102 102),Z492,Z492⟩,⟨(R Z1735 u38 38),Z7169,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2778 u38 38),Z3760⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5809 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2039,Z7694,Z2039,Z2039⟩,(R u127 Z3061 127),(R Z4661 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1171 87),(R (R Z6688 u44 44) u108 108),(R u87 Z1171 87),(R u87 Z1171 87)⟩,Z2344,(R u63 Z3265 63)⟩,⟨⟨(R Z298 u102 102),Z5353,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1454,Z6981,Z1454,Z1454⟩,(R u49 Z2546 49),Z3574⟩,⟨⟨Z579,(R (R Z5619 u38 38) u102 102),Z579,Z579⟩,⟨Z1814,Z7427,Z1814,Z1814⟩,(R u24 Z2875 24),Z3823⟩,⟨⟨(R u15 Z763 15),Z5853,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2084,(R (R Z7723 u44 44) u108 108),Z2084,Z2084⟩,Z3112,(R Z4785 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5079 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1274,(R (R Z6788 u44 44) u108 108),Z1274,Z1274⟩,Z2375,Z3324⟩,⟨⟨(R u24 Z372 24),(R (R Z5386 u38 38) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u32 Z1504 32),Z7075,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2652,Z3633⟩,⟨⟨(R u79 Z658 79),(R (R Z5678 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1848,Z7635,Z1848,Z1848⟩,(R u113 Z2955 113),Z3879⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6096,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2130,Z7753,Z2130,Z2130⟩,(R u127 Z3163 127),(R (R Z4823 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5157 u38 38) u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1307,Z6845,Z1307,Z1307⟩,Z2401,Z3420⟩,⟨⟨(R u65 Z437 65),Z5417,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1549 u90 90) u96 96),Z7124,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u49 Z2719 49),Z3703⟩,⟨⟨Z708,(R (R Z5792 u38 38) u102 102),Z708,Z708⟩,⟨(R Z1920 u102 102),Z7670,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z3013 u90 90) u114 114),Z4284⟩,⟨⟨(R (R u84 Z1021 84) u88 88),Z6451,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2167,(R (R Z7798 u44 44) u108 108),Z2167,Z2167⟩,Z3213,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4969 u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1107 82),Z6596,(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R Z2214 u44 44),(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R Z272 u38 38),(R Z5336 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1398,(R (R Z6927 u44 44) u108 108),Z1398,Z1398⟩,(R u49 Z2518 49),Z3517⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z7338 u44 44) u108 108),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R (R Z2801 u114 114) u120 120),Z3764⟩,⟨⟨(R u79 Z746 79),(R (R Z5813 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2049,Z7701,Z2049,Z2049⟩,Z3082,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z6719,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,Z2349,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z5373 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1471 u31 31),Z6988,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u49 Z2598 49),Z3589⟩,⟨⟨(R Z590 u44 44),(R (R Z5623 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1819,(R (R Z7439 u44 44) u108 108),Z1819,Z1819⟩,(R u49 Z2917 49),Z3848⟩,⟨⟨(R u15 Z767 15),(R Z5869 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2105,Z7727,Z2105,Z2105⟩,(R Z3121 u108 108),(R (R Z4790 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5084,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6824 u44 44) u108 108),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,Z2381,Z3328⟩,⟨⟨Z394,Z5390,Z394,Z394⟩,⟨(R u32 Z1511 32),Z7107,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R Z2669 u20 20),Z3641⟩,⟨⟨Z688,(R (R Z5753 u38 38) u102 102),Z688,Z688⟩,⟨Z1856,Z7639,Z1856,Z1856⟩,Z2965,Z3885⟩,⟨⟨(R u87 (R u84 Z950 84) 87),Z6164,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z2135,(R (R Z7760 u44 44) u108 108),Z2135,Z2135⟩,Z3177,(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z5161 u38 38) u102 102),Z194,Z194⟩,⟨(R Z1314 u18 18),(R (R Z6858 u44 44) u108 108),(R Z1314 u18 18),(R Z1314 u18 18)⟩,(R u63 (R u15 Z2421 15) 63),Z3439⟩,⟨⟨(R u65 Z449 65),(R (R Z5518 u90 90) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1659,Z7131,Z1659,Z1659⟩,(R u113 Z2733 113),Z3718⟩,⟨⟨Z716,(R (R Z5797 u38 38) u102 102),Z716,Z716⟩,⟨Z1989,(R (R Z7678 u44 44) u108 108),Z1989,Z1989⟩,Z3018,(R Z4372 u90 90)⟩,⟨⟨(R u87 Z1051 87),(R (R Z6476 u44 44) u108 108),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2171,(R (R Z7823 u44 44) u108 108),Z2171,Z2171⟩,Z3219,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4981 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z6624,Z1111,Z1111⟩,Z2241,(R u127 Z3251 127)⟩,⟨⟨Z281,Z5342,Z281,Z281⟩,⟨(R u32 Z1406 32),Z6943,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R u113 Z2531 113),Z3525⟩,⟨⟨(R u15 Z519 15),(R (R Z5574 u90 90) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1771,Z7349,Z1771,Z1771⟩,Z2806,Z3793⟩,⟨⟨(R u79 Z751 79),(R Z5820 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2074,Z7708,Z2074,Z2074⟩,(R Z3095 u44 44),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5033 u76 76) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1198 24),Z6729,(R u24 Z1198 24),(R u24 Z1198 24)⟩,Z2355,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z5378,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1495 u95 95),Z6999,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2623 113),Z3613⟩,⟨⟨(R u15 Z622 15),(R Z5650 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1825,Z7571,Z1825,Z1825⟩,(R u49 Z2930 49),Z3860⟩,⟨⟨(R u79 Z793 79),Z5992,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2112,Z7734,Z2112,Z2112⟩,(R u63 Z3127 63),Z4795⟩⟩,⟨⟨⟨Z139,(R Z5108 u90 90),Z139,Z139⟩,⟨Z1291,Z6832,Z1291,Z1291⟩,Z2390,Z3357⟩,⟨⟨(R Z402 u88 88),Z5399,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u32 Z1515 32),Z7112,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u84 Z2682 84),Z3661⟩,⟨⟨Z692,(R (R Z5759 u38 38) u102 102),Z692,Z692⟩,⟨(R Z1866 u108 108),Z7645,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2984,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z6288,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2143,Z7767,Z2143,Z2143⟩,Z3196,(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5175 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1363 u31 31),Z6868,(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u127 (R u79 Z2447 79) 127),Z3456⟩,⟨⟨Z459,(R Z5528 u90 90),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2744 113),Z3737⟩,⟨⟨Z720,(R (R Z5801 u38 38) u102 102),Z720,Z720⟩,⟨Z2002,Z7683,Z2002,Z2002⟩,(R u63 Z3025 63),(R Z4580 u120 120)⟩,⟨⟨Z1058,(R (R Z6516 u44 44) u108 108),Z1058,Z1058⟩,⟨Z2181,(R (R Z7834 u44 44) u108 108),Z2181,Z2181⟩,Z3223,(R (R Z4938 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4945 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1078 24),Z6548,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2186 u108 108),Z7852,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3228⟩,⟨⟨(R u65 Z232 65),(R Z5327 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1389 u95 95),Z6889,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R Z2503 u108 108),Z3467⟩,⟨⟨Z478,(R Z5550 u90 90),Z478,Z478⟩,⟨Z1712,(R (R Z7164 u44 44) u108 108),Z1712,Z1712⟩,(R Z2774 u38 38),Z3756⟩,⟨⟨(R u15 Z731 15),(R (R Z5806 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2035,Z7690,Z2035,Z2035⟩,(R u127 Z3051 127),(R (R (R Z4612 u38 38) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u88 88),(R (R Z6676 u44 44) u108 108),(R Z1126 u88 88),(R Z1126 u88 88)⟩,Z2328,(R u127 Z3258 127)⟩,⟨⟨Z294,Z5348,Z294,Z294⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6977 u44 44) u108 108),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u49 Z2542 49),Z3564⟩,⟨⟨(R u79 Z556 79),(R (R Z5608 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1800,(R (R Z7389 u44 44) u108 108),Z1800,Z1800⟩,(R u127 (R u87 Z2852 87) 127),Z3813⟩,⟨⟨(R u15 Z760 15),Z5848,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2081 u120 120),Z7717,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3106,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5075,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1259,Z6768,Z1259,Z1259⟩,Z2367,Z3317⟩,⟨⟨(R u24 Z365 24),(R (R Z5383 u38 38) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u32 Z1501 32),Z7057,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u113 Z2636 113),Z3619⟩,⟨⟨(R u79 Z648 79),(R (R Z5675 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1837,(R (R Z7600 u44 44) u108 108),Z1837,Z1837⟩,(R u113 Z2947 113),Z3868⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z6060,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z2121,(R (R Z7749 u44 44) u108 108),Z2121,Z2121⟩,(R u127 Z3153 127),(R Z4816 u90 90)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5129 u38 38) u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1300,Z6839,Z1300,Z1300⟩,(R Z2398 u102 102),Z3380⟩,⟨⟨(R u1 Z415 1),Z5407,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1536,Z7117,Z1536,Z1536⟩,(R u49 Z2706 49),Z3686⟩,⟨⟨Z704,(R Z5787 u120 120),Z704,Z704⟩,⟨(R Z1896 u38 38),Z7660,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2994,Z4264⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),Z6428,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2154,Z7781,Z2154,Z2154⟩,Z3208,(R (R Z4874 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4951 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1090 24),Z6568,(R u24 Z1090 24),(R u24 Z1090 24)⟩,Z2203,(R u63 Z3235 63)⟩,⟨⟨Z247,(R Z5332 u90 90),Z247,Z247⟩,⟨Z1394,(R (R Z6896 u44 44) u108 108),Z1394,Z1394⟩,(R u49 Z2510 49),Z3503⟩,⟨⟨Z503,(R (R (R Z5554 u38 38) u90 90) u102 102),Z503,Z503⟩,⟨Z1736,Z7170,Z1736,Z1736⟩,(R Z2779 u38 38),Z3761⟩,⟨⟨(R u79 Z742 79),(R (R Z5810 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2040,Z7695,Z2040,Z2040⟩,(R u127 Z3062 127),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1174 87),Z6696,(R u87 Z1174 87),(R u87 Z1174 87)⟩,Z2345,(R u63 Z3267 63)⟩,⟨⟨Z300,(R (R Z5354 u38 38) u102 102),Z300,Z300⟩,⟨(R Z1468 u31 31),Z6982,(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R u49 Z2547 49),Z3575⟩,⟨⟨Z586,(R (R Z5620 u38 38) u102 102),Z586,Z586⟩,⟨Z1815,(R (R Z7429 u44 44) u108 108),Z1815,Z1815⟩,(R u24 Z2878 24),Z3829⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5861 u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2089,(R (R Z7724 u44 44) u108 108),Z2089,Z2089⟩,(R Z3118 u108 108),Z4786⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5080,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1277,(R (R Z6813 u44 44) u108 108),Z1277,Z1277⟩,Z2377,Z3325⟩,⟨⟨Z383,(R (R (R Z5387 u38 38) u102 102) u120 120),Z383,Z383⟩,⟨Z1506,(R (R Z7077 u44 44) u108 108),Z1506,Z1506⟩,Z2658,Z3635⟩,⟨⟨(R u79 Z659 79),(R (R Z5679 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1850,Z7636,Z1850,Z1850⟩,(R u113 Z2956 113),Z3880⟩,⟨⟨(R Z941 u20 20),Z6119,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2131,(R (R Z7754 u44 44) u108 108),Z2131,Z2131⟩,(R u127 Z3164 127),(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5158 u38 38) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1309 u18 18),Z6849,(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u63 (R u15 Z2411 15) 63),Z3432⟩,⟨⟨(R u65 Z440 65),(R Z5509 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1552 u90 90) u96 96),Z7125,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u113 Z2727 113),Z3704⟩,⟨⟨Z709,(R (R (R Z5793 u38 38) u102 102) u120 120),Z709,Z709⟩,⟨(R Z1922 u102 102),Z7671,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z3015 u90 90) u114 114),Z4292⟩,⟨⟨Z1023,Z6456,Z1023,Z1023⟩,⟨Z2168,(R (R Z7809 u44 44) u108 108),Z2168,Z2168⟩,Z3214,(R Z4891 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1108 82),Z6608,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R Z2236 u108 108),(R u127 Z3248 127)⟩,⟨⟨(R Z273 u38 38),(R (R Z5337 u90 90) u120 120),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u32 Z1400 32),Z6930,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u49 Z2522 49),Z3519⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5558 u38 38) u90 90) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1763 u102 102) u114 114),Z7342,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R (R (R Z2802 u102 102) u114 114) u120 120),Z3765⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5814 u38 38) u102 102) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2050,Z7703,Z2050,Z2050⟩,Z3086,(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z6720,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,Z2351,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z5374,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1478,Z6989,Z1478,Z1478⟩,(R u49 Z2610 49),Z3591⟩,⟨⟨(R Z591 u44 44),(R (R Z5624 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1821,(R (R Z7448 u44 44) u108 108),Z1821,Z1821⟩,(R u49 Z2920 49),Z3849⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5870 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2107,Z7728,Z2107,Z2107⟩,(R Z3122 u108 108),Z4791⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5086,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6828,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2384,Z3351⟩,⟨⟨Z397,Z5391,Z397,Z397⟩,⟨(R u32 Z1512 32),Z7108,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R Z2670 u20 20),Z3642⟩,⟨⟨Z689,(R (R Z5756 u38 38) u102 102),Z689,Z689⟩,⟨Z1857,Z7640,Z1857,Z1857⟩,Z2977,Z3886⟩,⟨⟨(R u87 Z960 87),Z6168,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2136,(R (R Z7761 u44 44) u108 108),Z2136,Z2136⟩,Z3184,(R (R Z4859 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R Z6864 u44 44) u108 108),Z1341,Z1341⟩,(R u127 (R u79 Z2437 79) 127),Z3451⟩,⟨⟨(R u65 Z450 65),(R Z5519 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7132 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2738 113),Z3719⟩,⟨⟨Z717,(R (R Z5798 u38 38) u102 102),Z717,Z717⟩,⟨Z1990,(R (R Z7679 u44 44) u108 108),Z1990,Z1990⟩,(R u63 Z3019 63),(R (R (R Z4388 u38 38) u90 90) u102 102)⟩,⟨⟨(R u87 Z1052 87),Z6492,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2172,(R (R Z7824 u44 44) u108 108),Z2172,Z2172⟩,Z3220,(R Z4905 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1112,Z6628,Z1112,Z1112⟩,Z2300,(R u127 Z3253 127)⟩,⟨⟨Z284,(R (R Z5343 u38 38) u102 102),Z284,Z284⟩,⟨(R u32 Z1407 32),Z6971,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u113 Z2532 113),Z3547⟩,⟨⟨(R u15 Z531 15),(R (R Z5581 u90 90) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1783,Z7351,Z1783,Z1783⟩,(R u63 Z2808 63),Z3794⟩,⟨⟨(R u79 Z753 79),(R Z5835 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z7713 u44 44) u108 108),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,(R Z3096 u44 44),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5039 u76 76) u120 120),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z6736,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,Z2358,(R u127 Z3291 127)⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z5379 u120 120),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1496 u95 95),(R (R Z7004 u44 44) u108 108),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2624 113),Z3614⟩,⟨⟨(R u15 Z634 15),(R (R Z5663 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1828,Z7577,Z1828,Z1828⟩,(R u49 Z2932 49),Z3861⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6000,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2113,(R (R Z7736 u44 44) u108 108),Z2113,Z2113⟩,(R u63 Z3128 63),Z4797⟩⟩,⟨⟨⟨Z141,(R (R Z5112 u90 90) u120 120),Z141,Z141⟩,⟨Z1292,(R (R Z6834 u44 44) u108 108),Z1292,Z1292⟩,Z2393,Z3359⟩,⟨⟨(R Z403 u88 88),(R Z5400 u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u32 Z1516 32),(R (R Z7113 u44 44) u108 108),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R u84 Z2683 84),Z3666⟩,⟨⟨Z694,(R (R Z5760 u38 38) u102 102),Z694,Z694⟩,⟨(R Z1868 u108 108),(R (R Z7647 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2986,(R Z4060 u76 76)⟩,⟨⟨(R u84 Z1004 84),Z6320,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2144,(R (R Z7771 u44 44) u108 108),Z2144,Z2144⟩,Z3197,(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5176,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1364 u31 31),(R (R Z6869 u44 44) u108 108),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2454,Z3458⟩,⟨⟨Z463,(R (R Z5529 u90 90) u120 120),Z463,Z463⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7140 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2745 113),Z3739⟩,⟨⟨Z721,(R (R Z5802 u38 38) u102 102),Z721,Z721⟩,⟨Z2004,Z7684,Z2004,Z2004⟩,(R u63 Z3037 63),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R u87 Z1063 87),Z6520,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2182,(R (R Z7836 u44 44) u108 108),Z2182,Z2182⟩,Z3224,(R Z4939 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4946 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1079 24),(R (R Z6552 u44 44) u108 108),(R u24 Z1079 24),(R u24 Z1079 24)⟩,Z2187,Z3229⟩,⟨⟨(R u65 Z237 65),(R Z5328 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1390 u95 95),Z6890,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2504,Z3498⟩,⟨⟨Z483,(R (R (R Z5551 u38 38) u90 90) u102 102),Z483,Z483⟩,⟨(R Z1733 u38 38),(R (R Z7165 u44 44) u108 108),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R Z2776 u38 38),Z3758⟩,⟨⟨(R u15 Z732 15),(R (R Z5807 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2036,(R (R Z7692 u44 44) u108 108),Z2036,Z2036⟩,(R u127 Z3056 127),(R (R Z4616 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5018 u76 76) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1167 87),(R (R Z6680 u44 44) u108 108),(R u87 Z1167 87),(R u87 Z1167 87)⟩,Z2342,(R u127 Z3260 127)⟩,⟨⟨(R Z295 u102 102),Z5350,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1447,Z6979,Z1447,Z1447⟩,(R u49 Z2543 49),Z3566⟩,⟨⟨(R u79 Z557 79),(R Z5614 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1812,(R (R Z7390 u44 44) u108 108),Z1812,Z1812⟩,Z2871,Z3816⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5850 u120 120),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7718 u44 44) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3108,(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5076,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1260,(R (R Z6774 u44 44) u108 108),Z1260,Z1260⟩,(R Z2373 u38 38),Z3318⟩,⟨⟨Z366,(R (R Z5384 u38 38) u102 102),Z366,Z366⟩,⟨(R u32 Z1502 32),(R (R Z7063 u44 44) u108 108),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2645,Z3620⟩,⟨⟨(R u79 Z656 79),(R (R Z5676 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1843 u44 44),Z7617,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u113 Z2952 113),Z3874⟩,⟨⟨Z917,(R (R Z6084 u44 44) u108 108),Z917,Z917⟩,⟨Z2125,Z7751,Z2125,Z2125⟩,(R u127 Z3154 127),(R (R (R Z4817 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z5135 u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1301,Z6841,Z1301,Z1301⟩,(R Z2399 u102 102),Z3417⟩,⟨⟨(R u1 Z426 1),Z5413,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1546,Z7118,Z1546,Z1546⟩,(R u49 Z2707 49),Z3697⟩,⟨⟨Z705,(R (R Z5790 u38 38) u102 102),Z705,Z705⟩,⟨(R Z1918 u102 102),(R (R Z7662 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2997,Z4276⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),(R (R Z6432 u44 44) u108 108),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2155,(R (R Z7788 u44 44) u108 108),Z2155,Z2155⟩,Z3210,(R (R Z4875 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4966 u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1091 24),Z6572,(R u24 Z1091 24),(R u24 Z1091 24)⟩,Z2204,(R u63 Z3237 63)⟩,⟨⟨(R Z270 u38 38),(R Z5333 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u32 Z1395 32),Z6898,(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u49 Z2511 49),Z3505⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5555 u38 38) u90 90) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1737 u38 38),Z7332,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2788,Z3762⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5811 u38 38) u102 102) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2047,Z7698,Z2047,Z2047⟩,(R u127 Z3063 127),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z6713,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,Z2347,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u15 Z309 15),Z5361,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1469 u31 31),Z6983,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u49 Z2549 49),Z3578⟩,⟨⟨(R Z588 u44 44),(R (R Z5621 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1817,Z7433,Z1817,Z1817⟩,Z2880,Z3830⟩,⟨⟨(R u15 Z765 15),(R Z5863 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2090,(R (R Z7725 u44 44) u108 108),Z2090,Z2090⟩,Z3119,Z4787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5081,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1280,Z6818,Z1280,Z1280⟩,Z2378,Z3326⟩,⟨⟨Z386,(R (R Z5388 u38 38) u102 102),Z386,Z386⟩,⟨Z1507,Z7095,Z1507,Z1507⟩,Z2661,Z3637⟩,⟨⟨(R u79 Z660 79),Z5692,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1851,Z7637,Z1851,Z1851⟩,(R u113 Z2958 113),Z3881⟩,⟨⟨(R u87 (R u84 Z948 84) 87),(R (R Z6152 u44 44) u108 108),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z2133,Z7755,Z2133,Z2133⟩,(R u127 Z3165 127),Z4836⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5159 u38 38) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1310 u18 18),(R (R Z6851 u44 44) u108 108),(R Z1310 u18 18),(R Z1310 u18 18)⟩,(R u63 (R u15 Z2417 15) 63),Z3434⟩,⟨⟨(R u65 Z441 65),(R Z5511 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z7127,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,(R u113 Z2731 113),Z3706⟩,⟨⟨Z710,(R (R Z5795 u38 38) u102 102),Z710,Z710⟩,⟨Z1923,Z7672,Z1923,Z1923⟩,(R (R Z3016 u90 90) u114 114),Z4300⟩,⟨⟨(R Z1046 u23 23),Z6464,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2169,(R (R Z7810 u44 44) u108 108),Z2169,Z2169⟩,Z3217,(R Z4895 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1109 82),(R (R Z6612 u44 44) u108 108),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R Z2238 u108 108),(R u127 Z3249 127)⟩,⟨⟨Z275,(R Z5339 u90 90),Z275,Z275⟩,⟨(R u32 Z1401 32),Z6934,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u49 Z2524 49),Z3521⟩,⟨⟨Z512,(R (R Z5569 u90 90) u120 120),Z512,Z512⟩,⟨Z1765,Z7343,Z1765,Z1765⟩,(R (R Z2804 u102 102) u114 114),Z3773⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5815 u38 38) u102 102) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2063,Z7705,Z2063,Z2063⟩,Z3093,(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z6724,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,Z2352,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z335 79),Z5375,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1481,Z6994,Z1481,Z1481⟩,(R u113 Z2621 113),Z3593⟩,⟨⟨Z618,(R Z5635 u120 120),Z618,Z618⟩,⟨Z1822,(R (R Z7456 u44 44) u108 108),Z1822,Z1822⟩,(R u49 Z2921 49),Z3854⟩,⟨⟨(R u79 Z786 79),(R Z5872 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2108,Z7729,Z2108,Z2108⟩,(R Z3123 u108 108),Z4792⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5103 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6829,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,Z2386,Z3352⟩,⟨⟨(R Z400 u88 88),Z5393,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1513 32),Z7110,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R Z2671 u20 20),Z3649⟩,⟨⟨Z690,(R (R Z5757 u38 38) u102 102),Z690,Z690⟩,⟨Z1860,Z7641,Z1860,Z1860⟩,Z2978,Z3987⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z6264,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2141,(R (R Z7762 u44 44) u108 108),Z2141,Z2141⟩,Z3194,(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5163 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,Z6866,Z1343,Z1343⟩,(R u127 (R u79 Z2443 79) 127),Z3452⟩,⟨⟨(R u65 Z452 65),(R Z5522 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7133,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2739 113),Z3724⟩,⟨⟨Z718,(R (R (R Z5799 u38 38) u102 102) u120 120),Z718,Z718⟩,⟨Z1998,(R (R Z7680 u44 44) u108 108),Z1998,Z1998⟩,(R u63 Z3023 63),(R (R Z4556 u38 38) u102 102)⟩,⟨⟨(R u87 Z1053 87),Z6504,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2179,(R (R Z7825 u44 44) u108 108),Z2179,Z2179⟩,Z3221,(R (R (R Z4912 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4988 u76 76) u120 120),Z35,Z35⟩,⟨(R u82 Z1119 82),(R (R Z6636 u44 44) u108 108),(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z2301,(R u127 Z3254 127)⟩,⟨⟨Z285,Z5344,Z285,Z285⟩,⟨Z1410,Z6972,Z1410,Z1410⟩,(R u113 Z2534 113),Z3553⟩,⟨⟨(R u79 Z550 79),(R (R Z5585 u90 90) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1788,(R (R Z7357 u44 44) u108 108),Z1788,Z1788⟩,(R u63 Z2814 63),Z3799⟩,⟨⟨(R u79 Z755 79),(R Z5836 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2078 u102 102),Z7714,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R Z3097 u44 44),(R (R Z4748 u76 76) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5048 u76 76) u120 120),Z88,Z88⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),Z6737,(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,Z2360,(R u127 Z3293 127)⟩,⟨⟨Z353,Z5380,Z353,Z353⟩,⟨(R Z1497 u95 95),Z7020,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2632 113),Z3615⟩,⟨⟨(R u79 Z645 79),Z5671,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1830,Z7581,Z1830,Z1830⟩,(R u113 Z2940 113),Z3863⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6012 u44 44) u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2115,Z7738,Z2115,Z2115⟩,(R u63 Z3140 63),Z4798⟩⟩,⟨⟨⟨Z150,(R Z5114 u90 90),Z150,Z150⟩,⟨Z1294,Z6835,Z1294,Z1294⟩,(R Z2395 u102 102),Z3372⟩,⟨⟨(R Z404 u88 88),Z5401,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1519,Z7114,Z1519,Z1519⟩,(R u84 Z2693 84),Z3668⟩,⟨⟨Z695,Z5770,Z695,Z695⟩,⟨(R Z1870 u108 108),Z7651,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2989,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R u84 Z1005 84),(R (R Z6332 u44 44) u108 108),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2145,(R (R Z7777 u44 44) u108 108),Z2145,Z2145⟩,Z3199,(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5177,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1366 u31 31),(R (R Z6875 u44 44) u108 108),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R Z2477 u44 44),Z3460⟩,⟨⟨Z471,(R Z5531 u90 90),Z471,Z471⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7158 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2750,Z3741⟩,⟨⟨Z722,(R (R Z5803 u38 38) u102 102),Z722,Z722⟩,⟨Z2009,Z7685,Z2009,Z2009⟩,(R u127 Z3045 127),(R (R Z4601 u38 38) u102 102)⟩,⟨⟨(R u87 Z1064 87),Z6528,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z2183 u108 108),Z7839,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3225,(R Z4942 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19395 ok19395)
