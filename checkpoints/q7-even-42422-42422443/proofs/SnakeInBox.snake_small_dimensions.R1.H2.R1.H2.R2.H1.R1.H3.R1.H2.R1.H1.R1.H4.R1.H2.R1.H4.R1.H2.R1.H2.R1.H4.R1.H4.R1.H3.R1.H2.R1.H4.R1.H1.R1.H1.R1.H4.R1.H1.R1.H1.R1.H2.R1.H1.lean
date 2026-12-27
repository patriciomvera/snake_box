import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 909817291930681380) (lf 57349)) (node (lf 1319067) (lf 1008923975214694486) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 131955086458944) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 738665108095467528) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9739988966106397196292) (lf 3227987) (lf 846777896961278002) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 918820096091324440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 9298122896727891165262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 909801898767892488) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 89619861667856) (lf 1044938474623041596) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 1134992876326354972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430036119) (lf 1004413777510744084) (lf 14430036119) (lf 14430036119)) (node (lf 17249018101) (lf 115461069619212) (lf 17249018101) (lf 17249018101))) (node (node (lf 1261025489527685140) (lf 109963377926198) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717040857240) (lf 9297996781644673400884) (lf 101717040857240) (lf 101717040857240)) (node (lf 942187) (lf 97863783407666) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 7231970434992514236436) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204359) (lf 3227955) (lf 846777896155971622) (lf 1204359)) (node (lf 2214830105) (lf 684626312492679184) (lf 2214830105) (lf 2214830105)) (node (lf 15369609413) (lf 119860459274330) (lf 15369609413) (lf 15369609413)) (node (lf 8255266891) (lf 666607517815701512) (lf 8255266891) (lf 8255266891))) (node (node (lf 900803498022609030) (lf 3440993) (lf 8560172053591711318066) (lf 900803498022609030)) (node (lf 837765199679471754) (lf 900819991233216536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 127558314950719) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250566708) (lf 1044916484389896204) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7748434236364146507923) (lf 878301993096364056) (lf 1044946171472969802) (lf 7748434236364146507923)) (node (lf 11363716799950764670996) (lf 8043744272225569259548) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16711950537) (lf 860290893927120932) (lf 16711950537) (lf 16711950537)) (node (lf 8255266875) (lf 107759387836428) (lf 8255266875) (lf 8255266875))) (node (node (lf 101715631349897) (lf 1116994973108994106) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109995) (lf 1008918478797406260) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990819) (lf 1044957721713770556) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 7305658340891777351716) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 891803992932794406) (lf 4630618117)) (node (lf 303139) (lf 900818891184701456) (lf 303139) (lf 303139)) (node (lf 7896134315035445444742) (lf 1080983770759037018) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960495) (lf 6936723444023752441864) (lf 7449960495) (lf 7449960495))) (node (node (lf 1946263563) (lf 3391851) (lf 1098981675520393276) (lf 1946263563)) (node (lf 1351139265865875468) (lf 981896879154085912) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 63228026216531) (lf 1098953083654496264) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443547829) (lf 765703198936973324) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537345173) (lf 819744752848519196) (lf 10537345173) (lf 10537345173)) (node (lf 134702591025301) (lf 13691846696) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407790235) (lf 90167202013220) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558077) (lf 6567779561946705330196) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627467) (lf 123158725419104) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 963882482657837110) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547813) (lf 1004418178912763974) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 6936777502612443775012) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 101166479147050) (lf 4764852231)) (node (lf 125355399856260) (lf 1008916277358231568) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 1008923977966157910) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211053) (lf 891813890416492552) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706439) (lf 3449251) (lf 12348915804) (lf 13892706439)) (node (lf 16107552912) (lf 918833290499489820) (lf 16107552912) (lf 16107552912)) (node (lf 16443400389) (lf 14966030348) (lf 16443400389) (lf 16443400389)) (node (lf 16577781943) (lf 1044928579017981964) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 113260637044776) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669491) (lf 1117012562409111592) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 1098983323579875366) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 765693307761541140) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186389) (lf 123158994116704) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198940) (lf 8043744288718243676218) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 122609640243282) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 846766896073637924) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548869) (lf 3162407) (lf 90167201988644) (lf 548869)) (node (lf 1826977) (lf 1135024764781297750) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 1117005965339246656) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 101164196659208) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9740061028098951421956) (lf 3359063) (lf 945857088763609138) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 83567179005976) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679562) (lf 9298140915524447191126) (lf 1679562) (lf 1679562)) (node (lf 16577880275) (lf 1098953083654471688) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 109962102702096) (lf 9003056046445689634876) (lf 3422773267)) (node (lf 33538661834789) (lf 1008916278163537948) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761481) (lf 81371108990996) (lf 1761481) (lf 1761481)) (node (lf 16712114361) (lf 134152767569932) (lf 16712114361) (lf 16712114361))) (node (node (lf 84122774184073) (lf 1008906383028650038) (lf 84122774184073) (lf 84122774184073)) (node (lf 136351858458776) (lf 1008905279020466228) (lf 136351858458776) (lf 136351858458776)) (node (lf 1925349) (lf 14966784092) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 882786898073387028) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3424565) (lf 101166210580518) (lf 1335435)) (node (lf 2214797329) (lf 702640711002193936) (lf 2214797329) (lf 2214797329)) (node (lf 47834057990151) (lf 138552156946556) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787))) (node (node (lf 1812045835) (lf 3162467) (lf 945853785531105330) (lf 1812045835)) (node (lf 8633913991695749628042) (lf 927825091357048856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 1004396184519131144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549875) (lf 765702099425329164) (lf 16980549875) (lf 16980549875))) (node (node (lf 29139004497941) (lf 112161126023192) (lf 1098993765584830546) (lf 29139004497941)) (node (lf 134702591025331) (lf 109963242799144) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 1004411579561197604) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 108858899480588) (lf 16980599003) (lf 16980599003))) (node (node (lf 6789122479188201341064) (lf 13691805760) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150620029082) (lf 8265123228703135580212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 1004411581708681284) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 6567806592340562624548) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 1044926380263669798) (lf 10000343173)) (node (lf 1351843) (lf 918834389205827600) (lf 1351843) (lf 1351843)) (node (lf 13490512069) (lf 1117015866312949856) (lf 13490512069) (lf 13490512069)) (node (lf 16175194347) (lf 6936741458422261956616) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3441009) (lf 1044942878038360132) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 1135019266484961304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 105014500835340) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147495) (lf 891803990382395404) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 89620667170844) (lf 99516339626117) (lf 99516339626117)) (node (lf 6936804533563976614036) (lf 131954818023464) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1126021967331803290) (lf 1099000915631702052) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 7305649324896429572116) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 131954818023491) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 112162668806202) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 108858899685446) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 9002812838871671652388) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 7453331375972059414570) (lf 10134560903)) (node (lf 30239724216359) (lf 927853683088670736) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 1008926176989413466) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 101164197445640) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9346855575561) (lf 3219847) (lf 134152767570028) (lf 9346855575561)) (node (lf 63225878470707) (lf 837755296893321244) (lf 63225878470707) (lf 63225878470707)) (node (lf 1613973) (lf 14966161420) (lf 1613973) (lf 1613973)) (node (lf 66528440393833) (lf 846774590507466764) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282175639) (lf 109962841055278) (lf 12282175639) (lf 12282175639)) (node (lf 100617327796375) (lf 1135039055815114792) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 1044928579018416170) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 7231925398996240449556) (lf 974959) (lf 974959))) (node (node (lf 846764701413228692) (lf 136353133387896) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516151) (lf 9298276008120105762874) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 127558314950748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 7305793448880598712356) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 828755801064947750) (lf 286739)) (node (lf 1826971) (lf 1135026965952036954) (lf 1826971) (lf 1826971)) (node (lf 178127595151426) (lf 1080987063388209216) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117020816129425608) (lf 909801896485683208) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 84122371432581) (lf 3440987) (lf 1098979476094484530) (lf 84122371432581)) (node (lf 1333122667058069512) (lf 981868287690604568) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 5302214727) (lf 9150593986731289870426) (lf 5302214727) (lf 5302214727)) (node (lf 16309182643) (lf 747678904554258444) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 963859940119330832) (lf 1044942872938086468) (lf 10403094675)) (node (lf 64324987412517) (lf 927853683893977116) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711868617) (lf 860278799299035172) (lf 16711868617) (lf 16711868617)) (node (lf 16712016057) (lf 945859281344233484) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268893321) (lf 1135014320695902262) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558541550600218) (lf 927851486481334324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 12348915775) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 81371108966420) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 7231970444888118886438) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 9297861653864642740240) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 1080977173689270350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1126030764498567338) (lf 7231862342004387381256) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033517067) (lf 3309923) (lf 9003056040948131495986) (lf 5033517067)) (node (lf 4093992973) (lf 927851484602286104) (lf 4093992973) (lf 4093992973)) (node (lf 6510206993) (lf 846751500964691976) (lf 6510206993) (lf 6510206993)) (node (lf 16980582645) (lf 882795691481792524) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836929063844724740) (lf 963877532842246168) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 112162400288808) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398212635) (lf 1004418176631062564) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 1098989367538040844) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 123156241842240) (lf 6107389979) (lf 6107389979)) (node (lf 4362575931) (lf 1008906378532094006) (lf 4362575931) (lf 4362575931)) (node (lf 7315693637) (lf 122608700588100) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281824) (lf 7305676355290286866468) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 801734199408476202) (lf 13221666949)) (node (lf 1351717) (lf 112159850233872) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1135043458961997944) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 8560054936911655288840) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3539313) (lf 1044943977549987910) (lf 5301985295)) (node (lf 16040452267) (lf 109961632088092) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 12819300364) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1098969576328445964) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641530511650192507012) (lf 927848736091652124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857884217955877012) (lf 117661435084840) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605853) (lf 882810541465698342) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 9002749779680795328532) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537319477269) (lf 138551888470140) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107741) (lf 1135009369000771642) (lf 8389107741) (lf 8389107741)) (node (lf 7449927751) (lf 1044957722653294666) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 909828290805055524) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 9002857878166480322602) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 1080976070419546128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455051) (lf 1080987069562355808) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990771) (lf 7453331357280361742344) (lf 1990771) (lf 1990771))) (node (node (lf 2214731789) (lf 3506557) (lf 8560172059089269456956) (lf 2214731789)) (node (lf 92487031319406406267060242) (lf 8264979100320919928860) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 65426781003847) (lf 860278798225293332) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693423836756623464) (lf 97862709297164) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 12282159239) (lf 109964250480692) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 112163609231406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 122607895986226) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 882806691967041556) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 138552156905596) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 123158724870208) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 134155384815708) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 9002893903664964468772) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 8560054953404329705510) (lf 1204357)) (node (lf 1564815) (lf 1135030264486920288) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 1135039055815114816) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 1098953083653816328) (lf 7449976939) (lf 7449976939))) (node (node (lf 684626317392527492) (lf 3277149) (lf 8560136024794692288562) (lf 684626317392527492)) (node (lf 7181131819) (lf 918833290231054360) (lf 7181131819) (lf 7181131819)) (node (lf 5302181903) (lf 122606552866852) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867061) (lf 846758097832804364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 108858899660870) (lf 14161207443)) (node (lf 64325524299797) (lf 1080976071224852508) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843353) (lf 801730900001177636) (lf 1843353) (lf 1843353)) (node (lf 8389615723) (lf 1098981670956531724) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805780629) (lf 112162669617210) (lf 10805780629) (lf 10805780629)) (node (lf 103916399583387) (lf 1135017069340753972) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 134152767570015) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 6272640672762163413028) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 846767996659007526) (lf 2483101701)) (node (lf 15100813469) (lf 1008885487810969616) (lf 15100813469) (lf 15100813469)) (node (lf 127008023109831) (lf 1008923977697722454) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 738665112927502344) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3228009) (lf 909830491170488380) (lf 13624369291)) (node (lf 7315365925) (lf 1080973871933161496) (lf 7315365925) (lf 7315365925)) (node (lf 184724396556304) (lf 122604674056200) (lf 184724396556304) (lf 184724396556304)) (node (lf 16712114357) (lf 90166127788044) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876947) (lf 1116999920173121560) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447573) (lf 13422297128) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825608357357895706) (lf 1044925280483532836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 127550597431308) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 13691846851) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 981894682144096310) (lf 4094124061) (lf 4094124061)) (node (lf 6778560549) (lf 122608700719172) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 8560054952304818077732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 891813892698193962) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 112163608985616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 1080977173957705806) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040714415) (lf 801715507710803976) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3252619) (lf 111063023321162) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 918829991964557340) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 122609103093772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 882798990016725004) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 1116999920441557020) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578646) (lf 136353133035560) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12839492374438441861148) (lf 122606687322150) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975676) (lf 747678909252026388) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51131384569877) (lf 119860459233370) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905971869) (lf 1080973874214862906) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577798375) (lf 115455097012306) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 101166076493860) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3293521) (lf 909820590465564714) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 9150666003643397701648) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456770) (lf 1135039061183922288) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 846751503984590856) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 3408255) (lf 9002902924058358759484) (lf 87970662170760)) (node (lf 102816619585683) (lf 112160655540252) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672278) (lf 860290892853379092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 103366441533452) (lf 16712130793) (lf 16712130793))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 1135017068938100782) (lf 101717107974297) (lf 101717107974297)) (node (lf 140752589668512) (lf 1004418177570586674) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105535) (lf 101165002620948) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 1080977171206242382) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 113263388508224) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044840) (lf 1099005867393450088) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440927) (lf 8560181053094384680996) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 9002920925262728740900) (lf 90117)) (node (lf 1319063) (lf 1008923977362178134) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 136353133035584) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 747672307484426248) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9740061023700435124228) (lf 3277139) (lf 882806693980307506) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 8043483061248158040088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758972100) (lf 8265123242996786741326) (lf 13758972100) (lf 13758972100)) (node (lf 16846332147) (lf 945830695786921992) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 103361341521980) (lf 5570207763)) (node (lf 8929061900174174208146) (lf 112163609083932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650839) (lf 1004418175557320724) (lf 16577650839) (lf 16577650839)) (node (lf 141303956283577) (lf 12348784652) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1261021641035644936) (lf 927841589735833654) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136351858475188) (lf 109963242897460) (lf 136351858475188) (lf 136351858475188)) (node (lf 876579) (lf 1099000916571226162) (lf 876579) (lf 876579)) (node (lf 2023663) (lf 8560136008302017871892) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335431) (lf 3277107) (lf 882806693175001126) (lf 1335431)) (node (lf 2214830097) (lf 918817896531165200) (lf 2214830097) (lf 2214830097)) (node (lf 13758931077) (lf 123158994157664) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 8559955857719852957704) (lf 7181262891) (lf 7181262891))) (node (node (lf 900803498022609028) (lf 3490145) (lf 882803390747803698) (lf 900803498022609028)) (node (lf 1053944579064422562) (lf 9297996766251510611992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 12818677855) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028083) (lf 81371108376588) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 837759151089598488) (lf 1098989367538319434) (lf 1220629)) (node (lf 103916265447603) (lf 9298167905236374257692) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101141145) (lf 846766896274964516) (lf 15101141145) (lf 15101141145)) (node (lf 8255135803) (lf 1098986069003108364) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805780617) (lf 1135014320964337722) (lf 10805780617) (lf 10805780617)) (node (lf 138001260109979) (lf 1080976072835465268) (lf 138001260109979) (lf 138001260109979)) (node (lf 8929278100447367282850) (lf 103361341284412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 7453232293481722200100) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 909818391442309158) (lf 2483200005)) (node (lf 319523) (lf 918833289694183440) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 1117012567778066522) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927759) (lf 747672311108517896) (lf 7449927759) (lf 7449927759))) (node (node (lf 1946296333) (lf 3244397) (lf 891820490707484740) (lf 1946296333)) (node (lf 1433647) (lf 1008918476918358040) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 122605478772748) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 101166210138124) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 99516071190661) (lf 878301993364799516) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 113263120072744) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126021967331868874) (lf 122606553235492) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 828752501322055700) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 123158725681248) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 1008918478931623990) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369543845) (lf 108858027245638) (lf 15369543845) (lf 15369543845)) (node (lf 3178761) (lf 7305712384087305895972) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 1098979475557613610) (lf 4764917767)) (node (lf 1026919682161262724) (lf 1080973871396290576) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829174300683) (lf 1080981572004216918) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211049) (lf 909828288926007304) (lf 7584211049) (lf 7584211049))) (node (node (lf 13892968591) (lf 3506553) (lf 134152767570012) (lf 13892968591)) (node (lf 16107552912) (lf 8043591149838238384156) (lf 16107552912) (lf 16107552912)) (node (lf 14161584277) (lf 127550328922124) (lf 14161584277) (lf 14161584277)) (node (lf 16577650871) (lf 93465736462348) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 123156241842216) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 1080987063388209192) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 101166478778410) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 9002776801278559600660) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638229) (lf 131955086458915) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150149788) (lf 8265105217603160948794) (lf 138551150149788) (lf 138551150149788)) (node (lf 16577781959) (lf 1098993765584724050) (lf 16577781959) (lf 16577781959)) (node (lf 3408153) (lf 8560136017098110894116) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 90119) (lf 3309863) (lf 1044925280752042020) (lf 90119)) (node (lf 1269911) (lf 1135024766928781398) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 1135020364117164096) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 846751500762972168) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 84122371432583) (lf 3424599) (lf 101167015886898) (lf 84122371432583)) (node (lf 57727112224777) (lf 109961363652632) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758972100) (lf 8855446079352376918102) (lf 13758972100) (lf 13758972100)) (node (lf 16577880243) (lf 1044909887589253128) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 112159849996304) (lf 1098981670956924988) (lf 5570256915)) (node (lf 33538661834773) (lf 1080973872201596956) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040023) (lf 122605479493652) (lf 2040023) (lf 2040023)) (node (lf 17249018089) (lf 882808885621522444) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094462613) (lf 1008913531129298998) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 1080962874132135988) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 127555697705023) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 9002893894868871446548) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3359031) (lf 1044936279760633894) (lf 1597579)) (node (lf 4362346521) (lf 900805697044971536) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 963883583377424462) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 6272631650169745866760) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3195235) (lf 1044932977064902706) (lf 2885787659)) (node (lf 4093992997) (lf 1008889885857677336) (lf 4093992997) (lf 4093992997)) (node (lf 1071978770998050958) (lf 1004400582565707784) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 801730896981164044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83417800140907063963435012) (lf 112163273506840) (lf 127550597431388) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 112162266054696) (lf 103915996995749) (lf 103915996995749)) (node (lf 67626206978131) (lf 909817291058266148) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598971) (lf 1098987168514752524) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 113260637044800) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 837769590544482358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 1004413780731969604) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 828755800930730020) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 1098969576329019430) (lf 11074084997)) (node (lf 1368227) (lf 900822189719633936) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 1135030264822464608) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194343) (lf 7231889363602151653384) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3457393) (lf 107764488437828) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 8265123213309972791320) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 122606955347980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 909818389160312844) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 109964250284060) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759972) (lf 136352864600104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956382669815962) (lf 860285396503117862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 7453223277486374420500) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 136352864952440) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 927843783054721082) (lf 4094074909) (lf 4094074909)) (node (lf 7986815079) (lf 1098987168514957382) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 846777896021753892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 846770194608521258) (lf 11208302727)) (node (lf 30239321546759) (lf 963882480107700240) (lf 30239321546759) (lf 30239321546759)) (node (lf 12175328519691862294538) (lf 1080983771027472474) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194345) (lf 1098979473275912200) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973577) (lf 3375485) (lf 7305793462074738245692) (lf 1140973577)) (node (lf 92487031319406406334308386) (lf 900822190524940316) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2007189) (lf 134148203995148) (lf 2007189) (lf 2007189)) (node (lf 70926621122665) (lf 882803388063301644) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429659287) (lf 112161864310830) (lf 14429659287) (lf 14429659287)) (node (lf 135801968418983) (lf 1135043453861691432) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 1044957720505810986) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 801722104780570644) (lf 974943) (lf 974943))) (node (node (lf 103364831715482) (lf 136353133650040) (lf 103364831715482) (lf 103364831715482)) (node (lf 516143) (lf 13691846720) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 7248535644) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 7453367401470543560740) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 6936741474914936373286) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 1080987066810892384) (lf 1237135) (lf 1237135)) (node (lf 178125514752004) (lf 1117015860944044096) (lf 178125514752004) (lf 178125514752004)) (node (lf 1117024664621465800) (lf 74772964802568) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 110510650499205) (lf 3490139) (lf 7231970451485188653106) (lf 110510650499205)) (node (lf 1400875) (lf 1008889885857480728) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 9298167939321234718810) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056519836713138) (lf 765693303332175884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 1008895936393117712) (lf 9003056050843736145988) (lf 12013707411)) (node (lf 64324987412501) (lf 963882480913006620) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430052505) (lf 860280998322323492) (lf 14430052505) (lf 14430052505)) (node (lf 9445854497302812360888) (lf 103360267517964) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416393367) (lf 102265520652346) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 1008916279774150708) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 12819300460) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 1044916484659019796) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3522871) (lf 7305757421183091310630) (lf 1089541)) (node (lf 6510092321) (lf 79169132494864) (lf 6510092321) (lf 6510092321)) (node (lf 118211393167559) (lf 1117005970708299854) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501035) (lf 7305649318299359805448) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476787339) (lf 3342691) (lf 1098976173398786098) (lf 11476787339)) (node (lf 7315365931) (lf 963880281621315608) (lf 7315365931) (lf 7315365931)) (node (lf 7583948817) (lf 1004406080123928584) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028021) (lf 891802890870751244) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836931262867980292) (lf 981874339165716504) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322573477) (lf 109963645501480) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033349713947) (lf 105014367060004) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 115455969345548) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957988797898440714) (lf 136350381572160) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 112163609296950) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 1044942872669577284) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 7453250307880231714852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 9002812842170206535722) (lf 13221798021)) (node (lf 3557105701) (lf 1008885487811166224) (lf 3557105701) (lf 3557105701)) (node (lf 128106595147913) (lf 963883583645859918) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 765686710691774472) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3178869) (lf 108864000065606) (lf 9731956875)) (node (lf 11745419407) (lf 112160655343644) (lf 11745419407) (lf 11745419407)) (node (lf 16309248211) (lf 14966784012) (lf 16309248211) (lf 16309248211)) (node (lf 16712130803) (lf 801734195516096524) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 119860458373160) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 828753600833699860) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129505521677) (lf 113263389204558) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399665309) (lf 112163609329722) (lf 103916399665309) (lf 103916399665309)) (node (lf 7986798663) (lf 111057922941002) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 945857087824085028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 882798992701292586) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 1117004867438575632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410282221707) (lf 1117015866581385312) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986913395) (lf 7748479262460251439112) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 882808888305942588) (lf 10035172900632860393480)) (node (lf 102816619602099) (lf 8855274910680699322396) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 1004393986301149204) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693423836756607080) (lf 1044932977064558604) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 14429642887) (lf 112163273736244) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 927851486078681134) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8657838173) (lf 846774590708875314) (lf 8657838173) (lf 8657838173)) (node (lf 2105591) (lf 891813891221798932) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 963883580894396494) (lf 270359) (lf 270359)) (node (lf 1441187619047702560) (lf 131954818023488) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13282196226605860044900) (lf 127550597431391) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 7453376408669798318116) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 765703203366191142) (lf 1335429)) (node (lf 1826959) (lf 1135039060579942512) (lf 1826959) (lf 1826959)) (node (lf 13758963909) (lf 1135043453861691456) (lf 13758963909) (lf 13758963909)) (node (lf 7315742795) (lf 6051198663690790535176) (lf 7315742795) (lf 7315742795))) (node (node (lf 7379382255801213173892) (lf 3293533) (lf 846774593728774194) (lf 7379382255801213173892)) (node (lf 102816082649227) (lf 8043591147639215128600) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 122609103093823) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 882786895388639244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 734172511369134104) (lf 1044943972449714246) (lf 12013756563)) (node (lf 64324987297813) (lf 1117004868243882012) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040009) (lf 1004400584444756004) (lf 2040009) (lf 2040009)) (node (lf 8389615707) (lf 891820483057057804) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094446217) (lf 927843788759089210) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393259) (lf 927853685504589876) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 105015977672764) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 828753601907441700) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 9002857875967457067046) (lf 4630585349)) (node (lf 10805780625) (lf 1116971880478474256) (lf 10805780625) (lf 10805780625)) (node (lf 118211393151111) (lf 1080981571735781462) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 9002749773083725561864) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3260777) (lf 103366441795644) (lf 13624500363)) (node (lf 7315169293) (lf 1135017067461705752) (lf 7315169293) (lf 7315169293)) (node (lf 184725470298128) (lf 1044909887320743944) (lf 184725470298128) (lf 184725470298128)) (node (lf 16980549861) (lf 1044925280483049484) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626131) (lf 1134996726496591896) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859493557) (lf 13690732584) (lf 134702859493557) (lf 134702859493557)) (node (lf 104576584825607806998102042) (lf 1044957720103157796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727732084845) (lf 1099005860212703244) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 113263120769102) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 1008916279908368438) (lf 8389107771) (lf 8389107771)) (node (lf 16443580645) (lf 1098986069003329604) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 765702103854563364) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 909828291207708714) (lf 2617319431)) (node (lf 125906229436549) (lf 927851484065415184) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012041) (lf 1117005970976735310) (lf 15638012041) (lf 15638012041)) (node (lf 8855513644349823500462) (lf 9002812823478508863496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3375481) (lf 1098989372101787722) (lf 11745222795)) (node (lf 16174669969) (lf 6862999529118679597084) (lf 16174669969) (lf 16174669969)) (node (lf 1728709) (lf 115455096930316) (lf 1728709) (lf 1728709)) (node (lf 16577880279) (lf 891806189405683724) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 5838675991) (lf 5838675991)) (node (lf 11437512784544503480342) (lf 138552156323880) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1567320846287716380) (lf 1044957720237375526) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 140754468946108) (lf 9002758786880050085908) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 51131384569869) (lf 123158993305635) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916332548252) (lf 1135017069743407162) (lf 103916332548252) (lf 103916332548252)) (node (lf 15638257863) (lf 122609640112210) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 1098979475154960420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3342673) (lf 93465736871978) (lf 1122313)) (node (lf 819750800901554310) (lf 702645107438092312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 1135043459230433400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255332435) (lf 9002857859474782650376) (lf 8255332435) (lf 8255332435))) (node (node (lf 1204243) (lf 3441023) (lf 8560199080687033729084) (lf 1204243)) (node (lf 133603213631667) (lf 927827290380304412) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 1004406080929234964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 107764488110092) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 1135014320561684532) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297269) (lf 981896880630480942) (lf 136901614297269) (lf 136901614297269)) (node (lf 843877) (lf 122607492628530) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 1044936278552674324) (lf 2056439) (lf 2056439))) (node (node (lf 778263) (lf 1117005968225271886) (lf 778263) (lf 778263)) (node (lf 1441222253865320480) (lf 117661435084864) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860028456) (lf 134148204101727) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490079) (lf 891802893421166628) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 945846088949710884) (lf 155653)) (node (lf 1319055) (lf 1117010366271782998) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 138552156323904) (lf 680003) (lf 680003)) (node (lf 132506789388489) (lf 765686706262343688) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9740061028098481635332) (lf 3293523) (lf 891813893235064882) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 8264843990133075312664) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758972100) (lf 8265123247394833252438) (lf 13758972100) (lf 13758972100)) (node (lf 16443662547) (lf 1044909887320719368) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 89619861864464) (lf 1098981670956793916) (lf 3422740499)) (node (lf 8929061901273685835922) (lf 927851484870721564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 122605479362580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 127555697704972) (lf 16712114409) (lf 16712114409))) (node (node (lf 1261025489527685128) (lf 963870386754863158) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1116994424628740248) (lf 112162266153012) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 106994141370981130044981282) (lf 122609103994954) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 846758101054357524) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597575) (lf 3309875) (lf 891813892429758502) (lf 1597575)) (node (lf 4362346525) (lf 8264825971336519286800) (lf 4362346525) (lf 4362346525)) (node (lf 8412634141899923931268) (lf 131955087179888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133265261412394) (lf 666607518889443336) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1138699) (lf 3514795) (lf 9002893911361545863218) (lf 1138699)) (node (lf 1053937981793255562) (lf 109961363849240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 1004384089891045384) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114419) (lf 1098959680723648524) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944596496403) (lf 89620398735384) (lf 115455969427538) (lf 15944596496403)) (node (lf 101716973740197) (lf 109962840096808) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867253129368) (lf 882795693293994020) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599027) (lf 909835981346619404) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458905) (lf 13423108160) (lf 12416458905) (lf 12416458905)) (node (lf 7010609527555859234970) (lf 1117004869854494772) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 105015977803836) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 747687704271306788) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 1044926379995136038) (lf 4630683653)) (node (lf 352291) (lf 819734301314039824) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 1135026966287581274) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 747672312182259720) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3211631) (lf 909834889216999492) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 1080976070956417048) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 90166329114636) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023543) (lf 846767993437601804) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 837759151358033948) (lf 10268876933) (lf 10268876933)) (node (lf 134702859460773) (lf 119860189937704) (lf 134702859460773) (lf 134702859460773)) (node (lf 999919527894007962) (lf 1098983323445657636) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 6936714443421567451156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 131954818023459) (lf 14698373275) (lf 14698373275)) (node (lf 4362575901) (lf 8855446061760190873654) (lf 4362575901) (lf 4362575901)) (node (lf 1099005867796758692) (lf 122608834805830) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211529) (lf 7453286336677250744356) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 7231970447087142141994) (lf 4765048839)) (node (lf 1026919682161262724) (lf 1117002668415320080) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12175328519692063694914) (lf 1117010369023246422) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584194665) (lf 101164197314568) (lf 7584194665) (lf 7584194665))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 127555697737832) (lf 7600842263877932630150)) (node (lf 1966224) (lf 8264952078723155656732) (lf 1966224) (lf 1966224)) (node (lf 16443400341) (lf 127558314950668) (lf 16443400341) (lf 16443400341)) (node (lf 9150697582724241866934) (lf 1098971775351734284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893331) (lf 131952334995496) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 1117015860944044072) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 122607895920682) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 828760197903564820) (lf 1056863) (lf 1056863))) (node (node (lf 846764701413228692) (lf 131955086876784) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 532543) (lf 9298122885732774887482) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1099000918718709842) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 846766897147379748) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3424553) (lf 9003056033251550101540) (lf 155655)) (node (lf 1269903) (lf 1008926176385433690) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 981902372551442496) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 882780298318807048) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 110510650499207) (lf 3490135) (lf 1044936280565940274) (lf 110510650499207)) (node (lf 1333088032240467976) (lf 112160386908184) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1679556) (lf 9150593984532266614870) (lf 1679556) (lf 1679556)) (node (lf 16846315731) (lf 1098953083654602760) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 112159850258448) (lf 891820485607211076) (lf 5570453523)) (node (lf 64325524299827) (lf 1117002669220626460) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761433) (lf 1098959680724262932) (lf 1761433) (lf 1761433)) (node (lf 141303956185273) (lf 891816085010481164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893333) (lf 1116992774085738550) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 1135006070465888308) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 127556168122472) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 891794097328144404) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3424567) (lf 101166210711590) (lf 1335443)) (node (lf 6509830169) (lf 918820095554453520) (lf 6509830169) (lf 6509830169)) (node (lf 12027664488512300269574) (lf 981897981886939214) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 828752500516749320) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3228003) (lf 97863783383090) (lf 5033271307)) (node (lf 2885984269) (lf 1080947480969347096) (lf 2885984269) (lf 2885984269)) (node (lf 1071978770998018190) (lf 101164197077000) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662517) (lf 101166075904012) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182728842672787832836) (lf 927831143637172248) (lf 134148204101724) (lf 10182728842672787832836)) (node (lf 103915996995733) (lf 1080962874132037672) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133398278171) (lf 1004413778584485924) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 1044946171204288524) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 117658683621440) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 112162400370742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 1004418178778546244) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 6936741473815424745508) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 828760199379959850) (lf 13221568645)) (node (lf 1400995) (lf 9297996761853464100880) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 1117024662405972080) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194319) (lf 7305676339897124077576) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 3482023) (lf 1098986073566904388) (lf 5301723147)) (node (lf 11745452199) (lf 9298140881439586730008) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 97860763140108) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 1044926379994693644) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147990677) (lf 112160655302684) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759956) (lf 138551887888424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057755) (lf 105015709843494) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 8560027921910960783380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 136352865214584) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 1008908577555349562) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 1004418179181199434) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 882806693040783396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 8560136020396645777450) (lf 13355786375)) (node (lf 56628540153895) (lf 981896878617214992) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 1117012568046501978) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952553) (lf 7231970428395444469768) (lf 17248952553) (lf 17248952553))) (node (node (lf 18143082815497) (lf 3391869) (lf 7453367414664683094076) (lf 18143082815497)) (node (lf 92487031301390908245950482) (lf 918836589034422300) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154513055892) (lf 738671709124853780) (lf 134154513055892) (lf 134154513055892)) (node (lf 1693423836756623476) (lf 891810587452260364) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12282159251) (lf 1135014320159031342) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 918833291707449390) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 93465736896554) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 9002812830075578630164) (lf 909407) (lf 909407))) (node (node (lf 103364630364308) (lf 138552156323875) (lf 103364630364308) (lf 103364630364308)) (node (lf 1564859) (lf 113263120072768) (lf 1564859) (lf 1564859)) (node (lf 66527500754985) (lf 14966161500) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326235) (lf 8560172045895129923620) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 7231889380094826070054) (lf 1106053)) (node (lf 1564823) (lf 1117015865977405536) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 1135030259721961536) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621449416) (lf 1044909887320064008) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 110511187370117) (lf 3539291) (lf 7305757427780161077298) (lf 110511187370117)) (node (lf 3959808043) (lf 1080947480969150488) (lf 3959808043) (lf 3959808043)) (node (lf 5302214671) (lf 9298240000213807661152) (lf 5302214671) (lf 5302214671)) (node (lf 2007157) (lf 801722100888010764) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1080953530431176720) (lf 1098986069003436100) (lf 14161191059)) (node (lf 33538661720085) (lf 981896879422521372) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843401) (lf 765702102982148132) (lf 1843401) (lf 1843401)) (node (lf 2056315) (lf 1044938474622779404) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 109963646361658) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648923) (lf 1080973873812209716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 12348915807) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 9003056024455457079316) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3359035) (lf 846767995585265702) (lf 872488965)) (node (lf 10805813401) (lf 109960826781712) (lf 10805813401) (lf 10805813401)) (node (lf 127007486189767) (lf 1135020369217814606) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 7453223270889304653832) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3178857) (lf 882808893406216252) (lf 13624270987)) (node (lf 7315218445) (lf 981894680130830360) (lf 7315218445) (lf 7315218445)) (node (lf 7584096273) (lf 1004413776705437704) (lf 7584096273) (lf 7584096273)) (node (lf 16712114405) (lf 909817289648668684) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836931263069331460) (lf 981891931351760920) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702322573461) (lf 112162668757032) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626072694811) (lf 90166329573412) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846119099) (lf 127550328897548) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 138549404860480) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 927851486615552054) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 1044957722250641476) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 7748398213060121411620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 882795696851320965) (lf 3260741) (lf 846777896424407082) (lf 882795696851320965)) (node (lf 2751766533) (lf 1116971880478670864) (lf 2751766533) (lf 2751766533)) (node (lf 15638012101) (lf 981897982155374670) (lf 15638012101) (lf 15638012101)) (node (lf 16040911055) (lf 828760197098258440) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3277173) (lf 1098987173078532166) (lf 9731956871)) (node (lf 16040452263) (lf 1080949679992406044) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 105015977410572) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 101166478606348) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 981891931620196380) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 123158993305640) (lf 1499191) (lf 1499191)) (node (lf 1567320846489067610) (lf 1004413778718703654) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 140754468946164) (lf 6936723450620822208532) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 33537050976269) (lf 117661435715670) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021045) (lf 927851486883987514) (lf 139100906021045) (lf 139100906021045)) (node (lf 6912794663) (lf 122609103372362) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 101166076362788) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 8560181056392919564330) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 1135019265948090384) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 1135030265090900064) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255348851) (lf 846751502910849032) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956873) (lf 3359103) (lf 9002893916859104002108) (lf 9731956873)) (node (lf 100617462112403) (lf 9297996768450533867548) (lf 100617462112403) (lf 100617462112403)) (node (lf 12618104422856248672326) (lf 1004396185324437524) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775554793) (lf 97863783038988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 981891933230809140) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 1008916279371497518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321697) (lf 846774592856358962) (lf 6510321697) (lf 6510321697)) (node (lf 2105583) (lf 909828289731313684) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 981897979403911246) (lf 778273) (lf 778273)) (node (lf 1441222253865320508) (lf 136352864600128) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13282160193960349040680) (lf 127558314983528) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359007) (lf 7748524313849688014884) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 828760199111524390) (lf 1597573)) (node (lf 8191210140627507527822) (lf 1135043458626453624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369576645) (lf 113263389507662) (lf 15369576645) (lf 15369576645)) (node (lf 7315742763) (lf 828743704423596040) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 3318163) (lf 9002857882564526833714) (lf 900799099506311300)) (node (lf 129205167055019) (lf 8264952076524132401176) (lf 129205167055019) (lf 129205167055019)) (node (lf 43435743043599) (lf 122609640030271) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724918087124272316468) (lf 891794094777597964) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 1098987168515063878) (lf 14161240211)) (node (lf 11363716799950764785700) (lf 1135019266753396764) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1646745) (lf 105015709827108) (lf 1646745) (lf 1646745)) (node (lf 8389615675) (lf 909834881834975244) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876937) (lf 963872585778118714) (lf 10268876937) (lf 10268876937)) (node (lf 138001394393243) (lf 963882482523619380) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925283) (lf 103360469106748) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 6936723459416915230756) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8560172046994641551398) (lf 1409392645)) (node (lf 15100813457) (lf 1134986279256391696) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173319) (lf 1135024767264325718) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 6272640657369000624136) (lf 7584210991) (lf 7584210991))) (node (node (lf 909820593553129611) (lf 3309929) (lf 1044938479991849020) (lf 909820593553129611)) (node (lf 7315365901) (lf 927853683625541656) (lf 7315365901) (lf 7315365901)) (node (lf 184725470445584) (lf 1044957718224109576) (lf 184725470445584) (lf 184725470445584)) (node (lf 139104664461493) (lf 90167201529868) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312403) (lf 1135014318682636312) (lf 10537312403) (lf 10537312403)) (node (lf 101716973625493) (lf 131948912050216) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003407855819) (lf 90167201751076) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084829) (lf 134148204101644) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550627475) (lf 117661167542358) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1135017069474971702) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1099000917779185732) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 9002776810074652622884) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 101166479015978) (lf 4764803079)) (node (lf 98967120789636) (lf 963880281084444688) (lf 98967120789636) (lf 98967120789636)) (node (lf 1044945627757707400) (lf 1135020369486250062) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 846777894142705672) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 3408249) (lf 1098993770148298834) (lf 13892706443)) (node (lf 1425552) (lf 810733699129049116) (lf 1425552) (lf 1425552)) (node (lf 2007251) (lf 122609640030220) (lf 2007251) (lf 2007251)) (node (lf 16577880247) (lf 909820588183601164) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 13423108136) (lf 3691175955) (lf 3691175955)) (node (lf 101717107957927) (lf 1117005965339246632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067548) (lf 105014501408806) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 139105000128700) (lf 828755799856988180) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 85837127663781805736280084) (lf 123158993854560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198964) (lf 1008918479200059450) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638257831) (lf 1044957723190165586) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 7305757420083579682852) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 1044928579286925354) (lf 13745036271623)) (node (lf 1035927981531652258) (lf 702645109048705048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634004080183119200394) (lf 8265105228598277226574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332403) (lf 882780301003620360) (lf 8255332403) (lf 8255332403))) (node (node (lf 1543675923) (lf 3506559) (lf 909830486070214716) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 1008892084880932892) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134471) (lf 1004410478975811604) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 108863999754252) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619751945) (lf 837769597188259894) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297241) (lf 8265105211006091182126) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 1044932977064665138) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 101165002752020) (lf 2056431) (lf 2056431))) (node (node (lf 778255) (lf 1135020368882270286) (lf 778255) (lf 778255)) (node (lf 1597507) (lf 119860458373184) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 134155384815724) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 9002902910864219226148) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 1044925280483508260) (lf 286725)) (node (lf 1564833) (lf 1117010368419266646) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 963883575726948416) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 801715503818178568) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9740061028098951421958) (lf 3342675) (lf 909828291744579634) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 9297861658262689251352) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758972100) (lf 9150566962934502342742) (lf 13758972100) (lf 13758972100)) (node (lf 16443662515) (lf 74774039199752) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570224147) (lf 109960826740752) (lf 1044938474891575356) (lf 5570224147)) (node (lf 1482805) (lf 981894680399265820) (lf 1482805) (lf 1482805)) (node (lf 1843415) (lf 1044957719029415956) (lf 1843415) (lf 1843415)) (node (lf 136905641238713) (lf 12348915724) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1261025489527668744) (lf 981884785264377910) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136351858475160) (lf 927840484519837748) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892581) (lf 122609640865874) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 9002857866071852417044) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204363) (lf 3326259) (lf 909828290939273254) (lf 1204363)) (node (lf 6509830173) (lf 702640709391581200) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 136353133691000) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 9002677715489687502856) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3539297) (lf 891810590002561074) (lf 1006739467)) (node (lf 1053944578863022218) (lf 112160387104792) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 738665112055087112) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641320629) (lf 747687700647411724) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29139004465171) (lf 109962102767640) (lf 1044950569519480914) (lf 29139004465171)) (node (lf 101716973740181) (lf 112161863352360) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 891817740586237988) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 1044943972181000204) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416393353) (lf 13691543616) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029098) (lf 1135019268364009524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 103361341546556) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 747687705345048612) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 91266713616422) (lf 4630814725)) (node (lf 417827) (lf 900819990696345616) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 1080987069293920352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110620845065368920025317422) (lf 828755799051681800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171471) (lf 3285391) (lf 945863686236028996) (lf 1171471)) (node (lf 61026049777679) (lf 1117004867975446552) (lf 61026049777679) (lf 61026049777679)) (node (lf 12470512453668972421186) (lf 122606552645644) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147507) (lf 882796790993436684) (lf 8121147507) (lf 8121147507))) (node (node (lf 12147957909) (lf 878304192388087836) (lf 12147957909) (lf 12147957909)) (node (lf 134702322458773) (lf 123158724870184) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126021967331868826) (lf 1098968476817285156) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 7231862348601457147924) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 131954818441328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389140541) (lf 109963645550650) (lf 8389140541) (lf 8389140541)) (node (lf 1892455) (lf 1044957722384859206) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 801730900873592868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 7305757423382114566186) (lf 9597689991)) (node (lf 1368103) (lf 1135017066924834832) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1135024767532761174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8657969261) (lf 1044936277747367944) (lf 8657969261) (lf 8657969261))) (node (node (lf 1187857) (lf 3187075) (lf 1099005864776204392) (lf 1187857)) (node (lf 1466419) (lf 9297969746852769595420) (lf 1466419) (lf 1466419)) (node (lf 2007237) (lf 7248535564) (lf 2007237) (lf 2007237)) (node (lf 2039929) (lf 101167015542796) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 136350381572136) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669463) (lf 1117024657037197352) (lf 135802102669463) (lf 135802102669463)) (node (lf 778319) (lf 860290894329774122) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 6936777493816350752788) (lf 1007735) (lf 1007735))) (node (node (lf 87971467575444) (lf 131955086458947) (lf 87971467575444) (lf 87971467575444)) (node (lf 516155) (lf 9298167921729048674362) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 127550328922204) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 9002857874867945439268) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155659) (lf 3457321) (lf 1098968476817391652) (lf 155659)) (node (lf 1564827) (lf 1117012567442522202) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 1008923970718318656) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 891787497707765768) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110511187370119) (lf 3391835) (lf 101167016017970) (lf 110511187370119)) (node (lf 1333122667058085896) (lf 927825091356852248) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1695823) (lf 9298167937122211463254) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 738671705165299724) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 927831143100301328) (lf 909834884116725828) (lf 10134659219)) (node (lf 29140480991253) (lf 1135017067730141212) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255881) (lf 1099000914557960212) (lf 15101255881) (lf 15101255881)) (node (lf 17249018041) (lf 909830483788398604) (lf 17249018041) (lf 17249018041))) (node (node (lf 101715094462601) (lf 1135007172595253302) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 112163609280564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 127558315606120) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 945837292856688660) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3473719) (lf 1098979475289178150) (lf 1597587)) (node (lf 4362346513) (lf 8264843985735028801552) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 1008919579651211342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 6936714436824497684488) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 3260771) (lf 1044932977333436466) (lf 2885804043)) (node (lf 7315218469) (lf 112163609051160) (lf 7315218469) (lf 7315218469)) (node (lf 7584096335) (lf 122607895642120) (lf 7584096335) (lf 7584096335)) (node (lf 139104933028069) (lf 846766893925957644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931263069331474) (lf 963859940656201752) (lf 1099005860212736104) (lf 10182836931263069331474)) (node (lf 134702859460787) (lf 109963377033256) (lf 134702859460787) (lf 134702859460787)) (node (lf 67626206978123) (lf 945860936114782244) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 111057922768908) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 119857706909760) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 927841584031465526) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 107758515617860) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 7231889378995314442276) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 6936777505910978658346) (lf 11074183301)) (node (lf 1466531) (lf 109960826978320) (lf 1466531) (lf 1466531)) (node (lf 15638012103) (lf 1135039060915486832) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 7453250292487068925960) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3506545) (lf 909835988728627270) (lf 5301723143)) (node (lf 11745452175) (lf 9298167903037351002136) (lf 11745452175) (lf 11745452175)) (node (lf 14698602707) (lf 122607492284428) (lf 14698602707) (lf 14698602707)) (node (lf 7986896983) (lf 91266713174028) (lf 7986896983) (lf 7986896983))) (node (node (lf 12147925125) (lf 112160655564828) (lf 12147925125) (lf 12147925125)) (node (lf 9002839869819446395028) (lf 113263388508200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555816989) (lf 860290894061338662) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 738671709997269012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143888187405) (lf 138551888207996) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 1080966172667019322) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 122609103241290) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 891813892295540772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 846770195682263082) (lf 11208351879)) (node (lf 56628540137479) (lf 1008918476381487120) (lf 56628540137479) (lf 56628540137479)) (node (lf 129206509478091) (lf 1135026966556016730) (lf 129206509478091) (lf 129206509478091)) (node (lf 140753663541480) (lf 7305757404690416893960) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140957193) (lf 3416479) (lf 882808887232200764) (lf 1140957193)) (node (lf 92487031319405306755432466) (lf 7600896313666168111132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 1004392886789505044) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583272) (lf 909824986230177804) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14429642899) (lf 819754099167117364) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 9297969756748374245422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 122606955888682) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 846777894948012052) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103364831715476) (lf 138552156643452) (lf 103364831715476) (lf 103364831715476)) (node (lf 1564855) (lf 119860189937728) (lf 1564855) (lf 1564855)) (node (lf 66527500738601) (lf 134148203995228) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391773) (lf 882795694166409252) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 7305676356389798494246) (lf 1138821)) (node (lf 1826967) (lf 1135030262339436640) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 1117024657037197376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 74774038544392) (lf 1925227) (lf 1925227))) (node (node (lf 110511187435657) (lf 3244381) (lf 846774592655032370) (lf 110511187435657)) (node (lf 3959775243) (lf 900818891721572376) (lf 3959775243) (lf 3959775243)) (node (lf 7449731143) (lf 122605479125012) (lf 7449731143) (lf 7449731143)) (node (lf 68727597867123) (lf 101165002031116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 1116982327450206224) (lf 909835983628353606) (lf 12013723795)) (node (lf 64325524299813) (lf 1008918477186793500) (lf 64325524299813) (lf 64325524299813)) (node (lf 2040033) (lf 1004396186398179364) (lf 2040033) (lf 2040033)) (node (lf 8389615731) (lf 103361341259788) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715631349909) (lf 109964250529850) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001394393267) (lf 1117002670831239220) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 14966784108) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 1098959680724369428) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 8560136018197622521894) (lf 1409359877)) (node (lf 10805813393) (lf 112159850037264) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986823) (lf 981902379933450326) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 738665111853760520) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3211625) (lf 891816092660973628) (lf 11476885643)) (node (lf 4093943821) (lf 1008916277895102488) (lf 4093943821) (lf 4093943821)) (node (lf 184725470445646) (lf 1004418174752014344) (lf 184725470445646) (lf 184725470445646)) (node (lf 136905641205941) (lf 945846087204503564) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516071190675) (lf 1008895936929988632) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 1116994970222805032) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961242) (lf 122606553104420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 7248510988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 13691846819) (lf 10537361547) (lf 10537361547)) (node (lf 4094124085) (lf 963880283634581558) (lf 4094124085) (lf 4094124085)) (node (lf 7852564517) (lf 107759388057668) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 765702102780821540) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3293509) (lf 882806693443436586) (lf 1105927)) (node (lf 6778331173) (lf 1134986279256588304) (lf 6778331173) (lf 6778331173)) (node (lf 13490495625) (lf 1008919579919646798) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 6936777487219280986120) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3309941) (lf 1044946176573243466) (lf 11745239183)) (node (lf 131403384971407) (lf 1116978477548240924) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 107758515421196) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130775) (lf 846770192460890124) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910023) (lf 1008913529384468508) (lf 1677910023) (lf 1677910023)) (node (lf 65424633258023) (lf 131955086458920) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567305453124927516) (lf 1004418176765280294) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153060609606975676) (lf 8560036929110215540756) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 51129237020685) (lf 117661435977814) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 1008916280176803898) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 1099000918181838922) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 1044936279626416164) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3260753) (lf 891806191956049962) (lf 13356032135)) (node (lf 100617059360903) (lf 8043708236831480463376) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1117024662674407536) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 8560136001704948105224) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 3383707) (lf 891816087560699964) (lf 10805715081)) (node (lf 133602945179827) (lf 109961632284700) (lf 133602945179827) (lf 133602945179827)) (node (lf 12617996332616565440534) (lf 1004400583371014164) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554745) (lf 1098976173398310924) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7896026202252887867526) (lf 1008905283517022260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 1080973873409556526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1004413779524010034) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 945857086750343188) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 1008919577168183374) (lf 221207) (lf 221207)) (node (lf 11806492703664705601568) (lf 138551887888448) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 1099005860212703327) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408159) (lf 891802892347424804) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 9002812839971183280166) (lf 1138823)) (node (lf 1318945) (lf 5756068777307456864272) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 117661436018774) (lf 13490495621) (lf 13490495621)) (node (lf 7449960523) (lf 6936642379230459625480) (lf 7449960523) (lf 7449960523))) (node (node (lf 900803497552822404) (lf 3408225) (lf 882803389674061874) (lf 900803497552822404)) (node (lf 129204361715851) (lf 9297969744653746339864) (lf 129204361715851) (lf 129204361715851)) (node (lf 100949364644899552838074382) (lf 14966030399) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936101522781798452) (lf 909808493555515404) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161436819) (lf 878300893584719896) (lf 111057922916426) (lf 14161436819)) (node (lf 11363716799950764785684) (lf 7896134290838605381660) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2039961) (lf 122607895871524) (lf 2039961) (lf 2039961)) (node (lf 8255266907) (lf 1044942872669356044) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416393365) (lf 1008908582051905594) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 981896881033134132) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 122608163717180) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 7231871364596804927524) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 882796793678037030) (lf 2483134469)) (node (lf 1008894837687255184) (lf 810727102059282448) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466157489772093634) (lf 1008926176720978010) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960527) (lf 828753600028393480) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957195) (lf 3342697) (lf 103366441926716) (lf 1140957195)) (node (lf 1351139265865924644) (lf 963882480644571160) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1728595) (lf 74774039224328) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1098968476816801804) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 878300893853155356) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025317) (lf 136347495432232) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410684874907) (lf 105014367191076) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 6272631656766815633428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111123) (lf 119860190797914) (lf 14698111123) (lf 14698111123)) (node (lf 4362575925) (lf 927853685638807606) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 1004413780866187334) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 828760198977306660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 1044936280029069354) (lf 2617368583)) (node (lf 125356406513826) (lf 981894679593959440) (lf 125356406513826) (lf 125356406513826)) (node (lf 1663051) (lf 981902380201885782) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 882806691161735176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 3424633) (lf 127555697705052) (lf 11745222791)) (node (lf 1966254) (lf 900818891990007836) (lf 1966254) (lf 1966254)) (node (lf 1728661) (lf 6376095756) (lf 1728661) (lf 1728661)) (node (lf 16577781975) (lf 93464662720524) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 13691543592) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957911) (lf 1080983764853276712) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 91266713640998) (lf 1826911) (lf 1826911)) (node (lf 140754468896956) (lf 6936741465019331723284) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 85837127663781805736280076) (lf 123158993305667) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 1135019268766662714) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040911047) (lf 115455969452114) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 7453331372673524531236) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 1098971775352274986) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 900805697581842456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 9150548944137946316878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 891787500258377736) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 3539327) (lf 9002920938456868274236) (lf 1812111379)) (node (lf 8929061901273753084066) (lf 1080949679992602652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577650887) (lf 1004411578487455764) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283625) (lf 111063023042572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330320810210796666888) (lf 100066497396790) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136901614280857) (lf 837768491032854580) (lf 136901614280857) (lf 136901614280857)) (node (lf 942183) (lf 1044957721042681906) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 1098979474081218580) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 981902377450422358) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 123158993305664) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 666607512983797768) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178789) (lf 8560199067492894195748) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p34003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150e2b585428903102c240447b881611ea23cc40b08f1451e1279146895315bc25444a78ade129a256c56f09590dc61f7837086eb0fbc1ba437787de0dda1d6c3ed07590e9e1f683a6874b0fb41d2428184960a0213ec24b04f90a0e1258282854f093415342fd849e0bf2180c24f0601136620684d884f7092c13d444588121112282c56d0a090dbe1f7836e86e70fbc1b94305849e0c1217fc24f05fd0c0e12783028553093415444478812111a221c409088510fe204843e88831024220447d881611f223fc40b08fd491e326914a8a9715ac2a545478ad6151a2a2c56b0a8915262b58548a27b102c89e45798ad215e2915c409245547be12691ee868f17041a342638492098a0f7c24f03dd21961f78864832f092c0cb524582020bb48e68132a4870604920c8a10fcb23843f2427f8bce09fa3fbc7f703fd48fe0228418a47b04cc91dd1d9083148e62c986c2901b2384406488d914a2232416c8e1105948de34e9235883248ce42b88d6a463040420b522f859e02cc152522d8fba235a915c0770bce111a06fc0df01b600c2914c5610f4615da902c249009648142c38260a44f09242ee9157002a0a02912c1c301a608723f9c84d0fe5468e11991a2a44708ec0d45221853a0e9a90fc5dd0c21487632586490b4548661f7816906dd237e47088de9c4739dc70a81d51c45388690c8e139c2607640ed8dfe9c2738840ea8e12a437177430652199c3e382c0eb8e74a42f01ac0248098a3ab170c8ea5215903e213a909c7730ef61d5220bc3ff008a04c48ec8416a4231e9c8cc85e50b45468e2b087a30aee468c8a4520f881618bc2d143a987da0ea2906c201041606a2905c04b00d60262904c5e52409481e0108098a40b01ac14045e58bca17843c642ed848e0bb2901c2350351480639583a8a3331e9c8cc51ff917a1f2644e87c8a3fb01240ce809ea3f70dd40b48171013d47e6204844f0bb6110a8fbcf2b09223cc28fac24b0bba09f21d5c3ed075547ce1f6872b075547c60dc81eaa3df18bc05d82a6a3db1e4434c874c84cb09242e0833304c947ae121805b04e947a62d585f68caf195c32985a2a3cf29640618b02a3cb16ac20b51e3809e05428f0cc6b18f2153463844158082105242bc89d10ad098e2e1805304c5477e2e086c28fbb22743ee51dd8cda19ac3c651db87fe075c8bd919523b321643efc83f0fbd475e3be87710b7e19ba8eac05304c1474e2c885930e6d470e2c4858b0e6d45362f3914c9523153c54843f98f2a0f9411983c707f10fde3cb83f6868f09241a391c2a3a30ffc20ac5b10829473e0778a6ea39b207c3eb51cba3521e943c6470d8df61c343c651c985b202d4071847c903f239c40f51c78c6a31d28e2c249067a470e0278262a38308ec8dfc0d901f13fc67f885b70b6644527f8cfef0b5e3fc28dec11f09b10d661f48358a37700ec20a808123731f14428519f87ca467a8dbc03b082946d6204807101c6111a13fc24b00ee0b5413f51b386ba45328d8c1bb036e11ea8d7c4b5095e29a28d6c841103323dc40c51ab840e086407c47ef91de1fba8d4c7270e4a168a8d3c24b04fd4536125914c895715bc07184aaa34b1cb42698546a3472124451c8a5114546861f4919f84660fea8cec72303620e3a8cdc3ed0e664666324878ca32f15ac1f687350f1907be348811f060107b60f6820103dd465618981010265464e2d68258a32317540328430a31f02dc2cb85950b220aa40de8030a31b020c40087c591d21f128c5c72b0f1946263d38754a30f1ca43aa5185911223dc3f051838f6a213a208c3ff082146063a1869e88330ffc20c517f90a6230e46c88c2a2fb163c2c482a48f771eec46a869e90cb1b8c0ba8372832b2194473884e831306540c4821ca2f716d40228418a2f3040c0995177880a19dc08184cca2eb04cc3edc8030dff231c3ed46f58dea1bfc3c6517382b61b2c0c286f122e31fa445288e2a2df116c050516d87d20564366835b11b71bc441588f711b545ae3948546814716fc12f40a18146005405051698df21c2c3c6515f8816457a0cbc5dd06c601cc140418b8316065c0a8418b822208740c58150a2bf18bc05d847ca2b345647c3833f1edd45661a283371efd001e003800522d10446088810f043920268af880889571964255475f85663eda3aec75d0ee21d7a8a1c24f066a450a004c009000645628b4c67905d9459e2b784aaa2cb239c432485b8b82454a3dac7b510b5458e00380010b9e09c28b0c85b22bf239c45a485d90ba219a8aec16b0439220e3dd8882a2b7002400088b78b9a10ba3dbc7b7116d208e3dd882290bb1edc42e51598c3611a212ec249067a09728abc5bf04c121b6124825c8f7f1efc4364261849209828aac8e71011454e12482648fa723343e9515182e205b4018416782ce0594018514f8e5206ec2a3514d80ee0a028a5c56b08da12aa475c83511ee23aa8a4c3e507f1451e19381130601451606180f2a287044c3438300a283080c89fc20b03d544f60db81bb08fd44ee102820d03d544e63bc877103720ea2840d08122720c3418b8fbea2733f6c1849090a1033f2c8408311218144de85e8665217d44d661184b514b144ce3bc877700de01cc10e441387fe104a70dd1331c3600d401c8e8e9c3744cc70d803f1bfd44ce01b803d00863802898c23307ed) (ReplayFast.packedGroup 6 0xfb40dc821ca5b7038432692daa65f06e41d5532d88461232995c4b118114abe957931900614ca632c80e309594c3e0b1930ea64f0ec414a929aa64b078c088526b84660a541d88723036249ac1c8883710850b268d682c8a3e70f5c8f945398e4614e2532cc4914ca12c461953238372480294ed30d038a4a741d54615841a48bc1d546138c26161c30a483182c61b440ff883106b14c8609c814500614c6e3f687e502fd0bf698d81bf05f94c7e02d8272a63707bc98d82fea63b18b4153531b8d1e151a98cc1b5027a079a912c577244a1d3298bc4d909d94c56267877b0a8d4c4e206840b0a894c461059256a61f1b441ac530d88e64c2e0e18548a61311b4981530782c61b448e45305837e0872981c7710eea4c062a492ff841a459a3f9c1ad0e3a1fcc0ef52fd8fca1fb297dc20d0a914be63e88858a5ef497c20c52f38f6e214289dc1ed227607ac97980f8a5eb153491452f38092023496852f18092479401850359cea40d41428fe0a5df154c8d152ed878a4b52975c7e525d321141fd52e7844a4afc42488a30aa648a2972c1bb03d54b8e0e283a8a5c31ea42bc52df8b82097a94ec2a5054218bc94e52dd90da097c00b917ca5b710dc25652d98f4e1d6a96bc23925714b568a481df0fe22122954d2a908314b4e13b82f900614aee0d692baa5a306d40db8030a5770ef495d52cf82b20612966c21d06d20b628f9c1b923e54b2e3b9877b0eb54b2636d878c8d171a2c3c652c78c8a0b22962c04f22a54b0e2fb92c18f6e200295fc3c907ed4af60d692bb8e3a0e4295cc7af0af145762b6915ca56f1e5c95ad1490e9e231442152b3a48e11b407080dd0a8a135401852b18f52495293cc1bb24f14abe0a581e6a55b1ea492e52ab841a45aa954c80710b14a9e10981a8a54b45249298184a54745441ba52a18e6a152a94fc6d102c613ea94ec1c50a911fce3a787f311e54a6e0d8872307214a6635487548a7306c429c52978836121a94ac16906e94a4e2ee928ca523106c947c46d09054a3603591a683e307c41c8528b8f5e4972944c64f0cdd4a1e2ee91a6a50b069c050528382b60612940c1bb0a9149fe2f38444a4fb079c0dc83dca4f7083407c4ba5835e154438d8538972f2e949368b96a4f311b42a4527788da12aa93ac46d24e7071439a8548a4e30894937c7a1229149b620d848c902b1f5442442c1a2920b0440a8846a4d71e8c8a452698d761d52933c44f0cdd4996273848ca4c716ec30848938f46224a930c7290a91234642588d0a4bf1ecc427525d847a15e292dc04b23f549660ee87ef0fc5495e11a814103cd495611c8578a4a71fa44245251a3ca0272927c645059549364418854a46f19741725225918a227a47fc15b11fd488642488a32451484609181e6a413215c3fc51fb8b7e454a8f2c06700d208728edc7bd0ff147260ff88b0a377193425651b7803e02628d0c5b5246d46661348f9aa32b19343375193809621b28c0c795228b154c2bb5131914615da47fc7e5030923f6125921091f70fbc8fd48f98496482247bc3ff237523d620591c891df16bc8c048ed84464512474c56b2449239e1f8922091c300ec8f248d98e4e46621fbc3e507ed23561ff91b6919b01148ed48b7880222da465c241232522963d191a0913b01148ca43fb87ca0fea164c3eb059110ae200842a88631004218435b87d20d6a139c24304e509c6121827084eb090c13a42cb87d60b2a234c40308d10966120825885e3091c17842ef848e0bba175c24705d5224e1f2913087eb0f941fa43f387ca0fca426c0450825132e20284ca885b1004216442f880210ba263c405098d132620284c88a73158c29c47f5909a1fd2425c84d109520f6426883c9067213441947eb909a1faa0ffc8a503fd1fc645287f090df2294437483f914a224a3eac8a50fa91fa645287e8836720fc0d94013907e004a403c83f100d1f4641f87d08f9720fc3e54827907e209a3dec89d0f79226e44e889a90f3227443c47cf913a1f3a442c89d1109231e46688ca902b233440a480f919a203a414c8e11051222e470888a8c4b23bc31248c591de23b2447c8ef111d20de4778836902723bc40948ad91ee22b23e0c8f70f81222647b8888906b23dc41a482b91ee20aa460c8c711a922664638898912f236444b487591b221d2434c8d910d11f3646c87cc8c8f23a4323487391d221ca3fec8e70ff91ece47387b290fb239c43e476f91fe1dba459c8f90edd22c647e876e915f23ec3b748ad91ea1dba323c8c50c8d189646086248b0b22bc2c248ab915a1612454c8ab0b091ff645485848ff722cc2c247f9916216120ffc7fb03fd1fd63fe81fe8fdb1fe40ff47c18fea07fa0d9c7ed0365004e3e080128f7b1ef400947b98f72004a3d9c7b30025492e246847e871f0f9c1c7439187ce0e4229dc5630a7514de2b1853689eb159427a44f98aca13e227bc56509ed13ee2b284fa893f159c24f44678806119a235c40308d511962018464899b101426645778ac215da917c24d245d48a61199228a2d715ac8b5520f849a483a900c3ed240146ce2f391b2a4931e8c8cf51b1881646c28dec691237945ee1ff917aa33b0f9c8ce40a38492028a8c8c401232146962b591a484bb013c12e42d987e20b6212fc24904bd0a8612682a0854b093415242a3849a0a8a212c4070849)) (q (ReplayFast.packedGroup 6 0x37d430d804723a2213c8b2887d08d64f3c0588d7f1ad61a1c089830307260ae46d05449950636d46f4812d1bba50f46e88df50c3601148e8884f22ca353c672412d9bd237d45418db50ada15ac20691bd1afe137c68380450202474442c87df025a075c67254478b120a9a541c4db1bba139c6fc943d1ba237d4541877f0eee15ac28e8de90eaa14a43a18c44a88315b42b79440a88b1eec42a544397422b842a78b9ea88301b4226844094ef03bc2488a76a84f509c672543f8ada15ac2b7847b08f2009c2cc84d8826304c442c543d99ca50a6a1c9428a87734ec15d8df4a87315ac2b79437817618bc240543598663122908c4af1589033e06680cf0f652a6e3cd85771142237c3784a838ad20824108856b1bd250d454181e709d637a46fc8a9b159b1d0c6fa4a9ba422341c6f485690ad650d45418ce5286e2a6c6fc856f159a04f4a1d8d3b062235fca198ddd0a523744a1c83030b32120405d943ca87337a4a1a9437153637e4a1d8d3b062235fca1c8ce5072650f61568d6aa8774844683825d1b1d50e66f49435286e2a6c9088d071bf2363c6d0831704ba34eaa1bd2111a0e37a42b4856b286a05345415211841237a42b4856b286a2a0c1089210953715a42b58a9aa86b1dfc3bb87552862341c6f48209042233940f381d724ca2a02a19c56d0ad6504aa18c4eb0efe1ddc3aa542f87260f6aa16c54f158148b6916869ea8570f64a154acf84120844565c14d03cd2a0e5418acf1596154c5664acf8a9e1544567542b829a07a2a14cd6b284f0ad46fa52c781a24b1aa12c56d0ad6317c2a68c66a8471dfc3bb94218d7e1d52a0fd41309d950761ba82fea8371144a065419808e011469d825d1a0d467e19b83e294bb297461c84b118552f063d1919f0593034432282c88f9b1b345e047c78f9a1f1aa0bc7a107e9505608a84d8999f0c3c66753db8cf2040420c884f10b2215440f87df27b5504e20691bca8230cdc12f540f86360962a06c06d0881502e39a81c50755001e2da88d311ae207c42b800708314ad63cb871b256919f633e871d05dd49fe03b927ea6930f549004a87a6922c12541ca83150e2a128c5c7a7231547368e682eea8134bcc2fa527b840249eaa03c7ad24b950161c582a6a8071c443085401859a469a6a7c0ad1a9d4ffe1568e52a7fb176c22153fb8b320a9a9fcc39323dd4fde2588556a7eb1df42a14885910a20929f9c7830cdd4fc6265800d08614fbe1528591234d4fb6317847ea7d706940c9821ca7d30b3415253e7815a186c23453e58b9a0174217538d899a4e3445b531f8b9e4c7a098c7df02614f8e3bd87730d7b1af43ab53e1817202ec1d553df8dc64d0a9eec03f007238329edc8c105de22741de869ea7b345249ebd3cb0dd94f562db867904b20bb440f87fea7a7090c135826d23b54f4695f87c110814b5611292d4a79f043433f84cca79b4e2c45853cb909623929e4c2ef278f209c3fd53c584560fea9e1c79d0dda239442583faa7831e741fd53bf878e2ba202fc243015e017c00953bd8202011409891cd05d94eee22d819d01414ee63d987d6a76f455413853b5a45a04ca9d9c4fb084e12b26a7c52908d51bfe3c587790dfe353a9d8c5cd275f19942fa53ad81064eae8ff85f4a2b71ed4217485d892211a2004c491001221748ad53a98b9a17d29d3c7050c1546e601d84192372020a9d2c7bb10c14e8e00a8260a6ef0a8c9bb82a0a7430fc416e539f82260c129ced17103014e6e2cc86c2a553011c9548258a7330fb41f893978c5e02ec1545395911a22c29bdc61d0ff91bfe9bd86fea727005421253918c4611a29c7c1030cee132a9c6c88310c14b0e2d692c311954e2e2b380d103fd1f6e080830f0fb54dee1f783f123e94dde2c8801f05054dd62e6842a9ac301b42224d5d8162188c2354d5188aa184a6a7c3f126ed047e1f683ef023e1a441824d4d88b2344602684248dff357437f937b1a21352e2e082608dff1bfc6a64cf185460a84664c589002e098237fd375066e0cfc192833d1a9e35846a58cf119921bfc8ea8d508dff07541ff889d0dfe215420a8d5ca7131a1c17f53878e120e123edc1310fb6232a9c2c5cd27070174218538189ce1c4a9bfc047269d4df627e844f153f176c2224a9d8cfe04342654a9b953a2a6c2a68a9e90072304401537b857633229bcc6790d394dde33782dea6eb4dd41f78d4d0a3e0e029bac3ef0706353242dc04b10b54dce1f783f100d609ea9b8c3e70e3a22b2415c82b10814dbe425876e94b74dbc52d8c2f0966298252dc4b5095e296a9b7ca63186212c4623468b8d1e1a2a9b6c71d0e9d4dae35486bb0cad4da611b81eaa6cf016c01d808526cb46e420953638d96056c3cd822d03021f843f4888911c613ec37884270bd611729b0c1c50e6a151a912c79524494d7e06980d5006106d60db81b526bb02440458030a6b723b440ac81507f54d660d6871d071d4d5e3708376a6ab1b440b1835aa6a7056c36584f8a6a30b9c34a8350a69f16e420c47f3877a1fca9a6c54d18d94d2e8a8803105ea0dca619cc4d095e30ca9a4c4af16154d1e0ac86cd06b5471e8e38c70a68b17c4872534382ea1412543c54d150d4d061168184a67f1b2c376533d823a046410e533b9592154c540533982b2056c5e0533783720f4c0f2533584564cce1e183f6a663) (q (ReplayFast.packedGroup 6 0x7fc31280f10cca12f2083c87d0b02041c265815b090a308c28e8ac2819b18fc296871f008216ac20c8855118221643e8884f10fa1ed42c0854d0d361ba437588b110de033424f8cab09e63262066c0cd0c4513c641e815f1bae326c29980110082000c2d5841910aa2304427887d0f6a160c2c0857d07fe157c03d819d0f0a1c7c296886b1b7e2a0c31f8c99098613c427980cf090a32a42a6869b0dd622c4655c57503fd32a62b4855f18462b0c28d8c730dd6060c3f5c7eb0edd32662c0857d27e1324626184290f65188e020854f0c452a0e4358dbf033a01ec64d85690abe15bc215842f09e601842428c57157a15d498d486b8ada15bca0d4785808216ac20c88590fa2213c43e856b0ade4f3c2668d77001e03ec3c287bf890a31523c2c19d009215a42b58d85064e12140a88c690392188e25880c482bf20f430d8dfd0b0220f429980110082000c2d58419109e21f429484cd098e057c07d800d22ca02b42338a830c4621443db88551132230442c87d10c2e15f43df886b19321a6c3a38785195e32ac6598ca919220e4c00b82a6995f16ac14585f68f0b1ddc3c2856b033e14743898c42993316ac20c88590f9632640bc819f195e0a2c0424c998dce15a42b68525090a15a42b58c6926c62b02435c0ad0ad601ec024819d19221ba42428ac1030612443f0888909f51efe2c0883d0a66004402080030b561064427887d0a52133407d9165015a119c54188551132230442c87d110d601240ce87bf19231a74183815103924fdc06247bf833a15a42b686e70a4a1efc22884911a5121ae29985290ad621ac2458c2090d720f429980110082000c2d58419109e21f42949165015a119c42887b710aa22642be886b0be6146c2b4856b095e3242435c61b10d6067c6cb486b80061bac37485810a52133407d8a830f7e326467d47bf8ad61efc8f181c90ab61a642458b9e8f7f0cc419e8d708023137c0018dab1b7a36b42d486771a0e32f429484031a9e21ac3df88830ff200442664d078ada15bc2e785cd1aa648ac6d44cfb8c3e157c31088b1111a14a426384cd02be13ec672c42708b91f1e0e980ed0f8e031265ec61b1b7114c6298852f2391327e024819b192701ac04f4c8f8ada15aca0a45338a66137c6ed4533907a000c6f88c9309d236c42d4841910a21edc29986e70a36121464785690ade17cc60e84af184514ce41e8dcf000637c464984e91b6216a420c884f0f6a323c64f85690ada157c2b5856f1b12067c2928cbd08a212146e28491157a314c62a8c57085e056c11681810a66018497e4cbd8ad220f40018df1192613a46d885a9083221443db8d89191e086c104856f197232f42fa848501f246bc8e74cbd8516097469b4ca1809e21b2649c04109d236c2647c56d0ade173c2e68c839ab248ac6e24acd8fa2031241ec4eb1a0a340441e8d0a950714a49e748918f6e17ca41ec56d0ad620f4681868509b2006415e8cfb057633bc3f4c5c10fd120f630d84031a9e4594427841509ce33f23f4c34522a50cd63438113066a0c0a001c00319ca1fa4683834728751fa6541883d1b6a339402080031bd213746ee810311221064427916510fa1334a1385811ad6353c3f44891907a22446da4a9b8032481a541cce5000613746ee8de90a5250a46e848af91be22ba44acc39095e30ea448c5b11be920f627380028f8f1f1c04147e9a87237422aec0650baa10ba162c677245a45e2001c0031b6a0b146728209042215ac22b84db09d237a46ee8d0703ce075ca148dd10a522c1a162c0031b6a32f46f48ce50436082410884e91a0e079c0eb80f901de28b420d8a2a84eb21a49f34003800650646c7405f824613b2001c05f0006048c25f840f09d904b61168a9a800737e402f86770b6a106442a88c1000620f434f4003912237e402f8677150616d420c88551132213c43e91550f6a103c1ff800319421dfc3bb85690ada157c34c8de90a5214b46e894391ad604b42ae822104ea1d546474275848a056c36584c303021f8444487c109f602bc03087b2825b1b9c00181790ad215b4116879b0a4a09d4096917284eb15b4001879b045a32842af856f0996003408381810fc21fa43e088e30de21b2436684311b8e48ac6ad82c504e922466fc805f0cee16d420c885511821a6c41ecacd1bd1017e5418df90b6a106442a88c1109e207c42c8003194215b42af856b1bba10348de8d7f00be137c683405f8cf21f7c2da83ff06262274080869f0d3a08840d7867d05de0bb42a88537077a05644488895105a20f43fa934700be4af2541cdf90b6a106442a88c110b21f7c427881f07fe000c650856d0ad62a0c6ee840d237a35fc12386791bd2137c6838313113a040434e8221039a0bb464185530d3d320e2b4856d0abe15ac2b78c851906058c9a980cf11161fb2541cde9000637e42da841910aa230433b884f10fa131c26681031bea16d420781790efe1ddc2b4856d0ad61d0c3aa8c930d3608b4373879b22e61494096c07b26c5000ea1e8dd11bea186c5418db51bd204b46ee8529000634ec6fc8677099a003c002846b032a474269dc12d1bba37a4a1e8dd10a522a0c6da8df500064f3c6bf94491a0e0cd4a258da11a75000e30d8881110621a442a846b00064742a25d449068e341a6d0d4491a0e2a0c6da8de9025a3774a1e8dd10a52) (ReplayFast.packedGroup 6 0xc4c37653f78f221a6437653f1854a4f7600b801f013d4726366815923914f56035806906ed20ae9a3882b22914ec626d93dea75f0e641535395822205428ffd1ff01054e2e99e84d8a6f71b343785367864e07929adc45300da4ff2457c8af0de1232646f88c8a6b3215c6dc5343a77204ca98fc11706014c6e01d805b020e1a6e34d8082a60b08dc0f252fd8586041a976c06d0885458e2e785f5116a22f48aa885722c61062972c67902020bba969d40908314afe19283a8a57b040465e529d803e0a92910c0b7054911862028460a40f08bc9ad51e9849e4b4a278c5af09e1478e2d393aea39f0c449ea47db80861f6a8dec735253923e69b988f891eb0fc447a4931844e24c23e3c5ad0f8d462e2d5923ea2eb0fb48c5516d808210628a7c5a7276144ee1f5938a9bfb1e6c8b64d1b8dc6346a6fcc3c524e137d6144931e9bd3011c9ee4de1877a4d626eec225257d375611c92e491cf1ccc473441587fe10526e8c04b22ad373e09185f69b9b03648dd4dc78ad6453a6e2c24f049a37061ee8dbf87c636f60dc83ac9b7316ac46a4db5969e12c45aa4dad846e44ea6d5c06d08a247f26d4c5bb0e0a116c90f4da18bae17643c64d978bba50026a6c5bd1a99363e36683589b1b133c6c24d87987e297c2588c2c9b0b06ec2a34d7f8f061df4349921c9ae3082c10181e69adf189c2404d6b8bbe110a6b2c0710439356e25a8c249aaf08dc06a821c84e3173c1384d558dfe0a1c6c64d538d160c0a69dc56f01b20872694c22b0301346e26e93429263153c2bb492f925e24c42d14a1f844a08bc1158a1e9a2f225c4404d078ca2168a681c46d261234062bc8201040a15243be916699ff089c3d192ec99fb1dd43be875499f708ec474935d0ad64c1267ac237237d33ce11381dc99a71e6c99f4ccb8922316265ec67905d932de2b4856b187e2c1c2a98c44996b0c6c1898d1a9967106c04f4caf8ada15ac2a78c5e995715b45894ca98a9a2b22652c87d099532762b6856b0d0a136264dc6870d853266021917504b1325e2e0834504bd2c7e2e0833f04bd2a0e19d838894ef147404c49ed8b8221aa3f5c3190fd5238607780c490b70d1442d486b8096098242ec81f048e1ff41778617280920f619f885a9063069c22b8803809a324a3f5c1d90e8e0b123e3c28b04b11efe0228419109e207c08082ed268e105a3c2c80304b11c7e35883e28d3b214c46186368d3745543e14625999650e466c46238f6a4642310c2450b4e4dea2fbc52f002217da30fc301075917de12e8cd28b070604299d253229114c66ea85291bc114be0088cc289870cdc4364461821a19fc9e441d3809e0982008c1d3002250e467a82b508c1074e23081d30022130ca1c84f3856a345a261c01109861182278c7430d3513169798418898750e415a825d1ac911860e98d0b08c2350a24dc6770d391186650833d1b2d074e008943902bf0aec1568d6e82bb12442ae41078b9e016c144827081e316ac20c40ed809e0d0c43640cd86720f8a042c2330f4648841fd40638f6613143fe4011800615b410482110abe15bc41e80111a0a340464b81e71a1e100c05685a9019a33f40208419109e2164428915522ca1f2c3e887b7020e018c23585830c3e18840788cff245621ac6798ca500b603b414487b323d20214139815d0dd21bac3f5818081e3343c6828cfd0b52010420c884f22ca02b4104821103ce018c248846680c7041c2d4804108322154460884f0f6a100c64b856d0abe15ac294852f1a0610348de8cf7048e19e407886e90dd61ff430f8461116222340af84f509f2018c217415f8ad215b42b78c7d0a9e2c7a083c56d0ade173c2e68cf3245633fa078c6790d361d0c68540e99636153c63940cd89b6340c294821b041215ac07480f119fe510465280f9019903c62b5856f092230b2074c21b041215ac2b7844908ae33fc65280f914ed00462748010819b03bc52f40118a6620f4001877f0eee137c00883ff0b56010406680e91b9a375c33b8419109e03c43fe8755091637543a189ec81e315b42b785cf0b9a35549158dbe81d3010400185ab07fe137c2b6855f0ade02b40e98c9d1bca057c47080e9109e216442887b522aa45943e587d10f6e11ac23480ed0a5e03c40838dc12456355c2e7805b263e09c49b385f70bea1b3431e81590dd614c2083c5cd00ba126c083843083a701046a781950831057e00185ab09be32dc43584191b82213c8b2885c819b137c0668dcd0c363782083c5f7010a1ba4375939526a503a62d5805901d246e4078c28b1a6209746c340cd8b0215f4299883d0022010400185ab0ada157c2b78419109e21f40af8c9b1bae13c465a80cd279e131c266800f001a042c07881071aaa48ac26140ed8082074c07680c48987086c10480ef090a03e422e8a58820f213c8aa804105124c7c13887c701a220c2078c56b0ade1efa066cc9b008216ac20c88510f6e213c8aa87b50afa15b42af856f0e3e14b406693e51b7e48ac6aa805b05124c7c13893670bee46e42fa86cd0c7a056437580e901da4722066c52d0e3e326c02085ab08322144439884f10b2160c1ff85690abe03340838623098613cc06780ab01e1188e2b4856d090a3182279c56d0ade130c64880131b7e016c9158d5481e318fc64d85690abe1214611851b18e61ba437588b11166)))) (q (q (ReplayFast.packedGroup 6 0xa2485e4af195e22f32a92c3c515a923464689524aa5308ec07c539196720f145684ab195622ae2742d529184902c605893909c870adc1558ec09c6f390c71b82871d0955d675d82851d9955ce1c3955a8d37016c34d51db80ca476aab8ce03050e3852803cebb05123a9a7d2d00705123e92ab7c0ab03ae0312ab3d567070d105e2da8416aadb3ffc1448fa2aad73e9c144900aaad30d4cab3c35d06a1556eab38e2d2ab6399aab3d5671f360a247eb556785160a1481555658b6216ac80555638b5a16cc2dc9110aac317848d3555f8bc20b548d3555d8f6a0572aadc2871c7d55662e792c3850e4b0aaabc03b23414c6e144931aaaab40b41579010aaa7017447b5543850a550aaa8c6790d3d394672882871c7940de33b869e9cef40dc73b8e2f050e390281bd0371fc60a247ce5037850a0a2c81b554f832a11a2aa0c2852a811aae2f89514830f1df43ba8757030e1aac90e554d870e0c8ca4c554b96922d0c2578b46a0334064144828b1f3140667dc82852031552670282af1c01551e1578ec0aa8b0ab483e53ff9c2e4ffc71c554380b60962aa0c05b231b16cc12cc039231a0962a86c24f2a1954fe02e805b1d9154f633b953b808a4682a9cc5b304b154de01c8088aa6b16c47f84bcd979a2bf2575ce47055e38b2542caeb15ee0ee45e34a7d950a29f25e6c3b917992bae1e283b115d5527ea4f8524aa674394a77c2bb1fad29f653e94eeaa633c5415d8fe2aa5f3c5c83782ad1fc954563ce951507f554b61dc8bc895e70f141d88af2a61f08cc1158ab699e708ac1128a7e991706bc2a78cf2978b322c9878bc497db2fc45f68bf2aa571e841fd5529895e3072a93c101239d2fb62578bec919323243344af1878a0ec457855258f4219a2a91c46d095154863d0866911a249baa8fcc2d095e3102993c203042603e25bacbd7187e4c9c5ba44f58d9613d2542ca7d04560894542551daa3a0ed41e48af0aa3b2f9c1d98b22aa37134429245378e3606bc2a88536a8f31df40de947907590e3e0fb838eaa3306ec92b551789622fb2a8ad3cb0ddd544e9e593f684e701941395511829a07b28a2c791228923ae47592baaa071e74a81550f8d321e44117933327964cfaa86d4790061535617994d50751542e366941aaa1312d46005507886e01e2a82c2f70d254a663be87752531540e3c88c1495632ac455b54058f161e243c18377043a51e4a02536783724d9c1d454798f161e2408b9478a9eb02dca7a5471845a51c2a80cafd179a0ef460a54ff8a9e2ff2a7ed4fd163a0ed457654fda5ce0ecc5ef54fb876a2baaa7cc5df088d53de06c84a8999742e466590b698231e6c3ce8c10a8371e74a0d54278f3a509a53ec233044e08b453e54f58c520aa2a79c027060553c62ef843e976f056c0ac8bb6a9df2aac1108afca9db056c95f54eb8f3a1e8462654e998022ffc2578bf8a9cf154463454e58d7633f2a71c5b123715386313847ca3bf1a1c8ef4db59b6a28daa6fc0710885537631482a4a9b7144c22354d9816e0872a60c167298200c2a6bc32b07594d26179934929ab082c1b954858d7e5212a69c0170549534610683aca99f093412789af2892264a475c8eb26d9533600f8442a99715345cf51ed8d321e6c8f654c9881a4d8450854c78c520a8aa62c88d10912ac62578ab0a80305643669400a987175c30754c1826e06a2a5fc129078207761109149108a21243f287f103b923f63c5877d0f121e0c90e88fd049a093ca5c417186e60dc40b891a6a97b48841d454b9a9720ddaa5dd3350d324f5a230c24708c152e610583aca96f134c2368542a73b04a49ce54b583720f4c17983a8a9671afc67e54b18496093c1b841dd83ba06028f6d1ed0aed4b8e17992e2a95f175c3064d078caa341aa56c4d31b0952ae0e283e0a95345c469452bf845604a41e085828ec70cdc95f4691849e103434885a28de70bdc1b946ef8de61d8c3774a29844e28a28f6c8a1113e237c46286ed0ece47b2a53c0b3054952960ad92a4a9470f1c1fb54a180f63392a49c8df118a1a64a49549da93a1492a4fc4db0a09527626793dea73b4e74376549b87260a8aa4cc17506ed36d62b88db4a92f058c27c54958f362d9aa49c74b0ece1bb2a48c2010a8d523e11b8d3aa30b46140c2548d8792468aa45c2f326915226179934904160dda6c7c1591b1d13ee36584fa91bb231446e548788ba1444915548587b21d628ffc05d23fe4ea2a41c11102ed520620e947f8d821712a3ec797254951ee36084210b8914ce1158129078214cc0c1547982360872a3bc7490e8a438aa3ac4cf0a4951ce2778524a8e31e6ca37c18522e21bb2a36c047007e3c82a35c17506e951a60238258a8cf008404d5465807200fc70b546387ae1d6aa30d37f221d236e46d9354a8bf046ca02488f911e210aa2ec7110c25516e094817e8d7b116c04f41f387260d3a0c3c77d0eea1af20c1c18703e6060a0eec1f703b951663738612a8af4bcc208545587260f82a29c79d25494ef633c93bca8a301cc140544f89de05da952c22b2549513619b9192a6df1c6c9b7544b8c6a30a2a24c1c50759510603b91a6a87b0ceca1dc709071150a602d91b89013173c08388090be920ae3ce822b1055509e115941ba29250669e586f0a82b01d42808444a80b0e5418154018fca20b446f8d8f0302) (ReplayFast.packedGroup 6 0x158c2af8049022a00c405284671ba602e405a8189013137de2b3856500ae01b42168dc89b7736ec6f94de381ce16946cc4dcb883249342634dbb8b7e35026ccc5670ac212e46a3c68308213436025809e99d70c6ca9c44c78cee158c2b284c68aab158c2b08554998319dc2b1856510fa131a2aac7430aa911962b385630c361192305c0830f9621ea215c42b19d636ea264c5670aca4dd2215cd471a1a0114b10842b0ace15942b0884f10a21ed443984b72c3a37dc227845b198110ae6a38d0d008a159c2b0842b0b4a10644288873096e19742648df728ba3662264c5610ace351c686804508561694b0f84188857351c68684c91bc601142b385610826213c42887b510e612dc32e842b2c3a37da215c5650ac210ac6e585db09fa182c28b8c388857159c2b2842b0b8e183a6f7c0ad08cd13260228413249a1322675cceb1a8e34342b1856109b637bc6f181d70992345e68b85568993158c2b281030991351e6a39618ac371ebc8ca4cc19982372c02e842c9bf7159c2b096229a8f37ec6a396251982159c2b0937f10a221ccb0d84b8ac4b01246fd8d470ace15849bf884f10a21ed443984b901ce067404c85670aca015c036842d1b95588e9bf8683097157f62b385612bf937ee6759623198201042b385611bf647444288873096e19946e88df6ac47013c2b385612c3612e443988511b72455c6fb5621a3a237eab0fc85110e612dcb0ec6651bf5586e0778ceaac3313a46dd56178cfe0bb2235c61b08d5585601a8082ac27012c035809cac23296461184b11839583ea63960da72e459ab05c3ef0db21e32b04c22900fe45ca9f6c0bb27d9580e03b9602ac0f180c2fe85a2ac0b1ebc3268579040a12b254bca9700fe2902b01c5e708854c761cd931cac0316442c48610abff1a2c17f468d95a201fc53f46898d1a1a243c6528588b64a12afed37f0d0612daafdc337014557e61108223144557de5578a5900fe2d02af6c4bd0d0721d442946818d061a043c654b78e5a52da9c6c72b0759493e304866ea2c304f40a580de8cf70344927452b8f4608cc1fd884511be1b2c378815b2bda1b2c3d182330ac20f942578663010a0fec42288410fca222c4568d2909f64d4c33d852b020601749c646d5908a222c27d84b12752458445b46d38daa1b4c2d155f58d961bc2af9c37d252957c603f95eda682494e929924889f7056c27d46018c02181c8d452678f4a1d5237ac433265114d632283eb0ac621144248841111644ec456853509f102263d3864d1b9a022467a86f50cde12342ed85bd1ac2355628586108deb19343d3866f01b2373467a806d0112102432691670ade1e9c2ed8d611aaa57b493385bb0c221b5c37a88d923961ca4af7c02908fd57b6024809f031206d42ce913ca4cf08dc0f387550e4e44f26aac7810eaa16ec35886109a3b08dc07c40899b9a19343d39266810f355468e4001811200040435593a2f6564c2ad55eb829207b2af4c43f29e2579e2f1878c9b8f371c39484e50ea957962408488abc7092c16c407180e21102af0c22f2291577e1179514abbb102c2038482abb74f2c1fa55d9abb22e0c1e38b98abb30efc1e68bf6abaf0274033806d0959575615382d8aba710fcae8c44500e2459aae7c06d01395066a0c83fa871f18ac23c4359908a21044168835071e0d62ae6c6b10e25572e3be87710cdd57262ff86052351571e35f875cab8b180c2fe91a8aa3b05a41c442c987120dca09ac2c9112504be09a8005025d5406a8e950098331e7c3ca8c18ab87059c67d55658b725592a81c79b2a05477e19991de98231e6460846f38dba1bca3e3c0390f8d52b639694aca8d71b8ca3554418bce5102991c3d72645018e20280629923100464853c9848e4f22966c3f125994ace98992b2ab83196432682deab7f2fac0428c22ab7b311c620854f161556ee15a905eab733bec15a9056ab6f0aec7d555ab8cb2102cad594e0ab6b1e6c2bb517f8c6e45fc2084c6d83764da2074c0e918d956ce81490df050e3f52ad8c0190042027aa97cfad2a5d56bead782bb056a3ebaad7ced9055e3ac2ad4c28f101a21127d6d5a91f5956b63138478aa8b402caa28f38ab5700a432b55a9857a0acc15c8ea89f5b3eb475782af1dad3eb615d8facab4f1994a9855a58036008c04f55a3895e271aad0c06d1ad5567e0c7821cab3b0bcc542465b8bae196aacdc50b070d56660c29597a4a60fcaacac06b2ac1564e44b88528a7f02e429f81c6a55316e495455919d4e0ac47cc523583ae04cc00780c48d4316d402292350d41001e003869eaaf355e45ab5585ab0a55fa822c26910553e9628d83869eaf55ecab54e239c42388c0ed828b200d3d3611e91be9c4739dc711957503aa3d341428f569c6f38dc7d2828b050a41122f0c5e104f92346468952aab1f408472e82851f9555eeaa495472af64062ac6c2b71dc5562e2d6805d04b156267049587856a391aac2cfab056a3ab2ac1ce69205a432c98d90e4a5ef00d412280ab00b60ffc08085b525ed56067ec8e69050a40b2abfcfd91e0e0ab483055478576551a7d6c2b5057a3eb2abdc2b5200d5526abd9548aa8f0a14aa3557d855a406aabdc2b5057638aaabccb55095e2d3a27bc15b09ed55aeab5904920160a14745556baad638e41438e44aad70a2cab5557789fa04825e6ce5d2042)) (q (ReplayFast.packedGroup 6 0x115490f47658b6e1e1481b474b87a21eea342c10302021a12380c6790cee1a166bd94331bb50fde3cb83f7108a524c42144cd8cee13322afc1bf0241156654a8ad502522cb22a5d44101c6580a0fac6b50d4a168a028c1f500a2159c2b285070a2a30aa269c5db087d12960e18be2843323cc3a541fb86660ea20fac05103ea159c2b085650a1231f20fac0510ace1584617405199760864984805104321c043b68cbb0a961dd43b887730ed607d40fd87650aca158463089dd13c21a5426e850d1b1a129421584d308ea10e436085a28a97086402886950d0e152c2ac87ad0f52141c3b5856303ea1d942b28c89181a321c9ec85630aca0ebc1e483b5164244e45f045598ac2152c2b182190ee61dd402886850aca3214215843310ed152e028868504321dd43b884a508da361402885650d5a152c283851919022c4a2a5c5650ac2318402886a50d5a1a543b581f503f61d942b0850d09a72c5c5618ba1273a31ca252c4a70a96459a215c4d3095908663b6889b1946226c10c84cf0855086644d876d08da156410684a5262a08622acc46d11361db42af877d0ab212b22afc89b0abe133c2a3820b041e219c3c684ff0959226e3b685610aca158c6428051191a1db444d4ca78e5a168c23a8548991b11b426e842a8edb141c6538d030ed932060fd87650aca2e745fd92bf157d31fe0e28735075123ce479884b2291303e2dd866e84330864109855f0f1a303c2acc4330ab1303e282853d094d301e32a843909592f8e0df803096fb1934a61454b841a128c2a54a01abde168a269c2130a0912e625384a90efa4bea215c5430a8a1df497f42a9838a4a82028cc070ac615840288509187e301c02885090ace1584617842b00a20aa48b384a7041a13f42a242a9885601443be84cf0a8501462b28561180e303c2b28561180e10ac2b38c7d09562df42b18c85097201442699167094e037407084450b22176c9398be305520a546b444d38aca1584500856718fa158c6428a030efa341c2698542980f14542838ca70856301c9818d00980f141c2b3856518551cb639687310b45218632691668857301c2838c0708562182603c5610aca301c2158c60981f12e428d8c8d0aca1584607876b03ea1d94a0c4c07897210ac3b581f50eca15945fd851728323192215c5670aca330465d846d0972331466b8c7f0ac231f4603842b0ed607d465f8c8128361d146f54cd78aca15842b38c7d0a4230aa662c5650ac2159c65d846d198231f425c842b0a2e15942b3856118fa301c3b581f518fe32fc6408747283533062848cbb0a0e15842368567185d32fe3d491869977329c2838ca71947142443b48cf81b212b244dc5650ac2318243bc5630ac230fa433c78309421412430c5090ab3158461144c7859a510225cc5590972199421585670ac2218426d8dd9098e21fc43984b68ab310ac25c8559198921862158cc1097115662d48cba897310ac25c842b0ac615846738deb09d2136c6848ddf03ae345c26344c990ea217a25cc5a91b6e339c0208dcb0b52233c208446580da335a08ac87310cd0146671842b00a204520fec7ab0cdd044e036844d013d01462e1858b0b1201440fe86651a82119467381c90ace158c2b08deb0972044c2448c1d1846308498192548973158c2b088051136155a089c2b71a2a369c183831b062234246c0811306060e4c1568d6c88cb07f433280510392158c2b084491b9213244308899097107f602881c90b86159c2b18561096e21dc44c846503fa12e62ab8dea83fb158c2b082bb03fa337a232c5630ac2350469a81fd8e861562028c5c30ace15840288d410cca12dc43b88990aaa34d2028c05119ce158c2b2841d084207f443e84c719b6307c2678c2083fb19942b3856110e212da028c2bb0ace158402887ff100a1ed443c84c90972372407380ef197e062e026844d2b9d014615d85670ac201444388465097101466ca82b71b4e328c2c585890b0e157c3da9165099207f46e48dd31a2a0c1c18d83111a123604028811328be062c20e84a329bd345601f88cb055a0a1c6b68d5f01764fa2671c1150b8616f469c8ce3057637ca676c06d08a2335e6b0850d013d045608a8ced1b66335c2df8d25057636da676c115198b10ac6d78db71983159c2b08665096e21dc44c8554822b10ac2d281150822213c66088ce9977351c65d48cf909e21443da8873099232ec6ef8dc909fa329c3b6848308da233a65dc5670ac2199425b4ca78ac615942b08c370a2a3212467c5670aca1584615851518f91db62b28561183e145463041fd8ace158c6f74115885604540fe85bf0eda169446a8cbf194e011c8e8476d90a221cc2d285670ac23664232c4b701ce48da0fec5a51976379c46a8855113215546f941158856169408a81fd0822215444c85551bcd07f608a85a50ace15940fe805700da104442788550f6a226421685551b8507f62d281fd109e10420fecde303fa01240ce809883fb04548b284650b7e16940fe8d2b19da3664662876d057a348a3b6d17b10b21f7c06182b5113a34549fc8d1883fb378c91b95fc822b378c03d85a50eda159c2b181f503fa1d946dd80471b9637ec9bf95fd109e21648b287df0f6a377c6fb81151a1219a446787d501e623b405f82ad056e22742338d6d1b4e36049fc8dd2822b328c2c7858d0ace) (q (ReplayFast.packedGroup 6 0x4f7c49041558d321e5c1fe8407081a4cd411594bb108a21041fb87670d8e1b2436687e5105220d4319953509da048c6948321063e07dc0aa8241055e16141c8882305e10aa690889a90356167c2c686c30a3200748a9802f0816103446e82a91be60c0c1ef89192102101c206819f09d924664bc92ef127d23762cf858d03561b0c203840d11ba255c0a084ec91bb468c50a8979141a247434c918511ba4fda0d5c1ab0a3206ac48c89438a3a274248cc919128606ac4a8851d139925464a88233135125460d5850d12a214744de49519be606ac3ca8147080e103428e89bf0a9a15dc45088df19a6252e34a84ec928706ac4a1851d1295250e8ed84070356051c20689190a3a250c276494787c254ba4a1c553044e1a54912871d0e36265a48cc1ab0a3a270a0d5c1ab123257744f0491d8812103436586cd1315246628a848b880e102c24589b88ac317c4afa41ab8356158497389a88e9b02b400945618e9a101c20685611e8224722b0c74d080e10342b08f4112b1158611681ab0f2a1d342b88561080e1024205840d12321f843f28889114215dc276814d13b2255415493130a8612e44a3820b0ef625449b88505092e13ec4a949198e9a101c204840d12324f7c7a0822d080e10344a9815b00be060248cc22d080e10342768123029a06040ac8942835724f444f8a1d045a1d34203840d09da048c0a6895b248606aa44fc409081a056c0ac899083571e6c11685610812102c2068931142253249898543134612e40d5820b0ef61c541f389fd0a0a12c42578a0b1232286c0ad86cb05b624d44b6474d8e9a57744f8474d8e9a227a4ecc409081a1b2c3668f6c913f1a5444f87950ae21024205840d0aa6255448e89592626150c116820b0ef614144a986cb13524f5ca5149358c8a4f3244fc9a9046648a4453884b29451d3634a8407081637cc3a6848313b11d363a6922913511d363ca889f114e2314425874d045a528c4d4474d9be624d438d92110e9927662a689d8a4230f1c4d451db879226a2662c3c9198947163cb83f4a30b1c6c3cb874ca2c708443c651398b7251a2803c6d906e10656248916d032a4f9a66bc2f306e20dbc3bd8cd684e717541394d2b8ef61d5a4c8c99127be282a4abc95512ae256a184cd2b0611286634c8fe6932f102c2068997055226fa501d007051655d24c5c98b27be280a4abc95714313db64a193df12a5255e2a78a1092ab25542a88553141925564ab854d12a926a6aee89a89e8305342764dfb8416080c0f4475f9bf61d7c8044dfb85560ae483d4df78c9a129a6f9c1bb262537c617989069bc7378c5aa41f383e60d4a6f7c23526610c5e6f78317061137be6f78f51061a3d026f7c30b06323f226f6c3bd11d537ae34184ba9bcf376c1ba4de395a64b9c5ad4ddf85e60e226edc5e30dc635826ecc18903cd374e04895c29b9702e42404dc98bc61b5c6b04dc38a7a13b26ddc64d2b4136de0ac9340944f4b9c513434186820e226d9c58927351abeab195651fde169c7f646a38d461abc2d14db187e2036c05c821c9b5f18bc2414d9f8b6a16ac8734d998cf20bba6cac5ab22c536260208d818b56173c9694d7b808a48f26b6c15b230a13ea6b4c64d29f1357e06c88609ab317740b494509a8f48ec0974d418dc6526265cd0e919723c2269cc5bf238934de05d862f054934d644384ca9a570c4418b831b1ecd0c26184830f062a4272184cf8706123db2692c0cb0ace211442487e50faa07fc0bf81cb01e5348e36c95f283bf06b41de81de9a33193421d84ac9a2f0a8406e960e9a2b1ac43aa426f903e090c33c81010ffa1ecc1378cbc9a13164c2c586109a0b15b49644d018d160c12673c38910c906fe0df84d50a89338e16991a699c30e5418247f587d205643fa4cdf9586336e9088abc99af082c1d44cc58f2e06bc2a892d499831b741ba837705ee0e2265dc2890de109f613e827b0b224a7265cc2b520c5328e88582b520e120be15080b329b1203e407882e991b19e41c682ea99130c9c1c4492b925624a401841838306321e11592ea990b0434b0b4c83a9060872640cebd05563b8a63ec04108324be40624bdf878e0ec45ef4be18b6216ac2da912e96430934af14a2587e21ebc327878c920f1b641b9444b8b7a176c225861090ef1e740ad94a92be9219e96881e48edb56bc8398fef055a3c82380c0530b86109236ac5cf0be91a1638292628bef08ac1178a248437211446f888b0fca12d43cd84fb02b657d466995f1268216a402e86d481e31db469b8877000617dc10d8cb90096464c1838ded23aa09842d38db10b8201140788df110aa1c04460869f0e8a3624a268d9e84371db469b91d519c203bc104807b043603e4108876d1a6e21dc6e781e70bee00dc4338685000615b42b78db107fe16ac6dc91b9109e0a246ac922b08ba241c51580c10f6521de3b68d370b7e2c846d88ce1008221dc42c87df22ae097c02783071a0a1a145f080c1026521de5908db110ee3382606c04f22ad2f8e12280ab0f652f8618383ff0eda34dc3428be11be245ec42c87df026607546cf83371b112f8634283070eda34dc19983451af6367c12381d502661f5c3d988671ba232e2590c76d23aa34da479c24323b5226e246961090ef10546f648678ada15bc02d805d19051e16aa7937e8edb338415d8dec8ed7) (ReplayFast.packedGroup 6 0x3504acd499b84920934ac24999914a1036124824b049a10324c0c2691bf90a4643984ba8113022400d802305222604229d26d013d022604484090036008c1488981013e01ec22949979a820e1a229c911075e24a44f489a713de1e44952815b08a5262e020841288130a444c0801b004610224c0c291012e093c125898b243226024cac24b049a26441569011050e417a4c8cec3050e3c124c0c8a50492092c1268981081b09a4206498b834e0a423b0c20f22c50a463b082910492092c1268f568ec30924125824d0ec23d5a4c4c3c7238906562d88194862f0ebc18b497b861a32324bbc04319d525ce3ce94ec92e30dec6f8496981c234624b1c11b19c117de11985f692c315a4512495b8f46306206fc01d0586229406f495387d247224a5c03d2469251e1e99366928b1e5ca5d49438516562a49fc221228924de0709506922f1e749bd47618b1e165c308824b049e1c448038249049a25b4ac09547114a0924125919913010a4628e82910ec2269c40dc45509191d8648883af112621143f28455046e49ec0f3848d024624a40fb84538a122752148d2d70bd608dc0448911114a093c1258a1713621d844228841101a206422989f7258e19ec14a8269133e26244b883d30ef625dc1bb8253264e01ec14844538bd62294011858f0496165c00d8dcd237e114c03d809f0c22348c4c48269051d1d8648883af238902264528089052a093c991899924da26520f8c5b10c6d022645282c305ba093c991928b0112245c48883af114a267c4d889f7258e206c40c883710820fd41f9876103e1245e04482370f4e245c4d2926d134d245e127932312220ebc452889310822064963899b24d627d40dd8dc703cd245606c91668ddb1bb445042cb912646b416549138d620e22488c911127e092415582b105663af2488c24d04923eb449f8249049a56347dd490f8e2a1c6c38e94ce921315942b189fe920b265429089a09207229416182dc9203404c7ce82af207122964a188a51206242448284b1120124264a582db12c212bc4b2490592962582481c8a512b6258a452c943121e193c16d895b114a244c484891505b624244a2851d04960b6c48289172492211446f864f0492240c2f5955b0cde254c1c349038f46093c12595f512224dec6a08902914b250c4a5890f0496193c12682d9042622944ad89c1128e25a449b807f12d925a64a1894b121e092c327824d05b2084c452895b0a3a27024a3c90f1286251616d8023003629da452c4b1114a26ea496c7a70cdd22964d5824f049622946a0837713e61b6492489fb043624b2452c9ab13062294496c51d1259229645288450fca01fc6db49158f56493a487c90f12b6250c4a589dd13a612bc4f2490f928a24544ad89431296251c4878912928f256c4a1894b096a12cc4fb4915928625144ad894b122a27e42588a12921f12bc48749459286092412680d716421df44b4858d12e625144a38237037654bc0f3814d1b89251e124824d128d25161d78c6d128925e681690e512eb0a1c7ec4973891a25a44a180d7164252cc2c6877d0f121dd41f8875b07b608dc0dd80f90046006c6ec8cb292e3093c1268dbc92d300a42ce8943129657924adc94312b6035c590877524b925161d78969128a25241dc8992928b0ec41e2894492db0924126815492d708bca95495b9286256c1724969849e09341d283a7041a1df4590495b8496093432787af05b208142bc495988aa121a4abca032ae238024aacec31d5a0a147044953849e092c12687730eea0ddc4a8c21305b1252e07186591641250e4b5926d12d124fe12682492a5d24f630491949273051c1a7458d838a163249ac46d2601194e32982d8925f08e40f34921844e451248fc79b26f51bb636681590fca20b446f81811b1e1bb40919350923b31cc62d84af18ed246627e927e91e70b3416f48dd8afa1a72454d1830831227e6258b090aa230fa3b3d27f0e33376c94a4717809a0272364c3c31639167e00e872f0e66581a2cdc5d511e5165611382250446294a2c6c24f049a1cd41d64567943e0fca245c5b508311036aaa8f9a88172bac73444098a36027a00ec01d0915101e1f281af27a1007628d801c87fb1b641ba43f78f2a15da190c7190e2e22a218fc6cd0dd90bc62b38934855317c4a0d41ab845654aa0a8ce432b21007600e95dd13d5007600e85090915007600e95dd13ad00962d5918b0b9a482200ec01d0a3a122a00ec0250039017e3cd8930804b00943f2884513521e749e2402582a2009435f815b080e10344d4805f1a5100be92095b4805716a49d288b6804b0094aee8972804b06ac00ec02f004a00ac00e95dd125506ae0ad86cb13521e7411581ab25d21f9446f818106321bb20d5c22b0f3a101c20691490b06211409188df12961bb20aad54927fd05460d5815112f628740aa893d113e167c2c686c3080e10344d4879d04560efc02f858282ab250c0a8c1ab055226a40a8891f0456528c42488a302aa25e428a897082ab48a42a692e712ea37cc49f415183560aa44d492110b1a00748a9859f0d86055449c9335108a21243f288a302a225641788df3142a4bd45074151805e101c00e840d0392054427642f1880e103427685070246281c0fbc15b1a5105563cb815503ee576c9fb41f78b3e16342cd85950812103436586cd125e))))) (q (q (q (ReplayFast.packedGroup 6 0x15a4638851f18e6256c502800292b7147c28e86128b0700440e48a1b1426048c3bf87770ad2160c6388bff158250845d045838022072450740119426048c2b4856b144a2b948f081410022256c53b8583029a27922c1d42502b615ac2b78a0b045a15341e6858317f9004609185690ade315c5ff91c718ea2b0c31d83c7045654842f5801119d12b96a188a12958315a4561822b0ada31840ad87a1077e160a53bcca9158128962b4856b13fe280458b4a1f8a3a2c0a509c209042215ac0f389ff1402284c108820903ce15a458b81d718e2286c3bf87770eaa33a450f86650005287e108820903ce286c35f8a0d0ad2028c6638a1d84a62d5250dc5690ad6285e50a8c7518d2154458b4a1594222c742a68b149427084410481e70ad215ac50991e11a16471c50886351639284e661852f8a5e1dfc3bb8d0b0eaa0aec35f80a319dd283e2b58a0e9423153c2a98c6e93cb15a42b589e5174d283e50089fe940f281c5d04a0d8ad215aca214a0b895e3172504ca091a1e33bc1888cf6941332d46c1830f1a91281e5d184af173528162f88b54940312bc58c854f18d527fe2b4856b0ade315462b854f162127f66578caa92030dd41bb8379060505460a8890093f753ec57b49f98da2525a4fbc3b5234527d60dd92b308464a3a4f9cf3d055a41fa4e1c6b313851ade00b801f016e02640d0959e83f70d140fd46a78d6e1a9c2d149f18836312a4f7c0dd01c225024f5c5b50e8651148e849e98b761c1c64d49e5a9962e824f0cae50aa22ea24eed51d06ed276618d8f6493af0ad480749d582b6160a3d6c7ad24a9257e003895e93a706ec4dc49d180ea35924e6c6b113871e948c349c19256079a4dfc237137b26840f349bb8ee21df42cf866e937308dc0f349b59fce0c4c7e049b381c200c24d8c54d168926be2cb858f0c2117ee3c187750e2517e62fd857b0bf126b62ef95e69357544c999401d803a374a351c01d0d4507d600e81f49353007450049a7803a329a396c01d0e59129600e84a490cf007443349a3803a45824d0c01d25a1180600e8600933b0074ae246d3803a1b4a4cdc01d2545266600e95c8932b0074b034993803a54320c3c01d030d263e00e94c0931b00746834987803a33ea4c1c01d1afd25fe00e8dac92fb00749b5496f803a4d720dac01d036925b600e935e929300749a54941803a4c8249ec01d255d195e00e8656927700748f4492b803a4bc2492c01d2439248e00e91ca921f00748d44909803a45420b3c01d02cd00c600e80308b4700742d1490588da245247ec44f0c1d16863d5893c8b1b17c4a13440d87fe45b4020925e803726ecad189c0800f229420689030036001c124824b049a163413489490496093404489048b1b0de41bf823b12220ebc452858d131a25fc3ce83f5108220649638983034e46fa206c8a5081a001c127824b2432006c2d0892b0b1b24441d788a5052a25f44c783d30b1a25044c3890f12fd1686003824f0496486400d8911114a168414a82ad12fa263c1e9858d13251686126890905763b52044c2af05763b0200dc08904a6006c4cd4089800e093c125801b243226644b7401b849a093c48888a505860b7416f808907b60f8c9c682110e560fb4003858f0b2e006c335870d0a3a1842178c9231049085e2d888f68037007448888a505860b7416f808907b60f8c3d380070b42163c33788fd0a3e0e0a003c2f1000e085c011801b013224944cd44099d4e0ad47cc42f1800e0bc445282c31222093c12682df01120f6c1f1938d081249ea35ec54f19fd001e1788911114a0b0c18386bd05be0b74044893b067625b41348006924721e425d40079222229412782490b1e165c126892307160a5438883e11f763ea47de86110e7216bc33c8455000e1db2491c5eb12220ebc127824b049a1024388932724f60e1c1bb86c50ef60eb4491498f922225f41ea898e932725fc4a08cc5130d26160808679279125b635e8249049609344a4cf991f4e0ad4753493b8d7a266a491c9231326509c4d0492b849209347d549258492092c1269581055e24941429554924b0934723490984920934abf4905849609342ce46bd85e2092c126840912da0a14aa3859da0360ab476744098046006c35e4217914a0b0c16e88a50586085c16f840907110bc64d188a5058624444ca82df05ba022410b89051276249445282c312220b7416f801b0046027c2288dcd08ae022410b802d005216741ea858d12120bc42408487125524ee125824d049224ce80c8e511c55085e00e88a50586244416f85a1049e163c125838107120f6c1f186d911fa0ddc10b9174924b0f8448dd4b3125924164ca89a30492092c1268f57114a0a54161891105ba0b7c04483af00f6014448283d50b1a0bc448d893b12662494487c2250aa2331415a92b485e3229416182dd05be006c011809f08a2373403d808907d6093c12589850dce0e1c178815302b60ddc4f98a09135a27fc36286450f2e4dbc4c442f192220ebc45283eb133a267c36589b5135e25244d5890f0f2206bc11082f0930b006c011809f00f624441d78985133e146c4d9499f845656624cec911075e2824a3e89ac930b05640ad8a0506f62612482c911075e2674491899302b6514c95289050f46267a4cac9951335268e12580230492006c4d1955b0a12027a4d1c24b049e) (ReplayFast.packedGroup 6 0x8ec07a8ae3043a261c8e98ce9838233860de803082cb116438b804d19ba165c04f8147137e17642ee859311f6059411d91570cda03d41a7835312c608741f687810eaa0f820b2c21502ca455c571834f06a60e5c1824cdd809a116404f851f11d533662de845916fa01346594cd5817211fa667c16d0241236e13488da998f08149534b6f87da2e041f88b6f171a0f741d882951ace0a841518cd51b4a005c2c482bb22a63482661c3ef02d2087265bcdbf074d32d611b8ab6936b0c244da8f449967233caeb4caf81ee03d405d9437003a027c51281c523dd32ae907848691d716f422c86108337066c02481110672323401881c9014a0312462c0df05b11fde1668d368e9f01cc037821c8ca308348d8913d0ca212b2030c5b5008219e4200810122f60844189889d109e215411091a10396207c46092bd05de1a7c0ac871d0f221d3c47588c517c601843fb4ca9807a075c8bc4ca781ee087264ed2f3269d323e18992bc913b22748ec848a991b01245d44c83942a0212637c0e3237531b63cd937b22e236da634c0b704393156112945a9833512c61249d188fa11ec31585468007000c4e849ad800626b235bc0030d6d270600189c097fb000caff4ba980064e525d1c0031b612e7e0018dee973b000c6414b9b800645a25cbc00327d520be001882e96f7000c6804b6d8006354a344c0030d111a06001868096a7000caf44b2b80064942590c0032c150626001818895d7000c6ab4ae580063682571c00323b92b3e00191748d17000c3454ac180064c9255bc003266129b6001933c9257000c4954a4380064b32512c00323c9236600188d88bcb000c2f248f9800623e2386c0030e19248e0018922943b000c8cd4111800604423c6c0030f190876001821c9437000c344938a8c17124402e860b0975284e00189d1088504660018d3701ae47bc9cc862f0176093407c821d05a201348f281670062027c08c844d26c2233c2404a0f806e03bcab74a0d81fe072c0994a099a6e49ca234c57d08d128068c1815c93ff16042bf8469001610ba367c5810d3d130626086cf09f127f662d8a73096231ca4fdc5930b16183a42fc5d50ff909d60ae849104ea217a4f0c0ef11ed08462da82108eff04042b54777814a0a922b4c179071114c601382a681e300548d34003800603c2108c313246108262758712800714c427387770efe1d5429884e90006106c104821103ce15a2426c9e10aa615345714131808a04c442649e5956a2adc2a68aba93ab177430749ab83ae35ea3acc0a5006118960228d468b071c1c541456b808a04cc8ec84128ad315a42b5889f196e153c2a68b0e8adf1c440cf83868adb11ac00784cc8a6b16dc18895508a631234001452f8cf227aa279c51b0a3a0e1a272c9fb161d0d1e26c801922ad099602192c2839b08ac4ea415f84661b2c4d54011833e1c441c4400382be000c2b4801128462e820afc0030ad200445d0820904222b2c50d40118ad215ac0018c690ada15bc008941302be07341a382650b06005c50d8b1708f614bc29a41cd8ad615b400894130ad207320afc56b0ada0044a0983070ad2000c0af8c6880230c1c2b4856b000631a4272801102bf057c13184ed258a16fc6e740118eee1dfc272875514360c1c1048211287e00440f392c50b16323a272c4dd09ca160c2b4856b039b000c634815f8c4a0734a1c815f09e6350a0e6c53105760732312cce9198e337415785290c49139618385690ad6000c634856f14362c5c35d84e5068e454c2978017003211ec64e853599b214a466e44e594361dfc3bb875b060e0844272853528720eb41ed44e5800615a458b8a1b09ca14bc3ac8cc68a5f075c2974759999e330a29ac5690ad6000c29a8c688b070824108834703cd14d650e81cd9a5a14a469840118ad215ac0018c690022282426f81cd0a52375c1888d76839b37941888d78802334b42948d312866137c50440038ad6160c00189ff13fa00444f281cd141a2804116815b0ad61e8c95f8b15077e12c44498a2d1606146c58d82db0d9614d456c41cd8b0627f42b5801113ca056c50d89ff00061dfc3bb85690d7e29f43ac83af1402224c422884909621f940c08a0f162a29b40e6913b05b62dea507c58313fe1dfc50d87770d7e1d642b58a01000612c41ea854f15da28b493582db15b12806a7f8af893cb50b45404583841208444f28583285615ac500851b141730a42a68c208b0727942c18b970a362e3a2c1c5831416153461485830ad6279428d8a009417160c2b589e51402146c61045838efe1ddc68a89e50022160c1c48b5904a6347a4f2c9e50ada00443cd80030ad615bc5a98b4f16a22a344ad86cb02b608b45058b2b16760efc4498db50a6a0b6c5934a0594ea153453649e58006004437389e5159e1b9c2c183891a3e08cc2b6879b0ad615bc1299249173a2e7c5cd8a990d96056c10d853514092796008856b13ca282c5c2838904a6160c68f4a0b8efe1ddca424583841208440518dcf03cd00462c18010940b2db416d8a4294034d3463d49e597fa1534602495b96b615345a94789803e02722c1c21124ad0046008800315f2286c3bf87770b060ebc1df87590d7e28322c1c2331956147c58d86cb0f121ddca0d85eb0cdd00462b5854f12b5000e2b58011039227fc2c18a010005256e28e8c208007)) (q (ReplayFast.packedGroup 6 0xf8a91ec0b7275d48ee14e83931be60dda91bc50d0dca1a263408688842b081c10a81a8a3b70f8c8ed83e0a46b08dc1f05231816e0a9a916c5fd02ca248c1f04e2b8f321bc264ac79b0f2232522dcc5b50b7254d4807472f875a1cbc71552258b761a04361498f8286263a90ec39303de2744318521585e60f82184c3090f1948461d69144a3db034c49e51e986460ce409051e5892243627a0c3ed0f1a28747a051e1827e00c254ec885153947263bd91c8a3bb546c0904dcb9b9620ba8edc32307594766a4f8484a39729b426c519b8c5a466a8e4c6311be5471639a9448a37319e475551b1a2a62c828d4d20d0759375e00f8dd6a3370e6c1515199834a067c0f3518b875a0f828c2c47122cd2e265c486991825460e5c28aa7180608b48f65175800611128b8c74f04f545a63bd839706ed458e2848446a2c337cc3c651538ef60e5c1b942fb87ba0bec65b515186f61a9c389514587c252cc1ed513b9fb63efc1898f429feb3fd422e501986ea0ddc19183888e073f643818f7c9feb1444a7c4fc18f4a2c826b2c86d04be00546b24fb7847e0e1c1b1821c9f633f3c2488fd09edb04840184f418e5e168a682cd050dbe168a75cc4b117f120ae5398a2314a220ac5244e51845a2882344c68909d9390e50a91a29c571ccc2d14dfd935a110a6f9c6e10dba168a6f8c2c3114a0fc414d839902ce08726f7c4a50a913796153859906093766315878c8e070c3c84746f78dee1c0c3c64dd7804e05da6e9ca6d09d9140e28185249b9f1e341d6868b0dc92b0656081e303c234b26e5c3990439371e106821301be55dc8da4dc587aa47ba6dfc6fd0e1e1e326dec68f0e6d36c65bd834c9b5b51ac2924da5a31e08725e7caff07722f3a6d0d22d0265366e01d85ab23fd360e0c68199043935fe85c815d216d35e633c80249aef3a647858f191dd24af490a848a8eff3a5c773877f1df5359e00f94dc9acb161c1404d5786aa4af26a9c7a50ead35367fd849120013526b0082a69a8f16c46f588d49a8b142c93f41e9841a08140f44d438ef61dc43894d1f9a86347c57b4d43878e0f14587457b8076016c2bd49ff897621c43da916513fe1ff269fd567071134ce58583c517e515ee04191b90f8615ec9db4d3189224f94264c4c9097534be6f58db88d071a0c2094d2d82ee087243ac23522b90a4642884910521208643a88209a4f1ab41a94d2399820e1a690cfdf09223f7268fc3d117ed34662d592d29a2b16aca04916c9a27016c2e793ac9a1f06440d1821c915322a40ae4d0193420872677ccef1d7a169c75d4cef8b5a16cc79c4ceb846e33760dc81e6995f243c3aa471f8d721c7a652c72d137d2f561f19455069d2ed605c821c96df12942a34b2b8e5a150a565cca50fad292e08b817691d716dc021940e831302e405a818891b71b3446d445986f204621efc61b1309046694a8d230bb2184200ec3df01ee00744758a250ef21e041f684591a9a139c24487551ba20464525936919ed292e1ee8acb07c1291e2a089be91f7340447d8f29055a41da47dc2af05763b6a475c20f0b7a11644f888fb0ef617645cd88ea93e319aca6148fb841e116447d87710cda2e6c30948fb841e007400f8d4d0f1a23ec24489bf8c56120247dc20f13e21e32383c70706760e0a455ca4b17aa12c45eb43df88b2013405081a307be13c69d08b2a87bf11644558d09003a16f430885d9137e0284b0083df0cd619b428c801f1a9a1d8447d84f10e52579247dc73911f527c62a08488937f116400e85bd115618442ec960107be19ac336801f1a9a465caf248fb8912150439b48ab88b2213628f80a08ebf56a41fd471789622d0a2cfca4709622ed22b6d517149d13c65338c35096227c21efc45919de0282184c72d143505961f6859f0f19007626d83df0612059492d8cdd0b2e164422c8717009a027c11d8d4d1a5e00721efc30902ca496c1ef8d33097e33742cb859108b21c5c026809f0476353400ec0f5091200746e5856c87bf0f7c2008309009a353422c871719ba165c27381650b8e164425f925b013e08ec24480f5003a1204a1b80b90ada1bfc68982431a7e18746a2867709e115b60c8821c803b12942a384730f0200721efc309009a116438b8cdd0b2e139c0b2925b0bba171c9ad8d271ffa3fdc7d0824307be3fcc7fd84db1fea101433b84f10c3a32bc7d843dfa4b63e841218ffd1ff63fdc1ef84db1fe913c62d7874311561ff446188d30c6e13c432e945887bf16bc30d84030a5219dc455858510d2220c2b6430988b21c5c4df804d013e33742cb88fb09ce05942ec85d71a32116438b89bf19ba0c24026809f0b2e23ec0b28ceb09b62dbc2c883ed05b60a8c1ef8781041e4a2c92d8547109a1d7c6cd4ceb88b21c5c66e89bf009a027c0c88cea937f013422c8cef013d0c2602684590e2e027c66e8597061223ee0a089be8613013422c809f034e139c0b2925b19ba17642ee85d70b2e164c22c8717009a027c47d851f0c26345468781671a320f8c18482ff07da33aa68ccacf07b61d72687c0271a1d345609c8d0f86024204685c3db159e0f8a683c4730a8934067598ffb056a3ec267fcfb71d720ad48044cfb972a2e442578b9299ef2a14a97416589ce1164026809f02ca33be28f861282cb1164026809f034e0592583c5530a9a2c1a675c5d90b2e) (q (ReplayFast.packedGroup 6 0x11667238e69056a382221fc2a10cda19ac16d80e70b324c9c8d5927b0ade10fc8e0823b01f2035494391f911f6236c3b684550b7a58044d78611023211646f98ae511ee466467b48f7959e45a4aec952e91b7055402e8179115300ec9b28080887f15bc2cc927b23564c9c150866d0cd60b6c21f85ff0c0a113c22a8dcd1152236c125928706ca007c575878d1e82266439683e1137e247ca9748db91520a842cc843f08aa113c30285ff0ade19b43359327198205543b6803b11f601742008dcd235619740738413109e216442987cb1186020c00385a30c2e25643bd8631091a1dec93d8361075a05543b6803b11b6015450080f9046e23dc50e8fbb1d7a3d3c7e3810117c523de7d685b10c6e1ce48ed48db87120d0419c921317be54ba454c2a125a110fe2b782a10b3249ec99382db11b6176ca20843f0dc651ac6a0901911520e2221fc5251e9a10fa46dc9af2c0215bc150859924f64c9c32e88db0b7a13a4308921f1be64d5c1ba9019071254bc982959c91b7055493d80e70eda1c1c2b8803b0d071a0c25e47078a4a4f7c246947509be2fac6118c21137202142a78b028adf0a842cc81550cda0b6c073858302f2470411d80f901aa47e447d805d0ade11543b6803b01021f2c42c91d125a200ec04087cb10b223dc9bf85b51f763af480782b10e0e54ba2b7c155238208ec07c80d523f223ec02e81790bd6039cb0089af25a215bc70d80810f861ed459885bd0c22171c21892d10706034c93d932709b6139c46d8423091225b424091e9230e46f494e952e91b72fac6138b4116e22ecc3ce88da9663055402e80e71c3602043e5885908261db250ec2850b392806069896d08f613546674959943a406446c878d2a5e18ac48fc48717bd22a6179952f064e4a9a2ccc2a10b321e160d392d08b33116c150858305b64a4c94585251b5a1b8c0ba946b1a82406419482f32a5e1d7494e4583870e4b42150c2db054233c43369157002e0a9450e859901463744993927b002a365c31687850b0658023c2c2f3291652d41b7919f0751160e28492b285432cc4150823b01f248bc28e960085432cc493d9327123e0fbc16d8d371abe0934336866b0bd6197407391d90bfe1814227895908aa0a8411e80f9105e03549178f411b2e185c31686c50f0a0e241b083a9075e4d7c9b38583115235323c2cd3726b61e1499e934d169e262e8f290d2854334dc4ac8455089e18142ff83ef05260934336866b0bd61974593878507120a8466085a30c2e18b43c686c506c2160c4548fef1d7a40047fd8fa71402262a454cbc1050a3b3c82088a920852f0670b8e7f1d0222a615b849126cd160e12b88a90b063ad47598bc11d61160e18385eb057a4d9c690858306723e7ca9a8feb1f8a3e8c8018ff307fe235412386790baa48227cfc035080602b47cf84911f863fa42d888d51ffa3d249b5c26f109d4d9e5fc8c5b284e2af27cfcf9f032a3e82454ce311c6a38040ca8e3284af095412b82bb11520a147648ec717823b2a454ce0d1c22380c4548e0e8f0b34dc9ad933d26ce365c00f82a50c2e4d3478390d321b2432c24880ad0f094d3615d8eff1dfa3bec5e0c4911a8d2c9e59d8b55169e2f0459342a18c0a17fc126866d0cd6365c1b2801f1e820a82964c49124434f9c08a84baa3b3580415182a5294e007c07c8d97047a36b496185249663247c16d80f701ea2cc404b8cc32c024882598c2db08b658049f8491f849a19b433582db23b217fc302934d264e46ac598891f047a143c07c882f245e3d042cc92b2966346ac30285ff049a19b433582db04764b2407c8f41245e166428992b2923f4d348ec82db1a6e4a5c69b838723ea17ac2278455267a4d9c59d8b3116aa2d6492493cb123d4d9e9ad9581050a0aec761535f96762a34a138b58a6bb4d0475682bd1f954d6e70493519c5a0aec734534d88b647629a5c2b71e0d4d0615c82bb1df14cf67568fcf1fa23f340ca8fd8a66b0aec86551d985b634dc6af85eb2c020a94a538017003e4ff499a932701f208f411d933d0b7a184421285d923b14cf62438980a66b0b6cb0082a3054a07041f694a72667343c9ee53319726468c5c1413596522ce45a38b43164a0efc09a5325816e00c2991cebb056a3ee2990ca032ae14c5604f93dd144a0e641504dad871236b2989c6e302ea0dd41928d40a607442c8798f850422426a97fc50d25f14bee15e82b31dc14be621f84410b0e4e8a97ad0391cf20a2488352f1a5de0af41589060a5df42fc15a9054a5d7097c4368589002e11f2664c479199211ea96ac76d0d5e0554aa988fa99ef0f6c67b52d3887e11042c39392a5a355fc96882b52b6d4b4675682af1da94b3673b956b05720af45018e00a5930a8c2c8862d0f1a0a8c417859902d61b92962c32b066e0dca4c0cbb31682308c6138b7113022aba961c1750dc60bcc1bb52b38bb21b924c7c23b131e488a57ac3b1078e2bd25efcbdf17920eec60252af878a0f441dc8bd0a54f4c1454252a385460a842c894cca53b4a745fb83bb178d4a863d38756a53b0f1c1d88bdaa51f16b48ff52638d021a2c1a8525f877e0f2c1e68b00a4a31a3c1a5524f976e267a926cc2116e2308c5f5926b17a52ad69d5800082bf307c6148b8f17d6309c0af8c2294ff2aec5528a7f198a2ad2921c23707a620ba920c3e129ae) (ReplayFast.packedGroup 6 0x464c4f682bd056a0144020916d1402213c42a88510932125c3da881f118221cc25e867d25e2404c838825d064a090c0328f5f0ff2413a33ec041060e513419583431ac6418c808904d1eba464433c821102024af444e81cb0d3e08b433e9306937f197404082db056a34dc07386af1f5e3eb4020916d1402213c428881f10e612f424687ab0f4e0b6c64e80970b063eac1aa838906760ce419183071f7a3cfc95e8fa88ec703d407b80e7090e26fc2d38d2113da464c43585870b124a343b18d571e623c7477f825d066e0c9474f8f0f1dde011444e8745078a30126abc009099245a23b1c0e7057a1d8c96490ed289a43123b1c2bd056a4a348c980e7008245b40ca8a01109e21443da8873097a327404b808d0ec641a4a26905a8ec71de43b8877319e20a9401380b7043a1d8c85c9027065646440b8944e9a43039c6908eb11d6a00246f54d2181ce34849648fea9a430af415a80e7008228048e881951a42213c428881f10e612f464e8097267a0e2419d833906460e1c18390031e96355c7e24c9d96e22fac61483f9a58e46b41fc49bf90f621ac2c3928d137e285676684c91e5926fe94682bd137e0654264903c937f43eca2690d690f73aec7ff81951fd90a460738251022a0a4422e895911f6446c69b887a92b3558ca36845d04a2095443d8d371dba4ffa43dc487137e12561458b4085230454a36956304a2039c07b80f5052223ec794910d1a6e0adc8b68487222e43dc42c8851015a1f4443980c5097a07241f0911924e62852148d46d2ac6094407382550b9a0a4469b876d10f6125464e85f4892b0a1c78384951d9d21ee1288d370eda0ab468a828725a2125480d429181ce0944ab1825528da121c1488f2112b23cba148c0e7056e0ab483a808d01262c9c143887b052241e243dc0ad092212ec62e8bf918ae21ec9738acc8523410c86c928d04f60d8c6d24255aa8a3ce48888d3722da0a44890411581ce0abc15d825508ba3e7c78d8f271c1e0a2c08a4f9f9bd20aec15c82af2ac609447cf8d3702aa3b747704f9f890e41d48194edd851647fa12ac2bb055e094407b80f504aa34dc47d876d1dc2011c2e68d19050e4b447608495a51a01ac13d83630b22087405c8493891a11f212ac0f701ea0aec157825101ce121c24982550eda3e7c76e449385760ae415780e71e4a3c6c7868f27008e4dfc500884f10a21254249881f10e612f482880971dfa2c9c1c38a830712094c1aa91f706720c8c74e92bd1dd941465b88beb20a22d0212ac2bb05720abc073903320ea02340498b2704aa0a1c8b4928d04f6463c10e83631df637ac77f51699d8e37ac7655075983a2dc45f58c231682126424b9051850e0b2a819cf1f1e5a3e7e0238deb892228026c8c5891a9935de79382b520e92c0658082a49a9b12242124bc196020a942c48b3189123442580c0b726652876aa68388940337ac8e84115826a0c1c95440b1892212ec08a80b0937f39fc73e89591d0126be7228e7f1d0213260ae84910991262e1f183e1064647124c0c75107c125762d8874322fd25662488deb26fd20769ee890920310cce02d828529c50a3e46187390c6d020616d866b0cda020430485fd0c060ccc99391ab054220740519157002a005c00c804f250e0a3c38286f90e222e6c7a08375194a2dec67a922d06990a3e147881d23aa455c00a82db250e020430482a106664c9c30185fd0cda19ac2438b7116821be43888f4106ea2f4c5d9829504d2404240ec081051e1c44968443f8c561cda1abc8f72a5d0cce040871101020a3c301886b25a10a86003895c851f0204336866b05b60a3c6e882a0851f020438882db0cd619b40408d371abe0a3c150d1ab049a180c2fe86f917363d0431682a2851f34dc2fe86090cd64bb400e8487051e262c60e428f9a6e121c30485fd25da01ec14985eb183a2d045b88beb258e207440c880d10823ec41478989268209a4614919b1f822eca040c66d05b61974150843f23aa028c6e89157060e4c9c93d8015002e00cc027928701020d5c1aa83332bf60c9419f83a5260a0ddc3bd875711ee35dc48f906f1cf243cc81c8f8521364bdc885491f8b320ad47af901320ca413c838824300b616c43fcc101113a03042064333a2ae013c0198dd124f64c9c2df80a323aa09241ba836f0ef637cc199832b05e61d5c30b93050ff242fc47bd2af15ea2ba41dd8b008ff34bc43fc88db9e160acc76c47f98b62474442988c30c6e3be495783bb277d02066e893270492039c0bc91c1131e57ec192833f23f202043fc88db05623c847518ef504223cf246dcf6120a241cc108907e8ff30af41598ed31dca3b641088e9281034c0c2cc87f901021f2c42c91d11e160ad483247f980ba016c81945999c920ad4705435785b610fc8ab8015250e013c0198dd12356028c8ea82a10cda19ac32e80e7070e01442b785990bfe113c1ab90d31efa3c1c6c8906125e20ac464b832b1972423c341c8cd00c10d5e6e891570066013c8ea856f08b20ffc2df80a3049217ac2d891d1109e214442b87b510e612f41ab8ed51d863bf4122861d0baa46440ae87f909de3bfc33885a3256637621abd1d50ade4744427881f060e0ad4978905920223d7464b832b00ba32e482682170cf24af44668357025a46822ccc5eb0b3215c43414599891a26022b7d5b92195)))) (q (q (ReplayFast.packedGroup 6 0xf7c305906900ba00d42d385cd06ee20041c48a83060e0ce492183e107164b247e28f4b2006091c95e8101130a209430b87770f79251e1ef860b006a42da305d2c91ffd0f7e9648e3480130d5469b927b264e1de43b980e705760024129860b20d20ddc1ef88018476330c89980b327dd0f7e83485b31a6e039c1c48a830672490c1f0838b07be0a2c7968f3b1d423bcc24882f185e24af21efc4011c2a384470c8dff1c0e17341ef400985760ae41aa8d3724f64c9c07380090476330c05980d527de0ddc834860a8013039c1c48307001201748c64009871234dc9938e0b1c2a384454190690672002470c8e072a4e37fa066cd3724f64c9c0738387070605e411d8307105e45c44a380cd10023e8c96484c91d4d3e8eab68e349003039c4008cef1d4e380475d85d51569200669b80e70e0e0ce470d92c91c6a3e8c7ff85a71a25033615c82bb019a4c842d988012a71033601c8e1b019a382a400c80510021f243db953727523852787cbc101a24754040865d01ce3c3c86a50fba8ca4a3a86ad0d31fb239a487290cf8b5a519476e4f0f978203448ea808105b6197478792d0a1870aec15a80351f7242de2d391fe9f3f0abc01c91ff1dc13c3e8ea80e71a6e3e7a305c2b91e2a3c3c705828b0012182a834c393246a20ba7cfd35b0ec63bfc77e8f0519de3ab40048edc8ec70aec3b18fce978303448ea82db009a3e7c5e08d3720d13206a978c8120eb0ac415b8fbaa0df0a1cabe4bc181a203d416d877917823e7c068804d23aa41a622b90678f4e1dc4828952f253a4cbc68f4bc188ae2f02670c24d0116063c10e882f016e3382831cdcb031e4c527cfc0d105b63e7c06891d505b64b4407a84570ef22f0282dc2bb057a3f72828c0f501ee1de48288a25043a063c04f505988ae03d45e050518f561e9c3b982a12086160c40ecc931039410e04581b5207b33a41f05027809a01a40c78457013d3e7e8ea8edb9a6e4b424ffc40123aa039c3b18eff1e0a33bc756861b0922173412089fe8ec70aec9648fd08e0f0aec15e92c91fbd034604082db1b9a1dcc3b887790f4e1eac3d7865d05221d8c030932724f611743838acd1e52434c12e80d11a6e3ebc76d9076959b117493d932701ce3e7c12e80d11a6e3ebc98283ab150a3c5c8378e79220e43cc7c282450156017401a85ab22da10344f088590597049456640d1890e2dc45f58c2318522d0460e80d10c8a32741e38293052a0b2c5e9826704d20eac5d98337203214340af4f9f88ba39a478390e5219601742d5916d1f3e2782383c45d24f61abc7f78ebd1ff638e402e89e10e0e3f62030c0f700c221ac2c385a50b124a347698d370d063ca48699077289a3b6e15890f68d07012c8c989ed0492014476d825d289a0c941d38f250d063c5a792c8f7253a02344334683a1e6368c7c2910b0d06426a76dc4011e0e432c816906125e201048b6806506560d0c4278be3211e04047be4ed3a32627b407384871da63ca4886911d21a6010412e944d064a3e3487b90a703aa2272769d1931a7a51341928ecd074e2f7c87e84c9207134f686c84c920590186028829101ce1abc7f78ebd1a7a3fec020916d10b221443e88873097612448008d371f760ac40558fe5018a07241f18fd906720cec1918f4f201e3f1c0eb80608ec7020416d8dcd0ee21e9c3d587af0cba1d8c93d8ed31a6e3c947d58ff71db63bf4159825d1f5e3c327fbc2b5057a41648338feb84ba3eba7d5d27b1da634dc22e80e71f563fb412e8faf260a0eac54285991fd63c2a7f6c40108b23c1476a8efb1e5e169c2e68d9b0512235464b8ec3109e32e40788621065619e47734fab9a6e117493d80e7056a0af47d5825d1f5e16648328feb80ba085c383c1790e0e0e1a7d7c337233e33ae67583dc9f570ad4723905f0ade01742d388d5042e3e7e42781790f6a51cc9c240f184be21b42c380f09e4b020416d8dcd0ee21e9c3d587af0ec649ec7698d3708ba039c96a81790e0e160a769c45d090e309c5b88beb184630a45a08c1d01a2191464e83c705260ad414a82cb17a6099c13483ad1eae2ecc17991df171e1a648fb47638cba020416d8dcd0ef21e9c3d587af0ee20a44073876311b626fe4df8d371da63b6c1598f0d289a3bf2769c2b5057a419ca269058937f21ac2c3928d0b4a464c18389ed137e3bf47928f1b1e4e3cac764825d066e0c94201861b0b9e3a747868eed008a22741dc8984937f21ac2c3928d0b1216948c989ed056a0af44df90b720ce0c94766d4bd19e126fe183944d06560d0c86190d5204a433c8428f7307fe01048b6861b015a4daa46dc6af11f63acc7f48d3722da3fcc427885110a6186c056916510e6230c23584bd0c6e15347fb47638102197416d8dcd0ef21e9c3d587af0ee20a443b18d37137e3b344f691931dde3c74797825d064a0e9c46d8d7988023b4c122861d05663c6474c8d791dd13b4e7728ed31d263b5c02292af11393cbe76a82b31df13c76200944d06560d0c76a8f091df63b9c74b82450c3a35e2777d2fb1e2a51347824ecd937e020416d8d3701ea1eac3d38ebb1f5a1db475482450c3a3ab474f833b1bd737ac75f4e9f87ba0f8c1c4818f173d37ae200833906463a3c6bc8eaa9b4b515c2f949bf85b634dc32e878f01ce0ad415e89bf10d6161c2d2928d0cfa4194a26856e8cfb) (ReplayFast.packedGroup 6 0x3d407b878329664b441c483830116024404b818f19860a841bb89a11326070467b425581021abc08a82db0cba039c69b82550b9a0a4437385f3117a215c43c84bb09225184800429181ce197404082db001219bc3c580f5022a03dca6e80171a6e56543be8dcd1a7a33841c494b30cfa018208ac08101ea0024337878b01ee0a4408a91d511f60b6ca6e804d0cba1d8c670845727b91d8e77e8d3701ce1d8a08ac29101020b6c004866f0efa26fc148808105b6002433795950cba1abc08a86e711723acc7fc8fa11fd2173c43d48b985763c6c7938ec90b67011c2e78d12822b020416d80090cde0a4447d8dcd0cba045404080f5001216ca08ac78b01ce045446d4291a5160a4233ec08101ea16ce33786490f160b6c28a8b00852322e404082db001219bcaca80f501ee1e2c3be87831b9a197414886e70cfa47549c08b251f5a27fc2d385cd0be622d445d87b511822d0c4bb83dd196e16cc1f19479072a3a9c55b8a252322063c1af944e92ef17347d6840106760ce41918977055e18848dc8ebe96871e0c9c0878b0efa0aec15a8f99232213bc5a183dd196e0f8ca3c8395156e28940c7835f02ed2d0e9c086e7060e0cec1918fbd26f23ea2592c04d05b603d407b878b29ba338428d93dc8cfb0a4437388b901020b6c004866f2b2a03dc3be865d01ce2c945a1824913da464c435804b0bf6169412e944d064a19f25a1c6af2b5e27fc2e68da4964b0b6c14888b91b9a0a4c69b84870a361fe243dc5f325e645b2148c40101020b6c004866f2b2a197414891d510f63eb44488b4306720c1c19d832313fe17345928977055e3afc75586790c42234c4778cfe92ef3aa47608e931dca0a1c8a792c112ed2c968ea82bb056a3ef47d48f3f020219e401e8cff03ae4ed447749ffa6460abc15d8ee091234754968487b81ea03dc3c58d3729ba27fc05b902704390a4604082db1b9a0024337877d1172565407b864b0c9219740738291049227b48c9886b0096169443d825d289a0c94766867d874e3c94448867d056a35e4785467da3260c1c4f68ed720e2419482780410cfa19e4a8191a091233bbc15a906c90f721ac2d2959501ea03dc073887b232627b42b78891056a0acc7828f1d1df122468088ed520be17548b6867d10a2540c448487ba32656543c5877d0f060a4c69b94dd19e2121c00f80b7043a1fe404b887b1d9a335c2848a4a90f70cac0b885091bad1fe66118c9d18390a4632e808105b63734004866f0f1622e414895950d5e21ec5928b43178234dc7d695af06760c8c19c87f9048a0ad430e8dea8ff33aa47cc8fbd1e7e3ea4020824300ca1fe25e0c4871a412c9616d8b2491734a2c04082db001219bc32494b301ea03dc3258dcd0cba039c5e088b91937115c351c2a10d4633f22d9c2af0b660aec7708ec10b9a17cc14388b5026a455404b827306aa0e0245cc6e723261ce4aca87830d5e326cae68d572b5e4c8c2e685f3117a22e442b88c322da18dc30e8ea89aaf1e2c3be824d29ba1a8c00b87570a36418a64dc2af0576326c69b95af1dc23b0402385cd1a270a1c68c4c9b890e40cc5938d57050e3b2a5e0c78b2966464c5a18bc11db627fa5e0c11516492d0e8c9959501ea03dc3c5878307120e0c0488097031e330c67082a106ee3eb40da839522892c9676d933c90f73aec43d82b51a6e3ee24e9c03b130920861448d9a90030cac8c547bd9a3e06e494e43f989ce1172178c0391db903464848167070d033601c898481632d0c5928b39168e0fe45a640098f561e9c3bc87711b9a020416d865d01ce03448ea8bc1264e49ec7878009019a551447d8155219e3af47dd9075006a02c47f2900123b608dc57580f901a60bc438391ff2ad60d743de91a68e0f16942d4900f0676326c6e042f18ee249ec3d38ebd20ea3f948ed87ab2332160a066d27b264e1de407382f122363fec7948e7f051616b4a3282b7130a43dc8209069019a429c1aa880107122a0c183911d0e0e0962178cd3701ce0bc48058e391a624002178c0e705e23ce48678e1685e334dc93d877901ce0adc4e980cd06ba0d544008389060e0bc44a19121220e42bc2488339067612ec7c98821225d0bc61838e791d02396419c833b092238941788e8c9043208495e49d3aad626bc87d8825a242132482440099e1e2f0493d932701a2475404082db1b9a1dc43bc87a70f561974073800911f605547d691db080208dc57580f90eee20946778ea91d76091430e85cd13a60d54689957b06ba0eb475583dd060e0ce419d8e8f1d7e4af433c93c69a2717348ff8ab51c3605e419c838893a7055493d87ab0ef2020416d865d01ce160c06681791eae2ad2412c0e70eee034c7d691db056a430cabd92c9019a469c7d9835d0f7b164424083ad07ba0ce44e94777855e16cc15d8ee105163e7a004d27b264e1de40738d3700121ddc7598ff91c663fcc82d85a7006a100c30d80ad20d23f0c12389851f4203341aa880107122a0c183833924863ff47a483e10cf24af4080838b104a4f243de85c700ae469a4c2c2891a251dde3bc80e70b660ae415d8f0d1c1e3c9c834803905163bb46898ec9019a0d54400838915060c1c795918d0e0f00348e740cd870e08ec8b840099a6e49ec99387710ef2039c06680090e0e3ad47008d311d751c1e1aa84011a6e1de43b980e70e0e)) (q (ReplayFast.packedGroup 6 0x39c09a940d091e2804019818fa0a24b4209ad2d101ea1eac3d3877305b60024a2090671d3e0244aa64127801202043378779024b11440324115905e04361ba8ddf06ed03c693d80f91426164491740cd870e4d6a032c00900da03d407b82db1a6e357c97684410b220a9405b915d27b901860238d1280130204004866f0c9619243c18dcd05b619740738061264e033408691d508ba04d4032911b1e5239fc8869077006a16ac158898521ee41042f092c501e101968ea845d026a092493d878b0efa1e0c07380650bc25584078874f2966454411e8acc80cb475408a80651d9e3c844108e1680cb475403281250b5616a483991150562325c8794125806a01748ea8985207e406c81689e108320914055825d10b210341658f5880cb47547298e451cfa091415880ab00ca16ac0208e79083219f42068e6910b215c412e83370fa23894062812703ae4cc208ad1d51d163ce4888904920fa017401a8243056202ac8838c9717c210644f0840d10b21f4487280c504ba04947c9410d8102018406680090cde0b6c32e80e7021a446c7948e7f1ff623ec01a85ad29ba261400f9561208104360408061019a49ec99380090cde1e2c3be82db0cba039c08685e12ac2007c57594dd02aa55148678ebd20ea54bc8a283ad06ba4352086c4012ad604540c7819b02aa01748678ebd1f4e3eec01a9615130a1f0c2d4915517c6403c6fa84e106aa401408681031f8e450c7a7419b831e34dc4d790cf0521063eaa28d37104904564ac900b1c72366c7f740cd80c20204004866f0c9619246e682db0cba039c08a91d5031e23eca6e801f2ac209542d3819b1d663b240668e0e8337169c15d8e3303363e8212acf2705763fe20c7c65d01020b6c6e680090cde19243258061022a475493d93270f161df40c785e12ac2007c57594dd1f5a45141d6835d25a1063e200865d01020b6c6e680090cde19243258061022a475493d877d01ce063c69b815513fe55ec3bb85a70b9a42dc8a790c3156a3a9c70d88b51d5205e440491550c420a546fa867106aa160c28d8b33075a451c968418f831e33bc50a825509923ad41788e1084ab3a9c1788e02831f0aec4a3860b07be34c47d14115a4f64c9c3c5878301ce117408a8135031e35dc12a85e12ac203c49628aeb2966347c7fb8f0c84ab169c12a8f1b1d92274c70742558b4e0ad4726819b202d063e22e8115054249ec3c5877d0f06063c2f0956101e245443a794b3047a3eaa0c7c13501ce063c12a85a704ae09741328065051e187415982ab05122614a7180371d350aae7058dff1c1a3ebc02284190e721a72147ce0513a63b62132cec71c063b0401d84190c3a0acc4298ec5051e3eba12bc0e71fd909560738e1525f63c547708f1f0c3a16c401d841910a63fb4461825d0c6e1ce47d7418f81ce0ad415e92c9031e169c2e6825504ba09cc436803304ae1b9c2f988bd10ae45b472589852029095e436801701ce095c132848d29c109ce15e833f066e0c942cc8035123d09962438e4f05122d0212bce3d202a404c02e8217066e15a212ac0e708b240440cdc0351309063e8368c9720be097467e8fae826b0a4c69b94a725ba121c07c94b3047a1fe208ac45d022a23ec1498d3729ba529c243801f01f22d045f58b71183a558411e92cd258e308c1d788191082224a08ad27b264e1e2c3be80e7022a05547d689ff2b5e366cabd85e12ac24b441ae8aeb2421045622e8d3729ba121c00f8b41183a558424882571f45018604080090cde19243c582db0cba039c07b80f52b2a045403091d5026a446c79490411ff623ec2e782870b5a0adc01f824d29ba17d487b801f117a22fca4d87cf100e429c465830f1f1a066c869413581020b6c004866f0c92045403091d52b2a192c3c18dcd0cba0954aa285cd026a1b9c9c082731d7a3b3c77182ab1e2e063c183833904ca3a8a139c783270201348ea80f70f16039c83a86832a5e063ca59837f08ae4f7404f8d6f144a06ec4c5418f8f064e0407a80f70efa063c1c08c9b07ba0bec65b835f2809063e3c19381009a03d407b878b012e063c15086a32086087209ac081022a01848ea82552a8a0b6c004866f2b2a197409a8cef1d7a3b3c14393a9116a455413983550b06069c78341358cba020416d80090cde565408a806123aa0954073868320ea54bcaa28401009a03d407b877d1b9a04d47d38fbb0486019405588910ec60c1ca59833b06720c8c383900f1e9e3f1c33c803d02021ee42cd8823053236623b1c78307120e0c045818f19860ddc05c8992826b0204aa282db0cba039c2d682ad20de00fc80d93a9116a22f445f915510f2201c13984bd11960d542b883070b06025c09a468385220ab480d84c920f10a467d384c92001095604082db001219bc69b878b20b2018608a808105b6002433795950f161df46e6865d01ce095488d8f292082443402085cf0b56106468c867d10a20a1c2b887b71ff617cc8c986e72966018212ac11501020b6c004866f2b2a03dc324877d0cba09548c9886b296616943419193296656543be8d371da5095608a80810cba1abc12a95450eda173414886e70be622f442b916d1d7a51b49a7429184aa020408a95450b9a1db435782db001219bcaca878b0efa373432e80e7052201842b8867d1d7a3b3ca368d128cfb57b48b64291ab2a) (q (ReplayFast.packedGroup 6 0x3c66f18b3a819b1b4c0b240b185ea333a040c6b124cd01863d3866f0efa1d6a01cc7790f1619ba004d0551f960abc85f40018012020400087ab0cde04d404080010f5619bc3258649232a1b9c093825705b60024a20865d01ce018401c91d505561c4c0588ff51ad502c68ea927b264e1e2c00a8aeb10da130c19294b3074a23dc78b910725ea40e46c490f2807355acaa281550bf222f43e4803900b601962ce8fa68073585404180391d790186a6e801f29f214446b5400180c2000403291c10a3a4bfc004406580020184004886b0096025c2c3846480030184032823b02f2049c04082db0012510432e80e72a8a03348d5927b2ad605548e0800300021f2c45f92d10162111c6b485c70cde17d43b887a70b5a33bc38390752a5d02c604082db0012049c030806528820334ab591c1047603e493d91ab00060554073817900021f2c45f92d10a26551432e8d6b29be19bc2e387710f4e1ebc2fa80b10b5a33bc38382b12a5d0336030878500cb08ec00482db1a6e357c03291ab01e2144c122406585b634dc6af8009012e01941f692a280c3020412b82db0012510403080cd070e0e24192811506ed03360668061024e020416d8009288219740738150822b4c9c03a811482a34754865902d1e0e43942d58041130a1164092c06d022b114468640cd80c24754093808104ae0b6c0049441052634dc678818f05220a546af8487264e110c223810d070e143c734902d21ca0a245934061824e020412b82db001251040738061070e0e241838217022a0334993956b02aa4064a97815120ea016c67782591d79033603680cc822b02040308389060e0e1c093825705b60024a208125264e406408a412580c20e1c1f781250011085e040806107120c1c1c3812704ae0b6c004944102ea5534640811581020b6c004944104ae04341f780e7022a0a8c07b823711b223dc7f29107207239e42d6954280c3020412b82db00125104030946b06ea4c9c03a80cd9ad219bc3d784510a490186093808105b60024a20865d01ce160c7ec902d1e0e43942d6803f00c2261406640618102439416d8009288240b42e78d930cba019422680612195049e040825705b60024a20812704ca0a3c10b82550f56465433786490c960aac38982730a364be2139c25d0efa1b9c93d91ab264e475428884fd08860054575886d09860c1ca5983ab11ee09cc7858f111e3254f474c42ab84921704353825e842f099409380092382085c28e92f8842f08ec1329327024e002493d91ab000603e406982ab04ba47040bc91d5051e020416d944109fa144c2218d6b0b0e19bc3d3825f24f64c9c12480e7066e0c9419f9305074a04844b6803311ee166448f8ec51e16016c10b42ab8492488c4c78ca084ab099499381270102095c16d800928820bc412a42578ee64fca12ac12704ca0aac165828f24f646ac993838704ae325c12a801515d6098443691d72312200212ac28f04ca1164004812723aa15bc2d888d510b21f44427808104ae00ec93d80e7088e53e42c3866f04be1dc43d3825485970994993812701020b6c0049441091e4654165877305e30dd41bb832507110aae1329327024e0b6c004944109fe0bc4004812723aa099404082ab09fa0a3c93d80e7070e15bc22c82570b6200ec46a884f10b21f4417d866f0ee21e9c12a825f10da0f742c580190c3d09561ff830706560d0c40082550392002c007877f17c615ac7ae42fb851e099422c812723aa15bc2d888d510b21f4412b8c9724f64c9c3be82fb04be21b42c5801906020eb467e83dc85f71df412480e706560d0ca5989830242095412d875885e30dd4989838885970a3c132812723aa197407383870ade351c22c42ab851e099493d91ab264e049c04082db0012510400a8aeb04c221b48eb9313070e095c48d8800851f049c00482db1a6e357c1488295051e111a14ac015003e45f413042918b0e1644a698260848b49ec8d5824501f10a3e284812723aa020416d8d37090e357c96e8cf1052609948d582490012510407892f9047a08dc11d9313051e1eac4dd866f1ace37f2147cb2717d62abc5b88c2716062ecc1e2904484cb049c004886b0096161c6764257a5e23cba12ac30706560d0c40081c90efe0104062418f90d6161c00482db1a6e357c22892ec824f020416d80092882039c09387830eea1df43c5864b0c9a095c0c7957b1f5a099412a84492a923fd43b6805729c5095693d93270c9a1e2c3c1800904aa08ec001851329f1099693d932700122d4c509823b0a1609520c7c1270c9a002416d94dd003e35aca7c851104ae020416d81270c92529c07c823b047a193400494dd003e35aca638d3705264c9c3c19441021a0e1c94b818e84af049c004813588a236ea093c08105b60024a20865d01ce19bc3b987790f56049c993927b026a55ecaa48fad13fe169c12a8179238208ec55a80030b8e536c509425585b60024a2090190b0504d609380810cde1ebc3d587a70ef21dcc16d80091a6e357c09a84491a6e0a4c93d93272882121c0c78b27259a41a41bb838704762e5c2898245800648bc2c88446831f556c593413585264c9ca2080f1254602c411d810d2ae5049e040866f0012049c7d68135089a01340c74135824e00243b684510269066e1f083e305e60eb209ac1271f5a020433780090cba) (ReplayFast.packedGroup 6 0x55c10e815306c60b643ba877d2966476c92a8d0486cf115c2464157894a20ba068cc1108a20d5c00080d105be0b0c452882102a603d425483af0002115c24385150a4103f63658abe81a3146c1c38357064603d422884a9075e024c04680f7000201ec16f82c3114a0344a59845708b61abc24385c501fa23cc6a08157043a054c1b389090bd20a7c4878bf90f5253a466f94531239055e03d877f0d8a14542c640fd85be0b0c452807b05b247241338279121e18c43c685a30f521a4c53e94e919be55e464e8a6d07e6267c47d876d006221140ab80fd0802011491f80a5101a213c14682410f651636a748cdf2af2318c2c6891c81a30b0c4528b8507c21bfc14d80d10439148603d8d048a2312bc62943578126023407b80f512220d5c288838907021b6467b877f043a242405d897f0a411dfe1058377059a463c9464521811a0d5c07a80f701262444288838119ee323418b845109520e242908001252e281a288c0f701ea0d5c049808d122226d40188451017612a4000807b0a220e1c67b835102464a5c28a8ae08a2324444da8031016e08741bd85110efd0d5e4888093011a0d5c4d0936899033eb4640435786ae304628d838886af1d7428d8093011a244407a80f7136a00c400082df08a2115c22d85c5070e123499485150f620d5c05c8ba306ce0d8c66a82d9234a56aa1abc0bd03820d5a5d3c39b07b92e1616188a507c21bfc1d6821d0efa0d8c16c4ae19a4253a460887a118ed2aa655482e48d931b245c28ae107922e9a696c00105bd34961af8395043926d6088811706a10c5e18b89b48d931b2460283cf15f11b261e086c89a4353a40c18cde9a274fb42554d07ab8253e2682d4e9133e337a67bc35f022e4c9410e48bb91760b62678c00115534a2416e4a21944212c45544cef8cca1322676c7730dc60912670c75115c933663c191c8979f161c91c411b8062045e08b811a95e72bcc5e74cd788a24f7a631cc7718022b1408a8c6299ab2db423c4cb796da11fa389c7a50e2532d65548aad095e2aaa5b6c6271bb129c65388b6c98b326344674a71a35e29c42588c58993b53a466f81830f461e846384c9ba81a358432a8914992b3f041c04c8987a20f145c64b2196420e0260dcbc11a6d010e023804297f30fbc8b04bc98b2216243074bc7a7ba324c46546e18dc21b8c6f9846f088d2f06994915e97130d4c90a834e917718b498e88bb054d09560208254808700fc0218e9a96db29bc62b84b318e12d4e3c1877d0d2626325a1c79129492cce7428c22950f2a1c5844b2787922f1a592c98d09592c1e5a08c270be23092580cd0d0a4a1b8c9ea4af596322c442578b1695db2c646008c7125ce31e2575cb190be22c6a573c2f307521dec0864add817600c256dc2032031263e90b898e959b21f49e7498f931e012404c88cb19124f520b2c7ab02c924060b48900880f089420348679222219a1efc3bf07bd2ad61e28af4913b011444e4a0d807a283218fc79d063d292e3cc8c94942b089c8c0401d99b200720e1c1c31a0d27a619489e888cb1a3c2324a138002240a4e9c32b0726162c2c494f3054d179613385e48ac708a469244078ac6101a404c289101125fe488897e929352c44a441879222061a4dfd4ab033526ee2588abc935f294475c8bfe933736d45aa49219242540c63d879518e524864a3892117f212c45284991870e263c481804b24160344178498f802e46da35bc0b30d6d258e1a7896306a51e2600b878892ef4f541d54885a79e22146424975980a154c57c495986e652c44844921a346248499d494798c22ffca528ac29243224c952884902b6228c6338c6512422c4a48fd503297d246e3cd8c1a91b72e2460a48cba962266a08dc11b043921ee43d9500917f154c614487ba9fa21ea45ec6bb124922ee1d0835087670ecc5ed48b99ba600c244fc22d154d21ee5e48af9077a301243ccadf17060f245cc43319a0a1e32027c04f066221b2417c0b908f520961f18cb507b9208e35f8388904308dc07a808d01263402400c3a316d91fe693d93688f93572c3ab47c39ad219ba3dcd0bd1f960a2c72e478b8f3a0fd23c2c143026e00c2324c7af0cdd06f60de896e83eb19bc324864b03e91dfe1058a4b173a0d423bbc2572529114e246804d08a51d8e4ba902c8eb317ec337474f998602e44b7459987da1662383c5250dc6527a37fc9a120791a9e3d5866f0c92192c35385fa8d47539435145e58dfe1792351d29912491a0e4d691748c6f19bc8ca8d6e8c4316a44c2461f9cda0a24818460ba0460a2472f45f9821a0e1a2facc9f2ad1170644f8b07161e153c622459da34e007c652459b847a03e22ccc09f19d2343a2c1c20b017a24222b4d25f15ba0f1c573451387722b72270c3b1078a2bb21d2c2f3074913166118beb18524b9c58144658746110e08d830487bf0ec41e28ada87570fbc4848031043a046c1bb439d894a33521a1d32724450bee73290df05163f5216dc23723564c9c93d80f915d647b2165d27b13710a8e2d584c50be50a560ac899e85230e741f081bb23850a3e5128d2c84e72a345ac8b5526c62d42132cf01190a3b9a12cc0471d5909560228e8e822701340894245a4ba149210bd0231f9a0a1c864418fa346460c602415193223ab209ac15b133d049e60f8c27155e2fac08ac15b28a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40826e6c695091a373261bc44f024e31bc61b8001091a266a61bd2d10cba30dc6e9c48d183537364d789fd0bee54526ddcfb10ab93696000890313321d6a34ec5b10d3a47426cdd0c91cbe0a2c7e646a98d521aec2d14d939cd240b414490e49af339ac18d8e1c86970d2c9cf83529aef57442694d31a3ce34c26b7ca3501862b4239bc62d0e6d35aea998f049ad3432c872902d101639a26b3d31d15c9357e0938d5781ae166a69ec7af251134c6afb8e089a5b3d7c74c82b51f0934866418c809a37066c8a64d0d84ee049a682c5db22e933b66768e0899ef3ed475b82b520090a7e14f82d899db3c141458eac993f0a248164c9d895a0384943480b820e4d644054c938cb2323607182d88e2f28d438b8b4699070b340934c6380fe29ba61bc9552b020aec7168fd11f9e03bc964460b8c16432213ec2cd04f91b963c689ad0dc90036006813097f3049c17280d705b1275e75f89d71f792fa699482e097cf16ac2d890e497cb00ec0228e1c97bb3bec85a82bd21952e167be8f5d056a3a5a5a1d08f209a0ad47734b01a0be391c144901095c33c1470482891d8528869788f2f1e0d17a69ae85e926963f620e3c39f038d26d631a8c4a9323049c06b8d1c92ef16fc90d492b829e4782490c46f090523e647992d091770b44a6e4867931a245241ec657024d203e407835a90630004520481d9cd639943a18e689003176c30747a58f560b92392c5bd091917d608b83028bd33be47e582bb217d0fc68b3961085bb263425340d181a2464c192886b0096130c03d85f5070e17a416e85151a1a324c9ea931327c6544449042dd8bd20b7407b85f5070e0344092812726520fc48c9832510d6162c02591d504ba20f4261824916020234433872501ee023407a800100f6142431584a5043a054c6824725824e0fc42c5875d01ee03d4284862b18fe21ea315d1cb09d90b762fa80d105ca0b744c845f581a2049402591570e1e17a428b85f4852b2abc14a8bea8beb049c94493290a362cca2f4c0d106c7475424642df90022fdc1e78af685bb45bc12b40d181a2086e1f881279a5a0b72068c21b07120e1c06880a101ee03d4ad893dd024e1afc97085250dc605d410e82df06720f641ea8a1d038e20c426784ec85bf0e1c05080f725c214940ba86e3071252cc35f800105be03d42fa836329120b645708245a3de12aa093c21b07120e1c06880a100020b7c1228a830672049c3718507143a20c424684ed09fa16369948b32824f0ebc292858d091a049a2c6d5a50142013440e877324b9049e03d8126848b086c1c4838701a20284000861305be03dc07a95a5048a1b8c0ba8507043a1ec41b18113144236ac570878d24c612ac603862b28fe168a1b1c507070e05d437183892b624f74a4e8d1b2a22071c2fa810c848b086c1c4838701a2028400082df01ea4f74292925d0ee21dd412293290956044c6b0927f091a164416c847f25c60a9a122c0a10712544400082df00f650341228920851f0adc79c424587120e1c05080010c2603d49ee95a5091a51ec6768245009a20c43ba84891212330416c85e9241d086e2c6821b0f4a1ac414780d10142000416f80f701ea56c49ee95a5230e33f428587a50d620dec36c8fc114361c9498e836305b220c4276458d84361196358875c86c701246468c9f12ee47cc181421b851e0dec06880a101ee03d4ad893dd2b4a086c1f18825041624ac4dc421b851e0dec06880a100020b7c07a95b127ba5694384870f0a16086c0368a211b560d8c64d858d013e4cb49f6421b86f61b6428b80f700020d5c0268831006224241bb8a25136a086a1abd329131d0a3e1c086b901a2028400082df01ea4f74147833906ae453451088ba86af0a3c1d780d10142142c28b800105be01ec9948356851f034405080f701ea56c4285828f0e1e0e0435c800105be4f7423288f9144236ac45d48f981a20e0435c870f014203dc07a95b10a160a3c232800105be4f7447c84e9117626d61688c8091f30344050800105be4ca428b89b488cb327c47c846506a122ee45d8dbe95c328846ed80a100020b7c07a93dd25da580c2c8810d2ba92a8ea90876928352936a98910686c70e0416c8363104a3202510d5c12b4126d60508001131f123459949219852309c5578beb183e2d0c417cc2917d60f24581482197ea17c45f9480187860f04587477f97ee2fc42a68bee8d5730e461e854d186d1636050806d0226326c2228dc313590d5e558924f17d90d065588129150d086e38788011b7d034622880d10b1a1c241c3834115060e24194800105ba4ca48b7845704ae572c94489610f1e1e9c68d807b03da12344d7892106ae31fc10d458d8b1a03441c482df08a24ca41728a8312fe115c28a869514fa1afc24680f115da53a4355891c8b1b1c24068cc110a12116c068415785e63d043bd8df3053a534432940d181a2055c16e43b597ba0ed463a45218cde4654a70421b8bee0fec1d883c717ce2fa45268be504362a8a0abc45702ae4a243d395cb04ae258422893290a360e1c068898f091a01ec29083af026914861a882f317be04d21b3ca2115550d5e64183c5162d04d64d789fd2a06251c1ab84b1157a04d46294357944604d4535415785ca0346608851b070e0d5c06883af0126023407b80f50002114403d82df05864ca4452836722be) (ReplayFast.packedGroup 6 0x510401c40cd8c060332314ca111b290a7e50989f481b7036c14f42d78c520b5a523c0b9148d271e4818001138d2596481800112c922e610088b8872b0e5490e4dcf8ee648da1f6c3ed1b9d09be189826e819b1eac066474f84761d3a2cec24b0b3937ae126923a804b10040124ae996c2153c5b2480b90163c2a21bc43719c10f7e6eb81db03b23a5a1dbc3cb07be0edc5744bd191761e321e6c3bf076e0f345e84de3829604f40184dd79ede42ec0eb8ef890174aa47178f9d10163f8a689cd13192536c6a848a50877b196407183bc8a270f7c2898b7e85af0b5ca5344d98a1213626d2c0ef1c7505c62c986dd02e10cc63b98330945308c451448c98be223226cad4e718e9364e8da922b05b1362651e8386873b08341ce84a889cb12aca2084e49ad326cc4c691669acf27bc8b34d318032519a68cd0ef25523f821cbc361072e1e32670c9b30959331e366815928dd32ee01889b3230921de5288a7310ee29aa646c6cb11912c9e10682010a1218aa272c4a9094e0384ab043bd87461d8410e43b389ca0ecc593838b077a13921e4cbf3189e0f245854a35989e312c2578c34916328d45a484b5168d141629284df0876141231ec63d116126ce06e89b298db44d46124c6997d60f04581469389be0c9c3494bcda83e0d424eec9dd070523263cc88c91c552f0e71a80ef1d690e8e10e83a30be924264848376977f075479a4b9d9c4638da591c0ef1d5d2c06a6284fa87670ecc5fb4ac1a4f645aa29fc07f0305047608e853e86631dec3c1878706612926994914d192528f61bc80d094733f847a281d71d5d14c60a0920287432a9c53b91a283c3078490640f18c5a0e842988b7a807303c428f8038946719ac0b247c98f4e1f22078c0f10072050401c80f110f308d443c44e189c254b457c4a27a816457c939416b961212c458240f181e2049c3d3816b2511260653780c3162d248e5e18bbf0962292216fc2df182a0f4457e42df878e0f1459140f1824e248c0b580010cba34f407882de924712340b5803900022b8428e91e690571e9c678475799c21a1210ac0450076387a103c90f0ead05ae01c85190cd600e4000882b091a05ac2df81d30c22331c2ed892282d7000401c866b1056081c246816b120658444f7916713024b42059c0b318d105ae0d4920d198e08540b58a26930300e49cc8d370c5e47bc16785e9247a37c46c18054840f00e411a8205105619ac0938d0905b2081c4c083db07c650bc56792190a1a4aca4c0c207014617a2103c66b040a049c16c8039033220ac11a82070cda00045198981147216fc8ab8611002e359a51cc127000207cc8f784ab090e58424c0c68515ca0e6c4c04a33840a17a42df86110bb612b444d4a279a0a248e256961090f34c440d4482b8a3a00e23acc3ed26c233521a5c22f2a1500e601c92d70072145424680011a6107d63d58cf0807300e41a587ab0eb200e41a587ab0002240c0fa4809a8ee43a43a390e084331e5c10c46a7986a299c2588c4a8b070e8439b43fd8002240c35343f195a6030c51b434b80721be433587ab0002240c10d878d024e0d2c80383fd0d16082c1018213132a18b4521434b8072180c00089030bfa19ac37c821b124605941a580a307ba17a21a5c0390f5619ac382800112061be40b2821b0f1a0d2c093860907e2455c00b931d191a226a1f8c6f90002240c3358165024e182424692d123de0b3c1f8434b8696455c60680191b610d2e928834a85bf28cc51c8a2714790a7616f8878807300e4292946b0b06000414e8bcd075e1234afb8295852a2eca2c1c0390a4a51ac00085eb091a57dc5d98c27155e31b4611456d8ada2fc214ec0010cba03c451a41358426160a078c13501e203bc72f8d891c7d03c67048efb007603c476141359cce03bc78240f18b9e3c1468c8efa8073197414e80391b4a4b4409382c3105635a40768b011b2500e632e829d08ba095cae580391b4a00044818135091e10d421b8433091a03c40e4812705860b3c2558d69105647bc31780bb27da44f41c994ad06e2269c6c28dcd1582169426e8031101200cc50080ef1c3a395444e8e6a81e3095c8ca87a707c20e4c1b883e3060e0e64000823f091e00e432e812705860b3c6b480f1043a2e74305817701f632ec4154809a192397c40490229977010450080c301de15ac70e482b95c23c146ca8efa826b000414e8da5091a117412b8aa913361e3c3d3955b15c204d412f886d0b0e00548b14135aab60ebc19583710a1226bc2fb83f3108a237c4fe813501de20ac53586cb1975364e15a8dd69603364c15a8b009bbf3c2c83282b521e5369609382c3053a19745ee8d6917ce369415e8ae11e0a36566ca8ec2979b2f346c98dd9857a2b826ebd05f20ae40445f28d809b9b13546c24da5a17a3974404902091bb106446e8d18986f31bc09347cd89622d7214ec21b089e19b42f5800112060a744cc8da524da2b8c1d786c5024e31bc6bf429d8a12181461b825f060e455c0198017181a086c22785ff0cda19ac2f58001053a0ebc64b832b024e31bc6e682d904260dbc2468cb90ade2d0c33c91a11afe1b2c3e64dcd875e17ac000931d15c61b142468d7f935e27f42fb941a9957323c6428f76853b097c10d8001024e31bc4818a2117ba104c42787b51b9a0d3434585a31956483c14e8bdf1afe)) (q (ReplayFast.packedGroup 6 0x1d603a817692db19944c249518a0e4b4a49cc35f012e087248fca09238923a663d863518ed22e625788b915de0ec457d48b987720f145e548a5806e1882405c5f506ed160e34585830f191d9e0ea8f208ec32edc559816315411bb691882d88d270834a7a960c8c5726b4222460f9a824d5c223439f873e304a2dccae915ad166662185f1188106d605c81b50ec1163e6348b8e8b1b2b4458685f1161515a62cb858f0c1d09161228a488a8316e47f84443849601dc01844139492049a1e5d05d1faa0abc870439f981212bc60b423b857a38ba0e3c7050c2506d62a0847e816f02dc08b839f1bc9025e05b839f27f617d2045c6ed043603d404580971a1e0a840da41a997c206a488985af222106a62d385a92229047e92f856881230efc1e58af6811718ac08f89110116084c06980d5128203d4911408baa52047c488808b0d261474315850d0ece00040ce8519035202444f6834d0826121c2c68126812354a408f89110322022c1f7898704761a4c0ce862b0692071c452408b8d261474a948091023e244404585990c56067410d8d0f1016349c2218348901727b4435834d0b16110a349d529012221b408f862b0bd106f65c483e2823f06f408f80f5073b086c68741bd823e202c10d81bd028a04e46c1895f12d90d0e5a38693189106f63158342823f14640de81470a1a000493d8097023e0d1418382490122022c13085870b12358491e839d0c5609240d48179090e02e44b780fb197215bc20b8b84914b000404b851f0c26202c43dcb070975047e31581bd24f60244045820b024e0b0c45286ff0d7e051c28681a91272047c276480b835212320ded27b07b6049c0de82c311491d3e93f82d9192653c2289c5b528890ede03c86fe83830edc28941a9847618ac0e081a9012e02440458141054226f20d4c1411ae206a20e0c80b01ea070410d880b012e34442c785890b0e0004048808b0a1a14646878d61073b0e7459941c1901610840e0809104c1104e17a874e838f0fbc6618117038d070626d84e91016143428c84210c56139c43d81c087e30fc45a341c181ea064411d821b043a000404b81c10122022c0bc8d4d017222e465995232abe33f44c985c1082522e607a81910476086c10e80b925a21de4a1b487b81ea025c048808b193611142cb859923de4b42405c23b0c564c9c0d4c4e90351200610d821c8fb7229416181268b5b16b480585af201916b62d685a90b4e403a0e3c0b7038d1de69b091ef054e1cc42a1405f80be547a376c23b0d131a2407c46938be2311a315c62b0d13035c093462b8476069c07c4563857a3aea26acc8104fa4b3225dc9ff2a8911ee1f183db0e56499a0e0c5bd0381047e08f824f282608ec26a88e912dd104e7ea908b21be3de4ad987da8383200400e41bd838206f21f8cb450a9e2b421d5c7e511164a0ca5084fa846317dc118413f8bee04fc1148a528753084c09089b2874305041f143479332572a16fc2af1dc9047608e851d182109ce8cb836118fd096e87a909306263e020c7c6c9031e2e8458b8c7317fe247c561413f8bee08c4555411d823a145428d851d0a1249b409f85eb089e049c6379511075e27f46bf86cb18a631842588a6a81b70fbc66a847b08f20d9406d413f8a3a146c6c4845d2b96095c08e926d029a1454284865d120613cc09394b525121e3c3d395111ae20ebc19b901900aa171470d84c72456179c03b86ff091e081c09f81550eda104c428887309760e8403f8b3516762d6c4ad89f6840f52b44d3413f96aa29bc6448ac2823b04fc336811c82af29440428a6e829f01fc2b1411d8a3a04fc28d8d8908ba1e9c3b887730a2a0c1c08e833d09be0ce4193848d029e31fc1d383a9142e131c1058e3706ee346437682de829f21ec64091ef098e150c73b8e10823b123428e813f0a36362422e8515047e1e9c3bc87710ee6240c08e833706460f8402a84f3024e053c1cc82cf19060a6c00183aa829f0f848ed94b9041a070403b88b8823b147409f851b1b12117428a823f0ef21dd43b88509023a161c2c4858b2902096c19281271b8e18ac63f814f23de4c2c153414f9206364c16c92db094a3eda08ec51d027e146c6c4845d0f4e1de43ba8771060e0474ab3835109e60bcc09382c307e1047628a851b0a3a1424192826109e6049c00a8017023a31fc1d383a9164e320c1058cc0823b053c22391b5095647bc6498fb7023a13b20a7c59104f24d5c1538950827f240c1038123067a137c19c8327027e053c1a3844f0c0a260c67086050bfe113c94295c70a2a146c28e85091206123413984f3190226bc0ab8c1b19062ad45958a1720690d1e19e82572b9619bc2e286931249081e2468cf10c0a17fc48184f3040e0d1c4cc8754868f240c1f0866b02af049c7a0836502ad081e67885090a3a146c28a85ff0c0a13cc1f7844f0bd6240c103866b024e0d1c637872d144e2b8c43d86c51afd0d1e5e684ed0d120d1a1f8c8f71cee0fc44054e11942e3462707d07301563c82644c07f128d2eb60208dfe8ad332242b446ed810a30145538c030f2a08b4376423184623942376c0852b6a2eb43768aa69c0b0f1c95b4e03802a008421b4dfd8aa629d26f8c64f2ac10a0e2f282829b2b26847b64815845e20540794a05940a29ba2a4c77d0a91284e21a8b24942302d459249f588ba) (q (ReplayFast.packedGroup 6 0x457a060c2bb00022bbc049808d01ea03dc09a8087043600bc08d8be70082106442783ff049a03044f68fd71f7e3e6c2e78131017600c407d810482632bbc7eb80e708a23622082c02714da217433f8fd281830aec0008aef0126023407a80f7026a021c10d802f02362f9c0208419109e207c126807b01ce041424380bb23de00c41c580fb022229b406082ef1b32042633f90dc8183010420c88551182213c43e9091203a3d94844867d1402090c0988d7b271e133424d822d018232446b641058082021c09a8aef00f6039c082901d1402123c8af90870992114484241058002278c0458ac516ae01041d780e7020a3f6c33e8a0101da15c42478f7f020226ac0bb41058082106442887b710b21f44427881f07fe19e44f5810505de0bb4174838b205647bc135874d21ad04160078101020a0424062822124b205fa174c679103e0bb40ac82e904da172c407828c85d3207c33c82ef05da0ffc02885f30ffa21743758619014a0ba4135840c8237432c84190c920462bcc2d385cf1f9a464c4f680ed060e43347b8803d0202118424390c5015a046a230cf710202433433c824d017647bc018838b14da3664863881f08c2234c0edc6330d3d046e1838b5713ce046c30d8633218a371463c411b8cf2091c9e987fb104e32f2017c24d0436021c07b80f5011a024c57785e904c2464c4f685a5060e0d340888031014a02ec059848702a6046c5ee808b00022b142f49193010e27b41a68123012609842d2807b01ce010420c884f10b245943e880c5044205fc28d87e318ee1fbc01790bf217211ac645867c805f076c017867c8237039c08b913700820af420c908f21d2215463e86790e95021e2288086822f432c33290c8810f1a4409a80f701ea02340498aef01ce045c577808721ca1294a77408781ea03dc08d94f715de039c42d90d321b21294248808709122d3a42dc0f501ee046c07384a510b5046e12793990176046a42dc2bb1b11045e1278f051dfa33447838ec30cca045c264803101763bfa252c24f01ee03d457780e7094a086c13091d5009e045c2d28031014a02eca7b848710b63c1477e8f071d8633bc77f485b8002039c4a3885b21a243240ca90d6928f432c85f8f7d03aa31f242dc665057a332a043c24f010e054408b8031017625e415d8d891fad1a469688a21094b0cac8c942658cca1d8a09ac00111e604d210ec24b022e0da45da8030826b288409a827d240a4b4209ac00111e604d48c992d0826b049c13c800111e6146c046955f0496024c57781350ee61dc44a4802704ca1afc10e820b094a02e4962837310b618c4a40869119ad087604580010126023428d88f3026a09943b980f726e649b428a86bf1292009c3c783af01ea01ec10e80bd02a605d442d8477128e336c4cf94e890b7024c96882610b8603b42c5931684cb14543d84135824e09e41aa808d2abe092c0498aef026a1ce435f8ab304ca52046574265860e0004479937301ee03d413085c3065603b46c985a5143632e42b78411109e215440f88c1195640dc8444135860e049c13c800111e60d5404680f72abe4dcc12580f501262bbc37f821d148604d41b6817516da1e346d0885b04c2170c07685a51b86286c5c28cb90ade1044427881f04ca323c82682b5211d3686a40872f0b460f84356814d069d364e1958865240936267ec8ead1f9e3f4433292c8996b022c0008cb49b07098c2df925b0e4135fe3ce94189a57009c00b829b1189020e14480829a4f0c941ae8d649a33022c06848338b764e9a390c613243e00e2174c3e7048e0ba49a386cd0ffa20cc390876e820f041c7e48ef7057642ca687c7111aa132ce57782e4994f2bbc9424c9b86f6241a644c66b19c1027604e808b013d041e083909092db2bbc9dd48a981de25b20c5c05b29c5003600688a8820f322484e81072bf642c2083d0b31dee326c0c58e5b0b4e098c852812711aa0b0c4279155056a041c8298c83203d09c6161828904e1326e19b909d19133bdc15e90b2898716fc2ed844f2805062e859804b0986427415e8ef6803b062c00e4c6981ea329a60bc77313b92eb620c88d5175917de2fb83fa92231dcc695460192221802608c38929160e1a604c001243e2ff6050803897c31caca31468389fe1a0a4ffc5bd13a907ae0f581b713fd05260a480548ddb08340dc86ec97a3012cae742fd83de4d8417e4b35ab4e199459a8562823b000408e480b956e202a5e6c08b05c92f2e01b85a9176f19e40808da0973f08ac36593c29713311c0428bf2966b0ae4ad34b2b895e2d72593cb270f3e5252593cb630f322d92017c22d005e060257dcfcd15e74cd477d4aef8116116c9ee80010c261be4385821b15de2bc46e8945d25a12bc698e8bd095df3744000845b28ba17a2300c6011aa52ba67498ea3055e3a3a12ac04304a92ad69948126913f227c5ff822b1585227e119889e95671afc8c34aab8f1a0d845fe4167849a059c15382a501be2e7a550c31325c901d628080748967309452c84b31839294e0d380d0944f0064010809c875308341d4426996f209a45de4a09883e015244ac895185522e657988b915e127fe4888de293ef16f421249ad85763d421a0c08b00020d024ccc05b2c29264e1e294e8930f2fc41e28b08930708dc93d81e492df2fcc5858c41198a313a0bbd1a329d1) (ReplayFast.packedGroup 6 0x62c1528f930b52294c7128f890c5a18cc6418f590b9e0a245d68d15109e19748aa92fd05c118ce19e8005066e3d841588f848c5b0cf452982a5000a3e24751833f03163e4c2d48e25066e3e141928f6b011645b4427862d06aa0e1a316c81f22aa37d44bd8f5919063d822bdc7470eb515762df805308aa1092152c2a5000a0cf42ae87111aa23e222aec33d000a329c152833f03160cdc0008e251f123e1422a875d1f221d1c75180ef14cd0a9619e8005067e130c2df83250af63a8c1838ca7031616d45d6884f0f6a103c38885eb1c4a3dac7c682470cf201744f08179023a486c3068f590bb20a942ae91910c7e18b49938377070d18b671280ef0b6a2eb442888730082103c3168c8d234118b625e936314f115ee2078711194e184c0008ea31c4a03bc2468a58889b16bc34f923308290e2e9f68c7f23dd0bae036844d01390a96200885e84db47547c04005867e0cf40c58337064a0c1c3a686b71ece320c8ea8f551f021d5c7c18dd122ae16fc70f82151d32005c45d862d054e0a941c582c30cf20ffc12385af01de47442bd884f103e0bac13687fd0c660012316ccf90b2218b43868611023a18323abc33d0d6e0cdc8ea8f811d32105419e86b7066e0c1c19f818b0e9a0c947b382470cf2320c7aa85cf23aa3e041ff85af109e21543fe88c10c66024a35bc33d057a475474d82bd067e0cf40c583250d6e19e474a46b7867a0af41928e95067e0cf40c587450b5e0c1c35b87570eb71a7c9198db88eaf0cf415e8ea122ae005c19e82bd0e9a320c748833f03161d1418380050baa130c74e46b7857a0cf435b87571ba237fa3abc33d1d411ade3a68c8304360cfc19e818b0e8a0af41838dff1d22012c2e78005003e1adc3a7c025013900161ff85af0d3e234c46b885d10ae00148e8474d867a0cdc69682b3057a3a4a3a5ce251cb23a3444e8e7c8e670004a2e423b9c0208ec71c45998b322d121f7c3ef0dc623621b8c04d06e11c0e487875a8dd702d44d9847c8dbf1fdc25d40c1841a030236ec44912a11b6e36e9504886f008c21b43a38f020e8a078c77101e109560378ce28463103c12a413f827e15c411846d7804a3472348caef01411a3e577916e8cff08cc2b88a7d011628a21cac7330729188628f8dce8b972e7473b45a592e22b9a281c5a711b912963a98756886f005421b43a38d1e0e8a24dc5db1aed03c63be80f086cf32d41b3446985b603d404f914b0efa49e21efcb93172233ec2588830870311fc50884788663022c1c0417387be375c78181d51ef1044e19886d30a49027e04f8001004a263a04fc02508d20134045809f004a11a40b9808b02261246285949e82e711a404586e30dae0e1c248409f82e6027a248c02500022ccc210886b004a11a437186db0922022c3c384e7093631a4274896289371b5c2814491804a022c0008ab117da08ac23486d7286a1b14599842119f6251436b94350dbe1dcc362801b146a4f0c235c695195d0d061a08cfa88d30094045800117da01ec558822b112a4a0c3f2884503564924623446184560f04acb8c548137013422b809a885f08d44de440d8912285a07fc0ff277228321e6c3cd0f361e745f843cd98921e8c5fa43bb87761e843cb8c78877730043c98c04876312ac09342ed9482030c56f42e9a3aa0d3a0c5c2ed07763e2c1d88f9705d2389c6418ea51eb603bc0c543bb9f2e3a948ea89ac87633dfc1dd8f951f2e0ba471383b11eb60a147a885bf1d4a504415e8f8687770ba471382891eb60ec609382cd05db0bb47b1437180d60272174c3711ea20ba47cb4371a3263e5c8ac82bd1d490bb67cb82b51d490ba615d8ea4803b2bbc00e42d781de188214cc20d050f08140f3426b8e0a4892126d1650f6a01742488469085d01c693f8c9300e21d3a121d2870071083e915837083b721ac01c41cfa1361d0c84b417f85ca049c32782d882ef202486090bb0e8642fa09ac3cd026a2e341d88b80826b0eec1e38b7e8263256c5aa4117894e0b5c25441058df228ca060c20b041e372a055c08b0711024e2da869e804b022c0688024811b1d9c7c440878a2a2472017c02f05760ae4762402fa0720adc767402588ae039c5778093011a03d407b8135005e021c7738efb1e0a3c1c3328ec30b663ab4124824719a2464c4f683071e12114433c8efd09923bfc0128e9701da044456e8a20804b16ac91f802510aa18cc3dd402f810e04d4577802f25a228842b7919313da03b41ff8be700820c1c65c8419109e215440f88c101824184847902d1efa02ac550829904dd03061ff82b520be404482682430b9e19e40ed87fc805f021c09a808d01262bbc1268293005e030408b8be700821064427885910aa207c40388c1020a0aec31a811b232627b41838665211a5544873411b8cca3f5a082caef17ce022c10d80f701ea039c872908f205a0414128828722720c1c3818111175200c40e480a518f904161d78fd9057e464c4f680ed10220c1c8748f7d106a19e4550889d25761a7a060c02f075e0a4c10d8087026a03dc07a808d01262bbc00080e702362f9c020841910a21edc06090e5211e40b46c087630cfa173c2d989ed01da17cc15f90e91efa1e6c40b88cd113a073c89840c180022bbc049808d01ea03dc09a8087043600bc08d804101ce0aec0608307232628042478131091a)))) (q (q (ReplayFast.packedGroup 6 0x4a2201bc5790819004e051800586c6020c2ae8013000a014c062833d0119001602980c5010600148ea84c3221900168ea80fb00ba100402980c5000a00dc0498101048e0d8c19b8325060e4d0c7908e0f015a0e2c887405380a6004c00280fb006e024c18385b527b5031600980530e8a16bc049800501f600dc183869f176d029e000808b1529020e04980530cf2004c00280fb006e04041238363067e0c1c8ea81a9014e03140ea815d22220e3409990730fae1ed4041910d080201742e693e526861ff4247846322be443a041c0050026075407d8037060e024c08081330fb21f14029876306aa453481f80ef00b6020a0aec0c503aa18ca062c679006e040479c8f210af635ec20c81cf03a2213c3a087f30fdd029e0098053067e47540d48093000a03ec18387450cf200dc14b8bb680a7004c00280fb006e024c0808363066e0cfc183817d1e7a07540e580c5014e014c2e1842509b614543ae912d225204cc50b87d70a4e2b32053cf3d03aa029c88a40c580260cfc0be8f3d018a0ac483f40c582fa0cfc1b1855d222a0ffc261911d000a004c79e81d501f600dc0498101048e0cdc19283070716448c0568c83018a412c431815c83970cdc19e81ec82fb0cdc0e5832506c60e2c0be41cba3aa004c00280fb006e0c9419f830702fa320c3f182bd1e623b448e882ef109e5574152417d867e004c095c2b3057a3b92053c1a91af5004e0098337067e3c6419f83370026475487a80fb014e44248858005006e1e1a053c337067e004c88591d521ea0d8c1928f19098643e415a819520e20e2c87f4013866e0c1c0028363012603ec8ea817d0422004c192838b1bbd004e1838337000a024c07d812b23aa05f4108826f006e040412390ed080602b400987f521d5004e8ea8337060e001404980fb02fa0844053826f060e0cdc002809301f604ac8ea86b702fa084433c80370202199416b90310026072c875426f800a0cdc8ea8307012603ec095817d0422075c877417da3aa04ac07d8093000a0cdc18390f3119a43cc1ff8da31b4e1adc33c8037020245ec20b8d7b109e05f40bd953b0a26207c3c884d9154104ae19b8f1723aa024c00280fb060e04ac02cc05100b1084633c803713d6367402cc5af0cf200dc289917b2a761cfc39d884f00b221420e5c00501f600dc049810114a60cdc183924502660d543ec914d0f6e40c430f86d4814f130c8784045808a0ffc33c8101089a105420b8d7b0e7e1cec42788550442072c40f88c1191e2a849bc815925761b3441c883b106e20b40ff88b306b6029c30c826e81f70cdc52980fb1cf20cfc0028325067a3a1c0ec91d50e9503ee8ea80fb14a60cdc049833f1cf619e40028e6d008a0c1c4f58e7481f70d8c5298337067e0cf407d87450eba38840f68b1c839f011428940fb800a0d8c5298337067e0cf470c81d50eba3a240f687491639024e5298337064a024c3a68e568127475404980fb064a0cdc3ad4093800a0c9419f810701f6024c19b8307039e08442618d731aea00dc2d78419109e1ed42f5909500ba10b49c186430afe174ca9d85130e7e1cec4574211800a0c9419f8107006e03ec2d78419109e073c3da83070e8a144c2bf821127060af477642118986024a0e7c565064a0cfc0838005006e03ec0498307039e08443a281d50d421b2c3a285130cea16bc20c8855118217ac36786670cc233344574211839e0c9419f8005081e294c19b83070a5e425a0e7c325067e03ec1b18337067a041c3ae81ed039e425c15e8ef0839f1d0c58e40fb864a0cfc0838363000a0cdc19e909b0f021d7485681ed0e8e2c72049c33f064a0cdc0028a5306c61d74183810701f6024c8ea8107213e428484987470cca30a408e8c78812716bc0e790ab012642620e7c0450b5e106442a88c1039e011410840fba15e426c72c90ad0b5200dc3a381d90fd642a426d90a301f630a2108c7450cca144c2c0869c81271d143508045247e215446080930b021a743cc86730cea22642aa86650cc235f445740cfa09e0ad477440af89de4e3a02cc89d0422088440f8aa1035a323c33c8101048e01141ff80cf072218743fe80590eae17244a9405980b202bc3d940cf8d9a0fa40ac8101048e01141ff8839107620dc41688df03fe22cc3df937b019e172432f8619058e191a26cc1ad26da1fcc6f688f117c601640ff40fb8ad603ec3a3857b2b2619c429384d88feb01749a147ef903e2a823c3c665056a0f443c342ef806e041c0808f3d05de15aa3f1c2bd1e451eee8ea90f0839f19940e786ce87a30a246c042ef9b72213c40f866507a21a742c083b905dd1b3e367869c8f0f41c4641903a8d3f1d1433c82978d3e234c40f83b9154104ae19b8f0a8027091c200805d0b9a320c832861d0ff64f2414b8012818b1f7c3e8812b002601f40624781a136075477a475ba1260af4775452f83ae07643ad8f0b1e323c5c2978ee88ecf1d9c0ec81d71e291d9e5df91008ec719e4922475b807a00dc0228e0c8eaf1fd4472937a8e9b381c15e8e588d6f16bc2da90f28d1b08949e0438d83aa00f40808679071a47340994099804a0262319c1011af5144e289848a8c5b1a3451542a59e56130c79d4005a3aa0cfc19e818b000a0c947b58679054a0dfc0688e250dce0c1caab8f888af716a42bd42a5a3aa001419e8ea3067e) (ReplayFast.packedGroup 6 0xcd6000890319750cbe19e872d0ad50c36a8186f086073af47518f3d1c360c0c79943058e5a0bfa181c8eb100a1f743ff887d06361d948bb855122f10bfe5028d8505fb28b417ccdfd14dd093e396854709ae269a08cc45b194e1a1408c86750bb20e340008789263a4b4208cc45b0e0a34242dd824f0d86139c6538c0909ba1a146d481190bb2192c0008a2709d60be41a4830526c219b42c18c8085f3012c2dd870509ce116c3428ca7181214642ed8001144e240c644889a849f116c65386bf094a496c2f441ef82520f040ae40e581160ca448940df8d0e1d4c3a8824f01ca037c045925d03de1aec04086e302ce26342738283891a0ac2040c0810a4907be3a980df00021d440f785bb0722199a0f7c0df0d0e0cbca2f81ef066a26e41ed41ef89ba1d44040832f01be1d4c1c9802501ca0fe4224848d03de0a0c96f92d085070d841cb84a10eb107be06f808b0d0e00941fc8393264e039412786bb0a123364433922b2031037e06f832f25bd037e17f832f07b6139c1c980df050607bc3a98095094a2aa2141c4eb00aa034496841ef89d6015206fc39301ca1a1c197945f01be1c2496840df872607bc96882f9085a037c09341ef8726304496840e583de499407241ef8d0e0cbc180801927121fa41c9808b270e4b42072c687049e1aec072897d0ded039614180e5065e4e241c9868706020084a2f802703de27443a88753049e1aec2f28167072a0b64354839104ae0b8a072c687065e0c04013802127121d4c3a8824f040a03942bc897d072a29c4354839112590a0e343832f06020084013938907260bf48a184e728be1d4c3a8824f0d761ac44c6816706064ca416e828308fe16441f6855505c61424698838500710c0e27f85b282d705ac51542ff861a0f641eb87530ea20bfc30f82e50d0e093c45e42ff861a0f5c19a868707b20c0c00c8021049e10bc17f816d0d7615fc1b582e5153618c627380388aff1a1c127816706ea2494318430d8d760b943d38be1061a571c9c4430d85ca1e9c5f0833503d237ec343824f25961c0c358873b0afe08d41c4830c8e770ca4186c30d06e91c36000890312491bde49282e2818b0b44a63405180a20312022c05100891b9602893708d9f01443f641ff80a207fa35ec0510f811ade028876e8d43014445641678ea61d4419e40b3846a02cc0b3469fa1c2199486f468b8ee21e9c6e04683878e15b2201c5bb0806168a340c5db0d0919d61a2925a8ce735c496281ec8ce316ec333c7050c1919864b68720849b02b41264657845e35fa19fc33f2c01110600184408c8f113c22a821108b600e215fc7691c55094606b82d905260afc128956a8c630b5417145e58bca0a0c2d186570c6103c6273851901e10c4657482b505763cfa078c0f10cbe0c42078c6610c8e108495689030f520c443aa8caf0af226742ee84e9040a0e1c8ea817f01e20d3a330c42106224ab448187a90cbe1d743aa9213195e15e42ee899d15b5197e67e892c86234ab4172430fa2760c440c5830f020d0c4618889d88c8f4ac43d486438eba0f6c39587548c7b04a40ae421b8436523a135c21b04d5087610d821c8313086c0c440b3843602ca319c21b0d0518ae10d880a8c43086c578461f84362aaa30cc21b0c5517d610d89388b87086c69240b7843602da04bc21b012d160e10d8582872f086c1cb43bd84360ef2252c21b094903c610d80f08b67086c372457f843617d22bdc21b1a0915ae10d8cb68acb086c5b6455d843633522aac21b0c4114be10d8fb68613086c18444d984361bda261c21b1b7d118e10d88748007086c001444d84362702216c21b172d105e10d8b7a8807086c3404401843634ea1ffc21b22b90e4610d8ae4871b086c571438b84361a2a1a8c21b14490d3610d88d8867f086c38641118436044219ec21b0f190cde5168b1109622c5a199c1af0d790c9610d87a70e522b92121d1fb04c60054121430d84f2049a185c22b259d0bbe185830d03150bae06e8de285af208459c42c784362e6a159caa700fe2cea158cb3300025842111c223044a2a9c0458a50854b086c11a8d00852f08342a2427192ea2ffa137c15b0f464afa136c01905f22562132d36123dd091e02682ea842f0d44002834c822f4ca469b8116842319349948c9c83a3318c5aa415d9d3205747a282bb1f090576136815d1c3e294c7b741cb8cca16ca0aec1d11e8a3e1474c82b51ebe320c7aa815d0396075601d83d082bb07447a28f850b62197446a884f22aa3dbc02d815d00263e0c13882e083a307447c2415d9f0a05747a281d185763a620aec15d004a387c0738f8523aa3e0474c82b51ebe320c7aa805b29c60a240e5c1cb1f0505f6284922a82bb3e140be8e99057605720becf851f0205f45778e1f0002039c74c82b51ebe23cc7aa83331e8a072e0098f6e82fb00047c28f830cca30940008f850cca3e042d880e71d3234b424380410cfa34dc5008571059a123c5a48f55013e0a2470f415da3aa3d1209dc2d5250d02460488b83078a2b7a095c12b20fe0ac479e41338c9a126c6fb410183ae0c6c3ef87d1100e252c097807f11d503ee482846d27e903161f5863c8127321c694408d806a199416b408395de085c0a880830b56010457780e712f20994500867d091e15c404f408395de35aa016c02d004204ec4de40538f56)) (q (ReplayFast.packedGroup 6 0x2fc6138beb183e384c08a408d94ce298452792e71455018e0078ab480b7001c0078c37001e139c26d800708ae115428a805b00c64d8432f95cb1b0a47541f08c8080c7001c28a800f09ce136c22b845500b6197cae5851b0002145428e845508ae13a426d84e713fa266c8ea92d11c3632040aa84bb075e0a2c2f7813f135e540c1c48cff19ee275c1838629140a03bc1608e8f05fe0b1202dc05b22be018c32f812722be0004166899b23aa255c71b956b140a0aec07782751785018eae5854280b737dc6378264800f003c003805b00532fa4538400780b613a426d84e7001e0c0c22b8455083e107428d932724f60b2c01488cf011a4754279957915ea022c0738127123a035c093800717f2172c80c8deb24260f82003c12707120c1c0038e1b1a7e02b41ae88f304ee09e447d8155097600c4397805d0b9a250c2f885ef014a02f41f08cf713ae1ce48b5903708f2234c30b89e300c631aa046c41d083e0b2c57a95790396098417d81d719d900a6274830308ae49ec20e841f08aa016c26d800f0efa151c01494f7011a0b2c57a808b19be55e40e5812904c2281c17d94b30819023602d8303001e00a4a7b841d09b6139cabc80070efa146c04584f307121b6c41e402989b60c0c22b927b0efa151c3ba878309d20b2c28d841d08aa016c273800f0aba189c2b593290caa00a44d48b53011a02ac17b84f2811b007c3be87750eaa285c8d390e321c23c0c86f8e65011a40a2181c05b05c7003c0c5cab50561042e93d854680b7141c28c85170a2a016c08592ad184e2abc60f8beb105e1b2c58394268217003c5f4810280b7145428c805b09d2139c0f692b1125e06e41ee82e5047215e43b982cb009a3444068858b178e258a081c515096504063b88578815b0d74667405b8a2a1c0201fc64d2bad003e2aa844909d2136c08584e700b602b48949127001e091c741400f8e0240141458701200a16dc799803f1f1e075c18d88eb1932201400787cf11c102b62248701021602b4171855524fe55ac5a040ad88921554274805b09b6042c38084e709de091c05681011e72385c14583028203139c085805b089213a427782470e02136c2aa80ad02023894746831b020619dc5658ca8820304040c582cb0949040608084951f2509962c293ec820319dc08181011a6902b62d68ebd20163d3c71c900f03ae040c33b84cb110e21fc44087df0fa21edc4348897195202b48008a0f04ca3eea056c0ad0a52353c233855b0aae15f434c84af0be5062e79e818b0483075c05f405b89b6042c224870109ce3cdc804912d224a19dc27485551f2244ac18d810300b613bc2658887100e1f1c7438a5321c1016e08184050e02402401f824124fe0b8c8238e371d0e016c47587ff10fa2f8c3d9917720f602b429393ed223d099605d877927d9042e22484e709b61554132810b084912960778a5885ff0bfc3a18da51d7d1096636865f2b9656fc61184c51b0a282a085c44904ca1554380842509fe1404285824716820ac467a808b0002042c263887a8217556c0858386884b022c22482650562155427484db0e0249fc29282e319ea1094222801f1682255c00084a52ab6172c37e870f056a18844994425856233d493d85870b22164c2cb842510ce005c23f916b0989099622485070dba099406c859b05c734442c38d6084cb112428385550afe1b7426d826505c516169b093970d261512132d27f095601c41328d128aff586c36e4555889216f42ed89f70c2200542858a9e899332541c444a7a05243847ea95411cc910c639783e087d3129c285849a87cf2df425343d1953a32121cfc3e907ca0f9c5d5408981120192126c487017d07ee8ea85e883973a5c7be83d1039647547b841cb9efa07ec70e85b111aa213c0e586651ef6197420785551e8616fc74b852d056a3dcc7ae824d1ba63dd20fdc1cb0cca3dec32e8cb283973a5c0e58f5d056a3df20e5c1cb0aaa3d0a0e5c57f1c3a03bc0e58f7b081e16fc641825f22ae3d4c01c801700b614b445d8f73022e17542648f7523de34dca1b82c3038a1cd416381fb0c2618340c583910b6a1e3c46a867d13c2213c2b887b522aa10c48f5816326c6024c1cf457f83963dec6e88f7d07a30aec7a141cb9efa0ad47ae81cb07a2320c7a941cb856a3d742078c831ee216ac7a981cb1e86012c74b916d10aa230415a8d4b04c221b47ae818b060e0af47b789d31eca19e44778f7887a338745f283d08aab3df415d8e968a5b176c47e4047808200ec0238e0089af35e471644cda4a64a0a0cdcc8303350fe6227883282e705cc05f420f90ca111c2f1820e87d71e8c3ca891a866f000430285bd17f90bc6488871283d7005400f8d0d119506ce11b81eb03d9042e086837520320bc427080d11ced02fe5818a1f15020fe426b8b13094a00045168ad300fe08a494187e111124d4c25f87e511421f9c3e98d6d084e056c365894d129e145458b83372b6a46ec63780c7041a2b6407983eb017e1b3c3cd9471021658242968677099a17b42f78b15110e220c8b581b30b0a2c7432086e4894b2c641fc84d716261b2c3738ad315d638ac472884b15f225ac0d584a51459135e2848b02894b022c54043f99636146c58143ed933a0b1a1ebc6351c0909d615d8e3304ea38a21cbc51907110e5670b8e010572382a1a4c323132d) (q (ReplayFast.packedGroup 6 0x65c0008b0317d605bca59891508ee233c35f8c251bf221143f282a103ee307c267843b05c624ac276416f971e163c2998129039a01ec60f816d899e042a0afc11b1fb1029602888bf160501462b882b1027a0144467808103761df46e680d9014a11dc150815e80a315c41588081027a03640528573136e0142052d1670efa4a02028c001184a06ec21382b1043611dc23a84a102de057c93f8c1f1b9a05b438a8bb3014a4a7c3688b71111a01420b7c21b02de057e11b844d19e904f60408571056231b409e87290c9a4c048c4847512061aa419282b6827b15c41588c6d120602042b985751852154c05f8207183e04f40c584270ae22fac1fd88450fca222c94f8bb304660de41be815e846703f4afb9282827b0ac44818c6d040e001c09e81bb0c9a08cc4818207000e04f493f803900f606ec6b881ed24ae379c1d78294827b193409e814b136633844308227087a11dc6f14233850e12b2113cd6124fe00e2103c1bb0c9a25a42678d8d0a8a1dec3b884770856378c21c872d181e003c6e14081941630842b885750ae6153c05f808118da2d04158864d14b226dc1718beb040e081411a84ad01fa14fcaf8812302b2056c5d98c1f09fa0fbc60386a909d9081e3d3919517d61e9c32689b70bd60fb461381271afe12ac68986c50ad600dc5d14081984226dc15880d9032e08dc171820727da47cc5e9872303622fac22f808b046e0fec424883f0a7612fc1138401036e44f432887270c4e020427f843b067a06cc6f1875309d9089e0a9820b0126048c4dc4207a2ce12ac25485df282a2adc9264161849e08cc2b8820716ce058411385b916b249d459542278ae2081c5938b6702c22b5c11382a9114e15da154c84b1bf22cfa119cb5902c22b5c59b83b9040e2d9c59f8893109220fc5a5841b04664a44595423382c215c45b085b90a72117c242420796b2000451d87cd000228ec0b08ad701862cfc093833324ee2d820b0c967040e2d9c0008a3b09622d645a58b5d25b619341198b6b0f4e24b40938be1068e0e3430281608467081c5b38001147612c45ae8b59167e08cca518849053e228c5b0854d07ed081e32e82e500022d9c2578b4b040e2d72127cb650a2a2d2a0b0c24518de1b84255412f952e2ca207ec12f15920e545618aa701fa02fc99d948c81fb03f411b816081fb03f4172416181fa0e545618cdb08ce2aba097caaf0a2a03f45628ac3025e227c0b08509157d058655380fd158a058405f83c50a362b1c36582a9151905869588161040f08dc2334161958603f466d412f896a288a07ec24f158603f40008a2309622af4326892d049e2b0c55392490002288c3d184b1157a211446f8aaf025e1a542d08ac70a124cfc55f412f925203f4557824f15862a9c04292490002288c3d184b1157a4cec53b8ac902c24b9c42288df111621041f2851b0a122b1c55f8cd30d96543c39e830d0d422a642e4814d025d05860dd91a525b6107c20e95cb1bde081c6e684750dd6284a097c6cb09da047425f81cb09ea13e4097816122b61f5a127c0010f5e2aa407ec24f0a2e03f2127c4cb158600045118aaf13762a9c0008a2315862b1c924884511be17ac49485ff0c0a143caef846b049d143e56387a7049f2b0c5538929061a0214365933b14ee2afc0dd824e8997182455740fd8bd600045118aa7045e2b1c557850f01fa35fa1cac515155d04c65aa8b5b0262154c6c280be85c302ec43042b78d4624b2156c2b1119e31b211dc1ed017d08c61ca823b05760adc73c4189a63a005c05d8d4c808f3cdc156907a80872bbc4264033806600d42748042806b011c6f48e31006a3ac2019c231004a010c01981890c9a19641704189804a240c70180990312359a118c043033a0284021819d09d647f4577806d119e03442fd409b89460ec2021c5170a3e08c40218e1b08ae139c265853d0bf607f41978247094a12b4070809a8a7b147c3478e1a8997294c70d44b387c607ea252c8cf013d010e0218eb1007a3d1a24acc4b010a2fda23fc2b1000217ac304951513f9119e01291be88b300e472f8e6908b21fdc2638e631cc206547044425a50e5584337440d8db2232a202cc6d1bee584202cc31300b10e8e15a904d0b6a0c4c15a8d63008a41321c8d4410bc212b21b6c36d168e26c45a6436d80fe27920fdca5303f50d16000803e865f027c52d431187460e3215cc3030116584a147ca4d05720a3c80542b98572158a184c71100e50bde2ed82f68133026404e43038096482c035874e85ff07b471080be831306244a042c58116240c4f788608583324ca6f42138cfe165457e41e59a260b34524419781162aba084c0350b4e22a2039c5bd0ed500de17f82c500e6065c1098203041617741258303250e0a04327835502ea0db41b482f7058216fc051915723aa005c0198d970cda0e34397830904221cb4487848d194a2f7c084834503ca00dc85d41098396085c1f081c9168649143b18108860735643478213040603e417242ff80e6065c6068d9725a10bee28d82b085ef113ca0a42c5832e01cc943830701460b3496842c180e64a1c166819725a109de8e9839084eb0b1c1c8861084cb1c2c37c832e817b33ac0f640ad86222ba47a782ad1ec1029623f853d0ef223d2003c4e9000e016c03182b10a0e146428b800101420ac496b8aaf2bee) (ReplayFast.packedGroup 6 0x1644ae9422d824e035c96b82e4838f4ae417241bf8b7a18420b3c75d026905863c5884511be0c7a022c3130089024e3d58401232902060bc86e718960214040805101261702083c25b05de041c18c8f68825b18bc3294119841608341db410b803e005c04c4103800a0e22080c07f02c100de10682050202151a014c4e7091a00a401b8001038d00de014870502060c3419d80370c25040e08184eb03d9040e01486810206042c08c96050989046638280290d0a040c5e7810b006e001408c915f190104660858119005213ac34082ff080a1464afb410b8e0a00a4309410380521a142cb87052c02164c34085bb09ba042c08182dd164a4aac1c04103820629c2085c6bf0e0a00a434285972c02164c34085bb064a00dc1c0829e806f00a434285dd059500a628a844f0e0a16ec34a85eb0052000404594af037d00a6085845b02ce145422787050d2a17ac096802908b611542f58647007227f44d7803708fe577c298867f14dd04b607e889f025a01fc159951502c104b6539951514a1042e22d844f08aa1c142dd869509d62c7c4af812d0ce252bc11684dd13d2147428a826b14e20cf4085426b8bd606fe467891d113e06fa116c12d0e0a113c28a80290116208a096c66b0bfe257c336840304d60ca458f84eb08b6113c22a87050b7617ac26e812d067a12b2096c515000213ac4fe899b0d2a1bbc47188a30676000428e850909ba571c07e812d00fe0bfa096ca6b14de08b43658305025908b653a8a6f140a08b41fb426b8cd619b4382826b0a3a0d3454192ca837f5454a74416782ce4994003845882cf1c1473485bb0bd635440df86132436397c7308e3f0b6212340b388e90a3a1454525841101fa471c427822d22e6188a0b3c7051aa212342dd86710bb252bc0b384eb05fd0b062ed8001024e0b040bf42cb823218c214fc3e7072e0ac214bc7e51116237c146c0fb250601743cb83e52bea13ec5cf86cb0b524ea42e68697116a1edc3da87fd064222dc31f86b684f70ccc29b8529256909b607082eb0531016e20d805a83d30f4c8f841c19a3e39dc0d9cad1168a2ce45a68d6f198906c62cf8bba82b3149400793b082570704395811e82430f3c31e406f84f601bc1c840d381a604ac78c40d58846001a069c12b1945029e1728b3d014e14545a440a781a62b545b180a725ce2da2053cb6301a62b54a9291a30a9e2d7c4e680d315aa153c5af87a3014e022c06a8b2d0ab20e2429981cb00f6137c56040d596ae034c56a854f16be49b401140d392ca034c36b8b4881a708dc10680d301aa24f207dc22b16024f02049cc4b28ea024c533826d096230d42368297248d024e00080fb146902065fb8c4b2492210441a8845101a0214028822d02f21e6c373852501022e64a008bbd0dc6024c1738121075e05640008a67096230d44b4829f071231148ce8bdb03164cb40e641598a4a05d451a826d01b22092090c1790a4a1b8c0ba8c4b0242313c51a84b514ce07b428281b282432e646258bf7010a01440bc800114ce12c461a829f071251ac13380a1169a0db429f828d062a3972049cbf724922114116879b173250045de86e302ea05e437382c8810307245fb8c4b2492210441a8849107e211446f882d0fca02140bc879b0dce0c1c0408bbd0616056418f89171b1e2f2c0494081989601440a685250dc6020400082cb03da26e43d88a3d0ce606dc31092d081030d540a683070a4a13bc5fb8c4b139e299c25a84b1189e30d4040864d12d2311421b812107a62f6c0d8872324d646745bc83d10956117c29d412182ea05340f495eb095a32ec4d084fd05ea048221bc52502ea0ebc3de929d2bd60bcc8ee8cba88572f541a9441f923213b220ed4410421100600089030df6059216fc9d705760b7a01fc8b1007e1c5a1d2c8f7074a047a1fcd14d17f10fbe4c98af48773022c0008aad15fe04a45c543958cda1c2c90d437d875617acafa435b82b2245c18f830b268e2294694434785120d6a19ec05507510cd628d8160866737744478ba4861b1c143428bcf0bb2175c0b342e3804a357a127c3db049e0f8a154c71704a60f7a14acce707090a1e9778ef8808f33fc02382af05763b7a136ca67189612d4627424fa4262b3a119c64f1189088681782211cd5088e81090bd1cba042485f4221a1d204248734187830e24b2103c5bf0026475439041f786720cec27641cd8c9a0cd2016c019005904f63bd813c836b15940da410b8b0e042a021c609008506fe2ed83f8832f0884111418b804e09b2060c201018102de10680b6812f083404b40ff804210da078c0f1091902a605480fe82df1c7c23d40dbab5a036a09ec7730c65042e2c98a12816f080405b40978402025a040c90308da491c0df8081136502964818a5b08da042c23681bf296e35a4040c4230905008e0408051014a11b498494b7120a03ec25c81bf0efa133c30c8015004635a4085c421090502960008571013e28d42a98a87029a0b2a040c72900a21afc8c48571014a52cc482809f01021b9c045872928ea042a052c7291206296c98494b7126a49a44c64081a96624144e1943480a304f40008571010202940288b0317d630940cb8729056215cc6fc8845111605bca5986bf119e109c0c58123039a12fc26784f7183d073617184ec831702042b882b1027a02942b980510e52))))) (q (q (q (ReplayFast.packedGroup 6 0x2e041802517ce027c09e88510f6e002c7338e3f0cca1b52005c02517ce027c09e88510f6e0004073803b29c650a4005805700ba40ac8128ec318fa19948f1867d1a8e140c2e38571091e4b9c223850917d9025604a8126813f00940738e69285240b204ac02501060254041809f017b320c510409f8586103c01280e72b060af47048f0526363b0a04aca211df2320c1114083804a022c002810304ba21b412f92df024e1a2400a85871aae08dc04a806d02ba146c04182e32651020e000834080db0094344823708f501a62df80a3049200042ee922712ee04ec16386f312e21cb421f404985e21acc96f40259a3201a40128aef0116020c6e4806d024a0264024809f01ea1c4c05e8353075e08b205ec0bd0bd103d60458083024a17a4045806901061ae4358806d0132012405e409f82561232041caef010601a407b808b01ea0094ad2808300d21ad43528b25013d04ae273824700d2020c57780f78bf61292041c51700d301a42468025168200945778001184a309c9a28c19255a01a4012808b0002049c041812506ad020e01283cd011614940348aef00f600046b582d706864c3c1fd88450fca03dca358083151636dc59740f7800223e2034c12b024e03dc956808b004a200c8ea800100d212cc5fc84e709d210aa07bc0f7032101a604580f7009a02641a8806901ea00944018ab7030a06463ba8578830b00045fc86ed02a747bc6c8412b8116013404c8069048e00942528783293d027634d8df4812b04ac08f408f9d5e3f94047806b03f638bc0848f9d012a3f7c3fb8c80812b023c03581fb1c5e04247ce866516464b247ee84492c06123c910408f80523f9c274845503f638bc7f28b231fc207b451c875d0e8628c4000945d1f9501ae14790bd04ba1eec0ae840f024612343b3823a80cf019c11a81410002240c04d808f012a26f2033c33d08a22ad40c88369000204fc033809d294621143f2833d00d6464c22d825700f603f4185818502a64b444918c8306e902761b48001067a116c0c8882b18ea31742588a7480cf0cf422d83690002240c03382b703c9019e1b48001135e08cc035807b0e72019ca81829f11b606ec04e429f8e720da403d80010466019ca818367135e04fc03581bb054a12c45c3829f175d0a9651f8a45053f1a6466342338a360cf20f2cc0b14ae12c460a41bb867a116c12b81eb08a50646936833c830f0f640c3406b80d6142404d409d827e0d9c0338cc7176101ae04d830703920004481806b0282023c04a89a1013a049c0bc809b0396115c1ce82cf032215ba0d1cbe7247d06465f38624813b116c04d406b8136116c04d926d0136095c2288369000204fc04e806b00f62ad44fe89af0f3a17dc42287e501fa06140a983752671027628d81ba80d70274000890300d6049c1698191054a025404d409d8606320c968406794aa4cac609404b867a06740d182b9009600044f6886b23260274278858900ce1ddc000817f016e48f410b41bb8a3e0cf208bc2830422038c14f81bb2495026e000809b25a2012c15c8a27018308cc093409b81820d8c04d40c180021e2445d85e9022e030419e892d07c2049c1cc82cf0739045e04d801d0919026e19e81a301360da461b82b081370da415880c1067a045c026804b0bd24b4404d81e507fe48f41cc84ff069a0f820f2c33d044e164491e839c822f0004ae740c186da045c19e837d25a217a4641871906d20ac404d839d03760794060437d86da045c0008bd086db0cf411a814100020db41be919310d61e2499b944686fb0db42f483810b1218bc598837c87030cf491e925686fb36bc1b6c36325a1045e1b480010562193408b92d10096575a1b4c5150a320cf600080a08667056c63242758cd619b42de8274864b115408e4321859a4dda0c4d1ef0b7a11540c48d4d058e005c6a4431f824e0b44014833b063e1d444968bcd09910c7e19d812705a20f745d383e30372136492b8a828633038c649809719850c5693f8210861b050443c40c98192032c5b943058d061a9a177c45108920bba0e3c44f038d0bbe01c817d82fa580a175c5071879008601082e38a16111216ec26d22cd0b2e5158a4f14ce0ccc52f406fa65201ba14fc23508c615ea0cbc08b01fa000428a80e9832e0fcc42488a3108a237c0e4826b0f46468c973893101d20df4633926118bd03a663d926101d109ae6388c6116aa31cc3d08560845b2fac11682398416308a116cbeb011603f41158001184a49bc42288df0a0e307c28b8beb000230943d08c27160e57d2105c051234508262c985dd2839071e2ed8d5509a504ae1d7812b1aa505be0b78464836f0a6c310413d882a2354704411191e6055205ec0bd07c5043e2a080290d5d0226479955a80cb0194044840880eb0ce405540039b5626440a0814d00060b9409383890022014a001c2e5029a328427489031b5600e4a2089a30006078c2f4400385ca36ac0018111100206dc0a584e9088600e2001c0031b560504105820305ee140499380750a4a04f43d2820880eb36ac99382e5021e050403a84490072131c1b48dab264e0b9417b8203227e05343458aa8800708e40e3823904d6000c1168d071b5611042bd8f4d0c920b92116c26b04721404116880084d706dc0dc8239038e141c13541c785c6071a135c12700e247bc45d82a704b7) (ReplayFast.packedGroup 6 0x6549f38e6f091e071a08bc0f723aa38ba07bce0b057639e2079c00112060fb2070c9d705be27ca066c11d0a49031e39a94b480fb01f453340c58f4e14648ca80292c02190c09382350956038c994862b1746112c08b407d80fa147c03e87ab169a08bc32e89c700022aec03f8c29018a1a9c32691950bd6180c3af8267265a0fa423784710da603344ca91ef0716324c4848268818b145c03ec22f07f621143f28c29018a2d34117807d187a031c28c8abb00fe4a0a063c0010d4e491c23680e1026637dc98487c280fb1434283807c818b031424a80c500fa170428680c500fa050432e89c71852312c11783fb10921f5442288df111631445a68001187a1b2c66986570d2a1a9c2f5932d0c9a575c07b80c701e62ad4213927f09ea12fc27691d51405031e06381f9276503de326932d046a050492b8489091a4c6421781b923aa338403b91ef12660ad4ab540c5845e0fec42287e5169a146455d807f25060baa040c1f901d6267a03ecc5101022aea015c3d31a2e011a011c2e517e600ac6238023025656f469991a2805703dc62787a924ba298c28b8c4d018a2c2c5f980f70a321a3442288df11161f944208ab9044a008c62081af29d60f942838c3b02b62e7c4b980fb25061304afa86bd00fa032c01540f797e6031407b8519157103164e380c5024a298a062c517189a2fcc28c8ab92562313c4e289c9018a029611593c1108a237c44587e510964a0c03f828c8047029428b8bf3014a008c62792b116161ea409e8ab90a0e30ec626897315662e52011c13d014a141c61d802302da145c096416d827a2ae407b8bf2827b1464052412d9baa0ebc6268791157208a44e289c917e6578408a8845109601fc14b40a580460294623402394c62fcc0968c4f255a008a09dc46d0a922412096ca6301162ae407b812b938e049601282da8047311c4e38bf3024a2e24028802308d22e541e08b0a824b2fcc62389c72346082c0118469172a2c2c0458ab90e520094137816d1875029607380a51ab503de11587970e720f248a4884911462c2c0958b0b01ee331439c896f04561e5c1e49149108220d442288df105a222c3f2884b138a27242838c3b0a2e313408a828d12e64d4c03f84bf06b64d844428de117b103de11587970e720f248a48849107e2c2c07b8c41174a117c2448c2481ef049411587970e720f248a48c2501ee30c40968a6301de04ec28b8c4c82771ce41e48115018904b6293857110822064424886f108a222c07380250b36355ca0384bd018e00dc5bb8c4d10e212fc32292c70cf61ed48b293531aba464424f412584561e5c39c83c922922124451812b161503de07b812482572854623412584561e5c39c83c9229221243f88b0b12de340c623855303be49d45ec40f7891e08ac3cb873907924524424883f161603dc62384b71a0621c46209165174a4f9c13d40f784561e5c39c83c9229221244518a15161503162838c3a813b17a4019c033013a022c7d24033804a0274690927b26d2022c0008307018a0e1c37380330e220a3c26a80a727222cd481c95591fc90316012809d0e66135401280010d1208f4aa5409d9a420094993927b26d2022c1aa85a501ee0094344823d0002039c64080c523de245445c828f046239dc0538b3520723f94a32809c81ef0094344823d01164c9c690837b24f616949b480010c26320406291ef122a343c243824d29d20fbc1bd809e81eb131c64040838a363512034c0251abd017659c8ad1169a101c5a2400b80d201748ea8c83244e3594002800a80bb01a402e80050661017602e82630146009407381270586020cac1405d80da08f411b802524f601a402e8001075e52cc1ea812723aa09145fc91ef090e093411694e90a36027e284819680db00943444069811601a40028103163e01b2034c02500d2009407c8237264e000404f83db01ea0dbc1ba83930f062fe207ac2630146320c005409f804a4c9c000832b19360dbc8ea8c8312ee002e005856e80d30814344405d9fd601742df802500020ebc09391d50d12355c296823726520f84034848729d249cc7218a17238e4382034c001004a16fc296932922ae005c00a80d723aa4c9c034812d092501768ea805c812b0884784405d804a0004993927b0d12049c11b823d07c2017464182d52482454c8a6845d091a0ab202ecc9703520174041c00b004a3bec72f90230212432202ec025219643948168e690512027a02bc09f2195002e04a8083081e0094073800b024e1a240768c97058608dc0e58d9f00ba2b84ac182b500ae03dca1780f50cca19f41dc8085091a090207bc083004a049c16180e7081e560c64b8ae101da072c5f28307065603d433280f70e720f5434e91ef0b02186c0e790da81ef00943448237024e355c000848d15d903d66cf8d8b21ce0114846405d804a320c041809501da072c3448237192e32e40d188590fa2017402b90611cd2283c8704057810602540128689046e03b40e58c97197201740938d9f1aae103c00080e707460ad402b832b1c8e19f46a383b9091e021424681d715e901760d1885110e60ebc01280e71e0e38247828ed500b2199430e8ee7097a257419591a30771002e04a80830002002c64180ed014e072c02e8f070cca3c1202ec1a310b21f4400080a7004a015c8308e69141e1a7a02bc6652b75)) (q (ReplayFast.packedGroup 6 0x52cc35f95c707aa484c8f78bf92c061242019c0050065015e01d8c2f0c7600045f6808b156208aca958847118e210c4098849107e1e844da86690bd600045f68a35078e022c558822b00360494543827b187e0ac4000801b024a2a1c5f6808b1562123424491d508e6015c5c983e303de3204271877880af0ac401a848908e600940008bed146a0f1c019832307c2262c48f809f190622ec128403b804a022c93d8cf514fa00ec5f88b092a56212441f898700ae312c4da827b187e04ec6114057812200ec0008057296624541a1806c8123009467a8089806a022c0b7838880771e7c0128cf5006a000401d800500660ebc09384ab00ae01b42c68b0705ae49c493b88490b32228c498406d800200d4309800500661b7c01a808b0692149202bc035000a00cc09395c106f60914524829b263a130a01dc02519ea00d4048808b00760e24232805715ee2a945c18b3917ee0484129863519423f9202bc02519ea00ec01a809101160e24093846500ae49dc2e0808480af082c5f5403b804a33d401a808b07c60f6c39595c1099100d601a800b144200ec0368455091a00d4005803b0b7e00940e9898300da113c55a927b0052000422a80690116337c57a8c1b015e53a41f786010a1203a201ac03b00da11549688c83006a123406c403580da00ec22a8025006a00a42a08afb083221643e5805726b6113c07394e301ee54fa02bc025007600a403684550a82560402b406d80760004309806d00d2022c07c8089058e1c540538ab117da08ac1eb8b888113570431c80f90e72022400583af007600045e4861300da009401485eb00d2022c5588bed0cb608aca5191a30f2e035c4228d1d105a2a1c1f181dd024606f41a7850b05ce2f1431a88d081f3022401d80010c2600a403480a7146a0ac467e803b001601b4163872b0796062424640a78112002c01d80010c2601b405395c1058e245439591ef0795029e01d80010ad2045c04486130e1604cc17b95c1058e0a4410d83e1073646c41fc4089814e022401289911a3d029e044800100da01a485f80230c6a1252044c03b00521d72036c089075e00ec012806d19ea17a48ea85bf03a612340b9406d81120ebc01d802902ee1d740348001146a25fc03680ae813f0004aa540898112029c036809f01b2002c0e9897f02e50366012803b089e11540008035021e049c99492d115f623cc8af84192b02255442782bb0f6a3e6c6dd8fce813f00ec2df80a70c0e009422a806d089e49ec03480010d12049c11b932925a202fca74915f013d029e01d808900d2029c2de848d00a2308a053c03b004a0004309870b0df201a44ea852d29860ab4246848923aa4b44ac78d37036e0622044c03b00d2022401d80690002113c0368ab52af102260008b410542552c392811680db206c01dc069007601b45aa926d007601a45a3806d80da000401d806901122d04aa580f91672049c8d1927707e10226034803b01b200040538127011249b4abc4089a6521bd4224848d0111036601d806d00d2022c53d80fd01b2049c5449277078a2a448d140f9807601b49c840d98002029c0458a8f095e2a4a044cb51167614ac19a406d804a08dc07c803b00d2000406c957924da552a01dc03b009308dc036403b8076009408d812d0112002c8ea8049226e047c68f88f708ba4534a2085e70db20bcca6a88e70556350a044c12d0256057c145808920be04ac0af828b21ca009415a8cec811300940008088825b00ec000851b0045046e01d80252ab6002c02491d50c1604b428d8d1e8077046c01d812b02da199464f416d82360094aad91d50c160614096403b82360094aad91d50c1604b40b6803b030b3764872416d804a046caad91d50c1604b4734813d857a382201dc0252ab64754305812d17ce039c01d89851bb240b2096c00b004a025c810806b226e075208dc11b001602f2095c0251cce1994734411b804a320c09580e70816016c2848d9b08ba48ac01d848f025a3f6408d8a00825b0a2c82f82af21c904ae012806901161494095812d229a13fc09e87b9150a347c9a48090827b0ebc034848d04722faa096c0250256366c0968133ab82233a096c08b00d21494277800100460094a1a85f11cce43447eb937f109e320c3da905f27060abc2e985d1119104ae04580690a4a000401184db02564f7c13e806f286a17c482f8fd7055e4d12095c4c725a1045e00089fb0a5a316207bc02501ce03dc15d8e69133240b207bc02501ce38b44cc8f9a815f01a4043c0012af253a40458cdf04560eec1fd884511be2bb428d8509010e09ac2f895f50a21012e02580a1804a0282025cdd1034e012c28c832f004a2f445f440a38c2619b41c18d090d2206846a083bd024d025e057809701ee38bc01480a3181a085a057c0f71c5e475473c8e6d00d6169c04b8e5701ee38bc6588e5d163e097473d8e0b02ba0ad4022409781ee38bc02780f71c5e02bc0358e790cca04ac08b8e6d042a382c15a8e491906025c720825f10da4b742e785890b16005c00c82cf05460a9c18086e71cba0d7c1b0842d021904ae07b8e2f000a3972057c029022e39b473d815d22f6213c8b2812b01ee38bc7058e791cda39ec8bd884f10fa16fc1308015015e049c15a8e49091a2f02057c5db089e4df422280af1ce504ae73c8e6d01ee38bc2df8e711c16) (q (ReplayFast.packedGroup 6 0x6401380e513ea00e41668a491292062c09a886d07ba0022001d26d0b42063404487af01ba193407f81110236000c3d3878f0246197403e84eb00c6047407e818f0d923be485f90b502ee09c4099806b008214fc28140dd831a1ebc08d80030f4e1dc406e886127c202ec23b84e1142e3c4c83582b52205046e0448003031a1ebc3b885a10c9a04b400b802701ba046c430843327c202ec0a684eb09d203340b38286825b193407f812c8113051432680ff011204e40e640898c9a03fc0c687af0f4e050405f80890006050c09b40898c52022423b82c4828705040a386c8826f067c85d4003831a1e9c3b8864d01fe000c0a083e307c204dc0b28143065a05bc08b82e10759000e32680ff029602640a5864d01fe06343d380d903321dc403e84e908ba00e464180031a35052e0c6864d01fe005c3d3811102960f8a0ccc18d0b42193407f833903320e1419c87a707c6078c1ee864d025a073c0e380bb0b861a2a0ccc339031a1e9c1d0418d8c9a01f4337411f80520472041c029064901f601484e9002204744b684e90072099c00886470c1201f42f58515027e048c284848d01fa038407480f7023e1e7403f875e8023020c69c84e912da01f40088339091a039c1184083831a25b427480390a2e020c2468211056106364b684e90072177403e86110b7e1234073935a80fb25b4274819f031a066401c85dd00fa1394108841d0c8e038c1138077229a2e8c371886502ca0c4203ec4e90a3a1464141401b845e006a000c00100f9074600082ca839f1f6c13641c78fb60b720b5c00102d5070600088aa837b000418241bb8fb6365208cc7db023104be000812e836300040d841b780021a9a0d9c001038106be00081b2835b0004154403f800200fa0d5c00105d906a600084048347000452e41a1800229920cbc00104250236000808c832b1f6c132419180020be20c2c00103a105fe0008aa882fb00042b641138fb6044a0b9c0010c5905be3ed8ce8820b1f6c08241578002055a0b6c00102fd05963ed878482bf00042fb413f800204fa09dc7db075104ce00082fc825b1f6c6f1412b80022812092c7db16dd04860008db0823f000443b411b8fb6338208bc7db136504463ed892a821f00044c040f980021c5a07bc00113f903a6000899a81cf0004afb40e580022a6a070c001135d03663ed86fe81af000429740af8fb637ca056c7db02c902ae0008594814f00042b3409f8fb61cb204ec0012bf102460008db4811700046c340898fb62502043c00105c901d6000823e80db000448640698002242a018c7db0061017e0008a3680931f6c2d14037800229a201ac00114dd00ce0008a72804b0004535401b800228ba005ca510003012400d8035000251742278ab51a1e002c034848d010d006e00d803501161c2454180332875006e0129327006a017c002809d064600dc64d84f3003500de034805f00da00dc02d8074806f009401a805f000a0274641824b0646002c93d80370b8a179c2184075806a0014012809d0672022c93d9327064647741c383650496527c13f807700ea580a036c0350116017c002809d00d20d24292806d00b600da036c449006a022c012805f000a02741c3932706460ddc3bd93571a4601b449b8089090e00d402f80050b8a009404e800b24f6483c8ed4089801602ba036c03500be00142e28025013a0c8c993935706ee1e0c3078915241e017c01a800b004a4c9c002809d06460ddc3bd927b23b5017e01a808b00be0e2201dc09700d60a2c047400b80be002c01980ab006900ce0198034801700ec01a812707b60cec191800b23de320c2558025264e01a401a808b242612241bb8fa50561002e01d83db228a1ce402f8025006a049c06b82d90116002c19c8e1b06460cec183806914fa0ebc000801b00da17ac039844f091a4ca4a74891d2a2a506c3b686c70a2501d601a88cf123207dc0318423197501b6036848f156a112424680bf004a386c00080e70222011c3b680ad09760384697851303ae199433c8ef480db016c0be803680bf146c00d403b804a49ec01a808b0e5600ec9338c1080771cac012927b006a0394900831f075900de012845d00370004011801b00be501c01b803b18a22c3c5fb8df9108a237c3d08b4d0be257d4175405f806a00943d68d1d053201d43fc4037806e006c28b805f011254ac424883f00da272c62181250c6a0f1c13d8b0c80db017c0368089811608ac6798927024901b61e3863515460f1ca0b884b0c6a0f9401b801b0a2e1e4c331806d0e36086437486b680db00042cc405f806e006c28b8001134a2fbc092863515ee184c2a8805e806f006c03680250b36123426d803680db006c0458beb0f4201b433280fd0a2e06ac613884511be141cafa8c1e80db006c5f58517184e022c07e81ab108a237c115806d057e2342036c51700022c1a02fc2d72255015e19d8db280774ab400dc08b000200ec5588bed04561e84a9588491146015c257801b146a0124582805f185624c42958c2d139a50d202fc001003628d40248b05004a142c619805f099e2b0200dc00117da006c09292e71609015e01d8c2f00022fb40458ab1045654ac42483e50562015c0248a87091a122409391d50112571c1ea806d17ae47bc61c81ad00e2056c47d849903fd01b6158848d09120094993808b0002) (ReplayFast.packedGroup 6 0xe34362800d25ae32fc4df400d81c203dca138657008a15bc00681ca80a716442c48261002a475400281db234e21ac026cd3d0562288422e832b0099013e023800f00061934027801303fa040c09393290a1a01c2027c0030202193400791d5007201ac029825703fa24b409381eb265209e4222886523be013c02b406581ce011202bc41f2651014e08b806e808f003c8ea915f183647bc69b93ed0006128c0e28101008e0b3401c4047800a02242168388801f046400780530176457c8f787f70a42000cb0d8b412ab6255cab582bd001639dc9fc804707a6082c0874053801e046464081550976014c001919516824b44144812700ca4ca452491b30d160de40734053a5a2003c640812719e2014c3d38057131601d4a8c8a8280eb049c69e80990561015e0078c81024e34f402982b119e21e9c23c80570131003e007802900ea320433580c701b60ac408d8479071e0cfa06dc0db018e003c30483870a46047206dc0c700ea003c64081270cda00a406d811b023b020c158411ba5ae32fc4c540c780ea003c093866b0cda04640aa80032652292407180710dc606d421680e680eb003c8af8c1b23de34dc9f680030946022439a81c5005217ac216807d05ee0e241c3880105e6031c10f8075042e25841d786c509fe039c00580fd28360ccc4cf400f823201f496880bb22be306c8f78d370006003c2ed803900aa089c035893b10c90466080800322be294c96841178bba455c2df801703290406529809a81ff0284015806681db007408e40e5aa1606c2000c3cd00022fda066d43d143a033206ec1bd1ced03561d98e76818b045c43040b383ea0e1a046c08d034206dc0be81b102d61e2c0d186cd0696058c9738845109230bc41687d501960d1c47640ab8a3a00aa054c00305de1172052c02b0619026602d811c809b083c8a6404186ba17d40b6403f807e3c1c02092d11d5a00a478484e903960c6c22a84e90b7a00a44f88b2903e606241a940419d5a11542de895513fe27c42ee8073072a041407986f9058e0abc04f8ed50e6e0b342c1817123e900fe0148f091df64b447818f070e8600fc245885311863ab42f48855118214d477393f91dfe186c04c81f0807f010412c402380462bec01180450ade012c77d90cb024e3744168808706d2019c001892d24da038405f810f057a030c0c891a28047475402280a5003a008c7eb82bb1e09008e22b804d003a19940508371033a072c011836900ce0d1401f816b02a2075cad940a5808a115c00e804d01420dc44bc8519007d01167049351008a475472f40459cd201149ad80ed027a025a022c40f26b601147358e09192e0af404b4045a6b6072c72f8cad027a025c70495890526011472a832b13a6097a04cc65d010d002e5f585150015024e00380388017002c5f5809317fd00f60bd8129007a1af2049ceb900060482045c31327790226326809280df012c103406ba29a01ba022c5af0089018e2748660807b00f405440478f56305a016c51d010e00ae0a081ed005600b44158062805b00ac28c83d9005900ae28c804707b200aa023c029008e050428c82350a3e0f7468483832312484c0b480c503ce291c24482b0808f050411a8cdc805701ac0a081ed046a079c0dc83dd06fe0f341bc839f000a5464023817d048a00aa023c1ed000a0ebc0dc829907ea00044248841114648a4023406b828207b411a81e703720f741bf83cd06f20e7c00283af2a320a643bf83f50002210402380510a9a122404591ef0825011e41a8c4916ea2f5c61f8bbb0c9e091438e929b0d9a30bc3508293092e0b648a688fa805b018c035833b028208d40f4929d06fe0f341bc800514a65464023877f0a1a0fd400086ab108a222c044802d09da12fc4fc8bbb0a9a2ee2044c0d50291011e02383211c6e2ce40428b46805b018c11a802d2a32050414c8a53032601ac0f4929d06fe0f341bc80050a1a02243bf86ab07ea21144168099024e05b41339355048a06c204cc153016502260a0823503ce011c09382cd05a247bc059825b023101ae031823503d20dfc1bc929d0282049c12281a102fa06dc0d881c113121b3438e835905ce085c34a816080c7050411a927d0091016634c81b6809305040f6401b815619fc00d8196806702fc0618032804f04d41ee815c8013496c12140038a3a000c04186468007016cb0d85a10a12002406683891506034408184dd0d5a1b0422e843500922484b0d813f0c9a19bc3c795cb125a000c2d080ff0cba07b450480fd017e0494314806280131424b0d813f0c9a19bc3c795cb125a000c2d0865d001213740e5848d01fa018c035813100fe009c03380bf04e201640ec8080804f117401c8e091cd2131cac3400980121424996864d0cde1e3cb0d892d0b4204fc32e80fd00c601ac044815f04e2009c0338ce48113211442488a3011231946308c6716a224fc03f80bf00ce2072044c7e507560404941406b8066009400583ab25d1018e0318c7313be2ffc4ed8c6118ea02940ab4063810a15dc6018bfb0756228202cc0bf04e2075c40a402781fa300c1598d6d17f5002600485092c36572c12b864d125a000c07f81cd013200c408b89f5007221841668a49017211dc013941f1ae20dca013c03900ea285c0cd83a5043a441484b90ef22060bfc02c815c8013095c326892d01fe)))) (q (q (ReplayFast.packedGroup 6 0x34007864f19060f6c1f1824f0e5613ac06f91a8801f003c04d8011001e00e48ea955b1652003c01c84e709d2003c01c91d509ae00440e5809506363f5c7cd8fd902123ab2008c00f0012001cb008d091b06004405083370a4a00e4014811300c651ac207844b293e4c7c011830f025d0046008800f00020f8c07f81e124ad0046004800f1b0600040058009003a06fc32585d9159e0042007c0010012001c1c1800f1b5a00b400a83db00261cac1c64015805a0f8a009c7a7001e00241c196010ef649a4057400f8002003c41583e2801f002401583888003003c00080070012004c00a8dad04ae05a41bb9295024e069418c400f802a0004007800701f2005c05092cc802f001c00481a107be012400d817d27822114414800104ae004c00a816906ee0b9c0d6817f077e0c743d38058802b000400780130012000c12b801500321f24246801f002e0a740f6814122820b2200bc0171651007e007800921020c5c0cf8388803300540008013001201845e7825500321934256927f10ca143414a401980020184007800700060f7c07c81b702fa0f0c246801786e200ea00ac00f00260d742f44001801e000407a80010bb600240098015014235849768ddb0e3205a40514015801200042258039002a000c243845f0cda19ac0078013058257641c491ef012e00b413981d1035e2c8c142802e802b000c00480010896121c33592cb159e47bc160400180521d74014800f0012001c00081272bb24ca40d083df035a2862007c00900de003c436801904be162c2c480172b96095c0098009020627744808615034a0102007c86d002a098c96f87c91942005cae5801306aa349c6418df1074e003c09a802702f200ac98180cf003e3c2c08381aa803f022c069401784c6012c05e80388027004c00483830bd1004e0048383009647546b28038802300e40c492d0801300240fa400d81fe0292004c66b0086180c2fe80090f56000c07980290df21c4416380ad013e004401c84e9001a098c00982e8801b001c38880430072180c27485fd013e1be401487ab00060034009cdbd0aca1222006c2e90019004616387110c0617f400487ab001600441668890802310942ce80151a99003618783de80131eac8ca87110f56000c8ca80430c0617f432680f3058e041404f8009090e00e4237821100d636f417b89068013136c3d58003232a00a402186030bfa19340798011058e041404f851f0912108c285846f08e247bc18a8dbd081a324c174813b001212b4010841705d20c3c0978044800f145c3d78007232a002c22596048017123400140078a32141c28b800709a6028400192d701e21ebc2468489002201cc0df84db0842108c95c864b0bb20804101820500f2002c0e19361006201342af8045039608240b9830704c200fc07781d7094d002e2ec845f01425804240827703a234ac2fc810d019201143b080ef00160172003c51700064b5c07887af2b9634f433785190a0e123424480a109b6108495c845f000e1c34101801f261a10946918cc1008a07443b080eb01de2b8402e400b80fe29fa003d5cb0f5e18dca4892b88007001c001800b001a02fc1e2851d0471003600b80ab0007000c003c7af0065000e00980bf01fa001c00b800d00160094073818500060214048807f2b964a04095818712264622012c007002e00941c487ab0069009600b803706f6001400580d1002602fc07e80072b96061ca5a802518e60ed408a809718c20d246418154804b001c00980bf030e005c01b837b01a2002c07e83eb010a060c0288123004a0bfa01bc017000e02ca01ad19505f5004e00987ab0067001c6784013802e040c52980131906055464080e7004b2a0c04c401381fa004c0058127002e07241e280a7109200d442287e510820f941c4810314a60274003800d12ae55ac73b803301860aec1a4806900da00947d180fb02b64a0c214849d007a060201ac7d5000e017c06584b111da34f40c24013839203f40058013000600dc62d8b4f0f3a01fc1e28081240d004e5a08c1d002e0e1c003961b0a4a1b8c0ac864d0712040c529800d09ca24b406692c301a9001e0038083002d001e03e8013000e1464006800b0026141c96b824d0202039c07e8e13014e267c42481f902b61f544768024802701f400b8013008e115401a4047801a0ec41584035806a19ac00b800d00aa011c0d482b109362184062820d0a1a0fa4268804d870e02c41c44047823e005a01ac017005203b40804017802e142402380fd009a0da4033801b00f6002c0278035099a0092027c04701fa01341b48067003601ec00580170006013c92484b1108a23fc629404f808e03f4027804d06d2019c00d800d000e093400b800301d201ec00583e518ae31840ad8461029e2e849e083fd01ed013e00b845b009b005c28a8017000e024c02380a90bd6013402280fd0016000c074818501ee01fc92487a3108a237c28495f5004901360018609290d011e28e801782020194006801709ca146415840178202024a007c3890f562c841c4400d801e011c02792eb001a005c00f80b5017209848ab8587009a0e74085404d800a475401c804d234d0036007804f25d60014664804723aa538423e85910b121cc4130886b03a6076c00a828100a600a408b800d042e0dac1c6400d8bd6001418391d5075e) (ReplayFast.packedGroup 3 0xe1c0158007002612ac52480e30c5e48f4216401381f214340464011875e049c3278007001200341c3802b00360f843d3866f048a05f40d085eb01c9003e0a38000801b000451e80050006003417a835d05e60c9c0078421084603048f78d4c801f000c243805523de0302006c00106f2001400480070006149424481751a82003427e854b2c0609fc03b847102223484007833b01ae13b41848423125a0362006c007001200041bc852502ea0034001400f80064cb40dd40018002000c996886c801b1c1c2464001801e320c004800107124b42000c00d005600241c1800f06ca0004093864f1a15003609380010136)) (q (ReplayFast.packedGroup 2 0xb3c004800d070e02dc2164013ab8e0002003c011000e1ca496c4007800200140088c810026049c1678003248e34841188009001a0e1c015800b000e23dc047802f050a03e2009c127000200140088c81059e000c9238d210016001c63f873506524a8413a80dd01f10046000801107aa0ebc0938009001a) (q (ReplayFast.packedGroup 1 0x4b42002c009001a0e1c0d38009001a0e1c0158001000a00446908007002600540078217005206ca007c009001a003c1c340158022049c00080051902) (ReplayFast.packedGroup 0 0x438003091a016c002800b0002000c8ea848909d2139c2f4834f27f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34003 : (runProg 6 (evenMask 217) (s34003,get4 s34003 0) p34003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h36 h38 h40 h70 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7270 u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4678,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5722 u38 38) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,(R Z6714 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R Z163 u36 36),Z3701,(R Z7567 u28 28),(R Z163 u36 36)⟩,⟨(R Z967 u84 84),(R Z4912 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,Z5827,Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R Z6861 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3982 u84 84),(R Z7727 u110 110),(R u1 Z414 1)⟩,⟨Z1285,(R Z5147 u96 96),Z1285,Z1285⟩,⟨(R u108 Z2224 108),Z6140,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3109 108),(R (R Z6976 u28 28) u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4430 u36 36),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5531,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6443 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z7118,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3557,(R Z7332 u28 28),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4740 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z1755 106),(R (R Z5756 u36 36) u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2717 49),(R Z6744 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3760,Z7594,(R Z192 u84 84)⟩,⟨(R Z1070 u86 86),(R Z4981 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,Z5942,Z2015,Z2015⟩,⟨(R Z2991 u42 42),(R Z6898 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z455,Z4072,(R Z7815 u118 118),Z455⟩,⟨(R Z1314 u28 28),Z5178,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u108 Z2285 108),Z6190,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3139 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z608,Z4506,Z608,Z608⟩,⟨Z1491,(R Z5555 u38 38),Z1491,Z1491⟩,⟨(R u113 Z2538 113),Z6524,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z7179,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R Z7368 u118 118),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4816 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1813,(R Z5780 u36 36),Z1813,Z1813⟩,⟨(R u63 Z2821 63),Z6768,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u22 Z255 22),Z3803,(R Z7642 u28 28),(R u22 Z255 22)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5024 u38 38),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2095,Z6027,Z2095,Z2095⟩,⟨(R u106 Z3011 106),(R Z6917 u70 70),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z498 106),Z4138,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1330,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1330,Z1330⟩,⟨Z2341,(R Z6227 u118 118),Z2341,Z2341⟩,⟨Z3190,Z7040,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z658 79),(R Z4574 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,(R Z5619 u38 38),Z1512,Z1512⟩,⟨(R u113 Z2576 113),Z6580,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3327,Z7216,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R (R Z7432 u28 28) u118 118),(R u1 Z101 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4864 u36 36),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1885,(R Z5803 u38 38),Z1885,Z1885⟩,⟨(R u40 Z2862 40),(R Z6820 u28 28),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R (R (R Z7683 u28 28) u110 110) u118 118),(R u79 Z344 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5106 u38 38),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2170 106),(R (R Z6088 u70 70) u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3062 127),(R Z6943 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4222 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1371,(R Z5305 u84 84),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6290,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R Z7080 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z703,(R Z4608 u38 38),Z703,Z703⟩,⟨(R (R Z1550 u86 86) u96 96),Z5693,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),(R Z6668 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,(R Z7244 u110 110),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R (R Z7288 u110 110) u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z4690,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5730 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2690,(R (R Z6719 u28 28) u70 70),Z2690,Z2690⟩⟩,⟨⟨(R Z167 u36 36),Z3716,(R Z7572 u28 28),(R Z167 u36 36)⟩,⟨Z980,(R (R Z4926 u84 84) u96 96),Z980,Z980⟩,⟨(R (R (R (R Z1974 u70 70) u104 104) u110 110) u118 118),Z5856,(R (R (R (R Z1974 u70 70) u104 104) u110 110) u118 118),(R (R (R (R Z1974 u70 70) u104 104) u110 110) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6880 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4010 u36 36),Z7731,(R u1 Z423 1)⟩,⟨Z1293,(R Z5153 u36 36),Z1293,Z1293⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6163 u118 118),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3113 108),(R (R Z6981 u28 28) u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z593,Z4454,Z593,Z593⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5538 u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2526 113),(R (R Z6480 u28 28) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z7135 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R (R Z7339 u28 28) u110 110),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R Z4757 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1783,(R (R Z5760 u36 36) u38 38),Z1783,Z1783⟩,⟨(R u113 Z2739 113),Z6748,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3765,(R Z7621 u118 118),(R u1 Z199 1)⟩,⟨Z1075,(R Z5004 u96 96),Z1075,Z1075⟩,⟨(R Z2025 u104 104),Z5972,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z2997 106),(R Z6902 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z471,(R Z4086 u38 38),(R Z7842 u118 118),Z471⟩,⟨Z1318,(R (R Z5225 u36 36) u84 84),Z1318,Z1318⟩,⟨Z2300,Z6200,Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z612,(R (R Z4520 u38 38) u96 96),Z612,Z612⟩,⟨Z1496,Z5577,Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6536,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),Z7189,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R Z7395 u118 118),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4829 u38 38),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 Z1846 108),(R Z5784 u36 36),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2834 127),Z6782,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3828,(R Z7649 u28 28),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R Z5028 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R Z6038 u70 70),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6923 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z502,(R Z4146 u96 96),Z502,Z502⟩,⟨Z1335,(R (R Z5274 u36 36) u84 84),Z1335,Z1335⟩,⟨(R Z2345 u110 110),Z6232,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,Z7044,Z3197,Z3197⟩⟩,⟨⟨Z671,(R Z4579 u36 36),Z671,Z671⟩,⟨Z1516,(R (R Z5654 u38 38) u96 96),Z1516,Z1516⟩,⟨(R u49 Z2595 49),(R Z6595 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,Z7226,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,Z7436,(R u65 Z116 65)⟩,⟨Z922,(R Z4868 u38 38),Z922,Z922⟩,⟨(R Z1894 u38 38),(R Z5807 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z6827 u28 28) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z354,Z3868,(R (R Z7687 u28 28) u118 118),Z354⟩,⟨Z1248,(R Z5127 u96 96),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6096 u70 70) u118 118),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3073,(R Z6960 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z544 79),(R Z4330 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1381,(R Z5311 u84 84),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6339,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z7097,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4614 u38 38),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5707,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R Z6692 u110 110),Z2645,Z2645⟩,⟨Z3437,Z7248,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R Z7295 u28 28),(R u1 Z15 1)⟩,⟨(R u79 Z750 79),Z4708,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5747 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2697 u84 84),(R Z6723 u70 70),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z178,Z3737,(R Z7577 u28 28),Z178⟩,⟨(R (R Z996 u24 24) u28 28),(R Z4932 u84 84),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u40 Z1978 40),Z5864,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2958 113),(R Z6885 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4026,(R Z7766 u118 118),(R u65 Z437 65)⟩,⟨Z1297,(R Z5157 u38 38),Z1297,Z1297⟩,⟨(R u108 Z2276 108),Z6170,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3117 108),(R Z6986 u70 70),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4468,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1471,(R Z5543 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R (R Z6485 u28 28) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z7168 u110 110) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z7343,(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4767,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R Z5765 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2750 u118 118),Z6754,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,Z7631,(R u1 Z213 1)⟩,⟨(R u22 Z1084 22),(R Z5013 u36 36),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u40 Z2039 40),Z5985,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z3003 106),(R Z6907 u70 70),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z483 u42 42),Z4100,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1322,(R (R Z5238 u38 38) u84 84),Z1322,Z1322⟩,⟨Z2304,Z6212,Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z7015 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4538 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1502 22),(R Z5604 u96 96),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2547 49),(R Z6556 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3316 u96 96),Z7193,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7421 u118 118),(R u65 Z70 65)⟩,⟨Z864,(R (R Z4850 u38 38) u96 96),Z864,Z864⟩,⟨(R u108 Z1853 108),(R Z5788 u36 36),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2846 127),Z6790,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3832,(R Z7657 u28 28),(R u15 Z320 15)⟩,⟨(R u88 Z1159 88),(R (R Z5063 u36 36) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2113 106),(R (R Z6054 u28 28) u70 70),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3037 63),(R Z6931 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z506,Z4160,Z506,Z506⟩,⟨Z1339,(R (R Z5279 u38 38) u84 84),Z1339,Z1339⟩,⟨Z2358,Z6254,Z2358,Z2358⟩,⟨Z3210,Z7052,Z3210,Z3210⟩⟩,⟨⟨Z683,(R Z4588 u36 36),Z683,Z683⟩,⟨(R u22 Z1520 22),(R Z5662 u96 96),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2606 49),Z6620,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3380,(R Z7230 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,Z7443,(R u65 Z127 65)⟩,⟨Z940,(R Z4873 u38 38),Z940,Z940⟩,⟨Z1901,(R Z5811 u38 38),Z1901,Z1901⟩,⟨Z2912,Z6831,Z2912,Z2912⟩⟩,⟨⟨(R u40 Z368 40),Z3878,Z7694,(R u40 Z368 40)⟩,⟨Z1261,Z5134,Z1261,Z1261⟩,⟨Z2203,Z6106,Z2203,Z2203⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6967 u70 70) u110 110),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4384 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R (R Z5464 u36 36) u38 38),Z1389,Z1389⟩,⟨Z2454,(R Z6404 u28 28),Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R Z7108 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4620 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5713 u36 36) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R Z6700 u110 110),Z2665,Z2665⟩,⟨Z3456,Z7256,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7304,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4720,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5751 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2701 49),(R Z6730 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3746,Z7585,(R Z188 u84 84)⟩,⟨(R u22 Z1032 22),(R Z4970 u38 38),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u40 Z1984 40),Z5886,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2978,(R Z6890 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),Z4048,(R (R Z7792 u110 110) u118 118),(R u65 Z447 65)⟩,⟨Z1307,(R Z5162 u38 38),Z1307,Z1307⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6183,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3126 63),(R Z6991 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4478 u38 38),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1481,(R Z5550 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6491 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z7173,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R Z7351 u118 118),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R Z4780 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1808,(R Z5775 u36 36),Z1808,Z1808⟩,⟨Z2806,(R Z6762 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3795,(R Z7635 u28 28),(R u65 Z238 65)⟩,⟨(R u22 Z1094 22),(R Z5018 u36 36),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z6016 u110 110),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u106 Z3007 106),(R (R Z6913 u70 70) u110 110),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z489 106),Z4116,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1326,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1326,Z1326⟩,⟨Z2319,Z6223,Z2319,Z2319⟩,⟨Z3177,(R (R Z7034 u70 70) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4556 u36 36) u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1508 22),(R Z5612 u36 36),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2551 49),(R Z6564 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,Z7199,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7425 u28 28),(R u1 Z89 1)⟩,⟨Z888,(R (R Z4859 u36 36) u38 38),Z888,Z888⟩,⟨Z1860,(R Z5793 u38 38),Z1860,Z1860⟩,⟨(R u127 Z2852 127),(R Z6816 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R (R Z7665 u28 28) u118 118),(R u79 Z335 79)⟩,⟨Z1181,(R Z5093 u38 38),Z1181,Z1181⟩,⟨Z2135,(R Z6072 u70 70),Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z6936 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4184,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1364 u28 28),(R (R Z5283 u38 38) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2372 u38 38),(R Z6280 u110 110),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3226 u110 110),(R Z7066 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z690,(R Z4604 u38 38),Z690,Z690⟩,⟨Z1545,(R Z5669 u36 36),Z1545,Z1545⟩,⟨(R u113 Z2622 113),(R Z6659 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3413,(R (R Z7236 u28 28) u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3694,(R Z7466 u118 118),Z139⟩,⟨Z961,Z4901,Z961,Z961⟩,⟨Z1918,(R Z5815 u38 38),Z1918,Z1918⟩,⟨(R u49 Z2921 49),(R Z6837 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3882,Z7704,(R (R Z401 u70 70) u104 104)⟩,⟨Z1273,(R (R Z5139 u38 38) u96 96),Z1273,Z1273⟩,⟨(R Z2212 u44 44),Z6126,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),(R (R Z6971 u28 28) u70 70),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z565,Z4408,Z565,Z565⟩,⟨Z1423,(R Z5472 u36 36),Z1423,Z1423⟩,⟨(R (R Z2504 u104 104) u110 110),Z6428,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3252 127),(R (R Z7114 u28 28) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4638,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R (R Z5717 u38 38) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2672 u36 36),Z6708,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3463,Z7262,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,Z7271,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4680,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5723 u38 38) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,(R Z6715 u70 70),Z2684,Z2684⟩⟩,⟨⟨(R Z164 u36 36),Z3703,(R Z7568 u28 28),(R Z164 u36 36)⟩,⟨Z969,Z4916,Z969,Z969⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5828,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6872 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R (R Z7728 u110 110) u118 118),(R u1 Z415 1)⟩,⟨Z1286,(R (R Z5148 u36 36) u38 38),Z1286,Z1286⟩,⟨(R u108 Z2225 108),Z6148,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3110,(R (R (R Z6978 u28 28) u70 70) u110 110),Z3110,Z3110⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4438,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5532 u36 36) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2520 49),Z6448,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3257 127),Z7125,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3559,(R Z7333 u28 28),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R Z4742 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z1756 106),(R (R Z5757 u36 36) u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),Z6745,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3762,(R Z7595 u118 118),(R Z193 u84 84)⟩,⟨(R Z1071 u86 86),Z5001,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,(R Z5947 u118 118),Z2016,Z2016⟩,⟨Z2992,(R (R Z6899 u70 70) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z459,Z4074,(R Z7817 u118 118),Z459⟩,⟨Z1315,Z5189,Z1315,Z1315⟩,⟨(R u108 Z2286 108),Z6191,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u63 Z3140 63),(R Z7000 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4512,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1492,(R Z5556 u38 38),Z1492,Z1492⟩,⟨(R u113 Z2540 113),(R Z6525 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z7180,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7375 u118 118),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4817 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,(R Z5781 u36 36),Z1814,Z1814⟩,⟨(R u63 Z2823 63),(R Z6775 u110 110),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3813,(R Z7643 u28 28),(R u22 Z261 22)⟩,⟨Z1129,(R Z5025 u38 38),Z1129,Z1129⟩,⟨Z2096,(R Z6032 u70 70),Z2096,Z2096⟩,⟨Z3013,(R (R Z6920 u28 28) u70 70),Z3013,Z3013⟩⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,⟨Z1331,(R (R Z5269 u36 36) u84 84),Z1331,Z1331⟩,⟨(R Z2342 u110 110),(R Z6228 u118 118),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,(R Z7041 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R Z4576 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,(R Z5621 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2577 113),(R Z6587 u110 110),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3351,Z7218,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7433 u28 28),(R u1 Z103 1)⟩,⟨(R Z914 u84 84),(R Z4865 u36 36),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1887,(R Z5804 u38 38),Z1887,Z1887⟩,⟨(R u40 Z2865 40),(R Z6821 u28 28),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,(R (R Z7684 u28 28) u110 110),(R u79 Z346 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z5110,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2171 106),(R Z6091 u70 70),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3063 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4238 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,(R Z5307 u84 84),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6301 u28 28),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7081,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z709,(R Z4609 u38 38),Z709,Z709⟩,⟨(R (R Z1552 u86 86) u96 96),Z5694,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2634 113),Z6671,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3433,Z7245,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z7290 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4692,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5731 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2694,(R Z6720 u70 70),Z2694,Z2694⟩⟩,⟨⟨Z172,Z3719,(R (R Z7574 u28 28) u110 110),Z172⟩,⟨Z986,(R (R Z4927 u36 36) u84 84),Z986,Z986⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),Z5857,(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6881 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4013 u38 38),(R Z7732 u118 118),(R u1 Z424 1)⟩,⟨Z1294,(R Z5154 u36 36),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6164 u118 118),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3114 108),(R Z6982 u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z594,Z4456,Z594,Z594⟩,⟨Z1447,(R Z5539 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z6481 u28 28),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),Z7136,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7340 u28 28),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R Z4758 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),(R Z5762 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z6749,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R Z7627 u110 110),(R u1 Z200 1)⟩,⟨(R u22 Z1081 22),(R Z5008 u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2027 u104 104),Z5980,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,(R Z6904 u70 70),Z2998,Z2998⟩⟩,⟨⟨Z480,(R Z4088 u38 38),(R (R Z7849 u110 110) u118 118),Z480⟩,⟨Z1319,(R (R Z5226 u38 38) u84 84),Z1319,Z1319⟩,⟨Z2301,Z6203,Z2301,Z2301⟩,⟨(R u127 Z3154 127),(R Z7008 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z4522 u96 96),Z618,Z618⟩,⟨Z1497,(R Z5587 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2544 49),Z6540,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R Z7190 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R Z7397 u118 118),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4839 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1847,(R Z5785 u36 36),Z1847,Z1847⟩,⟨(R u127 Z2837 127),Z6783,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3829,(R (R Z7650 u28 28) u118 118),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),Z5047,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),(R Z6044 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6924 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4152 u36 36),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1336,(R (R Z5275 u36 36) u84 84),Z1336,Z1336⟩,⟨Z2347,Z6242,Z2347,Z2347⟩,⟨Z3199,Z7045,Z3199,Z3199⟩⟩,⟨⟨Z676,(R Z4582 u36 36),Z676,Z676⟩,⟨(R u22 Z1517 22),(R Z5655 u96 96),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2596 49),Z6599,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z7227 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R Z7440 u110 110),(R u65 Z117 65)⟩,⟨Z925,(R Z4870 u38 38),Z925,Z925⟩,⟨(R Z1896 u38 38),(R Z5808 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2892 88),(R Z6828 u28 28),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u40 Z360 40),Z3873,Z7688,(R u40 Z360 40)⟩,⟨Z1257,(R Z5128 u36 36),Z1257,Z1257⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6099 u70 70),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3082,(R Z6961 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z545 79),(R Z4334 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1382,(R Z5312 u84 84),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6340,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7105 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4616 u38 38),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R (R Z6695 u110 110) u118 118),Z2647,Z2647⟩,⟨Z3439,Z7249,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z7296,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4710,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5748 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2698 u84 84),(R (R Z6727 u70 70) u110 110),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z180,Z3739,Z7578,Z180⟩,⟨Z1023,(R Z4933 u84 84),Z1023,Z1023⟩,⟨(R u40 Z1980 40),Z5865,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2961,(R Z6886 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z4034,Z7767,(R u65 Z440 65)⟩,⟨Z1298,(R Z5159 u38 38),Z1298,Z1298⟩,⟨(R u108 Z2277 108),Z6174,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3119,(R (R Z6988 u70 70) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u108 Z601 108),(R Z4470 u96 96),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1478,(R Z5547 u36 36),Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R (R Z6486 u28 28) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z7170 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z7344,Z35⟩,⟨(R u15 Z768 15),(R (R Z4773 u84 84) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1796,(R Z5766 u36 36),Z1796,Z1796⟩,⟨(R u22 Z2762 22),Z6755,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R Z7632 u118 118),(R u65 Z232 65)⟩,⟨(R u22 Z1085 22),(R Z5015 u36 36),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u40 Z2040 40),Z5988,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3004,(R Z6908 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R Z484 u42 42),Z4102,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1323,(R (R Z5248 u36 36) u84 84),Z1323,Z1323⟩,⟨Z2313,(R Z6218 u110 110),Z2313,Z2313⟩,⟨(R u127 Z3165 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z643,(R Z4546 u96 96),Z643,Z643⟩,⟨Z1503,(R (R Z5608 u36 36) u38 38),Z1503,Z1503⟩,⟨(R u49 Z2548 49),Z6559,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,Z7194,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,Z7422,(R u65 Z71 65)⟩,⟨(R u22 Z875 22),(R Z4855 u96 96),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1854,(R Z5790 u38 38),Z1854,Z1854⟩,⟨(R u127 Z2847 127),(R Z6791 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,(R (R Z7658 u28 28) u118 118),(R u79 Z328 79)⟩,⟨(R u88 Z1161 88),(R (R Z5064 u38 38) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2115 106),(R (R Z6056 u28 28) u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3045 127),(R Z6933 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4168,Z512,Z512⟩,⟨Z1340,(R (R Z5280 u38 38) u84 84),Z1340,Z1340⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨Z3216,(R Z7056 u28 28),Z3216,Z3216⟩⟩,⟨⟨Z686,(R Z4590 u38 38),Z686,Z686⟩,⟨Z1532,(R (R Z5663 u36 36) u38 38),Z1532,Z1532⟩,⟨(R u49 Z2608 49),(R Z6623 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z7232 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z7451 u118 118),(R u65 Z128 65)⟩,⟨Z941,(R Z4874 u38 38),Z941,Z941⟩,⟨Z1906,(R Z5812 u38 38),Z1906,Z1906⟩,⟨(R u49 Z2914 49),Z6833,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3879,(R Z7695 u118 118),(R Z374 u24 24)⟩,⟨Z1262,Z5135,Z1262,Z1262⟩,⟨Z2204,Z6108,Z2204,Z2204⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6968 u70 70),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4388 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R Z5465 u36 36),Z1390,Z1390⟩,⟨(R u40 Z2468 40),Z6405,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3249 127),(R Z7109 u28 28),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4626,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5714 u36 36) u96 96),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2668 u36 36),(R Z6703 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3458,Z7257,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R Z7305 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),Z4728,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z1749 106),(R Z5752 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2706 49),Z6731,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z189,Z3747,(R Z7586 u118 118),Z189⟩,⟨Z1063,Z4974,Z1063,Z1063⟩,⟨Z1989,Z5922,Z1989,Z1989⟩,⟨(R Z2986 u42 42),(R Z6891 u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z4050,(R Z7794 u118 118),(R u65 Z449 65)⟩,⟨Z1308,(R Z5163 u38 38),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6184,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6992 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z605,Z4482,Z605,Z605⟩,⟨Z1482,(R Z5551 u38 38),Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R Z6518 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),(R Z7176 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7352,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),(R Z4782 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1809,(R Z5776 u36 36),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6763,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3797,(R (R Z7639 u28 28) u110 110),(R u65 Z239 65)⟩,⟨(R u22 Z1095 22),(R Z5020 u36 36),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6019,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u106 Z3008 106),(R Z6914 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z491,Z4118,Z491,Z491⟩,⟨Z1327,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1327,Z1327⟩,⟨Z2321,Z6224,Z2321,Z2321⟩,⟨Z3182,(R Z7035 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),(R Z4558 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1509 22),(R Z5613 u36 36),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2569 113),Z6567,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z7200 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7426 u28 28),(R u1 Z91 1)⟩,⟨Z910,(R Z4860 u36 36),Z910,Z910⟩,⟨(R u108 Z1864 108),(R Z5794 u38 38),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2855,Z6817,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7666 u28 28),(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),Z5103,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6079 u70 70),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3056 127),(R Z6937 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4188,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1366 u28 28),(R (R Z5284 u38 38) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6284,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R (R Z3227 u110 110) u118 118),Z7067,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z691,(R Z4605 u38 38),Z691,Z691⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5671 u36 36),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2623 113),(R Z6660 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R Z7237 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3696,(R (R Z7484 u110 110) u118 118),Z141⟩,⟨(R Z964 u84 84),(R Z4904 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R Z5816 u38 38),Z1919,Z1919⟩,⟨(R u49 Z2929 49),Z6838,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z406,Z3883,Z7709,Z406⟩,⟨Z1274,(R Z5140 u96 96),Z1274,Z1274⟩,⟨(R Z2214 u44 44),Z6128,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,(R (R Z6972 u28 28) u70 70),Z3106,Z3106⟩⟩,⟨⟨Z567,Z4420,Z567,Z567⟩,⟨Z1424,(R Z5476 u38 38),Z1424,Z1424⟩,⟨(R u49 Z2509 49),(R Z6436 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R Z7115 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4642,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5719 u38 38) u96 96),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2673 u36 36),(R Z6711 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3465,(R Z7263 u118 118),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7281 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4686,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5724 u38 38) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2685,(R Z6716 u70 70),Z2685,Z2685⟩⟩,⟨⟨(R Z165 u36 36),Z3704,(R Z7569 u28 28),(R Z165 u36 36)⟩,⟨Z973,Z4917,Z973,Z973⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),Z5853,(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨(R u113 Z2946 113),(R Z6878 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4006 u96 96),(R Z7729 u110 110),(R u1 Z420 1)⟩,⟨Z1287,(R Z5149 u36 36),Z1287,Z1287⟩,⟨Z2241,(R Z6156 u110 110),Z2241,Z2241⟩,⟨(R u108 Z3111 108),(R (R Z6979 u28 28) u70 70),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4446,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1443 u96 96),(R (R Z5533 u38 38) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2524 49),(R Z6464 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R Z7126 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3560,(R Z7334 u28 28),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),Z4747,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1761,(R (R Z5758 u36 36) u38 38),Z1761,Z1761⟩,⟨Z2724,(R Z6746 u118 118),Z2724,Z2724⟩⟩,⟨⟨Z194,Z3763,Z7596,Z194⟩,⟨(R Z1072 u86 86),(R (R Z5002 u36 36) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,Z5960,Z2019,Z2019⟩,⟨(R u106 Z2994 106),(R Z6900 u70 70),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z460,(R Z4078 u96 96),(R (R Z7838 u110 110) u118 118),Z460⟩,⟨Z1316,(R (R Z5212 u36 36) u84 84),Z1316,Z1316⟩,⟨(R u108 Z2293 108),Z6195,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3151 127),(R Z7001 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4514 u36 36) u96 96),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1494,(R Z5557 u38 38),Z1494,Z1494⟩,⟨Z2541,(R Z6526 u118 118),Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z7184 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7392 u110 110),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4827 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,(R Z5782 u36 36),Z1815,Z1815⟩,⟨(R u63 Z2826 63),(R Z6777 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3820,(R Z7644 u28 28),(R Z269 u38 38)⟩,⟨Z1141,(R Z5026 u38 38),Z1141,Z1141⟩,⟨Z2102,(R Z6035 u70 70),Z2102,Z2102⟩,⟨Z3018,(R Z6921 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u106 Z500 106),Z4142,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1332,(R (R Z5272 u36 36) u84 84),Z1332,Z1332⟩,⟨(R Z2343 u110 110),Z6230,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,Z7042,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),(R Z4577 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1514 22),Z5647,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2593 u118 118),(R Z6588 u110 110),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3352,Z7219,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,Z7434,(R u1 Z104 1)⟩,⟨(R Z915 u86 86),(R Z4866 u36 36),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1892 u38 38),(R Z5805 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2871 40),(R (R Z6825 u28 28) u110 110),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z349,Z3864,(R (R Z7685 u28 28) u118 118),Z349⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5111,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2172 106),(R Z6092 u70 70),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3068,(R Z6945 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z539 79),(R Z4242 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1376,(R Z5308 u84 84),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6304 u28 28),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7095 u28 28),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4610 u38 38),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5697,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6672,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z7246 u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,Z7291,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4696,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5738 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u84 84),(R Z6721 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z174,Z3722,(R Z7575 u28 28),Z174⟩,⟨(R (R Z991 u24 24) u28 28),(R (R Z4928 u38 38) u84 84),(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R (R (R (R Z1976 u70 70) u104 104) u110 110) u118 118),Z5858,(R (R (R (R Z1976 u70 70) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u70 70) u104 104) u110 110) u118 118)⟩,⟨(R u113 Z2955 113),(R Z6883 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4015 u38 38),(R Z7739 u118 118),(R u1 Z426 1)⟩,⟨Z1295,(R Z5155 u36 36),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6167,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3115,(R Z6983 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u108 Z595 108),Z4462,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1452,(R Z5541 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z6482 u28 28),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R Z7143 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R Z7341 u28 28) u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),(R Z4759 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1787 u36 36),(R Z5763 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6752 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3769,(R (R Z7628 u110 110) u118 118),(R u1 Z201 1)⟩,⟨(R u22 Z1082 22),(R Z5009 u96 96),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2028 u104 104),(R Z5981 u28 28),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u106 Z3001 106),(R (R Z6905 u28 28) u70 70),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4090,(R (R Z7851 u110 110) u118 118),(R Z481 u42 42)⟩,⟨Z1320,(R Z5232 u84 84),Z1320,Z1320⟩,⟨Z2302,Z6204,Z2302,Z2302⟩,⟨(R u127 Z3162 127),(R Z7013 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4530 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R (R Z5599 u38 38) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2545 49),Z6548,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3296 127),Z7191,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R Z7411 u28 28),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4848,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,(R Z5786 u36 36),Z1848,Z1848⟩,⟨(R u127 Z2840 127),Z6784,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3830,(R Z7651 u28 28),(R u15 Z315 15)⟩,⟨(R u88 Z1156 88),Z5050,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),(R Z6049 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6929 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4153 u38 38),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1337,(R (R Z5276 u36 36) u84 84),Z1337,Z1337⟩,⟨Z2351,(R Z6246 u28 28),Z2351,Z2351⟩,⟨Z3200,Z7050,Z3200,Z3200⟩⟩,⟨⟨Z678,(R Z4584 u36 36),Z678,Z678⟩,⟨(R u22 Z1518 22),(R Z5659 u96 96),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2597 49),Z6608,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R Z7228 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,Z7441,(R u65 Z118 65)⟩,⟨Z926,(R Z4871 u38 38),Z926,Z926⟩,⟨Z1899,(R Z5809 u38 38),Z1899,Z1899⟩,⟨(R u88 Z2903 88),Z6829,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z364,Z3874,Z7689,Z364⟩,⟨Z1259,(R Z5129 u38 38),Z1259,Z1259⟩,⟨(R (R u106 Z2187 106) u110 110),Z6103,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6962 u70 70),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4368,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1387,(R Z5422 u38 38),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6343 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),Z7106,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4617 u38 38),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5709 u36 36) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2656,(R (R Z6696 u110 110) u118 118),Z2656,Z2656⟩,⟨Z3449,Z7254,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z7297,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4716,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5749 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2699 u84 84),(R Z6728 u70 70),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z182,Z3741,Z7579,Z182⟩,⟨(R u22 Z1025 22),(R Z4934 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u40 Z1981 40),Z5870,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2965,(R Z6888 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z4038,(R Z7768 u118 118),(R u65 Z441 65)⟩,⟨Z1305,(R Z5160 u38 38),Z1305,Z1305⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6175,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3124,(R Z6989 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z602,(R Z4474 u36 36),Z602,Z602⟩,⟨Z1479,(R Z5548 u36 36),Z1479,Z1479⟩,⟨(R u113 Z2532 113),(R (R Z6487 u28 28) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z7171,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R Z7349 u110 110),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R (R Z4774 u36 36) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1797,(R Z5767 u36 36),Z1797,Z1797⟩,⟨(R u22 Z2768 22),Z6756,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7633 u28 28),(R u65 Z233 65)⟩,⟨(R u22 Z1086 22),(R Z5016 u36 36),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u40 Z2050 40),Z6000,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3005 106),(R Z6909 u70 70),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z485 u42 42),Z4104,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1324,(R (R Z5249 u38 38) u84 84),Z1324,Z1324⟩,⟨Z2314,(R Z6219 u110 110),Z2314,Z2314⟩,⟨(R u127 Z3166 127),(R (R Z7031 u70 70) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4550 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R Z5609 u36 36),Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6560,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,Z7196,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3637,(R Z7423 u28 28),(R Z87 u70 70)⟩,⟨(R u22 Z876 22),(R Z4857 u96 96),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u108 Z1858 108),(R Z5791 u38 38),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2849 127),(R Z6806 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,(R Z7659 u28 28),(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),(R Z5070 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2116 106),(R Z6058 u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3049 127),(R (R Z6934 u28 28) u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4172,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1341,(R (R Z5281 u38 38) u84 84),Z1341,Z1341⟩,⟨(R (R Z2369 u38 38) u42 42),Z6264,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),Z7057,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z688,(R Z4598 u38 38),Z688,Z688⟩,⟨Z1533,(R Z5664 u36 36),Z1533,Z1533⟩,⟨(R u49 Z2610 49),(R Z6624 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R (R Z7234 u28 28) u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,Z7458,(R u65 Z129 65)⟩,⟨Z943,(R Z4875 u38 38),Z943,Z943⟩,⟨Z1911,(R Z5813 u38 38),Z1911,Z1911⟩,⟨(R u49 Z2917 49),(R Z6835 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3880,Z7696,(R u88 Z385 88)⟩,⟨Z1264,Z5137,Z1264,Z1264⟩,⟨(R Z2210 u44 44),Z6112,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3099,(R (R Z6969 u70 70) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),Z4404,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,(R Z5469 u36 36),Z1392,Z1392⟩,⟨(R u40 Z2469 40),Z6407,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3250 127),(R Z7110 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4630,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5715 u36 36) u96 96),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2670 u36 36),(R Z6704 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3460,Z7259,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R Z7320 u28 28),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z4732,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z1752 106),(R (R Z5753 u36 36) u38 38),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2707 49),(R Z6736 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3756,Z7587,(R Z190 u84 84)⟩,⟨Z1064,Z4975,Z1064,Z1064⟩,⟨Z1990,Z5930,Z1990,Z1990⟩,⟨(R Z2989 u42 42),(R Z6892 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R Z7796 u118 118),(R u65 Z450 65)⟩,⟨(R Z1310 u28 28),(R Z5164 u38 38),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z6186 u28 28),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6993 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4490,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1483,(R Z5553 u38 38),Z1483,Z1483⟩,⟨(R u113 Z2536 113),(R Z6519 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),Z7177,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7359,(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R Z4783 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1810,(R Z5778 u36 36),Z1810,Z1810⟩,⟨(R u63 Z2815 63),Z6764,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z244 u70 70),Z3799,(R Z7640 u28 28),(R Z244 u70 70)⟩,⟨(R u22 Z1096 22),(R Z5021 u38 38),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z6020,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z3009,(R (R Z6915 u70 70) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z492 106),Z4120,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1328,(R (R Z5265 u84 84) u96 96),Z1328,Z1328⟩,⟨Z2338,(R Z6225 u118 118),Z2338,Z2338⟩,⟨Z3183,(R (R Z7036 u70 70) u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z656 79),(R Z4568 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5616 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6568,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z7201,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R (R Z7430 u28 28) u110 110),(R u1 Z92 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4862 u36 36),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z1867 u104 104),(R Z5795 u38 38),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2859,(R Z6818 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R Z7677 u28 28),(R u79 Z341 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5104 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6080 u70 70),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6938 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4214 u36 36) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1369,(R Z5290 u84 84),Z1369,Z1369⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6286 u118 118),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7070 u28 28),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z694,(R Z4606 u38 38),Z694,Z694⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5676 u38 38),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),Z6664,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z7239,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3697,(R Z7486 u118 118),Z146⟩,⟨(R Z965 u84 84),(R Z4910 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1920,Z5824,Z1920,Z1920⟩,⟨(R u49 Z2930 49),(R Z6846 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R Z7710 u118 118),(R u1 Z408 1)⟩,⟨Z1282,(R Z5144 u96 96),Z1282,Z1282⟩,⟨(R u108 Z2217 108),Z6132,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),(R (R Z6973 u28 28) u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z576,Z4422,Z576,Z576⟩,⟨Z1430,Z5495,Z1430,Z1430⟩,⟨(R u49 Z2514 49),Z6437,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z7116 u28 28) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4648,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1659,(R (R Z5720 u38 38) u96 96),Z1659,Z1659⟩,⟨Z2678,(R Z6712 u118 118),Z2678,Z2678⟩,⟨Z3467,Z7264,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R Z7287 u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),Z4688,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5726 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2687,(R Z6718 u70 70),Z2687,Z2687⟩⟩,⟨⟨(R Z166 u36 36),Z3706,(R Z7570 u28 28),(R Z166 u36 36)⟩,⟨Z974,Z4920,Z974,Z974⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5855,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R (R Z6879 u110 110) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4009 u36 36),(R Z7730 u118 118),(R u1 Z421 1)⟩,⟨Z1288,(R Z5152 u36 36),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6160,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3112,(R (R (R Z6980 u28 28) u70 70) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4450,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5534 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2525 113),(R Z6472 u28 28),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z7127,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,(R Z7335 u28 28),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R Z4751 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R (R Z5759 u36 36) u38 38),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6747,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R Z7603 u118 118),(R u1 Z195 1)⟩,⟨(R Z1074 u86 86),(R (R Z5003 u38 38) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),Z5963,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2995,(R Z6901 u70 70),Z2995,Z2995⟩⟩,⟨⟨Z465,(R Z4082 u36 36),(R Z7840 u118 118),Z465⟩,⟨Z1317,(R (R Z5213 u38 38) u84 84),Z1317,Z1317⟩,⟨Z2295,Z6198,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z7006 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4518 u38 38) u96 96),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1495,(R Z5558 u38 38),Z1495,Z1495⟩,⟨(R u49 Z2542 49),(R Z6527 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7186 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R (R Z7393 u110 110) u118 118),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4828 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R Z5783 u36 36),Z1817,Z1817⟩,⟨Z2829,(R Z6781 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z300,Z3823,(R Z7646 u28 28),Z300⟩,⟨Z1148,(R Z5027 u38 38),Z1148,Z1148⟩,⟨(R Z2104 u42 42),(R Z6036 u70 70),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6922 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4144,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1334,(R (R Z5273 u36 36) u84 84),Z1334,Z1334⟩,⟨(R Z2344 u110 110),Z6231,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,Z7043,Z3196,Z3196⟩⟩,⟨⟨Z669,(R Z4578 u36 36),Z669,Z669⟩,⟨(R u22 Z1515 22),(R (R Z5653 u36 36) u96 96),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2594,Z6592,Z2594,Z2594⟩,⟨Z3353,(R Z7225 u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,Z7435,(R u65 Z115 65)⟩,⟨Z917,(R Z4867 u36 36),Z917,Z917⟩,⟨(R Z1893 u38 38),(R Z5806 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2873 40),(R Z6826 u28 28),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z353,Z3866,(R Z7686 u28 28),Z353⟩,⟨Z1235,Z5114,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z6095 u70 70) u118 118),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3071,(R (R Z6959 u28 28) u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),(R Z4246 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1377,(R Z5310 u84 84),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6306,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z7096,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4611 u38 38),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5704,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6691 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,Z7247,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R Z7292 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z4704,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R Z5739 u96 96),Z1712,Z1712⟩,⟨(R Z2696 u84 84),(R Z6722 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z176,Z3735,(R (R Z7576 u28 28) u118 118),Z176⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4929 u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z1977,Z5859,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R Z6884 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4018,(R Z7746 u118 118),(R u65 Z434 65)⟩,⟨Z1296,(R Z5156 u36 36),Z1296,Z1296⟩,⟨(R u108 Z2273 108),Z6168,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3116 108),(R Z6984 u70 70),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z599,Z4466,Z599,Z599⟩,⟨Z1470,(R (R Z5542 u36 36) u38 38),Z1470,Z1470⟩,⟨(R u113 Z2529 113),(R Z6484 u28 28),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R Z7161 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R Z7342 u28 28),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4764,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R Z5764 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),Z6753,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3771,(R Z7630 u118 118),(R u1 Z206 1)⟩,⟨(R u22 Z1083 22),(R (R Z5012 u36 36) u38 38),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u40 Z2038 40),(R Z5984 u28 28),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3002,(R Z6906 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R Z482 u42 42),Z4098,(R Z7852 u118 118),(R Z482 u42 42)⟩,⟨Z1321,(R (R Z5237 u36 36) u84 84),Z1321,Z1321⟩,⟨Z2303,Z6210,Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4534 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R Z5600 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R Z6555 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),Z7192,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7412,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4849 u36 36) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1852 108),(R Z5787 u36 36),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z2841 127),Z6785,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3831,(R Z7652 u28 28),(R u15 Z318 15)⟩,⟨(R u88 Z1158 88),Z5053,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),(R Z6052 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3030 63),(R (R Z6930 u70 70) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4155 u38 38),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1338,(R (R Z5277 u38 38) u84 84),Z1338,Z1338⟩,⟨Z2352,Z6250,Z2352,Z2352⟩,⟨Z3201,(R Z7051 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z682,(R Z4586 u36 36),Z682,Z682⟩,⟨Z1519,(R Z5660 u96 96),Z1519,Z1519⟩,⟨(R u49 Z2598 49),(R Z6616 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z7229 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7442 u118 118),(R u65 Z126 65)⟩,⟨Z937,(R Z4872 u38 38),Z937,Z937⟩,⟨Z1900,(R Z5810 u38 38),Z1900,Z1900⟩,⟨(R (R Z2906 u104 104) u118 118),Z6830,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u40 Z366 40),Z3875,(R Z7693 u110 110),(R u40 Z366 40)⟩,⟨Z1260,Z5130,Z1260,Z1260⟩,⟨Z2189,Z6104,Z2189,Z2189⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6963 u70 70),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4370,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,Z5430,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6344 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7107 u28 28),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4618 u38 38),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5712 u36 36) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2662,(R Z6699 u110 110),Z2662,Z2662⟩,⟨Z3452,(R Z7255 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,Z7298,(R u65 Z20 65)⟩,⟨(R u79 Z753 79),Z4718,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5750 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2700,(R (R Z6729 u70 70) u118 118),Z2700,Z2700⟩⟩,⟨⟨Z185,Z3745,(R Z7584 u110 110),Z185⟩,⟨(R u22 Z1031 22),(R Z4969 u36 36),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u40 Z1983 40),Z5882,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2966,(R (R Z6889 u28 28) u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),Z4042,(R Z7774 u118 118),(R u65 Z446 65)⟩,⟨Z1306,(R Z5161 u38 38),Z1306,Z1306⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6176,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3125 63),(R (R Z6990 u70 70) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z603,(R Z4476 u36 36),Z603,Z603⟩,⟨Z1480,(R Z5549 u36 36),Z1480,Z1480⟩,⟨(R u113 Z2533 113),(R (R Z6488 u28 28) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R Z7172 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7350,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R (R Z4775 u38 38) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1798,(R Z5774 u36 36),Z1798,Z1798⟩,⟨(R Z2774 u38 38),(R Z6760 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R Z7634 u28 28),(R u65 Z237 65)⟩,⟨(R u22 Z1093 22),(R Z5017 u36 36),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z6008,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3006,(R Z6911 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z488,Z4106,Z488,Z488⟩,⟨Z1325,(R Z5256 u84 84),Z1325,Z1325⟩,⟨Z2318,(R Z6220 u110 110),Z2318,Z2318⟩,⟨Z3175,(R (R (R Z7032 u70 70) u110 110) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4554 u36 36) u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1505 22),(R Z5611 u36 36),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2550 49),(R Z6563 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z7198 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R Z7424 u28 28),Z88⟩,⟨(R u22 Z877 22),(R Z4858 u96 96),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u108 Z1859 108),(R Z5792 u38 38),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2850 127),Z6807,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,(R Z7664 u28 28),(R u79 Z334 79)⟩,⟨Z1171,(R Z5071 u84 84),Z1171,Z1171⟩,⟨Z2121,(R Z6063 u70 70),Z2121,Z2121⟩,⟨(R u127 Z3050 127),(R Z6935 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4176,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1356,(R (R Z5282 u38 38) u84 84),Z1356,Z1356⟩,⟨(R (R Z2370 u38 38) u42 42),Z6272,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3225 u118 118),Z7065,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z689,(R Z4600 u38 38),Z689,Z689⟩,⟨Z1536,(R Z5668 u36 36),Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z6628,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,(R Z7235 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,(R Z7459 u118 118),(R u65 Z130 65)⟩,⟨Z960,Z4878,Z960,Z960⟩,⟨Z1912,(R Z5814 u38 38),Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z6836,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z396 88),Z3881,(R Z7703 u118 118),(R u88 Z396 88)⟩,⟨Z1265,(R (R Z5138 u36 36) u96 96),Z1265,Z1265⟩,⟨(R Z2211 u44 44),Z6120,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3101,(R Z6970 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z562,Z4406,Z562,Z562⟩,⟨Z1393,(R Z5470 u36 36),Z1393,Z1393⟩,⟨(R Z2477 u44 44),Z6420,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),(R Z7112 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4634,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1629 u28 28),(R (R Z5716 u36 36) u96 96),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2671 u36 36),Z6707,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3462,(R Z7261 u110 110),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,Z7331,(R u65 Z24 65)⟩,⟨Z758,Z4733,Z758,Z758⟩,⟨(R u106 Z1753 106),(R (R Z5755 u36 36) u38 38),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2712 49),Z6737,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R Z7593 u110 110),(R Z191 u84 84)⟩,⟨Z1065,Z4978,Z1065,Z1065⟩,⟨Z2003,(R Z5938 u110 110),Z2003,Z2003⟩,⟨(R Z2990 u42 42),(R Z6893 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4068,(R (R Z7813 u110 110) u118 118),(R u65 Z452 65)⟩,⟨(R Z1311 u28 28),Z5166,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6188 u28 28),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3138 63),(R Z6998 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4498,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1490,(R Z5554 u38 38),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R Z6520 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z7178,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7360 u118 118),(R u1 Z41 1)⟩,⟨(R Z810 u96 96),(R Z4815 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1812,(R Z5779 u36 36),Z1812,Z1812⟩,⟨(R u63 Z2820 63),(R Z6767 u28 28),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u22 Z250 22),Z3800,(R (R Z7641 u28 28) u118 118),(R u22 Z250 22)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5023 u38 38),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2083,(R Z6023 u118 118),Z2083,Z2083⟩,⟨(R u106 Z3010 106),(R Z6916 u70 70),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4136,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1329,(R (R Z5266 u84 84) u96 96),Z1329,Z1329⟩,⟨Z2339,(R Z6226 u118 118),Z2339,Z2339⟩,⟨Z3188,Z7038,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z657 79),(R Z4572 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1511 22),(R Z5617 u38 38),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2571 113),Z6572,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3326,(R Z7215 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7431 u28 28),(R u1 Z100 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4863 u36 36),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1871,(R Z5802 u38 38),Z1871,Z1871⟩,⟨Z2860,(R Z6819 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R (R Z7682 u28 28) u110 110),(R u79 Z343 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5105 u36 36),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6087 u70 70) u110 110),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3061 127),(R (R Z6942 u70 70) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4218 u38 38) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1370,(R Z5304 u84 84),Z1370,Z1370⟩,⟨Z2401,(R Z6287 u118 118),Z2401,Z2401⟩,⟨(R (R Z3229 u110 110) u118 118),Z7071,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z695,(R Z4607 u38 38),Z695,Z695⟩,⟨(R Z1549 u96 96),(R Z5679 u38 38),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2632 113),(R Z6667 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z7240,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z158,Z3699,(R Z7488 u118 118),Z158⟩,⟨(R Z966 u84 84),(R Z4911 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,Z5826,Z1922,Z1922⟩,⟨(R u49 Z2932 49),(R Z6854 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,Z7711,(R u1 Z411 1)⟩,⟨Z1283,(R Z5145 u96 96),Z1283,Z1283⟩,⟨(R u108 Z2223 108),Z6136,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3108,(R (R Z6974 u28 28) u70 70),Z3108,Z3108⟩⟩,⟨⟨(R Z586 u28 28),(R Z4426 u96 96),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1436,(R Z5521 u96 96),Z1436,Z1436⟩,⟨(R u49 Z2515 49),Z6440,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R Z7117 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4674,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5721 u38 38) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2679,(R Z6713 u70 70),Z2679,Z2679⟩,⟨Z3488,Z7269,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34003 ok34003)
