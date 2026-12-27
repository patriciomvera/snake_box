import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 882806689282687032) (lf 57349)) (node (lf 57728185999399) (lf 13825065000) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026216531) (lf 909832137216704520) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 7231790284410349322248) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 927831143100301328) (lf 9002984000946279481426) (lf 11476787339)) (node (lf 1089973376418857106) (lf 16643981356) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354476007638) (lf 891794096455729172) (lf 136354476007638) (lf 136354476007638)) (node (lf 9187586568371679461560) (lf 828753594659684364) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1237139) (lf 79168327221264) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 1080983764853276724) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 122607492759602) (lf 1990885) (lf 1990885)) (node (lf 17249050865) (lf 6567806583544469602324) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 117658213859356) (lf 221199) (lf 221199)) (node (lf 50033081294923) (lf 131956428636256) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960523) (lf 1004421477716131914) (lf 7449960523) (lf 7449960523)) (node (lf 3522863) (lf 8560118003799113007142) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3342691) (lf 972878681830260792) (lf 1597579)) (node (lf 129205167022219) (lf 119852807913512) (lf 129205167022219) (lf 129205167022219)) (node (lf 48933972369429) (lf 105014500835340) (lf 48933972369429) (lf 48933972369429)) (node (lf 138554908754148) (lf 9002776794681489833992) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 1597484) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 1008926169741606956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817037) (lf 122605479493652) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250171) (lf 97862709297164) (lf 16846250171) (lf 16846250171))) (node (node (lf 14563942549) (lf 864770298930003984) (lf 14563942549) (lf 14563942549)) (node (lf 1564859) (lf 105565599039546) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 122607895412792) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 7453313349478921994260) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 1116978477548601372) (lf 1564823) (lf 1564823)) (node (lf 8634058124478226456770) (lf 8265123241897275113548) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 1044957723190165586) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473723) (lf 9002812842170206535722) (lf 3473723) (lf 3473723)))) (node (node (node (lf 107762072748165) (lf 3457393) (lf 945863681135755332) (lf 107762072748165)) (node (lf 11745452199) (lf 837765192095219756) (lf 11745452199) (lf 11745452199)) (node (lf 64327135043605) (lf 111063492804620) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 8560172030501967134728) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784712) (lf 1008906383028650038) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 102260219002932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995575837) (lf 105014501408806) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007735) (lf 107759387836428) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 1008885487811330064) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 8265060184905422045248) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 107758515617860) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 9002902902068126203924) (lf 3490065) (lf 3490065))) (node (node (lf 1843361) (lf 117653515894824) (lf 1843361) (lf 1843361)) (node (lf 13758980293) (lf 1008926169741606996) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 127556167467100) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 1044928579286925354) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 9003056051943247773766) (lf 11208417415)) (node (lf 131954281660560) (lf 1116992771199516716) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 7248535564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456473) (lf 74774039199752) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161207443) (lf 1135020366734786638) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 112155823800372) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450695256) (lf 1044940128319766570) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023647) (lf 118753430536204) (lf 2023647) (lf 2023647))) (node (node (lf 18143888187405) (lf 837755296490618908) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 1004421477447696454) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178789) (lf 1098959680724238356) (lf 3178789) (lf 3178789))) (node (node (lf 56628003282983) (lf 12214255656) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893214353) (lf 74773166129160) (lf 13893214353) (lf 13893214353)) (node (lf 7852679251) (lf 134155384815724) (lf 7852679251) (lf 7852679251)) (node (lf 3539279) (lf 7748542335944778924082) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8560181064089500958776) (lf 155655)) (node (lf 7046766601) (lf 15033172008) (lf 7046766601) (lf 7046766601)) (node (lf 102158438002440724053245970) (lf 105012488011784) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 666607517815701512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624500363) (lf 105564055535656) (lf 1044950569519480914) (lf 13624500363)) (node (lf 3557187605) (lf 981896874993221676) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357961242) (lf 945837291984273428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 1044926379994693644) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 1116971880478507024) (lf 12282159251) (lf 12282159251)) (node (lf 16980123805) (lf 1135039055815114804) (lf 16980123805) (lf 16980123805)) (node (lf 1990887) (lf 882806688410271800) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 9002776801278559600660) (lf 17249018081) (lf 17249018081))) (node (node (lf 778255) (lf 136349911810076) (lf 778255) (lf 778255)) (node (lf 99740291233317385855918146) (lf 138554572243056) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 1044946171204460618) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 7748515307749944885286) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1098979471933538360) (lf 1409359877)) (node (lf 1053944578863022218) (lf 138546787287080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158341) (lf 122606955347980) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 7231952413996934955016) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 123156241842220) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 11677368366) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 1004400584578973734) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084845) (lf 909828284765110284) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416458889) (lf 117657408552976) (lf 12416458889) (lf 12416458889)) (node (lf 1441187619047669792) (lf 138550948364346) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 827461) (lf 891820491177246788) (lf 827461) (lf 827461)) (node (lf 3457287) (lf 8560117993903508357140) (lf 3457287) (lf 3457287))) (node (node (lf 2214830097) (lf 8265123215508996046876) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 9298276018015710412876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623227781164) (lf 1099000918718709842) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375425) (lf 828755796099006506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3539315) (lf 9002983993249698086980) (lf 2617319431)) (node (lf 16040452263) (lf 105557411659820) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 115455096930316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926621122665) (lf 891787500258377736) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187977) (lf 1008908582051905594) (lf 1187977) (lf 1187977)) (node (lf 66524279136309) (lf 918839882200645684) (lf 66524279136309) (lf 66524279136309)) (node (lf 105180088500219139439820828) (lf 1099000915765919782) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 909407) (lf 108858899480588) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 8265105194513416765456) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 13690896460) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1044957722250641476) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 9002920916466635718676) (lf 3227925) (lf 3227925))) (node (node (lf 1400995) (lf 136347495268392) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 1135030259721961556) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 7248535644) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260743) (lf 7305739413381651562546) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3416479) (lf 945866979670638666) (lf 1122313)) (node (lf 32439284441139) (lf 918839882200645676) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777753) (lf 134155384815628) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 1098953083654602760) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 85771570872336) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 1135019264605519924) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12987084341976450662432) (lf 1004403883919212594) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 127550328897548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875818004) (lf 85767544537116) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027664488512300269574) (lf 16107044948) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 1044943978019749958) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 6789167522324991524902) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912192706764806) (lf 1080963973643681832) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16175079629) (lf 860278797419986952) (lf 16175079629) (lf 16175079629)) (node (lf 8255332435) (lf 828737101985054728) (lf 8255332435) (lf 8255332435)) (node (lf 3342675) (lf 972875382221635634) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 909828287046959160) (lf 1138821)) (node (lf 32438747504683) (lf 112155823800360) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970954113218) (lf 1044957718224109576) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434528969722038816768052) (lf 6272640657369000624136) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 42334217707533) (lf 123156241842216) (lf 1098997064119582808) (lf 42334217707533)) (node (lf 7852204085) (lf 981897974504865836) (lf 7852204085) (lf 7852204085)) (node (lf 138003407855771) (lf 1004421474092253204) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 882798990016725004) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659209) (lf 918813493921480720) (lf 10134659209) (lf 10134659209)) (node (lf 138551351525532) (lf 112162400469046) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990819) (lf 1004418177973239864) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 7748434233061047418900) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 7896125283639350624284) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 981896874993287244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722712141) (lf 122609103372362) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424567) (lf 9002956955159259398182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3244397) (lf 7969903274725300846660) (lf 106501)) (node (lf 59926403964941) (lf 1080987063388209192) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672078421) (lf 105015708942348) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130791) (lf 7969822176946659196936) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 11678277678) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 918829987132964910) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1004410480183771174) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 1044936275599491084) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 828750302433935496) (lf 138548129792016) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1581241) (lf 113262583201856) (lf 1581241) (lf 1581241)) (node (lf 134155989721284) (lf 909834883244310596) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326217) (lf 7748515297854340235284) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 3490021416) (lf 6509830161) (lf 6509830161)) (node (lf 42336231399437) (lf 1135020364117213262) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1044953873624399960) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 891806191956049962) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 1044942872938086468) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 5637570604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 122610042732556) (lf 135804250415315) (lf 135804250415315)) (node (lf 66527500640313) (lf 909801898767892488) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422724115) (lf 927847087293972544) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 13825065012) (lf 35737953542185) (lf 35737953542185)) (node (lf 778331) (lf 882798991828877354) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1044946171204288524) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 85765396955164) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 131955086458956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 1098986074036666436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 945837292856688660) (lf 3375389) (lf 3375389))) (node (node (lf 3557138437) (lf 100059182432296) (lf 3557138437) (lf 3557138437)) (node (lf 16040714439) (lf 9298167937122211463254) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 127556167499880) (lf 16175194345) (lf 16175194345)) (node (lf 3195211) (lf 8560118010396182773810) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188972292932182022) (lf 3383707) (lf 1044946171204436042) (lf 1188972292932182022)) (node (lf 63225878470707) (lf 1116998268757737516) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769429) (lf 765693306889125908) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 909808493555515404) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 83418980840616371454885892) (lf 79167790317584) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824091) (lf 1080977167783411764) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 1004411580500721714) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 1099005860212703244) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361557) (lf 1134992876326256668) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 123159664394326) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 122608834936902) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309863) (lf 7231925408891845099558) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981531652258) (lf 1008908577555300392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131956429406412) (lf 860285394489851912) (lf 131956429406412) (lf 131956429406412)) (node (lf 16846332147) (lf 74772964802568) (lf 16846332147) (lf 16846332147)) (node (lf 3178841) (lf 9003056040948131495986) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 8560235107285029503032) (lf 1204359)) (node (lf 10994736881380318601226) (lf 1080976068271767592) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8929206034056095482002) (lf 1098953083654496264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 747672312182259720) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000834017453136196747268) (lf 100066497314860) (lf 1099005860212703324) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 136347495596076) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 1044916484390510612) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 1044928579017981964) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563860617) (lf 1008885487811067920) (lf 14563860617) (lf 14563860617)) (node (lf 516155) (lf 136351656640566) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 101161445851192) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 801722104780570644) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 7896134290838605381660) (lf 1269903) (lf 1269903)) (node (lf 129207314784459) (lf 1135019264605585484) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 115455097012306) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211577) (lf 1044926380263669798) (lf 3211577) (lf 3211577)))) (node (node (node (lf 565253) (lf 3285391) (lf 9002920942854914785348) (lf 565253)) (node (lf 61026049810471) (lf 1135039055815114792) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610133) (lf 122608700391436) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 9002839845076273135624) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 123156241842228) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 963870381587218484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 91265841201190) (lf 68725987057741) (lf 68725987057741)) (node (lf 140754468946164) (lf 945863679390810124) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 972878685320429704) (lf 9150503874056812068880) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 882786898073387028) (lf 3326221) (lf 3326221))) (node (node (lf 12953329821) (lf 360488) (lf 12953329821) (lf 12953329821)) (node (lf 59929625468997) (lf 981902372551442516) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 122610042896472) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 8560262121186212380714) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 972886378411655238) (lf 11208302727)) (node (lf 16174817425) (lf 864791188308672556) (lf 16174817425) (lf 16174817425)) (node (lf 118211661586583) (lf 127556167467020) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 9002956938666584981512) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242388008) (lf 15033172020) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1827035) (lf 1004418177033715754) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 115454895603724) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 1008892084880736284) (lf 14698373275) (lf 14698373275)) (node (lf 112163408068740) (lf 117661569302606) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642281) (lf 909835982755938374) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 972858890620960788) (lf 3522845) (lf 3522845))) (node (node (lf 1315106070263562244) (lf 5637570600) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 131405532717199) (lf 122606687084582) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974505) (lf 1099005860212703327) (lf 1974505) (lf 1974505)) (node (lf 3342667) (lf 9002893911361545863218) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 3539327) (lf 9003056054142271029322) (lf 1138699)) (node (lf 133603213631667) (lf 14362001452) (lf 133603213631667) (lf 133603213631667)) (node (lf 136904298930391) (lf 1004403881905946644) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 1044916484389896204) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85771907383428) (lf 918813493921382416) (lf 85771907383428) (lf 85771907383428)) (node (lf 16845856923) (lf 123151745450036) (lf 16845856923) (lf 16845856923)) (node (lf 942187) (lf 122607492628530) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 7231871355800711905300) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 8265006121918684200988) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 123159932829786) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 945866978798223434) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 7231952430489609371686) (lf 3326251) (lf 3326251))) (node (node (lf 3825541159) (lf 918839882200645672) (lf 3825541159) (lf 3825541159)) (node (lf 131956429406352) (lf 882780300131205128) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577880243) (lf 6124985639985762959368) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 7748515317645549535288) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3277149) (lf 9002893914660080746552) (lf 90117)) (node (lf 57727112241161) (lf 688168) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618214931) (lf 909801897895477256) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306159701) (lf 7305577260705321746440) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624270987) (lf 89620667007004) (lf 1044950569250947154) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 16912449580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 1004411578487455764) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 891803990382395404) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237127) (lf 9664036880) (lf 1237127) (lf 1237127)) (node (lf 12953542813) (lf 1135026961187029044) (lf 12953542813) (lf 12953542813)) (node (lf 1876163) (lf 1099000916571226162) (lf 1876163) (lf 1876163)) (node (lf 17249050849) (lf 6789167512429386874900) (lf 17249050849) (lf 17249050849))) (node (node (lf 778267) (lf 119857237147676) (lf 778267) (lf 778267)) (node (lf 50032947060747) (lf 136354475212896) (lf 50032947060747) (lf 50032947060747)) (node (lf 7181262891) (lf 111057050501194) (lf 7181262891) (lf 7181262891)) (node (lf 3162419) (lf 828753598149492774) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 9002983986652628320312) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 123151745450024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995625029) (lf 91265840758796) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110105316) (lf 6789203534629336137736) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731956875) (lf 113260637044780) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 1135026961187029036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 1098983322371915796) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 1098976173398310924) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416360585) (lf 8265006115321614434320) (lf 12416360585) (lf 12416360585)) (node (lf 1564855) (lf 112162668904506) (lf 1564855) (lf 1564855)) (node (lf 893029) (lf 1098979471933300792) (lf 893029) (lf 893029)) (node (lf 3318163) (lf 7748461254658811691028) (lf 3318163) (lf 3318163))) (node (node (lf 1826967) (lf 1134992876326518812) (lf 1826967) (lf 1826967)) (node (lf 8043708269824413548682) (lf 9298140910026889052236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 115461539594322) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506491) (lf 7231952432688632627242) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3482023) (lf 9002956971651933814852) (lf 1105927)) (node (lf 11745452175) (lf 11677319212) (lf 11745452175) (lf 11745452175)) (node (lf 1761367) (lf 111057050353676) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 882780301003620360) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971768328) (lf 864793393975787578) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1515577) (lf 1080966172666970164) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 122606687453222) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 1098986069003108364) (lf 1007727) (lf 1007727))) (node (node (lf 3959644179) (lf 1116971880478834704) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 9150503900445091135552) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 122608700588100) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 7748542319452104507412) (lf 3522833) (lf 3522833))) (node (node (lf 15100813457) (lf 119852807585832) (lf 15100813457) (lf 15100813457)) (node (lf 13758972100) (lf 1117012562409111636) (lf 13758972100) (lf 13758972100)) (node (lf 16040714415) (lf 127550328922204) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 9003056036550084984874) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 1098987168515063878) (lf 13355901063)) (node (lf 131954281660560) (lf 12482723884) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 14966161420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456441) (lf 1098953083654471688) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 702640709391581200) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 981896874993221684) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 1044957720505810986) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023615) (lf 1044953867785797644) (lf 2023615) (lf 2023615))) (node (node (lf 51129237020685) (lf 10469408796) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687948871) (lf 14362001492) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044840) (lf 108864469696582) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195173) (lf 1044916484659019796) (lf 3195173) (lf 3195173))) (node (node (lf 30239724199943) (lf 918834384642424872) (lf 30239724199943) (lf 30239724199943)) (node (lf 16175079631) (lf 122604673400840) (lf 16175079631) (lf 16175079631)) (node (lf 7852679219) (lf 666607512983797768) (lf 7852679219) (lf 7852679219)) (node (lf 3162451) (lf 9002920932959310135346) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 9002902921859335503928) (lf 155659)) (node (lf 57728185999369) (lf 16107044904) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 74773166784520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 8559955857719852957704) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 909820593553129611) (lf 1335336) (lf 9003056058540317540434) (lf 909820593553129611)) (node (lf 7852171315) (lf 1008918473160097836) (lf 7852171315) (lf 7852171315)) (node (lf 104576584825608357357895706) (lf 1004418175557320724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 91266713174028) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 783705503489703952) (lf 14429642899) (lf 14429642899)) (node (lf 12886425756) (lf 7527109351664846848054) (lf 12886425756) (lf 12886425756)) (node (lf 1892515) (lf 1004410481391730744) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 6789203541226405904404) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 138548935098396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 138555109113976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250155) (lf 1044957722653294666) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 8560172046994641551398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 73733) (lf 3342697) (lf 1044936275868319800) (lf 73733)) (node (lf 8633913991695749628042) (lf 1008923970718318632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 105015306240012) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 7305739390291907379208) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 123151745310764) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 95663149187118) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 860288695038050342) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 945857082320945164) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563942537) (lf 123154966773776) (lf 14563942537) (lf 14563942537)) (node (lf 1441222253865320504) (lf 918836584202731578) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 828743702544842772) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 9298140883638609985564) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 963883575726997582) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 118760074346584) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 828755797172748330) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 1044942872669552708) (lf 4764803079)) (node (lf 16040452239) (lf 426028) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151126) (lf 122609640030220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 7748542312855034740744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1319057) (lf 1116994973108994106) (lf 1319057) (lf 1319057)) (node (lf 35737953558569) (lf 105558753935412) (lf 35737953558569) (lf 35737953558569)) (node (lf 105181121531399715726917660) (lf 860285396771553322) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 115457138689183988937637950) (lf 945866977925742604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 9150548910053085855760) (lf 10537361547) (lf 10537361547)) (node (lf 11953940565911115702338) (lf 117661435084876) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577781959) (lf 107764958199876) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 7969939277134040809492) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 138546786959400) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 1135043453861691476) (lf 13893198023) (lf 13893198023)) (node (lf 70926084186217) (lf 14966161500) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 7748461271151486107698) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188959098322862084) (lf 3506557) (lf 9002956974950468698186) (lf 1188959098322862084)) (node (lf 63225610018867) (lf 105558753935404) (lf 63225610018867) (lf 63225610018867)) (node (lf 53332287348821) (lf 860278798225293332) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956283577) (lf 765693303332175884) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46732801187861) (lf 702640712344371216) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 113255335444532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821465) (lf 882810542271004722) (lf 17248821465) (lf 17248821465)) (node (lf 8658067577) (lf 7248510988) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875817996) (lf 981870486713958428) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736546106338197510) (lf 16643981396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117024664621465828) (lf 1044957722384859206) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326245) (lf 8560054953404329705510) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 1116992771199516712) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101173905) (lf 1004393985495842824) (lf 15101173905) (lf 15101173905)) (node (lf 7718199347) (lf 882780298318807048) (lf 7718199347) (lf 7718199347)) (node (lf 3408215) (lf 9002983983354093436978) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 9002920936257845018680) (lf 1204357)) (node (lf 32438747488267) (lf 963882476215304232) (lf 32438747488267) (lf 32438747488267)) (node (lf 981902380672499858) (lf 105012488142856) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676543674628493180980) (lf 6789149491433807593480) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 42334217805837) (lf 138549404860456) (lf 1044953868054364248) (lf 42334217805837)) (node (lf 64325255864341) (lf 117653516222508) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407790235) (lf 81370236551188) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 891806189405683724) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416376981) (lf 927820693310439440) (lf 12416376981) (lf 12416376981)) (node (lf 16912957596) (lf 12214501430) (lf 16912957596) (lf 16912957596)) (node (lf 8929278100447367282850) (lf 972882535221231672) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 7969795161945964691476) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 8043699236229295472668) (lf 1564833) (lf 1564833)) (node (lf 120410416455883) (lf 1008918473160163404) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722712109) (lf 1098989367538212938) (lf 62129722712109) (lf 62129722712109)) (node (lf 3473719) (lf 8560262118987189125158) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630618117) (lf 3260781) (lf 909834883042984004) (lf 4630618117)) (node (lf 7315234829) (lf 1117015860944044072) (lf 7315234829) (lf 7315234829)) (node (lf 51133264076821) (lf 122607894986764) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130775) (lf 828737104401334280) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 105564055535668) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 12214255668) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767885) (lf 1004411579695415334) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020102025498824900700) (lf 101162317971468) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 972865490509791368) (lf 918813494458548240) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581217) (lf 12885590080) (lf 1581217) (lf 1581217)) (node (lf 1892455) (lf 1004413780731969604) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 7969876226739257507860) (lf 3178765) (lf 3178765))) (node (node (lf 6510092321) (lf 100059182366760) (lf 6510092321) (lf 6510092321)) (node (lf 59929625469003) (lf 8043744299713359953998) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 1044957723592818776) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 945849386410852394) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79187223900077411688054791) (lf 3252619) (lf 9003056050843736145988) (lf 79187223900077411688054791)) (node (lf 12953444497) (lf 123151745187884) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748119) (lf 12818546700) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943320) (lf 9002920909869565952008) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570207763) (lf 1008911880586788928) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023605) (lf 688180) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 1004410480452206634) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 111057922768908) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 10469310492) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 136353133035596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 1098986069003329604) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 9002956945263654748180) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447624708) (lf 105557411659816) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 13893165199) (lf 9298167939321234718810) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 127550597431391) (lf 16175194345) (lf 16175194345)) (node (lf 3244363) (lf 828760195219259442) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188972292932182020) (lf 3441023) (lf 111057922916426) (lf 1188972292932182020)) (node (lf 11289920813158069854226) (lf 13690830892) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12691900407449987498068) (lf 1004396185324437524) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956185305) (lf 945837291111350284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10182981059645553156100) (lf 79168327188496) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16845856947) (lf 1135020364117164084) (lf 16845856947) (lf 16845856947)) (node (lf 876645) (lf 1004418177570586674) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 134148204101644) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813397) (lf 100066027552796) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 131955757547606) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549880550) (lf 1098987173548294214) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457321) (lf 7748434242956652068902) (lf 3457321) (lf 3457321))) (node (node (lf 1035923583015338118) (lf 1080966172666970152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123159128408208) (lf 1004400582565707784) (lf 123159128408208) (lf 123159128408208)) (node (lf 16443662547) (lf 1044909887320064008) (lf 16443662547) (lf 16443662547)) (node (lf 3211609) (lf 1098976173398786098) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 9002956965054864048184) (lf 1335431)) (node (lf 102816082649227) (lf 1117004865827602472) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076883) (lf 105013292728332) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982863588) (lf 9002758780282980319240) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 102265520603180) (lf 134148204101724) (lf 1171471)) (node (lf 31339772796967) (lf 138546787287084) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331803290) (lf 1044957719029415956) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315739) (lf 1098971775351734284) (lf 16846315739) (lf 16846315739))) (node (node (lf 14564139159) (lf 1080943082922737680) (lf 14564139159) (lf 14564139159)) (node (lf 516151) (lf 138550679928886) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 122607895281720) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 9002812830075578630164) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 963856087936303132) (lf 1564827) (lf 1564827)) (node (lf 120410282221707) (lf 8043744298613848326220) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 122609640112210) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 9003056034351061729318) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 7969939303522319876164) (lf 10000343173)) (node (lf 11142328850567594852390) (lf 1135043453861691432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 108864469516300) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 7453367386077380771848) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 138546787147828) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 1008906378532012084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 122606687322150) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056891) (lf 972885277557686284) (lf 1056891) (lf 1056891))) (node (node (lf 972878685320413320) (lf 927820693713305616) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 581699) (lf 136352327729216) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 972885284470063172) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 9002893894868871446548) (lf 3375377) (lf 3375377))) (node (node (lf 15100813469) (lf 112155286667304) (lf 15100813469) (lf 15100813469)) (node (lf 51132458639373) (lf 1008923970718318676) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 1098997069152944216) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 972870985248866346) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 108858899660870) (lf 13355786375)) (node (lf 12886327440) (lf 12214255660) (lf 12886327440) (lf 12886327440)) (node (lf 135804116164759) (lf 127550328922124) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 8560262102494514708488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 981897979403911246) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 16107044916) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 972882534281707562) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 1044950569250865164) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 1116978477548240924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026932878448541828) (lf 119860592590926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282196226605860044900) (lf 1004413780866187334) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 9002983966861419020308) (lf 3440927) (lf 3440927))) (node (node (lf 1315106070263595012) (lf 119852807651368) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 8781650092016033906830) (lf 122607895044152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105585) (lf 1099005867393450088) (lf 2105585) (lf 2105585)) (node (lf 3359055) (lf 7748524321546269409330) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2885787659) (lf 89619861667856) (lf 1098989367538319434) (lf 2885787659)) (node (lf 837769598262853778) (lf 14630469676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272279) (lf 882810540257738772) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302812360920) (lf 81371108376588) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1237015) (lf 79170474672144) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 131948912214068) (lf 102816351084699) (lf 102816351084699)) (node (lf 13060808272824844976194) (lf 1044940128856637490) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8657969217) (lf 7748380189865518874644) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 112160655638556) (lf 270351) (lf 270351)) (node (lf 1035945575395639430) (lf 131956025983066) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 1004418179181199434) (lf 8255283307) (lf 8255283307)) (node (lf 3359023) (lf 7305739406784581795878) (lf 3359023) (lf 3359023))) (node (node (lf 2751782921) (lf 105558753935400) (lf 2751782921) (lf 2751782921)) (node (lf 131956429389968) (lf 1004410478170505224) (lf 131956429389968) (lf 131956429389968)) (node (lf 16846315731) (lf 6272559592575707807752) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 7969876246530466807864) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 7969885253729721565240) (lf 155653)) (node (lf 3825541129) (lf 14362001448) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020456222141603906) (lf 945830694914506760) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329415221) (lf 7453151213295266594824) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11476885643) (lf 10940022812) (lf 115455969427538) (lf 11476885643)) (node (lf 3825639475) (lf 112155823800364) (lf 3825639475) (lf 3825639475)) (node (lf 51133398278219) (lf 909808494965243924) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854496202495295672) (lf 972868784883023884) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1499287) (lf 918813493921415184) (lf 1499287) (lf 1499287)) (node (lf 16980123835) (lf 1080987063388209204) (lf 16980123835) (lf 16980123835)) (node (lf 1876131) (lf 882806686598291512) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 8560054943508725055508) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 123155772080156) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 138553498501216) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 122609103241290) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 9002839861568947552294) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1044936275599786040) (lf 1089541)) (node (lf 1053944579064422562) (lf 131948912214056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045651) (lf 122606686879756) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 801715506637062152) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 10939433004) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1117015860944044076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1099000914557960212) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 882806686598234124) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14563844233) (lf 112159850332176) (lf 14563844233) (lf 14563844233)) (node (lf 1564847) (lf 123157785346106) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1098979471933562936) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 7969822183543728963604) (lf 3326211) (lf 3326211))) (node (node (lf 1564815) (lf 8043744272225569259548) (lf 1564815) (lf 1564815)) (node (lf 8634004080183119200394) (lf 9150593979034708475980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630434348) (lf 115455969452114) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522875) (lf 7453313361573549899818) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 972885277826285636) (lf 1006706695)) (node (lf 16040452267) (lf 95663149137964) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587207) (lf 122609103093772) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393833) (lf 9002893888271801679880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731956873) (lf 927843788759089210) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 1135009369000722484) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718491165) (lf 1098983323579875366) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 108857825738764) (lf 1007711) (lf 1007711))) (node (node (lf 3959644171) (lf 1134986279256752144) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 927847081992372288) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1044942878508122180) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 909808494763917332) (lf 3178773) (lf 3178773))) (node (node (lf 15101075617) (lf 123151745122344) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 1135026961187029076) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 127558314950748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 1098971775352274986) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 945866978596896842) (lf 13356032135)) (node (lf 16107700368) (lf 102260219002924) (lf 16107700368) (lf 16107700368)) (node (lf 9076798002144061472918) (lf 134153237331980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775325369) (lf 1044909887589253128) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161240211) (lf 702640710196887568) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1008918473160097844) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 122606955888682) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 118754504278028) (lf 1958111) (lf 1958111))) (node (node (lf 10477894764999764770828) (lf 918820090991247388) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47834057990151) (lf 14630469716) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028456) (lf 108858027245638) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227941) (lf 9003056024455457079316) (lf 3227941) (lf 3227941))) (node (node (lf 56628540203047) (lf 100061195714600) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101190289) (lf 666607518017028104) (lf 15101190289) (lf 15101190289)) (node (lf 7986896979) (lf 747672307484426248) (lf 7986896979) (lf 7986896979)) (node (lf 3227987) (lf 945853784457363506) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408225) (lf 7969903268128231079992) (lf 9518817189505810874372)) (node (lf 10920940896786378440712) (lf 16643981352) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020456222074355730) (lf 122604674056200) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 666607518889443336) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 24740957921293) (lf 1597480) (lf 1098993765584830546) (lf 24740957921293)) (node (lf 64324987412501) (lf 1117004865827602476) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 972882532805312532) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 1098969576328445964) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 837748699420852240) (lf 12282159239) (lf 12282159239)) (node (lf 16913006778) (lf 105565330604086) (lf 16913006778) (lf 16913006778)) (node (lf 1990891) (lf 1004411580903374904) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 7231925398996240449556) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 7600977378459460927516) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 927853679062138956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 111063493083210) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 9002893904764476096550) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 9003056044246666379320) (lf 4630585349)) (node (lf 3020251149) (lf 1080981565829988392) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158293) (lf 97862910623756) (lf 64327135158293) (lf 64327135158293)) (node (lf 113038991888536552793096246) (lf 7453313342881852227592) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 13892706443) (lf 136350381572140) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 112161863598126) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 1004403883113906214) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227619436) (lf 972878680487821324) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14564139169) (lf 131951059927056) (lf 14564139169) (lf 14564139169)) (node (lf 11806492703664705568800) (lf 8855419042361449857082) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 9002839851673342902292) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 9298167905236374257692) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688581) (lf 981897974504915022) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 118753631895640) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 9002839863767970807850) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 107759388033092) (lf 4764852231)) (node (lf 96218744414351) (lf 112155286732844) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 118760074313740) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 7969903241739952013320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 12886237248) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1008911876090232884) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1004403883382341674) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 972888576092618764) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 9150593946049359642640) (lf 12550643867) (lf 12550643867)) (node (lf 11953868503918561476612) (lf 119860458373196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781927) (lf 107759388057668) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 945837291782946836) (lf 3293461) (lf 3293461))) (node (node (lf 3557138473) (lf 11677319208) (lf 3557138473) (lf 3557138473)) (node (lf 16040714443) (lf 8265123247394833252438) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723052) (lf 134148203995228) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342663) (lf 7969822200036403380274) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 972888576361168970) (lf 9740061023700435124228)) (node (lf 63225878454323) (lf 981890277923356716) (lf 63225878454323) (lf 63225878454323)) (node (lf 66526426882133) (lf 747678908379611156) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238745) (lf 828743699054886924) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981046450943836164) (lf 8264843985735028801552) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957843482) (lf 981897974504865844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272225) (lf 1004410480989077554) (lf 15101272225) (lf 15101272225)) (node (lf 8658067569) (lf 134148203970572) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164980977407000588) (lf 1008892084880834588) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736550504384708614) (lf 16912449620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465828) (lf 108864469827654) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 765703203366191142) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 12482723880) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174915729) (lf 860280996443275272) (lf 16174915729) (lf 16174915729)) (node (lf 111830139851395719213236274) (lf 909801896485683208) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3424599) (lf 1044932977064902706) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7969939296925250109496) (lf 1335429)) (node (lf 10994736874783114616842) (lf 981896874993221672) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1089988771729391762) (lf 74774039224328) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 7969741112153366380552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000833945388945089052676) (lf 10939170860) (lf 1098997064119713880) (lf 81000833945388945089052676)) (node (lf 7852171285) (lf 119852807913516) (lf 7852171285) (lf 7852171285)) (node (lf 1126021967331868874) (lf 122605479362580) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599019) (lf 972870983906312204) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563860629) (lf 79170474770448) (lf 14563860629) (lf 14563860629)) (node (lf 16913006748) (lf 117659958689846) (lf 16913006748) (lf 16913006748)) (node (lf 1876069) (lf 1004421476508172344) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 801722103706828820) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 8265060165114212745244) (lf 1826977) (lf 1826977)) (node (lf 129206509478091) (lf 1080976068271833164) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792478765) (lf 1099000918181838922) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506487) (lf 1044926379995136038) (lf 3506487) (lf 3506487)))) (node (node (node (lf 172037) (lf 3309933) (lf 8560199085085080240196) (lf 172037)) (node (lf 1433647) (lf 1135030259721961512) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 107764957872140) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130743) (lf 8560117987306438590472) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 1597492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418967) (lf 918834384642424884) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057749) (lf 1004418176765280294) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599029) (lf 1098979471933243404) (lf 16980599029) (lf 16980599029))) (node (node (lf 972878685320429716) (lf 7896125277042280857616) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 2105537) (lf 119859653066816) (lf 2105537) (lf 2105537)) (node (lf 7449944167) (lf 945863686705791044) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 882786896999645204) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 102258474057768) (lf 1319069) (lf 1319069)) (node (lf 51132458688525) (lf 8265105228598277226574) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 118760074477656) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 8560235099588448108586) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3277175) (lf 1098986069003436100) (lf 9597689991)) (node (lf 16174817455) (lf 138546787024940) (lf 16174817455) (lf 16174817455)) (node (lf 135804250415303) (lf 6376095756) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943288) (lf 945830694713180168) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 13691543628) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 14362001460) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 891817740988891178) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1098989367538040844) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 918820090991149084) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311429) (lf 138552156323916) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243881) (lf 1099000917779185732) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473693) (lf 972858889547218964) (lf 3473693) (lf 3473693))) (node (node (lf 1315106070263595048) (lf 426024) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 16040714383) (lf 9298276029010826690656) (lf 16040714383) (lf 16040714383)) (node (lf 1974511) (lf 127558314983528) (lf 1974511) (lf 1974511)) (node (lf 3260747) (lf 9002839868166017318962) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9731907719) (lf 3473791) (lf 1098989367538188362) (lf 9731907719)) (node (lf 11289920815357093109778) (lf 13825065004) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1549291054346977364) (lf 801722103908155412) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 141303956185273) (lf 972858889278226444) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 819734300642836496) (lf 10537312403) (lf 10537312403)) (node (lf 12550758555) (lf 117653516222516) (lf 12550758555) (lf 12550758555)) (node (lf 876647) (lf 972882534818578482) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 6567788569145960087572) (lf 8658034785) (lf 8658034785))) (node (node (lf 87971467575444) (lf 105563585773596) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035945575865442498) (lf 136353804124246) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549880548) (lf 1098987168514957382) (lf 136355549880548) (lf 136355549880548)) (node (lf 3162411) (lf 8560090982201348735014) (lf 3162411) (lf 3162411))) (node (node (lf 1035927981061849222) (lf 1116994970222805032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131955221430416) (lf 1004403881100640264) (lf 131955221430416) (lf 131955221430416)) (node (lf 16443662515) (lf 74774038544392) (lf 16443662515) (lf 16443662515)) (node (lf 3277145) (lf 7305793459875714990136) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 972878680756518968) (lf 1204363)) (node (lf 129205167055019) (lf 1135019264605519912) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369477) (lf 81370235961356) (lf 48933972369477) (lf 48933972369477)) (node (lf 138555110105330) (lf 6789167505832317108232) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3154255887) (lf 105564055535660) (lf 1099005860212736104) (lf 3154255887)) (node (lf 31339772796951) (lf 981902372551442476) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 105013293449236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 828760191729549324) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805747849) (lf 1134986279256490000) (lf 10805747849) (lf 10805747849)) (node (lf 516143) (lf 9150503894947532996662) (lf 516143) (lf 516143)) (node (lf 860261) (lf 1044940129259290680) (lf 860261) (lf 860261)) (node (lf 3260675) (lf 7231952420594004721684) (lf 3260675) (lf 3260675))) (node (node (lf 1826971) (lf 981870486714220572) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 8265105227498765598796) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722466349) (lf 1044950575089516626) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391803) (lf 1098969576329019430) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 945863680062013508) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 95661001654316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 108858027065356) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 7748515291257270468616) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224988445433233416) (lf 837769597188259894) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 1135007169977434164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 1044940128051331110) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 107758314094604) (lf 1056879) (lf 1056879))) (node (node (lf 1269787) (lf 963849490866536464) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 138551351017536) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 972885278027612228) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 891794096254402580) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 113254932512808) (lf 1319057) (lf 1319057)) (node (lf 59928551661581) (lf 1117010363385823316) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 1098997064119607384) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 93465736871978) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 1098987168514932806) (lf 11208351879)) (node (lf 16107700398) (lf 918834384642424876) (lf 16107700398) (lf 16107700398)) (node (lf 135804116066455) (lf 127558314950668) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554777) (lf 972852293551194120) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161191059) (lf 1008919577168183374) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 16643981364) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 1004421475568648234) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 115455969345548) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 10469343260) (lf 1286173) (lf 1286173)) (node (lf 125357547602052) (lf 123159127523406) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820840) (lf 945864779774967878) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473695) (lf 1044916484390486036) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 123151745187880) (lf 1368103) (lf 1368103)) (node (lf 15101190349) (lf 122608834625599) (lf 15101190349) (lf 15101190349)) (node (lf 1990771) (lf 134153237332076) (lf 1990771) (lf 1990771)) (node (lf 3457359) (lf 891810588928819250) (lf 3457359) (lf 3457359)))) (node (node (node (lf 5033271307) (lf 89619861700624) (lf 972892974407680082) (lf 5033271307)) (node (lf 1089973376620322978) (lf 15033172012) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16711885015) (lf 882786897200971796) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 1098959680723648524) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691175955) (lf 1008885487810969616) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109979) (lf 138546787287092) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1044957721042681906) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 8560036929110215540756) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 113260167282716) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 972888583004946506) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 7969822193439333613606) (lf 3408175) (lf 3408175))) (node (node (lf 7046766631) (lf 1008911876090232872) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 891817738707189768) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 6567707497755597504520) (lf 16846315699) (lf 16846315699)) (node (lf 3490139) (lf 882806688208945208) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3342685) (lf 891813887463702584) (lf 90119)) (node (lf 7046897705) (lf 14630469672) (lf 7046897705) (lf 7046897705)) (node (lf 102157552558725185994768402) (lf 1004418174752014344) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 7748299118475156291592) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 10939105320) (lf 1098993765584699474) (lf 13624369291)) (node (lf 31339638579221) (lf 963882476215304236) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978123) (lf 1004413777510744084) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 91265639432204) (lf 2056315) (lf 2056315))) (node (node (lf 1761431) (lf 79170474704912) (lf 1761431) (lf 1761431)) (node (lf 16980074653) (lf 1135030259721961524) (lf 16980074653) (lf 16980074653)) (node (lf 1925351) (lf 882810542673657912) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 765693307761541140) (lf 17249018097) (lf 17249018097))) (node (node (lf 778263) (lf 131951865233436) (lf 778263) (lf 778263)) (node (lf 58829174300683) (lf 136355548954736) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 1044946177043005514) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 7305793449980110340134) (lf 3309875) (lf 3309875)))) (node (node (node (lf 872488965) (lf 3260777) (lf 101162318266424) (lf 872488965)) (node (lf 1053937981793255562) (lf 136347495596072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995624981) (lf 105014769303564) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 9002812823478508863496) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 119857706909740) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 1135030259721961516) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294605) (lf 860285396503117862) (lf 51133398294605) (lf 51133398294605)) (node (lf 2072701) (lf 891813885987192844) (lf 2072701) (lf 2072701))) (node (node (lf 14564139157) (lf 9664364560) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 131953878499386) (lf 1581121) (lf 1581121)) (node (lf 958565) (lf 1099000916973879352) (lf 958565) (lf 958565)) (node (lf 3416479) (lf 828743701471100948) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627507527822) (lf 8265105201110486532124) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058123378647646346) (lf 9298167931624653324364) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824868412175078228012) (lf 122609640243282) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3350935) (lf 7969822195638356869162) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 972885278900027460) (lf 1543577607)) (node (lf 11745419407) (lf 100059182432300) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254343) (lf 115461539381260) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295513) (lf 891787499184635912) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187983) (lf 963872585778118714) (lf 1187983) (lf 1187983)) (node (lf 31339772813353) (lf 12885426228) (lf 31339772813353) (lf 31339772813353)) (node (lf 105181121531399715726983244) (lf 1098969576328912934) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974959) (lf 1044943972181000204) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 8043744265628499492880) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 113263388508236) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1044942872669577284) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 909808495837659156) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 131948911886376) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 1117015860944044116) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 12818677852) (lf 1974385) (lf 1974385)) (node (lf 3227975) (lf 7231952437086679138354) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 8560235117180634153034) (lf 7305658333200028598407)) (node (lf 1466419) (lf 12885426220) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 134148203995148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 9003056017858387312648) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 7084252365015470014480) (lf 14161436819) (lf 14161436819)) (node (lf 11584834533905444192282) (lf 1080976068271767604) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12987084341976450695200) (lf 1099000916034355242) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 1098997064119549964) (lf 1958079) (lf 1958079))) (node (node (lf 85837127537679366701088780) (lf 927827290380206108) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 15033172052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 122608834805830) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 1098959680724369428) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794660253702) (lf 1008906378532012072) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16174932113) (lf 1004384089891045384) (lf 16174932113) (lf 16174932113)) (node (lf 7986896947) (lf 765686706262343688) (lf 7986896947) (lf 7986896947)) (node (lf 3277139) (lf 8560235103986494619698) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 909828285973217336) (lf 1106053)) (node (lf 1400875) (lf 16912449576) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 1044940126038065160) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582389332) (lf 9002677715489687502856) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42333143965709) (lf 119857706909736) (lf 118754504310872) (lf 42333143965709)) (node (lf 3825639445) (lf 963883575726948396) (lf 3825639445) (lf 3825639445)) (node (lf 120410684874907) (lf 972858889748545556) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 828755793682972684) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429905047) (lf 9664102416) (lf 14429905047) (lf 14429905047)) (node (lf 138551351525532) (lf 7527136373262611120182) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925283) (lf 1004413779926663224) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 7305712375291212873748) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 918820091528314908) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 963882476215369804) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1126030764498567338) (lf 111057922941002) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3408183) (lf 891803992932794406) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1098979471933669432) (lf 1409392645)) (node (lf 7315234859) (lf 1008926169741606952) (lf 7315234859) (lf 7315234859)) (node (lf 51133264076869) (lf 122607492284428) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130803) (lf 7748461248061741924360) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 138549404860460) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 11677630510) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 882796792805621798) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227619420) (lf 101161244229644) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14564139145) (lf 136349106503696) (lf 14564139145) (lf 14564139145)) (node (lf 1441222253865320480) (lf 112163071557696) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547845) (lf 909834889686761540) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 7453367392674450538516) (lf 3293449) (lf 3293449))) (node (node (lf 4362346513) (lf 95660598984744) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 1008919572671791182) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 122610042765400) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 882798992701292586) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 3309941) (lf 1098986069003305028) (lf 4764917767)) (node (lf 131403384938639) (lf 113254932578348) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 118753631862796) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 8560199052099731406856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136297) (lf 13690830900) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 882810541734133802) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 111056849027084) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 85764860084252) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 123158993305676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 122608700719172) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 8560235087493820203028) (lf 3326229) (lf 3326229))) (node (node (lf 6778429481) (lf 918829986595848232) (lf 6778429481) (lf 6778429481)) (node (lf 13893197967) (lf 9150593984532266614870) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723048) (lf 134155384815708) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162443) (lf 828760194145517618) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188972292462395396) (lf 3359103) (lf 972888577434910794) (lf 1188972292462395396)) (node (lf 32439284424723) (lf 1008911876090232876) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769431) (lf 1004393986301149204) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238713) (lf 882786895388639244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182981059645083369476) (lf 9150287701274697891856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824107) (lf 1008919572671742004) (lf 12550824107) (lf 12550824107)) (node (lf 1153045214564909216) (lf 891817741525762098) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067553) (lf 127550597431308) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875768844) (lf 1080949679992504348) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582820) (lf 108858899685446) (lf 131957033582820) (lf 131957033582820)) (node (lf 3211559) (lf 6789203551122010554406) (lf 3211559) (lf 3211559))) (node (node (lf 819750800901554310) (lf 918836583665713192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079569) (lf 1004396184519131144) (lf 16175079569) (lf 16175079569)) (node (lf 16577896691) (lf 972852292208394248) (lf 16577896691) (lf 16577896691)) (node (lf 3490135) (lf 1098976173398655026) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 945857082992246840) (lf 1138823)) (node (lf 10994736881380184383498) (lf 1008918473160097832) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089990970752647314) (lf 122604674187272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028069) (lf 8560036922513145774088) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 81000834017446539126980612) (lf 4496719916) (lf 127550597431388) (lf 81000834017446539126980612)) (node (lf 11363716797751741530132) (lf 123151745450028) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 999919527894007962) (lf 1044940126843371540) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599003) (lf 93464662720524) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416376969) (lf 981863889644191760) (lf 12416376969) (lf 12416376969)) (node (lf 532543) (lf 131953610063926) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 101161244287032) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 8560090972305744085012) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 9298077833243826683932) (lf 1269911) (lf 1269911)) (node (lf 113813212455051) (lf 1117004865827668044) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722662957) (lf 1004421478253002834) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522871) (lf 1098969576328888358) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3342701) (lf 909834884116725828) (lf 4630683653)) (node (lf 25841409253391) (lf 1117024657037197352) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 107758515421196) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 828737105475076104) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 113260637044788) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 100061195714612) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 1004421475300212774) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050869) (lf 909834881834975244) (lf 17249050869) (lf 17249050869))) (node (node (lf 972878684649324680) (lf 8265060158517142978576) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526433) (lf 123158187999296) (lf 12953526433) (lf 12953526433)) (node (lf 7986815079) (lf 945863680263340100) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 8560172037099036901396) (lf 3293453) (lf 3293453))) (node (node (lf 10805813393) (lf 105557411594280) (lf 10805813393) (lf 10805813393)) (node (lf 59928551710733) (lf 9298122896727891165262) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 118754504335448) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 945849387484594218) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 909835982554611782) (lf 10134560903)) (node (lf 16174669969) (lf 837769590141796396) (lf 16174669969) (lf 16174669969)) (node (lf 135804116164807) (lf 14966030348) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 945830695786921992) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 14630469684) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 1004411579963850794) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 972892974139195404) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 85767544438812) (lf 14698111115) (lf 14698111115)) (node (lf 125358017388738) (lf 13825114190) (lf 125358017388738) (lf 125358017388738)) (node (lf 66527500754985) (lf 909835989198389318) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 8560262109091584475156) (lf 3490077) (lf 3490077))) (node (node (lf 1315106069726691332) (lf 112155286732840) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 131405532717255) (lf 122605479125012) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 1099005865245966440) (lf 17248952553) (lf 17248952553)) (node (lf 3293515) (lf 882803389674061874) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79174032212100) (lf 3506559) (lf 1044946171472969802) (lf 79174032212100)) (node (lf 102816619585683) (lf 688172) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248486510676) (lf 1004400583371014164) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956054201) (lf 81370034634764) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537312389) (lf 9664004112) (lf 10537312389) (lf 10537312389)) (node (lf 16845856939) (lf 119852807913524) (lf 16845856939) (lf 16845856939)) (node (lf 942183) (lf 1004421476105519154) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 6789149498030877360148) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 8043645193033766928412) (lf 270363) (lf 270363)) (node (lf 963883583311200390) (lf 138552827412566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 1099000917913403462) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 9002812839971183280166) (lf 3309867) (lf 3309867))) (node (node (lf 8486322024707295297670) (lf 12885426216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080987069697327248) (lf 882810539452432392) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16577880275) (lf 1098953083653816328) (lf 16577880275) (lf 16577880275)) (node (lf 3293529) (lf 7453367412465659838520) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 8560262128882793775160) (lf 1335435)) (node (lf 129204361715851) (lf 1117005965339246632) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327403610195) (lf 122605478772748) (lf 64327403610195) (lf 64327403610195)) (node (lf 136355885498596) (lf 765686710691774472) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5301739535) (lf 1335340) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258007) (lf 1008923970718318636) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332555817045) (lf 81371108990996) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 882803388063301644) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416458901) (lf 105562780467216) (lf 12416458901) (lf 12416458901)) (node (lf 1581247) (lf 1135007169977679926) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 1044957721445335096) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 7305739396888977145876) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 1008892084881096732) (lf 1237135) (lf 1237135)) (node (lf 120410416439435) (lf 9298122895628379537484) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 1044950569250971730) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440955) (lf 801734198334734378) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 8560235113882099269700) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 819750793317302316) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 122608834625548) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 882780299929878536) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784716) (lf 927841589735833654) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 12482723892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556749) (lf 1044957720237375526) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056863) (lf 1044942872669356044) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 981863889644453904) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 918839882737614912) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1004421477313478724) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 891794097328144404) (lf 3457297) (lf 3457297))) (node (node (lf 1581217) (lf 5637505064) (lf 1581217) (lf 1581217)) (node (lf 59929625468941) (lf 1135024762163740756) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911055) (lf 1099000919121363032) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 1098971775352143914) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 1044943972449714246) (lf 13355835527)) (node (lf 16107552912) (lf 100061195714604) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061571270) (lf 12818677772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554745) (lf 1044909887320719368) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 1117005968225271886) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 16912449588) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 122606955757610) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1098993765584617484) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 981870486713892892) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878448541828) (lf 136353267253326) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040680) (lf 1004418178912763974) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 81371108966420) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 138546787024936) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174932173) (lf 105012487356424) (lf 16174932173) (lf 16174932173)) (node (lf 7986913395) (lf 134148204101727) (lf 7986913395) (lf 7986913395)) (node (lf 3490127) (lf 9002902918560800620594) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033517067) (lf 10939924496) (lf 972892975481421906) (lf 5033517067)) (node (lf 1089971177395601554) (lf 16107044908) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711950553) (lf 1004410478975811604) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812229816) (lf 765703198936973324) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5838921751) (lf 1116971880478474256) (lf 5838921751) (lf 5838921751)) (node (lf 138001260044443) (lf 1008926169741606964) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 105015306715186) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 9002758786880050085908) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 10469670940) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 138553095848026) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 972888576562495562) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 828753597075750950) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174537) (lf 13690830888) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 1004411577682149384) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 6789068426640514777096) (lf 16309182643) (lf 16309182643)) (node (lf 3178845) (lf 8560172056890246201400) (lf 3178845) (lf 3178845)))))))
set_option maxRecDepth 524288 in
private def p32742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8240158515204243fc0eb87650e3620c422b900d221e408c88190e120391c563b087b7104607641a8860b0ac11a1634c86e88d031a14367868088af115c28184ff0e2a0ce419d8ffb200a0f041e583a48f871c0435c471588ae008471885150a0613fc8938ffb20420f041d28ead041208cc0eb87610e2a1f0c8884775a23e1d923b6c7010e471a5c35c471f8412075a22bc0211c623ab401380891f4e08b488790230a2a4084104857f03ae1d9438d8831203a0d6635583bf0b4d008688790230a0a140c28084fd1a261c7c00b801d00f20d6427b84f90bc2178c80a8fcd224e3fec81090ff004240340448fa71d5a00c488587610e2a1db43ba82170e460b947be828303fa0a640f48051200a0dec22c8457057d008638f912700423fea893c349224d44ae86c87b6a24f443c2a9853086b30d6481051158a0613f41bc43598e3e443c2a9853100420d62880c82d10c220621acc553221e14c487f90230a2a4034756803106b23df439187750e2a1d84885912d05163f32391c71f201a02247d3857f21fe01e400b850509fa085411a81f286b31c7c756803101123e9c2bf8553221e14c487f80170022145428184fd0a7607f40eb87610e2a206427d833b200a0de41cb83588e3f443c81191150a0a140c89387231ff600f4011913522563c9401a90210a2a44cc8808fa7045e076c3b3871f109a44c289ac5e10bc640540738fcca26744ac7928035221e408c88a91270a2a07643b3871f109a4084898d01d225f1aac21f8612a257443c8119115224e141428187231ff600f401180db1f9a178c28a9021225e037480a912b084a4072897cead225b00c411981daa2571d9c38f884d2206184a894c57d0b45449e2828503052a0a2c7928fcd0076036c01147238e463ab41dd901c8e4700e419c9115221e408c28a912700763ab4792829521de1efc391876921d6076411691011f4d449e01c9115221e408c28a85050a06008c89387bf0e461da48958fa72202076414a9128a25700e4895822d1d5944ae0ed90eb22530a2c79280db1f99449e19c90ef06a63c9421480dd202944962bf82310b45445e0da8134a22b44540188eaca22b445402c91171ef9448e1a785a722431eec88fc853106144662e3825ea22f443c81185150a0a13fc81081fd03ae0764117828b22323e9a88ac0190086016c80290210ec21c5440c876d00b23df429c833b221e408c28a85050a0207f40f48299222a3e9c2bf84fb0bc609fc7e6511589fe141402d90050a7201647be87610e2a1db402181fd03ce08d4113510fa042445488b852f1ff600e481085150a0a13f46898d152236076c0eb81fd04123df47188059220207d40f98fa7048e443c79282891f9a0ac488f857f06721454282850100260a0475682e5077a01ec10b834f220b44143ba511f8a0a140c0118277026a44760da81bf0615443e28285030076443a88dd0ff2041446611482ef1f99440628284fd03fa440288bc52f1ff600e419c90210a2a444c1a7902121fe01e400b852f1ff600e428a850509fa1edc3df87150e461dd43b481d703fa3df40f98241046a43447d351158ed21c8c3df852f1ff600e419c8515069e444e1dc901ca2230f141e590050a72012c1b5510f8046047406b510d8e3e2134309510b8a5a407c28a85050a06140427e8d131a2a43ac0eb8f25041207f401f80db1c623df4140827f00b20ac40f982f1004602ac08e81a6a1e708cc01890230a2a1414280833906920ef429890f3221643ac0ed8fcd1e4a036c14082e505de3e9c03d857f042e1dd438a87b7105a0d4c30685a6a1e70ef419c85150ed21c8c3df90f306a5442e28a852b204608cc14581daa21318fc08782bca20f032403b47cf8f9e441643087b6a2071aac80e51019efa09040f950ff84663ab2010d0210afa0cf429790230a2a140403c8021003a3ab41db8233203a1aac870882d0e2a1f3c1c78483090a105c80a50fd82c6026287dc017002201da87cc7cf10c21d8287bc033045a43d629481d6a1e710ec80e50f1823a04440d350ef8a4a00dc2208352a1db10b406980f0a1d7149c14a81daa1d318fc0878462a1cf03c4872c7670e9720e43a550e38cb6199c37445a98d2e12622d2c6610ce61ba206cc34501b113ce2d484f30b4943862be83b30b4d03662c680890749035e06c80d7034d437e26e85c307b542ce0e590b28ee31dc43e5c8090f954376438883aa1b721843e7435f86820d7a86cc7150f8543261a090c8a1af21843ba50d5803a03e2869c34106b143462bf8214a19f041c0d347e78e3e1f9a412c53906d51c5e38b88248f0b1c7c3c247c58e2e1f12866c5a721971f3c430882c8edf218c3b750c98a5e0d7a863c5d90add1c9e393875302c9431606d80f88faf1c8c3eb50c386820d72860c8610ed942fe06e80f8a17b030c85dc8110e7f210c39f4109821a042401150b98206040401150b78d2e053c24c50b5813a03024a1c06503e90cbe18b832e8c47036c13f40bb811a02ea30ec6230a021872126c1c7049a088a49ec943128211bc49e50b381b617d413f50b1836a041409c50af8296053c1d350ada15a40441de8ff6a15b0edc1d89000a15710ec211901aa153017403081a6a14f10742178f4ca14b0ce421b834ca14700ac01a80311bc542868508ee50776423a850c3bd07723b8284fc1b30659) (ReplayFast.packedGroup 6 0x214c3e9473590a61cd23f9c8630fe51e6643187988ebf21843af471390c21c4a3f1c8610fc51b2e43a86ca904321e4365481f90ee1b2a40ec8730d95206e43786ca8c5b215431645ed909217b227dc81d09f5206640d84fa8ebf206427d475d904213ea3adc81f09f5062e3af818a8e531d740c547258eb6062a029c72900a50036392800c8e431c84006471d8e3a003238cc71900191c4e389800ca3ef0f2c1d442e786320b9a175c31905d50bb618c82ec89131344244444989a61122225c4d308951136269844c879313541e4438b867a0e2a1c7c33d071d0e2619e838888170cfc20544e5899e1392270c4cf09c1138e26784e2a14f10dc85351e1839247828eac1b323a90d761a0835c8b5313642d451a7838e469a8c2c4db230946ae1a391aaa28f153c8a351f58362456a84fc6fd213d45ee2c1917aa28b0d148a2514f8bfe453a877c33921dd44b6291912ca3e7016c88a510b8632442a1adc34106b547c629690c2a3df00fc8694251864a09421edc4dd07b5088e0e48222844f072411342258392089224ac4d909290d5e1a0835687530d141d443a3868a0e8a1d0c3450741188e0e5862285770c8c15d42bf86460afa160c323058110461a3841086030c8418041f5838e07d20f8c1c703e107de0e381f684530724114424d8102093213dc1cb04f509fe0e5827e88330d1c20c4413868e104a0f7c1c703dd0dee1a1837a88cf136c233446589b61192231c4db08c50ae619182b8857b0c8c15e428383960a0a13ec1cb04f90a060e5828084570724115437d86860df21bcc34306f10dd61a1837486ef0d0c1bb43a5868a0e921d3c345074d105e1a3841688bf136c22f446189b61182277c4d709dd127626c849c8933136424c449789b2125a24dc4d9093542be1a290aea3b70d0c8ed51d785be475a8d2c347234946460e49190a1d3136c87450f3839643ca884c323221147b601f90c8a3d721a443386ae817706a404680bb030205920f9c54f03e547a60b881a6a3cf00dc1a8456d8a5615b48f2c5090c3546d608391b502651fbe40a87ee8f23216c3c851e38c220d443df884ea36703448db4efb9df646ca8f0c2430102089a8efc74d109d47762a685450cf9093e374824f034d476e032854f06f947660e586990d260a0a055c0af0156008a1a8c33906a1475e1918635020a0af28eac4cf0dfa13927c4cf89083e10e421a8f309f133e2421684291e653e267a58441207510561a384149df7475477d84411f11475621684291df1474e25b91b0a3a310b481e4817835a205c0b487598f6a1d628d8c1b32361473e0a3869107fe12228e6c1bd0261059e046913302cd13a626784e8945711c42368a2a86bb00f41ae51cb89b6135c24051c98a8a15c28e3c5b50b66144a8e2c323020a0ae28e1c80f10b3216c42c51c1899e06b425b84e4a37f09242e9825c9dab0ebc1de8ed4a37b3cec8248421208546ee7b0904f0856421a8dcc6cf0dae1ae28dbc339006e03bc8b68350882b17fc20a51b589b6250c8d3863b08c946ce77f8f9108563e3220ac0e7082946c626786fd09ca444419751af831a065c09847798f4e1de28d6c195034604c28d5c0dd082d46a68d191a780b207d28d2c4d909b610428d1c54d0a921ba28d0c1b50261467e1a380dd082944063809100a33b0d1c20a519b8a72012c2b0806f233320a4397c8090e5d465e0de8138a32b0d0c2a18378a1bb071c2a281f08ef7173c86e877aa327027411f51918b1a0224114518f8a3615828c6c5c10b7a144a23bc44508ed0d3619c834ca31701ec10b5177924a25ec0468a729da708c48bb4eb79d6e3b4c75e83af1dd53b4e75b8ed3075a3b028c4c51b06a13b4e1d98eb69d9f0f341d44eb79da63b3c1dc8eb6a30f1b5c3668682a30b041c2315183864217c42fa8300a3030ed41d8904ca2ff00cc8bc517d831a065c099517b80fe085a8bcc52106a545de1de85210afe0ce403d8033042e44141a947bf90121efa8bac18d032e04e28b9c0d3006a0a5421690eb22e34394077474d90121d328b7c1cb0206037c0fa850904fd45b63e0874f8f4e1d3a8b5c3b9077637d272ace55087e109c72c4e559caa10b473151698a0e1424352516789fe140435249438a9e250a8b2c0eb02d1458e36e86d90dae07b4160819f04a145862d7831d013a08f241ec86710d220f28afc5af0b3617328aec6f10659456e26786f909cd4566291857f00f644b410a9157a1ae1d828aad1390dfe1ba233ac34309ba136c1be46638cc619d4374515384a2020c05983a4a2a301fc10a478390c21e0a09dc5270a46415209bc137031e04ea8a7c0e708310a8e18d82a2a29b00b41a7806b08af115c3dc509f862e427a8a5c02d069d45261a1805f01660df20f9c1c700ca09240f95147854e250a8a2c14f02960e8a8a1c7a9228321c43bd513f901a1d4e4348752a27b06fc89dc107027144e634a86930a2544de0e381f29287071c4a151358a5619bc2b65133830202fa898c5af0b9d449e26781b3213e139c888c7b110272054409510f820a06fc16d8138a2171a440a382eaa2070c8435091018b661ba287fc4d906421a8c374435b807e0d6a879c5ff01ce09fa811c5ef0a2618c430f500589f644042d348318a3a0762396c06d0e371d8c22bc8630e590086010901f0a5a3fec295902121e63ab2010c0211c62)) (q (ReplayFast.packedGroup 6 0x4bf634682eaa5f71bbc25184e6a5f306ec27752f78dfa4bca97ac1b125194bce0d884e8a4cb084493252f18ed61d72977c52906a14bb62d685cc8c9f4bb4815864f21394bb63258651205d47fe2ac91fe8d67166c35952eb821e119a974c68b246541ce3138656a0673adc4349033077a41ca973c0e501c2069a837d06f1dca0ec482352e5897212ec25089aaa143428482252e3897212ec25989a2965b1a343458b2ca5c30c840a681a6872f02b41cb52b781fe4ada96fd2df065d485e0d982110d22051c90b82ed25bf1e743d552a7a54e0d3a96ed14304794b6e0d99216a5b31e6c17652d78bea187a956c141095645922bac691255915ce2b984fd0ae944ce0d487410eae44ca96ac09f03524b4e93392d1a17602fa394c729017d1d563aa8164a5934b240a9827aa59343cc964827ca59f02cc1fa52cd8b1608a2965c1ad24cd4b262fe8498a58f0ae431c8280a57303fc95c52c581b609ea961c10f08c94b060838464a57f12d490152bd89ca4aee8bf86aea573134c18c862b04d20a8c3cb8820a4671bbc91952ad8422458495682eca56f18ac15152b58736055c24d52b38c1a03ac7b052b1a3f20302957c7570f454ab63ce877ca407166c90152ab812e4aa639c87c0a54f1584952c7170f714a8e01d805700454a8601e90d2a53f152c1bd52278d2e489a94ec75302d54a6e27f850d0c3d4a663f6880ea52f14ac30f526ba17649aa94ac7fb10194a4e90c909ea2bb03548ae5291865e05ac947c7570f614a3604f80bea517171c1315289a4ae0d42943c1490296008a942c5f3233d1ca639f8728a5071f6c41d85cca50314bc30f52738b5e02743f087db0e861e0441d916124e602fa93fc09924fb169c93dc739106d49863789260a4f316c41e352778bf21ba293ac5b1047949ce11885cca4e31584937c7170ec549b63d8881309d149ae04e80bea4d31b7c1285267897a1bbc27351319022210439f880b228202742d79131063a080c0605265827e1a3417652638a5e430a867c4db219d49860d780910f4d497e07b80f50045497610882eca4b711ec89d5259829e489a8b7c1b322dd20be38b882ea4a7023492952578ed61f0292ad0bb09d1494e04e8211017e4584928d1410e75493e0cf8130a49b0704277524b82120afa8a6d14d017d492625e9214a48f06ac25e916ea48b1a8c24e5215835a02348fa92151022060439f80bea487041415e52118b5a48423d3c32f243202fa358c5990dda13140a0868b07021ac43d3848a8ea31fe43a847598eb221b2920c1470d220bb274ace9504663eea91fc191033e04ca91ec105057d48ee2a2923980b244da3cac7570f2948de1c98496a46b1bbc25c859f24674604273523182ee0bb2917c545226d48b690c832ea457053c24d52298a9e0dea435c68b09151e9e3d3886aa44f0e4c24d52258a4608cc896921b8eea169a90ac1ad24290e5e1cb808aa4071bb490d91f490eb1a3443a85af042220ec8a0879b240608f2911c39324430564351849aa43f06ac90e521b901a204441c88412435487637d832ea4371ac436185cca4331d043d852178dfa0cba90ad1f5227e05aa8b7c6fd22dd484e08282e2a423027c1e3520f8a5615c2906c8410b9d482e09f816aa41305ac89f84e6a40f1a5c24d48478f66211a902d1fb09d1480e0c082eca403015c03b448982821a2c1ff8488a3ff16b42e751fd89ce47ee4098844a3f31f6c39d51cf8b6208fa8dec545234d46d68a685ce8eab030c39f8754a3531f9c3de483d907a1ac28c9c7ed089546260cf8138a3031ac48bfc839101945e6009919ca2df0cbc8afc7b11026139a3bcc7790eb942f60d88091217a139a02bc05500ae069a8aec7210eb544ce899816aa2b342f48fa51538316207a8a8c0bf0b9a45363a18846a29714948f1512f813e0302893c0e70bfe0a02891c00f003203e238ac5250e29093e192824e82cf06a40b34ecf868a3b3a880c339224543ae0e391b4a16b071c8d450a58672453243cc34522a521de7c491bc90eb1bb48af48738a3e44ba1acc51f06b121c618b912690df13448e74869876e4602433c3bd22fd218e016918890c31a54880431d863a464a42dc10522dd215618b915c90a70ce48bc484d84664562421c339229520962c19150902b0cec4124809806a43aa11ec31d04790e4619e83908ffb06bc85a44e7899e139a1b3c33b06cd0db619d836c854b0c6c152423f863a08fa1c6c33d07190a8618d82a085d30c64174423b863a08ea196c31706590cae18b832a86530c5c194434f86720d3a3dac03721490d2e19c834a86a70ce41a94409867e10221b4c33b06d10dae19d836a86df0cec1b74405867e1012206c33f0819101e19f84068917134424543c789aa0f1a3d9c7b50f651e963da87a48f2f1ed43cb47818f6a1e023a1c7b50e85062e40a818a8eaf20543ab47df902a1f7a3d3c8150ff91d0640a8740801b1e9c006476b8f4e1daa39cc7a70e711cc63d387308e4320243904805901220123fbc8090fed1cde404873680a7210c0294841908621023eec8430fb91dfe421877e8ee7210c3b9478b90b61e2a3f6c85b0fd920e643488668ff721a43fd479d90d21e7240dc87110351fe643887f88fb721c43ed479b90e21e6a3c6c8710f1918b641c862c909320e442648039072200a3fac8390fe9200642988008fa7) (ReplayFast.packedGroup 6 0x4d5c6b481a10dc6049c2328db1233e10bc6ce8ed3088a09a458a477b80f61d843b4876521ae1cdc88f8215012e168c2d385af0dda1dec18e526f8afe15f4670937d1b0d31066208c26a20b14e42af50f783e213f40f790dd801e430a6e3c5f32339332e2be8cca9adb4ddc0ec406d964243740364d2f80f601f4667937d1a5d358e14881d89aaf082c016937899ff44141a74ccb8b8e168a600c32106460c945f8c22526a6088a036d35b00da14742948d4480db4d6c0368b209617171c2af48198c9a2b72395c50d0c351c5603d93588b230c8c18f931a80db1cac0368dd70b221c541458cfa8e2b375c9ab8323064a0a2c5f84591851633aa036d357064a0c7c2c88d291a8a14e498b8bf70096082401581d90ed21d8c397806c8abb49bc2ae45918e564d5c38a85e3161616446b688190412358c9b88d570ed20ebc3df884290334d5c6b690f7103230042bf937d19a916465858591181200e41048d8d06a210ec6e345919616178c1908323064a164410481ef03e24c5c40c80170a0e15fc1158bec9617374498b8c0f18b20ef4896925710851c5638a8dd719f51c566eb8cca8c074a240ec4591807214e419c81d90e2a1da43b187bf0e2e0d441a78cab0abe180c2c8875e8e570c8419183250e562c2c6658cff00320a0c28481f099ff0c8c19281ee99df012c0374ccba6ae0c8c1928ceb17e333bc67f81ef26fe141c01c8321064a005c02c822b17e2332c1048c9d045e075a9bfc323064a07c26ebc32106460c9413e827b0a1200640fb4c1386420c8c6a8932d19d52c2e19083231bae4cb467d472b86420c8c192872b1a8a374419c9317181e31641de88430f6e1f043b5912d161607bc0f880170a0e14cc115875f0afe33825fec07b012d1cae3958bfd262e2fda5fecbfd18134c5c6094bfda1ee2ff2600d31718012ff601c931717fa43643db834f0772302240cd0f706724e0440c87c517fb4d5c191832503de07c498b8043002e141c5fe8c01074a0f1440a50f780720ce49c0837f075e15f487b937f16164a2c3ad5381a6ae0c8c19285330a7207dc02c8bfca1ef1b7419086e706460c9487b85070b1e07dc00b8222a6ff0ebc01c81db26ef1da4945c7bf069d2c2e190832304da09ac58550f786420c9411782251ae74c5c5f6472b84124d5c6b9872b1a5235b401c8d631aae0ebc1a787c10ed6075c1198c3a9ac700e49ab937d19aa08bc0eb87690f7e210c1dc8d629b474de41a74c9d805a3272395c53900960cec36e819b00561cac6a58da326ee1d8466790d926fa0db469784430afa1d7c2ee85eb1a6a126c2084da383ae08cc61a472b9b1a1cac4214d8d805614e40258325063e1f043dc873100db1c5c036928b0abd1cae015804b06761cac9bc88628e5700ac6c6872b077a32740eb822f184d3276025871a8e5714e4025872b21b20db42218dc7087a108c64e92851b45377687b8c5e8e5700ac025872b00dd36366ee937d1b1a0ec462f537d86420c949bdc58d011208aa6eec3bd075e31066ee8089188137761908325044535ce6a88d731bba00e4025937910860ef463253798f821cc40375377809608bc9bac71b03ad4dce397806ea6b72c84191832526b613f40f8537180560a2c418536f97d221ca9b6d26f0abd4dae2bf875ea6d343745905367801e0d7a9b2c58307194d8e389876103b14d7628383a4a6b74d6c590428d8a320a349ae536188121f9c3e452718a3a49c4418471b8e3601ba872c0d1051243929afc3c5016e171c1fa535d8bc64d029adc323064a0d7c00781eea6b31c843b4535786460c942a7806503ed4376191832521b94d5601a828f21c94d4e283801703ed4d4629181db0eea43829a7c07d269b1da439b8098a6970f2c06c53498a720d9a9a3c05b06f54d1603e8098a6870cec29c875ea683192c21c8610a67f0ef41a7533d8a5619b430c85090ae14cee2968356a6730c84191933781ce17fc14153358a5a4cce01e835ea66300fc8f85329a652025a3c3c5e301a21e1c167932f81de477c308532d8bea09f2995c07b01314ca639a8764a1cb03bc8728830a63314e48c7c04b06d9331601a8cc181de43940ec4cab8a72463a653c44f233d30862f580d508112c865908ca726323082635c1db0c222fa6424876696432c84191831f18420a241428c6b19560b8c0918be9198a2782610c3231642291c660823318414c9e190831f0b4e0264353815d061d1e1e13987870e9a03ba98dd31b05c54c962348132a64714bc1ae531d8bc61842590cb21064a0c7c65ec0c904b52c8618f832517d22c8465e85d904b92c86015831f263a190c59083250a3a082441887690ec61cbc38b80730aca4a2e05b928aa64314b41ae531f8bb2098a8d5c5f323554c765908323063e2b741718cab059a0b3c4e9531b8daa1b8c33e81270cf52c8698c8ca726360c84191831f164227b41628cab05c64c74091828918d54c66190832326314c765f48cc584120a2c65e866f19894c6e190832304d2329c98cc27d258a17d4635829519894c5e1918325262b01640f753138b5e1732988c6fb0f4f06bc3d3530f80720d2c986d25703ad49de2fe9276a617070408384ef0d9e1192984c0a124f14c1e0838132a60b0604060526789461a2c37781ad2576499a981c45706994c060ac86a309314af637792bca433486419652ff827e))) (q (q (ReplayFast.packedGroup 6 0xedc04b440d801e314c89687610fc64304069802500220cfc61d8f9b00921c4c03d807d1f8641e41d3848318be08d40f384f70a7a1034830844306f5317e00882269877003c61d4c5383f63e6c61dd137046a09044268fc28b2b16547b284251eb916562ca8e0f084a3822425c12d0236069a2cac50109fe14542ca8c3b1096314c7a4820904660e940eb83c50ec243646ee83cb1e81314e27f851518a610947a24c53874a082411981d70ec243641e28ddd084a0f2c79e484b9ece3d1c42583a50ec20f1486c8ddd07963cfa61dcc3b1ece10947af484b8412212c9b88f1898770edc2be807d041208cc0eb87610ed21d9486d8737223e0e3404b876fa6be168a2cace7d084a39da1c1c01307061654629876e9097075c1168f070fd30bbc140438d80fa15f41c6476f8a2a0cfc7068e0f1bc617843b7912d0ece212430986ab1c111dbe280851505160a446fe8dff04fe0a0415382e505de37e46fd853b0afe1de46eb459589fe145401280110ede314c2f080d3067e30ec6fa85950816120c1d38ded090a37c22cac2950fd21f9c3f1876b109620c440486130c22155c2ca84fa98770a5462f8c3b0bc2034c2058483074e39442428e609bbb14e4025836a9baf15fc118918a98b30a9c0fa476f8a021454012801318b237dc104876f21ca3a8a6a2c5390ac11dbe069820926aa3ad4779820904fe0a0414c82a705de3a3474d853b009208bc0f4876f03ad316662c8c531cd131666298b49077e398a629c20914050e361db838c98830a9c13f43838a0214540128013067e314c0698383213a3bc4733823318b21c56012801305120a3c6208ff1205a0a9c1408f9b05de07ec0248fc30e2a075a62cc0d3004a44b43b4874d01e2058c84c438389fe13f40128011001e0e0c7328eef052a316462fc7e90e9e1dac876880901262d2262cc5e101a60094008800f0812102c221848306f60e9c82f9077009601f462f43838bc2034c27f851509fa30ec6f9829518b2317c6a2840b09060e9c76883831691351614a87e90fc61dac42588090c26167c5a44c5981a6012c763837b0886102462c87e898bf0a54069833f0e261d140774c598e9e03ba629cf631eca382c73c8c5904660a2c1488c531e2e3ca414082a705ca0bbc77e8f0503f615fc0eb9157231531662f0912d0ece212430986ab1eb9314e145827f1e2d311e8b8912c98830a2413f8ff0987708cc8b94c318c7e4baa615c4ff09fa0f2c1bc8c27802e0e9260dc03903b5303e03e857d076e43341c64bf7806200ac6f54bdf80da0c8c18f81fd03f60b8c091866f181d084e29480390dba066c6158213050a30c40938c53189a10bc5fb8c472356126c1bf8c4117be4a24294803903ae08bc62f4bdf80da07ec5ef4bf7885e14a401c8bf718be306c1dc822b23520d4a60dc2851862317c2f5852900720ce403684851882306c1a987bb0f7e447c117857f0b46075c3ad85c703fa14cc89a8c5898370ee462f4bf7885e4a225efc12317bd084e6298529007201b45fb8c411836311c2f98213085e31340938ca7186230ec14d81f90a7a01440ec81e90edf1dbc3b1421386420c8c55b8ac104de084a60dc42301aa084a5fbcc530dba066c1bf849b2356311c2118d4483cb079461a427180da07e40fd8d07025e2fda0f2cc1b1bae31946158ddd184e0344144852900720ce4036832106460c9455b8ac1155609c40ef81d90ec21dac0f24ddd81a20a246eb821380da0c841918325156e2b041098aaa9baf10f46294dd18a5617cc336861e9b830c8418f830a9b3b06ac9484d8d82d64a3c42a4213842614a401c833903be078c9b1422b81aa17ac20541e580da0c8419281e503c61d74389857700f208aa6c3c6710c39217e3d9885e9ae71bdc32b885f0f660cb26b4c6f70659290652081df136935162428af68e5713fc3954d29a182079a67dc57f0b45338628485010ae1333e1a991210b45325e1a891a90811319661a8c97183600e499c8c4719c233ec6328295199e202267dc32106464cb2670c32106460c9462f822f184e088c00e827a99ab19bc1714ccf885a034c8b84c9786420c8c9624c09864a0c7c1314bed8466075a590c57f06b12c56242838e83ab07543bac7750b451dee04c84b121c101b6590806d06460c9487b406d964201b43bd8c97164230041168d728ef701b45908c0117da1dec28e8cd516292fb661a822d199d01b6670877b0a3a2c849ab806d0412075c3b4872f0f7e2c546778d2880db33843bd851d00da0eac590832106460c9460481ef03e24c5c64b80170a0e2fdc115834f17da1f043dd857f00f61ce488f9326981330245904cd58f821dac5908c010ef614749ab82091b1a33541178ddc99c32c8498b802b00622f7a64bd31717bd1dee590931726d21dec6e84b15805601b41d5834e8ef74da462c8c0f005601b41d58523046649bc3bd8d8700fa2c543b087690eca436c39b911f071e02642d384b11b812c569b4926f0466148c59093571ad2012c015833b03420c8c371832503ae44b410281f11bae3474284853319f60a2464b812708ca467c6ce85eb22b91dee9b4926f18b208cc2918c0f005601b41d58b2126fa33843bd912d1bae33ec1e08dc1162a0a2464b4b15a6d235145908c0f005608cc291806d075649bc3bd81d71bae33ec192832303e214241028d1d225a) (ReplayFast.packedGroup 6 0x6540ce8c95190e05d4645895f046632826b5c52f06ba4e424afc48509ae136454a895f096e2a826a4c51d0062076a3bdd11f0ef533f62998ce38cea359a64dc0db05011dee03e857d071e08cc03e877a983714a460d4c5da6564aa44294c1180a214f41b547258bc2477c876422b84624caa002c7ed0e49000e6088d8b1baa15f46b58d49075e37149c98da1090a108c001822b1bb61784205800b000a0e3c3e7885280070ebc2be87e50fce1f4c3de838f0006214a115cc5d193635ac6a48dc5272636842118c111b1612146ea83af0afa00e442987b721b61f8c1c7822b00fe33f467193958bea036c3f44c5d9ad635246e293931b42108c6088d8b1baa0ebc2be803710a61edc86d8b1518b94e4e6e28dd51822362c6b58d49075e136c26c8347229e33f48ab8c9b006e10f406888530f821d3c076816318b94a4602d86749ad736cc6d08d6b1bb637546088d8b0db61b4c26c8dc50d7210942428bc58d562f126d9c4db09b2104c8d280130a02430a6b5d2910a5e35ac6d9835d26364e468d6938f8ce2472a98dc52f271935ae297931b0346065423484451ad64e2c099938d807e430a9c5c4db09ba41d29c4c195033a1364074816302ea1214213899ca70f0ec41a95385824e4e0e33e91caa7030cc418a53798a1209fa9bbc43b09b22d928b6c35324ae306a590c2311641347e26d84d909ba0e8c1d0801d197f143420c4c1189b613646088da109ba32fc1d4801d082532fe6088da10a1a4692608cc1118b9268e26b84d913462f142528bc89823375460883bf1b893046018916d19363754119852326fe338c03d857f2636136c26e937702ba02646e287390e6e20dc3b485a706b2075c3538ddb0c3a347c33881231b6630442228cbe9a3f1b4c3708d1f0d0608140928c10a6ef45b464d8dd50466148c9bf8ce30afe4de439987390e6e435c41b87691bae169c89682e526ed4dfe26c84dd26fb02242c683a8a6f300c48b68c9b1baa08cc26b84dd17fa02dc9bc8d4907820fca9bcc33f26f2108c6e253798afe08cc29188671da61f043dd82e50ed6447c89685a726ef1a9c18783311a3e0a441428ddb19fa4da606d935f8bea0a028b6cdd526be45b46a4936387824d6a8b6c02f01a60cfc215916d10cd4d7e0b18dc4a6b7136426e83a307424d5e00884ff06bd4d5626d84d921c94d4e177830aa6830eec1a951dfa3be184a99cc195033a05d293ac0a124e94c9e0d691fb09cd4a2e9458834a637135c26d8c5d26362a7c1198dd4a63731746e284db1baa08cc98d849f15254c6e26d84d916dd45b68b680eca5d711d43f987b8a5bb02842d892dc997f35ac0fd91db197d4a4687b8da0a51f1bec2d681af241a0cb2937c6f923ea47ee8fd85cea4530cc4132520da41a1eba8b9c0b707f145c63e0873119dd457620e8c4b22af136c26c90e6a1ef17cc8d250e781ba104a872c347229d433614a81d8987f30fc8ed8c24a0eb016c1bb50618e064be282fc4a3133941762be8ccf8a42333a802c06524513f0e8e186569f371c1c34146858e021a1279fc51b07e60fe41d585c70696398e952855e9cab146c32882010ac13926973919c9c4314649a04e1f80a2079a58ac07d076a2c526fec233101137ee3ce82ea8e3b08b470f471585160a546fe436389f2102a0f0c03d07fa0d8c72a803d0e3a0d8c7a283ab004a004c0f085dd0bd6389c7108dfb1ca639a47318e490e66435c14082e505de1c52710c2331cd137ee38e803d06c637ec0b18e629bf701f438e803d004a078427c8f450756026439990db071e121473147159bae38820f0c03d0e3a1c5471081e11ca60d8c06980250026004479f8e6302c612146fd80f09e7f0a2471382ef0502381628682288e2b00f438e81e11ca60d8c7a283ab004a08b473180d302c61214995840b0fc61cca0f0c03d0e3a0d8c0698f4507560094007833f1cd2398c119852302c638141448e271c921ccc39b90d70ed2075c79f8e210afe01ec10a875f046a078429987149e7f00442c68f3e9c93058c9958e211c130bbc8c84e05a1ce44b26fdc40b0fc61d1238ec3631e8a381421680d3004a0a54623829501a600f40128011001e0cfc6fd8e091cca15142a18e191c92014438e807d07823942702c3630b2a00f40128011001e38146fd90c71cc9382621680d30e9603ba6fdc295085a034c8b88dfa9c0b0d8c21680d3004a0a546234363807e00f47078f451c121094706803d007e08cc2f085270756003c19f83c11c0a382403e857d0d560d642429005105a14cc1b14f458b2a0d5a004c40900120db2701c33106190d8e19f90db0fc61d7c1c88405078a0d8c221837d1c053c161fe8f049e7f0bbc1144f3d8d2e1252782c495090a0ed45c84e8d8a1207d26fdc295101220c411681fd1c3e38641208df9844e141c89b4c538b1a0e9a2cac03d007e0094009801107fa14bc1aa852d070616542068e548e2b44dc70d440d8022004c0128595081a1c5261dc241226d1c5621684271dd910360088013004a1654206842d084e426a206c011002600942ca8427085a103428a87150412009411981d70eca447c3b487370ec2436c83a876f8afa0edc1c6876f09051c5610480250a2a08cc0eb876121b213fc00883a5078a3774216842718564172206c0d30a0213fc28a84fd067e42747788e6704661c54206448380fa)) (q (ReplayFast.packedGroup 6 0x2f5e5eb81a30dc20af429c853b0a6646b49c591a719652f5e0d186e1057a14ec29c878b09e214cc1038125151e00ac0ec87690e5e2a44659806f008607d2548c4db09ba0dd2547c4db09ba2ffc8ed8bea8fbb00343ae478b89b6137468691db19591dee10493708ebb136c26e8c3e8d9707f41048bea8c0700e4301468998524dfc6224605836245622c0c51726d5100613f830086d736442428da684db003460f4239896212f45e04237a54a0d3a026c33908762c848908866801b00340018bef009a328411c823722ae369a11cc4db09ba14ec29c8580846f09b49bf8bc30062147426c84dd046e15dc1d083ab0472305c38f87690f7e210c1b5423989b2137428e937f178609b411b857707420eac018823903ae1da43df834f06d70f046a74239840e08e2136d37f178600c428e876103ae1c7c1038c170473048c6904237867e435c3af918b0bd617841728d0126d23782026cbef001a4dfc5e180030c0a09b426e84db06fe2f5c5e38c8b046e31bc8ed8c830afe01ec018851d099a0134103820918f22f9c02c8689067e435c3af82150bd608d463b82a703dd013619f857f0a3a075c3b0876321ae43643af8717042a17a42f2855f0b92172c365877f0fba08fc984804d06d508de19f857f00f600c428e84db099a136426e81fd03ae1d843b190d70ebe1c5c10a85e90bca157c11b82390b961b2c3ee9279152210045474689992a0efc2bf80310a3a135c26c8733105a321c995426d8c0a2fbc0068003068a136c26c914f1a3e31dc1d5826d078231fa136cbc70062147419c834f0afe1edc3e090d70ebe1dac6eb826d225918165f7857f001a4dfc5e180310006147426b84d909ba181468f83a30742005c28384ff0cea1e2c3ae8bed0e3e081c0fe868906b61dec2d185c707ee0d3c05b87c10e722ff23aec57f09ae13743b487650e6e447c5fe875d0b451e2e1de835b0062147469693851a720cec3c5876117da1c7c103877a8f1715fc86b875f1bae17ac2f082e519da4da46aa468980f620b486b8215046a44dc5f58123195918161d58bef001a4dfc5e1803100061474302932b0e721cdc3e0876917da1c7c103834f07821dea302c00d17de0eac2bf937f178600c4001851d09ae13741e08ca50b46169c2e386050ed21cdc8b98bfc8c0b15fc018851d17da44b438f82070aaa1dec19c834f0f6e435c3af8dd70d1209b4302813f05d60a5c3c5879e994b00c428e8835106e1efc3b58bed0e3e081c1a7877a990f169c25884bd09862f02639c33104c52fbe006937f18e64dfc67280031786329428e84d909ba330c68f83a30742336400b85770a0e13fc286833f0cea335c29c8bef0ec21d943af911f0bc2321c2d34cc3a6fe000c1e08cdf19ca2f0c018851d19a62fbc3b487bf2682108c8ab8cd8994b0efc66f4bef806214745f6820717de3332643c6a70c42339a5f7c0310e3e048c5f74bc3846608b467249a186a64aa404c47efa1b60e323bdcbfb0246342a0f3c53b0092080c0f3471f8a3a1c7a3adc51d03ad191601d91068b0335c48ed8cc2890f0ec41a7444983661bf4196911123a90e168b78b2e801b000c0ca819d0ef6003464a8c8702ea1d6c4d08ca5192a31fc0ca819d02ea11a41c28ca5192a4ddc63f4385978e10ec28c803326821ef442487b721b20cf45eb84db099a1364242848719160d1c8a78c770bc62f0c32286490ebe16041c2881f0fde343c224844b009e0daa687c4d709b613745da84a513312f1e26d84dd0a7614e463791db19052f0e2f191de9343329464a8c7f0876000c36984d70dc21364648867b0c9626845e1475b994a1d6c00149a1978e12944d04bcb931212945c1475b8a3236cc64585e11796320c29c875a9797136c26e83750a661d6e3ad857d1941100e00990c2801b1dec00684031a1e362c8ab86d30dc2136433d8d7b1796121420d8bc297971b6c36984d709b236a42188bc3178e128c35c8bca9af713646df8d97084a3752687c00d0ef6100c8ab8d8b09ae136c26c8d0f1b7e36a420d8dda9a1f000c36d86d309b2192c6cb8425090a1ae45e28db88807000c6ca8d7b080619343258d0f024e36026bdc6d30dc2362c33d44039b2a455c6bd842516d5002627c84f500110d9620183650e25495604f81b124aa03023adc33d162a1f5c3ad538589b6137429d85391962476c69651df851618426b0c4db09ba32dc8ed8d609bb712145e0846f177135de26d84dd1992476c6bb4dd5890a2f0a006c77b00192ef606483f88ebb02dc2e383f6801b00c46e791571b3617840018cfd0a32361403e833d0da6136c37084d91b9615f46c5867b1b5e107c3258bbd1786100c222875d1baa00326c5c6d30dc24e1267ec4db09ba14ec29c895f9976476c6b3477b8006257c98d8d8b0ef6350c1e18cfc9bab359c02184db09ba0dda67ec3b10066000c28d90f71b3601f419e84db09b213746ea8b8f17222e341a9840108060e143db87130ebe010c1b28cfc9bab37541d890f71bb6366a782d0db0f6e0d3a6edc4db09b22a241ff8a869bab08cc6e5477b9b161b6c1e18dd51bb643dc019851b076a0d3c3dd877b1b4d376e2118f049bab0ed487b84d91a7212146a782331511371601980990e721f041a74d8b9b1636426d0c4d716cd362e87b8d7b1b0a34cc21183bb04660f0c542477b8fa61cd43bd495fa1ee) (q (ReplayFast.packedGroup 6 0x33342c0857f00f63b4c5fe932b0bca17a42d182150e2604fc0b085cb0b92027402791528f97090417792390a0e08923c2c51b0aa600e43c28c33001a09cc1a887c10ed62fb469047858072146c14685530ce2049c136827306a21f043b581d905121e143e58bed025e305a3e5c403185d1e1601c851b008a154c093826d0d9709cc8b88350868f146c87b828d0aa6312c006802f04e60d443e0876b0d96344433887850aa60034017834703b11e1687b8209025e301a365c553001a00bc28d827306a21f043b58207005e11de14781d8868f0a242018cf2851b154c3c2828d196e0114139834708ee32c428d803906a21f0439891b7051e32b40978beb0d9633ba3c5c2ef06250d8e2428363162911de074828d196e35ac6648519051a32dc02286d309ae136c3708553184a120401786430cfa04bc5f586cb23350a360d181950aa611a41468cb10f0a03a423b8132851b154c1468785801a3092146c0390a36011426d827306a21ef4424828d196a155e2228b62851b136c26c828c868f136c26c80d301a232d48728ca8851b0d1c8a790f719520a346644477807a09cc23486d30dc2154c931867b16d633243258cb688070a9c1c342198da61b842a98295051e0a2410c8cc91a4e340c153812f0cf60e1e19882e284330a3c10c9323025e342a10cc289051e09cc02284d909ba0e1c9918cb11a1633b402c82a718b24d542fa827f04fa07bc2838d39003a0b9417782350752334c699807f0b060cc410c82e30eee190c3fb8476870f4c8c69f4273880609cc1c390f7087a10ac6cd4387a1ee155c69c4273806a147420180450676001426d84d909ba1e2c6588d55052a10b469c8347229e104c8d28ced019a007400c85090bba14341d48d33070e2fec8d38299226e09cc3c284fb0482160c669478b888210f46e743878a3a0cec025881d0ec24364389875f070e37722abc4271a85100e2018501234a14bc3c5440381d2155c2018d6b0f171e2c6e7842d1b351e2e21f84271b51100e26d84d90806104a3aecddd0c931f2c3b445578aae43dc3248dcf087236ba324c43f086636fa2abc5570866109c6cb45579b3610846d740efa1ee03a421984271ad6365a022c5530fba136c26e804501de307c216842b084e35dc6b391db196214bc86e837681df136c26c90f7082646946bb80190a1210fc6714045808a03bc547802b041214743248cc0808b034c0688557183e17fc02246498c92358414a828f1aee4e3c3c54675854e0b8a324c0ef01d206540d1932481df03249c58cb300b203bc284850709ae136c26c84dd0aa60fe41f985c7075601dc6b880110026009401d803d075210643ae826d1a5a356c60f8233085641722abc4db09b203340698419183d1026149881881df4a44659855301de10243ee40ef81de01142ab878b25221b4c37085530c9234b433a8d770cfa206233ac6d30dc22fbc297868325ad192607780450aae1e2c103851d26aa307c9488553007207643b487bf0eba003421593411acd03be9488cb300b2068c370826701de0af40fa40efa52232cc8d3923917ce147414482351966090466b875d006a08b403d81db0ec2435c3c1821509f21922002c5530a6614ec29c8005151e4a4407787dc8aaf4a4465040ef8a7614e40028a8f01de14cc659840985120a3c0228c870f150016002846900d2068c0ca8bff01d204ca002c5390a76154c3ee85390a7600142ab8d76808b136c26e8c76800b14e429d8d611522049c5e38675270a00b45ec853709e213dc26690f7183e10ac06983510f6e1f043f1874f0e62102420580ed02820824039806f0352011c022800508992a465ff8069187d19d607785390a7619d43c5828f17fd19d62a98cc30a662a4407785390a76155c6bb86710a5e187c2fa828919e1155e14a80ef8a7214ec2a98bd718de35840978a8f198614e429d85571aee14cc5488cb317ae13c427b84db09b200a440e87610ed21e0c3a6864901de307c33a841281df034c21680ee903b08240ec45578a72155c9c280e90a7631bc6b58d608aaf14e429d8cd90aae11042158c831aed155e66c85390a7613c426d84dd0aae476c8d98ca926aa307c06991b68aaf336401b84f117ae14e429d85571aee0d443db878309ee14cc6598649236633c42fa827f0ceb00640fa464985320a9c67880d104e5155e66c80370a7214ec5eb85370a6a13c427b853323c60d4432485570f821cc440e8cb30cea4e2c021806f151d207601b83510f7a212430982c317b2136c26684dd23b62f7440e8791236633c415082a713a12f7626c868b13b52f6626d84dd17ba476c5ec4cd98a7214ec6378d6117ae154c661c12704d932965f481d8994332cc643c05918b1320e87b8c1e98df31bc5694c798f76447c2d04c6f8a7214ec63c8c6f1aed31e629c853b0aa6107c21c8c79183d31be29c853b21ee321c60f4bd78a7214ec5eb8d6118de307c6418c87883633f2641c53b0a721e2c2a9820717ae358432886e10da61a0c5134c6f8aa631bc63cd15704d931de67891db195131be0d1819517ae03a409a4bd797ae2ffc61fc0e92359307e26d84dd196a476c6af4bff8a7614e45f3c5530fb92f5e5eb93550a724e2c6af8125178e2f9c01a80d309e2154c077874b0f7a2fbc1a8938497df1b4c370932327052f9e29c853b085610b49c293231aed) (ReplayFast.packedGroup 6 0x54420b4d9580561c7c025872c9b17208c8608d709b03043c15f4d7b8a5e0f0a6bbc03903b134a669487609abf00e46af4d718a7a387a67bc0e319ed358697384169abf4c3460b4d5b8cf215ca38ac7151c1e0a247134d3399fa126a0b7d0f9071d05b6075816d02ee05ba696c03503ad349e14a8d268d6712f4965917f0d65349e220828c9a4301840fa4d1f85c215ca68ec59b0b3a2d52687c15906013436032913688af115c0394ce580c23392681c617062934062cd859d143933f60ac814f062533de178828099e33cdc5478f6499d31bac304865699b3336453082c514e1339e890885299cb0aac0fa4cd78366335a671c47b06e9337617a822899b30b241698a5899af1bf4669d26d213d333632690949993016c8ca4cc3a38613a241fc859107d330682a907b07623bca65bc0df04fd28e64e38a190b3e28e265ac05b06f132ce731834e996303c40058098995b005c1134cab8a364a9a0eac52303a9311e0188c46995343dc724478785261e1a650c5851d9d327629091008427319410944878066121a64bc033267d321e25192e88d671bb43594c8389864aca63bd317216921e619288788f0b038c3c245e583621792146c5290519207628e881c97db00c45f64477806a11da637c033270d30fe28d91e68d0b0c843424c3b8a763952614c033268112262558488982f14a460b4bef84622fba38fc02b0e3d2fde01c8bf6984b11ec9854c218382496a433c33910cd218e19c8862983f136485b4c1780720d3a5ffc30d062a05341804bf58a36210a5f9c529087a0a32004c42d00112fbe03d90d097d714941a84be781ae03e25f1c63f25852f76295866d2391150629f85410dd12f6e2a28c3a97b318a41514bd7829e12625e7c06306ed2f360cb818f02e92f1e2c283a895eb151c1bc4a9180be069a547c43b08823d724d3c9a705160a247a049a79e1e0a547ef498d931a3fc414a8f16931b0a2c1448f64927f01b40fe81f91a39084e1098c3490e3468c85481f48f0b06740cd874ba4ee0a021a1c1c70686153c89c404588de0112392c4cf09a62f3a365c3ff09563d3214bc269052d16ee2dd85128bcb027496891f488331bf443843c98b361bb42e64365813e16b41e44347838a1c44277428d807245b210cc6d10db21ae2079c6ff0cf501e685c8130809f06b40b540458dea41ca004c035052a1c92002c045067606540ce84d909ba154c027800521ee00246288d97001a00bc07481751b5e058c0798219051a36049bf83a319ba01e46dc8231077e02644c9898d06ca1cca146c485076a264a079c553001a36bc9c483c11b01002687b80091b3600242a980f301d209b60068c5681e70114222855304da09cc02780050692136c1a386ca8013011400284d709b606540ce84d90aa603cc222800923da05d410c828d173a12bc5e6428d89b6136425d84a51735086626b84db09b226444d284a1134d002620d844509b606540ce8219133605d4074800d001212141e08c448433106c22284d709b600242528bba81e743dc02785531896003420c8553000a43dc625800d04e6058c0178349051a03cc3a58767043244b46d3441981d21b2a004c4db09b2111420d8bb8800b013c2a98005001a31440048553000a09b48ab800d0bca146c0228c2f189645742f580d5088a00e464b4403888a3082004c553000a09b4027800d051a42cc15386e10aa61b4c3418c5100121944619400989ae136c5ba8b8308d62daa002c00504e6179428d804f00121fdc67b4009851a1e1402c85e504e6013c022851b006e0d443dc87170f6e435c26c84dd26aa17d46cb80d3236e0a3c68a8403054e316432181ef04fe09f42838cab046a007417783a9039a33744128d80800b0a343c280590bca09cc02780450a3600dc1a887bb223e1ee438b87bd0fea1f043a787b70fc643640748601000a068c26b819509ba03241fc83f31e7e01dc09a85c70756004c2ad84190c86100c49f91b7051203b46798d01088a101c00481cd08ea499c2d3493f81a6034467947f781a20a248db40f381e603b406680d1083233cc2fa827f051e0a9c68847dd894a24fa3e5c2db0269106626d84d90be610623c2c0e9009e1b2e0ca81a30265179602781a3032a1b2c07481330bca43dc69c45e58d9609cc0278d3f008a136c222834784322bd2027c04f0bca353c02785e51872013c2f28005008a0cec14683470a3a1b2c13987cb19a600d487b8d390f0a075c3b080d300f61c4c0258bfb043233023e5c03521ee34e43c281d70ec24dfc699857d0ebe17742f58ced05de09f41538d0b051e26c23c2c23318711b2e2a9800d187117962f2852f0aa64e3413645e9a6fe08bc61445e581d235aa1a3c04f040e0d1c0748d6b040e342c104812f17f50d1e2a9800d04da049c619404f809e154c1a385e90bca1b2c1a3804f0a3609cc01b83510f821dac23b46cb824a09b22f4c0450a36154c01685e9001a09b46318c9d03b2075c142822f185e4e5461445e9805a011428d86ca8bcb146c2a98be3001a00bc23b827325110d1e103804f868e146c14685530f0a013c338812704da09cc0698403025e46dc104828917e513362f58580809f154c619800d005e011428d827306a21eec88f87c10ed61ce43db90d7068e034c5ed8785051a0cec00284cd04122fd4690912d077a08cc1448ce90f96))))) (q (q (q (ReplayFast.packedGroup 6 0x1da9f7c573064a03d408a80f7024a05c40d382470156384c44553eda32209429f5c3e904c949a693482c0a7d32b4c9eb8ad6a7cf15645c4434587d60d129f2c1af065d41e683c9099090a422a1a2c3e904bd0d061a2834107854f8e90c80bea7c3041409853df864a104c20892e70bf617dc12586e8a7bb412c213903ea7b717cc208522da45a030a9ecc34704c94a3e5ab8b6b124e2da45998a030ab24a3a41fc6f30ab2182c31385ad107e173a9ebc4a90c0e46ea3c7c05b00ed05e62c483a082ef05e40bb878ea06f1eb43d487910f3640dc15153d58ad2159c89c52dda5ba4b6a002c00500054f36294842b01a633129cecd1f04c94d669ac81d2a64f1be49934d81879a03624bbc4b7093e25da41fc83f0ca500262938008890f146c2434c978a42325a40ec02b10392fb62918bec9a1b18fc6c04b758a9e3432586d3cd273a2e0c2358b7493c7278c9ea8b0d16854f5616582d716392c361678b0e95eb4ee457a82cf05ae2c3258cd01f03fa3df257acb1905962cea1e8c3d115e94f4e10381f91f254f460fe8f84a79f3dfc0fe9024a73b4f34238939ca79b2d9c5b5846f16c5291652f81df14893a46119822f1d213f067e08eeea797016c57a453f8a7e17129e4c8771f1210dc20e8f52a78f129459a53c580b242929e1c353098e4f0640087baa77f12bc25d8bc0a77b021c247815a9adb14a401c8d6c9f7710b475c409582c603c400580949f2f42640fe8f969d2b3a547dd53bba72248728fec54903e11de62c187791049173637c91fd0b994ee64fb8a0d059a27829dbc3b11abd3e962be857f1f49474e23891d2a7234e446f34e6594ce106453e4de593ee1064504472d8a3a012c39642019be608046f249e3943627e416689e29c334edc73282011c314ede10581ff1f314ed69da820503f238629dace3703f63e0a7d5ceb3045a3eaa9c8c23327214ece72d81fd1c29379e1198de6a72307ec9c84fbb9f7608b4772521da43a3e640fd8e64a43b08240fe8e18854b0a9490e48478366211a9b2c9b719ae2712423c1ad12e90a9642382a480ff01fc9b253b1884210cc84353af887210c420f8f4ca75b07ec74453ab840a07ec7c253a99bca07f46f953a7a17247329d2cf1d1e5a10a479153a385ae0b3c52c51b781a610ac8db52579836385e92b8c169c273e04709820703f2385a709ce131c693e06102820903f63e029d0c51d0a4614a482850a58a9244da7b4c549049244da709c1fd1c25391672284410856406a722d003085a3fe271ecf83045e3da2703c04b2149380671e8e011c0e10a47074e3d9c7a11042158e589c7b39142168e3c8c27178c309539f8bc2184a027c1ad009d4e762368b70a73738c40fd8f7ca73312040838466a72f0b5c5974a2b941a28ac501539593ee335c50453939406282425b8952a2a72834501847114112ab65888b4922a62ab27b5c20903f63daa6f3c22f1bcd4e461178e7e9f8308b47e0471d8e3a37d274ac22f1d291cb6015872d03b14e3e85c813888af210c0168456a7134e248239055083e41029c4d389083a10d48465389a12a10a483f521b8466486a961c5ff25854e1e29181d8a4fb15fc118807b24fa025a906c6fb241a487a5c8c4a517211e860988137020e12023bfc23320551b9e3d0877f24e91b9637386e5270b4b9c20953839e9a10a479a53778a52357a152c6fb0b9908ee152907304754dc60d9936b8dfa13a488892daa683211c90e52bd8c1a4af2661c6f508de330c022533f832e067c04590b8a64b16141e683a08f1f1e3c5ec47a5863218a4164826910421e5c3d2920997b240de0bf82eaa06706c49044eb78c0e11c425a92bc90d33adc8198869077e0eec81b5209811e12ec9044dfba24e30c20f4c05103d11e3e6fd878ea62f1d3c41550738efe1e4a42fc85f20e54c2e23d8134a5d306cc2744e1f8dfa387a961c0e7082d37560288dd49ceb00c473a52b7875a0eec76852b3a0563ac41de8ffea55f187c35c4f3987623ce2954c5f504fd4a9e1458f18a54b2b7c56c84a315ad4a4625284b716c94a262a38374a4f3070c277526d89fa13fc2e2525b898a12c45d04ab98c4e2ae2905c585074947d600780110169479e07182f104f5017e02f83788b0f161c11351e384d24ada8efc4bb1421476e04281a6a327127440783fd2325475614890949f8711c47e142e7a55e0b9a8d9c5870449227e450889f0a2546b629f856ea34b0b4c22451958a1214342e2518b857a0aec086913682d3130c0b45165827e45922dfc1c703960aea2ddc5bf0b75195e37586070cad45fe7a8841d1e7145ce30a86b8a22740848898ffaa2e30b1466b516d820a0b7c8cb515f8be6187a8acc6ef22b145760a781749f871bd430584b31f85387e0d98e1ea2b312e4270515383be3bea027c04f09c5453e1df8eba97532e2c5b6860b15bd1d665d4860b15d105a6357875902d144063068adc9f873f0c27050f985de0892872c6f509d14376047895ca16f007400c80b4a16b043c160505d896e138a79fc0ff0895205e40b84e69e1f0b7433e404fa27e013a767c3050501398e37784b509c9395604984bb1c9f06b49054e49893612540a9919c9c3f12ec8af909e9bc31be42744ddba15a3acc75283af1d511aa6354881a8a07399472783b71be501e6282850300f1375629e836e9b7f0ebc4294db382b2) (ReplayFast.packedGroup 6 0x373a139c2732642000a205c07d09ae137400693350756025c05b83f91996372a150c0d1052a3312136c0cd181a315c01881770a52075c3b487bf0542135c37084dd04da373c87b8d9b085610740068daf199219b49cc426d888210a41368c948543219c6e540cd98ae00c40bb84db09b214d42058dcf0a4e17b46c2937f19be01ec15081d70ec21da43df93631a860ce41a88713085203342098d9a854300c40bb817f0542350c1e0852d09b213741d1801106bd0a869bf8cdf00f6149c0188177054218241de8dca8c134aac42142a189ba00c40bb817f09ae0a822f6c40b1b9e149c62b803102ee135c26e837f00fa17b40bf81fb197615143048d430762210c3e08739012e02dc2ec83c307ed182629690c68bdb01f419e8535006205dc26b84dd03ae17b43b087691a861c4c39b80d1192a00342968609054302dc1504609812e0eac1ad440b8a6a102a2f6c1770a524eda29ac4db09ba0124025895e8817315c20585351b0a0edc6e545359b960ef49b18d428817315c29a8d8526fe337c03d840b1a8614bc87b8d9b067e17b406680d101aa182464a453598ae0cf403e840b1a8617b406885348c1333e401f93690bea03e418386208bdb00c40bb84d709ba1c8438c87690e6a1c7c04b80b70542000a29ac52f271a3252205c03102ee14a46af817f03f6081465d8d1b0a8a176489a42e98192097a150c5d907f10a5e0fe800284db455c6cd41878a4e32949cf41779b9608cc62b40d181a603440bb417f8006081c10481fd1a3630340028dcf02fe09b4139829518d6192c0978dae82ff178c2f0817799f24d546cd414581a610b42f0840a828709541fa40fd9a52075a029c2c904d218a434686eb0c1240dc3c681770f12215c4328855052e33a432a86af0d5a00d423484330a2e03f43cf92ff05d60ba40c0817f0306050c0a2857f045e2f643d287930f2e172429a8187041207f407687450e921d1c88f87f30b4612e423a82a10ebe1c4c2f6844500a50a864558347119d061e01a936d03ad03f6304868d0dd609a4164878d10ca1ab4357862910ae195428b8789052e33a4234803501d240dc0bb88550e760a64321879105422f640fe853b030a03ec0c380fd0f4a17244fe88fd068e0b8c0e0813493fb10cc25e80ed262e157a47eca3113fa06fc099825900d2030447e4177859209a40bb478d8f1a1e6c90447fb895221ba3a8c4ab255a1d4443747eb8ff61faaa21c5d90d05170619285c10dd150ce0ab9432a883020c1d2543f836a04ca1b3d0d906cd50f634d8513073a126a4c8c4d307ba2642a1dc5f10be62f5a436c86d0f660cbaa1cc543268d50de2978356a86b0b84131543382a6008aa15d429285550c62db91aca48b05649224bc189a2133c5e0469b8d361a7c2894bad89aa13445d64baf89aa133c5d7542f84822dd2a16c43b1b5950ae64984391b5950a6218843f191d3c160198f052829432e2be838921961682a07c389281e5072a13c7070c6619eaa12cca71b49508e01e878e9ac7081c6b15421981e1834896541f852a2072a0ac4d509a25052a0ec4d1099e5072202c4d109a61784202541b89a2134c21485e12836214aa0ec6ab098d506e8d48404a8330eac1ab54178fea1f221c4c4d509a215f41c4534989aa134c9a4541580fa0e2aa09c1630991101e26884d301a6101aa08c38b281f436c3ff540d81ba008aa05c04b06d101d603a9196a81315f41c754078f9a43643b588230e3e16748824d578092355a94cc5ad096e4c9a038c47d00e111366f092990899501630a86170b75500e19186350dd1314e0448c52a7f701949fd54018ad2159c28950a9a15207da9ffc29505163c3286ec09121b94ff61458ea0a7f7153c1bc463b8c761192966c2f725994fe693b827c97532ea48808ad30c122daa635c52718d544063039100a7ef17ec2fb86e8a7eb18dc37485fb08cd2e5e5cc8ae10c122e5a9f9c54503e94aee2f885ef0dd1217e0d786f710be0cb20b5c1a9011a05aa8e7c6990601138637784b50c1a1a3495d84e09a2b02848e74d139a2a344c0d353ef8ea61eac1944cd38df606cc66953e98c6218bc2895219835e48629f3c2df2479486690c80c0a7bf1be497953d78dfe1ae2420c13500761e3a329c6f325e6203c40888591082194c36385cea57318540794db180da07f46d8407388b2018c1bd40718c661192000c073000201c262ec3bd18b94a261ba9289255f152c37450798a8215aa1a2c4ff0a1a0d1280dd17d02e93e5e60f8697250a1ae2596c70908fe13ba4f9c4230876422a4f4c0f701ea0c9405581a70296497a1a2c695255d00261f580088683071c1284009868a0fa40dd815d09ae4fac3888347061211fc23d83dd0ae618741a0830306624fbc0ba8bcd0262053c0a5814927be2cb44f48a0f17162b7c16a93e7205a3ca4004901893d3066430e857313d227cc12480590f0a01dc7cb803d27d218244c682d50ab2400c81490ab16d127ce12886df178e0afc13d89f31f2f2b740e68a8093e727cc56d8ad315ae1564303907893e718244c682d51f2e1564809901b090a2dea4f4c19913e627a2596d191045228b627f835d078527ce30e805900ee283401e8a0327ae281a4f4c2510dbe16ac15f8a0d13aa4fcc37589f313d228b459682c925714fce4ea86ed140e27b44f084d10d161e929f8c0150036)) (q (ReplayFast.packedGroup 6 0x139242fc60b05a6217a8bfc02d1b4545761828260a073023476c46578c520b2432b50359862120276ad04b1d7e0ed481a4cc199823b5481c83b71d851fee7df87eb0ff5452e0d88cc5012249aa7dfc3ff1e7d3c06780828b1e113e7e7cf828b1f7d39163778e449a2b077468a5111884240f2872c41b1e61437e0cb81348df71bec2e74d95828236522f2c08f0bc942d634586f10d5d41fe03e822d0b06085a6cec08d1b3941be12b8076a083067437450319a263aea6bbc5291aed405631a82ba9e2b3c549ef4fed8a4615f497881da9fd314a49874ecda0de3b3481883b71d753b361d78ecc9fcf00ac291877503ad3b361de8ecc9fcb33fc5f74fe18516452a7eec6d70d9a19fa0f4c53d03d13f6e7ad842b21013f5e23493c89f5f06c405f4f6983624b442734489897a06b4377846b09124a542724f59855a07d245ac209275922861448fee911b228444688b49e8b4ff4776488d839a223278ac8110e7e4bd2596c1c116593b5e841842b1eb93a4683e904508524242722d2f722224f92712d25124e937ee05990de9b9f4d7c89380e30b510b7616e863506460af415d81a3021a3da437445fb8bf610426e5c1b525c137060da915c9b77130c4ca448d8dd212346234db59e523ffc21590189b6333f417c91689b5f0f8c65a4dab8a9618fc9a34d9ba1e205d26cac1ad094a205a4cec4a1097612cc4ce4a45948a26fa6c2c4bd035a48ca6bec0870751359e2a58633268d0d7e1e0835e9ac312e42598a289abf16dc9e54d298a5234a26a8cf5b05163c4a6a5c6ff0d05350e37f86209a770204041858e9a6b1b7c36886829a5f185430b85129a5300e49868350999b333484947f38e161fca68dcf3b08623cd2689c7211dae10a4773437d8a9618cc1be4d0782821a2c24544638c66118a67cc037069d33d628d853b196533ae29d8f7e8c0714a43014ce9a24e442266fcf4521a5336e083863308fa118a66ac1ad094a139a665c59d09761732664d12b182d33160d890e4997704146904cad8c7e42d2652c1bf27c132561208c4c87070ef41c183bf1fad323686e890298f70f2c5e74c6b846a2fba632c3cb27f5315e2b493e8989b02242c68226988f4fdc20b4c3581060f3c1d14c2b83f62fb22b5c5090a0215aa609c5d90ae50e0e1df83831e2a0eac8f7435f98560f2c1af800f00224d741bc4c0d87960de22cac5d907f50e0e1d583830026434a206c52f0c410e0e2068c4718260eac07483bf07063fa462b82951bfa1d9c4248c0d18d50e0e03483ab08d231ac626855306ae50dc86983831fc910366238c13077e31946268c13075603a41db933b081a0d5c27f83ab1856434c0088595074a3f9c1e28c34881b01a47f08357286e10348694c4d875646747f4844f189a31ae99d8fec989b145c8ce8443189931961df843918af0eaca1b8fee989b3f7410494072631311e1d5850106ad30d628b8fdb0412501c6ee4c1387560efc6094c2987564a82609d2a11c49303610480350c96388427b9270972f18d49f34aad896e106252bc1af011a48b2520cdfb221128f627f850d0c4128c61048d94834b31346da8a4119b601ec1198a3d006206943b4873701320efc6d541a59b6a01b40d081a50326066c191831f14622fb46dd81f91b6233546894a419b6a08cc0188523148228f41908325063e4dec6be830d00fa0edc353927e946328c48964a4186420c942bf857d19b64dec6be4a3186420c8c5184a3f887630a251ec15d1b8128c614a828b191a4b1467a49fda4ee0a0a393c7270e7917862f080d3265d26be123913692bf035c07c811523d105ee1788282818700eca0640bd817a05ec06148fd8326068409948cf813e4ac41b2448b89ce4a5424546c18d820baa1ccc3991c9122ae27e85090c41225e0f881ef0a0e32b2432c0b327ee358242bc2230102476a42ad25101811fce16e87a58c6a1a0a3cfc5af0f2f1be48fd93de8f2706a4929478d9c8a4e923c4caad13fd1d665cb91010eb108362ac820c8e931b7c9e282be8e8f4ffc7ec82891e751cd6294851d1ffd1c8620e84351dbd1c667fd901508563c92389c50709fe15aa1a0c1c906811bae5f18b751a191ab631a82bc84e318d491e426f9d223ebc1168ec083c70c8c37586ad186a34bc018826f18f6078c6758c13052a09c452341e380da0c8c144871303c6291a137cc35006234bc35686eb00da0c8419192c519d61c4c0f18a4705160a146a88d0717be26ca0f1c26f04d2077c0f1889726b11c4e1918325147a09a451f427186460c8499b8d3501a6319438982711a7610846238d4a8e270c8c19093371a6a0cfc0368c65006234bc069832503a61d8438981e3135d1bae375806d06420c943568a408dd70c8c1908a570d5b30d41198d4a8cab148c3ba8bec8abf14ec2af45ed8cda483a29ac5351eb2411c215907e8a6b45fc21b842120810cee08283230675102e08283230c7e0cee37482c105fa1e12150c57f0b4d09ce4c78b99097a2e4a0bfd27b265505de03d871281a319b424040cd98ae00c40bb80d102fe176426e80cd181a135c5de426d87824cd2068c0cd181a136426e826d1a8603446c28273074213fc999427384da350c06883c11b09034606885231b95034662b807d019a30341368d432716359c19d803102ee075c3b487650e6e447c20580d10e42014413993230542) (ReplayFast.packedGroup 6 0x1be42d787e10fb649cc3c08743101620ec8b0823f018202fc27393130b9e012401383bf0afe145c10185a726e620d22f2c4bb0bc905ae3a9816a8423084437392649cff14ac3104ad595aa2b642358ad29523018c5484e63811e44ca71ec08d0f4d384644c81749aef236c0ba4d6b87c60992151c3df04c906160c0818505450a962d6859d0549358e05880229a5f06c475b4ccb828206b4245445f88be2f8c31b827e8e3700e4102871b1aed102e0ce840a997b0be41874ca994824fec6864ca5835a332a62bc6df0da219f22b2c46b26e1158e2a2856e89e3159427885628a8f151c9574a3f8ee235c23f5c7eb1f7d27a61688e1e911b223469748e1911a315a061c88d0185237e446943c8d37223434d48dd911a50ca46dc88d250d236644693d491ab22349f448d3911a27a2468c88d249523364469404919722349c748a7911a4e9a452c88d267d16ee44685ba913b223492f489b911a463244cc88d2545225644691c6910722348aa4571911a408a289c88d2271042644681088a23223485c4023911a008a194c88d0a250a8e3d687a90f221e6c15140a189f20d6200ac899002a007c11a8895058e144412e825b113a0284185888324fe06ac45383290ae21ec2288c899002a225416388a50a22072c28281c706623dbc134828b11363e14464c3050c411abe30684b50d5d231e0fe8f2891871764456c5051191229600f81df113300540e581c71132471400a8895003e08d4161833105be097412d889d115a028437b830b11060cac93f87b1114e15c63ab86bb1149006e11782331cfd00562b888c30036005403b88c6918715c406488c68ae307240e58331003e08d412d825d01420c2c18a91cf033a1a6419085050a16230c2e986630ae12326285856e918f071c0e493b5045e231c0fd82051c79231e0e381c91c3a07e470848c59eda08b474548c3838e07249dd801f046a0cc465e48c180660d3245fce8103fa3ac245ec19b208122e60d69164916f10c481e46fb8b5e1bea16ec70b05b922ce1d88f04916314746b148af807243d2454c6fd25d105ee071817a9147149451f489f85b6329203ac10300e9224631792b8910f4c6c6b540ab911a08d400f80aa812b00bc04a4817835a205a442c5f319511e7626093be8e5b082439646bd88724ec235dc1ab2559028605081c70392176406493ba8143028445786bb04b22274442916e8d770fbc45440a1803e1aec0508211078d028635e83e707de072c1838309003e071c46188c9118a06cc2d880a11122077c45e8cad118e4dac2378b9711951af618488868b4314842d046bb8612007c11a825b060e0c2400f83ef07ce227c35d86bd113a4b7445146bd86120fbc1f381cd113d1aee00f88c911a6237416892750efa45043ce87a90d7a0ca435d9230913f007c45c88b325ba22da2bac1470ae9221e443801e912711ec8304891a5b6450c11f488f8b5e0a92444c1ad22b5221e11a825a8d7b072c0e3832b25b60b0c35e889090fb00cc995450f846a446200fc50f003e22a444881cd11711af616591c51181143e28885050a1e142c44f86bd1162094c46688b10d7a06cc44580a70682032412b85ab038e07249c882a511b121be9e98b1880e3041c03846bd8d7a233443788b090f71be42d691b525e921be12a886e8d7b1af4443486f90de007c1fc46bda5b61ec43a081b31162071c0e485b90bb2094404d86bd0182222444546bd8036005443d887d111201dc35e488980d24d62443c01f116221bc1fc4885896a2292440c4711cc521fe8e7830a8f5f3e0c0fe902a803f007c1f5801f0012007c9f883e90a0a142c2b785110a0a143c285887f110a222c44f808d26f51af60e4871c878f1444282850f0a16227a1c0c09f25ed0a760e581c70392065c0cc9268803f22c443781c7039223549b1932f04aa16e4128809b033221fc287801f074a0a7400d80150702227444480910bb201dc9bd43818a1e007c1d281af1102221c0489261017e224c39d873f240e1f6c3d7888f07024f9435e83c69103006c00a80770a22141428781c70a1607242ec9354853b072c0e381c91102228c46881af0122483c18b92610e761cfc470879b0f5e481c8e788db118a13440a3869127ca1ca417586f706520a7446f82c3202a22fa9bdc1c7116b22d49d4532fa65e4d8e12b85050a1603242b7888b26b31444282850f038e142c0e49355a43a4e4444f532f87ea21be05985c306811fae3f5886e8ff718ac3fd46c1897645ba151c6c10545210623e8840a4ff056493f45bd8b7a094297bc6f72431210631992c1020e06fc12c82e1108244f28f4d1e925ed4c5e120825ca61f197433486e8a61b2e144c284b116f14bfe6d5923ca5e310f421590169fb716e43a44f898dbe1b4433d45518c62154243bcf8910ee3f5c7ed52df807a01da968c6fd24311a868428ed9076e419234ec88d0d3a1a84a00503d886a107c81e52b1886210bc20d9042a55712ac26184b717a54a56351830e815302cc17080a904b5248e0d681ab0352248a93fc1cb03921a8c180526b911a067c05680b10272030c09a5253819209927a6c3ff1e9949462598418a45b1cfc3d783289f7f18ac7df5165896e4592907c091017d48262ec8e129bcf4b7c885471d9bce1c723ccc7990ec547ee385870704c147a685d87fca3b718d415f44e58dde))) (q (q (ReplayFast.packedGroup 6 0x3a4a685c5d3235933ce2c483a899db124445e474585fe08a211cc69b093503c634b815a81a7034c0b1802f04721d1407844d780fa135a1cdc8dd0736022a670c2e10e1619fa65fcd51052a0a247f54c9186161a1418a4c8b85120a3c7e64c7f950229e42378a7c930712f4251898298ef292c5638ad715522afc90b8ad888bb117494f4c69a2922dd2631c643220211c425a909098bb06449274c51864604140d34c4b836e220a053c1bd014e069a623c2ef224d30e6217847498674a848f78132985f1c0c2774c078382041c9854bfb8a520d2a5f3c0ab04a12f56030805d034d01be025820b005201ba5e8c5d901924e725e5c2fb034d1fde29487f6978b2f145e58f5308763cc25e5c423084a3cea5e2d3831ec12ef604281a695ff18d47874a91952229fc539859915052a4668e8b510b3e2e22428c3a50746162424c47878a4e0a2401a931d0f0e21443b584768007000c54845478006151a571c0031c212a96001930e9547000c9fc4a9f8006366a246c00309192a760018c469533000c6e5495f8006257a2d2c0030b49212e001884a90af000c42b49fd800627f22e0c0030b810cee001833a9527000c9c24a6f80064fd23a5c0030e9529b6001907891a7000c4694a6580064fda517c0032575276e001928893a3000c85449ab800648024d1c0032805264e0018be69133000c8784871800621c22a0c0030a811a160018684910f000c93b488380064b82431c00325cd2186001889880af000c02b424f8006093a3f4c00310c11eb600191a28dd3000c63b46638006198a370c00311051b6e00190e28da7000c88140d78006035a35dc0030dd1069e00181a68d1306ac9f786ba8c2706d45e681348bd34cdc1e0922089bb235433f44dba5ca264a263c803098d13662fa87e889af44b40189328890b1424280856e889329242248a5288bf1d8c38b910484eb17ac13a441b8a12187a1ffc233077a4dda1b1c03f01f10a5e6ab8862819b08c462e40038006033211cd0db0fc60d8a0d1c22f05410656184826481df32fc1d440d197962df2006d36902e90016293828b0c25000e0018239001a0a5c00240458b8e0cc4929400d801a01140d1819507fe04e2022c5d909ae13745de400d847219bc295861f047219bc67040038006011426b84d912ae288c2528a20800708e426b84db01de109c20d8003001a0344297938d1921003611c800301de106c213800d110e3142001c0ef0846106c213823903461b8463f8d3f024e342c0928bfb07fe000c002820303ba0afc8598ced05360a144e843ff94ca08e2077c23921ee2b8c1d580ef1a7210f42178c8b1b2e049c6888125180e1a2400180051aae2fd2077c23921ee14bc077938d191503be07782398da61b6c35c804507fe08e44d143ff89ae136495583ff093e12a44d643ff89b2135c95589ab096a26a211cc04509ae136411c905f133d08e626b84d9047106762d686f925064842022c195033a01140ba436b813e16b42cd9150808b01141ff915701d21b6c36984d9090a003422f85e906d64e3429786b918d22f1463145e995c60f0c2f48c6288bf455c074800d1896000c26c849f083610942118c5118d230e4002852f024e07740fe8c3308be276c1428c2e890b1eb4022915706d6011426c8af7039a28821ffc4d707fe011457c84d7039a288a1ffd15701d2011426b84d9090a0c1c3d6800d1896106c2128c51024e0dac61983ff15fd1eb602287ad083610942118a2f26623554532c66d239528be62882331b711eb68ab8045189608cc6d34689a2ae29948e54485a2ae03a426b84850d122c1c625800d0f5a344451791571cfe17d41428cf294cb19b4517d3311b5210ec69c47ad89b6135c5e88a6514da365c33c8bd4890b011426b84d909522bfc0e68a2e87ff03a40068c69050a4da46174045a672121402284d701d2455c3d6830907fe294c5378c4b001a2a4c68882d113892a4e26b84db153e29b4552866f0cf236a42188d9694db11b40938d968f5b01143d684a9090a135c5534a6589b6135c5e8846d08622f543378da88f5b121426b84d91541121602284d9096a127c3d6848515460c2453647ad89b6136454e44858aca011626c8b651a9e2a6c1848a6b09b62a4c52884d7152e1bf41838a650d2206cc2428a5f03461b8402282bd04ce379a022c4db1526294437e86910366121452f82c3213e1eb43d488590f36442c16f8a99051601126a7c4a31b41311654d84a315292f0e25a849f15450ffe26b84db09b22a7c55083ff152d1a2626b84db09b22f445e983ff1791121631582c504d240dc196436b890a0dac9bf8bc286d708cc1b5448598c6312c11784850d112b8e6228ae309ae2d3a571c4d9188a2b8c6a7849f1512073450a4d4f9a9e2a12571cae3093e2b826a7c1cd1421264e5d189970946264a5d1c4a5097a2e8a5c8cd4f096e2e426a7c993093e263a622cd4f188a318c1da8d90988b0efc1d98c449a9f4d6c8118d4f077e30e2811c3b90776318a80ac47123813e0e8698357001e4452432c5c309ba0c944324f6d840e08142814f3f8c563cfa79ac295254d3c2e14a8e7a9e0b3bcc1168fc49d6f2dd45f1445fa5ae2e5c859410b88be042c230488b811a4b4a160c105058120ee75a828b1d391f8614a8f0a8fb718cc33f4781802a222a3a1cf55214e3cd2373c1b1013a) (ReplayFast.packedGroup 6 0x4cc61981e30426399421783bb15094ce612c933906291b4e283850d0c821b4a9a6cc7f1d6d4cfe2348eb79d6e29f299cc259061a06f40638883266f044c5e6532f8a8e497a7f6c33d1fd94ca68a288689d6f335c5334aa19d6e32b2254c4a9154104265078a09097a254a069c42701a5022e0cb808b0211256625c8958a61f105c618530d897a25fa96ece330412409211bc51b046e156a96dc55d1061459e17c8311029e459a59fcb3f26e22e4a941c67d025e03ca5d0cb9117422e4c2558994972326745c851dfa3be25542598956a3bf12dc8ef51e588d244ec5155059945e18624acc4c512b131de5a58c7716a5413601c8cb29d333de40fe8ffe881f103c2d44e078b724f1263bc46f169d300619081a697bf10f48264bcba61a260c948898a962328ac74a48fd807214ec47e4ab3845e08cc74c493fa64619f247ec1fd196516c627e91e48923144401180d70269119e4ff83e7965e0b2c5cb8b1086773eac102871c85ff37a41198e36844308cc80041df8442095c2ec833b03be0fbc1f680c9018e09642ea80cb0e0e268c38e832305fe11a498993bb040a3eac15581a705f20c2c0a781cd18ed0bfe31a86830cf60b0c35a82ff061a0c549dd82ab110508860ef833b0e0e095c2ea92731345077e1f783ed07ce02dc0ef82570192176412c871d04420bfc9dd93fb03e207bc2488507002e381c1d2886885ff27fc11dc9f7141249445014221840a07964ea89f7058a27820efc33b0e0e0fbc1f683e7041e03242ec8257018e09642ea80cb127e0bfc93982c303be11a4093904125b60c84600930f243a078c1de81e483bf1c1c107893f05fe49cc0ef866b17be23f20efc707041e24fc17f82c30cf6509c31286e30c5e18c41ba81f10442119c09980fb039a2aa45598ad103be16c411d42218dc60724298832917960bd411081a70a22044c0204bcba3720c3249fc9f71412280496e89cc88cf072408980d7007e069c03380850045102e5028a0308d6282219dc0cb0bb6175406383e7127e0c8c628846727f6102c82c833a88cf03241f383ef04ae031c2ec85d50bb6032c49f8bcb18a24a0c233848094df2b249b88ae488cf0414191863f186229bc35d80e508cd4a0e74a928327f62f8c5865283a776102c51550598dae276a703c26f27421c747038d1097972f2c82c832324e60bd4941527f995a4fec5f150598646089442b858b24fd2f2e1918c51020a45d442b848106462f2a396ce5d21261cb482c4bcb821e2f2c884493f84b224fc17191cc892307c424881eea63b11a4989c9f726e22822248c4fd26cd119e0cb84670922105a8e6caf51f573eac119822f1d1d24fe06585db04b21764064825707de0fb41f382e305fe24fc9dc91cd1456120488d52e793ee27fc5048e1f12a54736064810723de473249fc2ff01b24b9a17fce13127e4b945f882ff24954c3e112935704450e161c28b4ea6172ccc66b8b66a5d3041c32052e59c2624fc97252e795ea376c4ff52e58f5a07c2970c1eb00454b6e5978cd7169d4b4e8789242815f06440cf80af027204d401d807699bb021466e52aba35e4f84955449da322127295dc58f06514ae60c981a102614abe04282288cb31bcc32c52ada1ee3d82955c54513a14a9e2cd8c868da31b7c368867ea5471b5c951505fa0be215a0fbd1dd0cfa18d40fb52738b1649ca951c58f21e14a7e06f8d389a1f1a8c6874f7b8a7614e47bd5289a41e268a943d1af06014a0e0d3927f855e1aea93bd109200949ce17b8224a4cb29948ce4ce999d243a2773cee30c9a3b9a57fc70b15fd498638591dca4bf000c1bd5253803a02d2927ca2f0c3e13f4320524b97aa07ba919c1b702e948c67248410a42f43c435d520f8dae0bcc15e520180ba07d28e5c509233942e685c8f2aa38f1bfc4d151c18f5a07d28dac2ad0d75042e879810aa09b413484d51a3887a2f128c6cbc5088246ea4b2c4bd12c9459625a9232a2c3223462b5157837e264a8aac2292153141c8544ccd8c9e33328a4ceb31d520ecc75751438856110476f513994ca44ce431919c9e8f39bc73e84291ce53ce679c8f469ce339bc73d83af1ce144660da8174a22f445c21e843f2005445e7fe84412051445621d8f26a207110421f9044a1ef10dc21c8433209d43d62a38378a1e318f431c8328843708d400f832504360bd428881a68507143414150e38dfe08d400f865f0b822232866c5890d7542e61448fd2a1531434320466b8cbe19ac35d504d888210fc8264a9f836a2a7a83cc2f50615417e17a81a6a083199433b86baa07b115435d445d864a1444053406380c6117281bc3cb2289408e5b3929112fd3fae46a867c9f9b024c04888e89f6302344ba4f59822a04840d34f318a9a3d62787c73100013c2e36b86cd0cf93b269e389749d27171c8824e11836a433a6f3c5391965372e46a86e09967146c6594db98252045c0d34da9823204ac0d34b05829a05d2289c5130d712bbe577896d160a16b49064da7965a0fe26d0c511222d336666c8a471492366e1668adc9b2f058c658876891bb237424c4cb1805e1d3439b8cb083a74d340e94d918a4e00d48664d578a46149c7b34d55a82e11ca36ac6e30daa19fa0b7c57d02dd354604380831131353e14a8f429a7f3c2c7794d39910e09fa68ec49319e534466888ec9045a3ec2688c22f0466)) (q (ReplayFast.packedGroup 6 0x3c8e2a993f127f206941299401148629fc4ae8a7d1e4629caa01c54324bd50060d2855307c229fc4ae8a7d14ee4ffe94c8a74a7f3444472d93f1026e443c0df813902064fcc0cf870b227a03a48ba85d904be4d54128915700224b3499783fb07f237ec1c98a7f12ba29f453d93f78df236529f8c1bf0272040c8878e15227a073456a53558da214ac8d643ef87de2cec16a8ac69cb7304c72d8a7126aa096c9f893f584820cea9aacc13037e443c9f888971cb60cec9aa53f19826384a9f6d3ed1bd14d662a2935914714fbe1858315043a1b5270ad3f31c29087e10f8250a7db08247584a6185aa0b1c53053e9892e1a929f3c5c31bf602cc9f6539b99da069a058c0b1245d385670a939a91c7024c04888e29dcf08cc77353e5941623dc50481092406283a99fc5c327bd452e319837a9d770f7c1bc4e5ba67e081c72d4e85834a171c50689cd11ee28244a9914b011a3b8c74288fd1d754f7e0598250a5ab254c47b8a09141e4b5450053d58a764db215bc92b011a2612100c2b70402082c0ff8e88912f090444b53cb8d76151c3204bf1802e056c5ea42bba1e20aea035c02d00d50ade7588de904063a02126c335066649cc5f891b3049a1aec15b905ea793099412d80c704a14f1e06d8ece9cb7081472d4fd3a05e0a541458f2b0c463f4a9dfc4b513b14eee8c38d350d06268c31888d51a4208742de4587848a161a9dccef703f637fa791c5af1e451b86333865b0dc14ede0b88bd4a76718cc7cd46e18dc228bc73f5111863e0c9412d50e58c6a3e6a853c70b214d277671986ab1c6d274e4ee937113a5429e38382649a03037c1404a398bb2099212ecd011471096e12d81a504b93c067808289052a3e823a1d0a70e8610cc8724743a14e44443a14f339e663d2c2118f5495932b2450d53b19dc608cc84953ad9676156459c52bba5760dea5bfcb6708322cca4cfc49f096a2dfa42ec6ef24a91e760fe8f9c8ee71e744cf420d841a15643b9885d0cb13ae6293909c883f107c75c52bba2d2151a951c6b50a81126e24d8416a31b1b7c9514bc5850246543a540df81be4aea58ed18d178a10fc58e47a58e121e926a1c4fd0a12350a9d4c28f1ce13ce64dc8a810ab229fa797cf2905123f42738ce711e720edc1de8f2ea74f43341d053a595b2335c56353a38d6a18829cfc5ff186133b66768a9c98034aa42fa80e381c6037c600827ca73b2b744ea855915b5468e86683a699e31bfc33e4a8f99e22a3c8d1538fa55a305a9c5d195145d43362c290cc978f33cc5e389a28b1316142c49040a70b1ad49715383934647029b5c03926d54dfe2c58744951f33c4547843d21314d7637f8fea996b0f2c9ae8cb4a42f06441ed43238646485a1d1d20b074a0e8c34f866a8c7b18f491c537b8a0e13fc2b75373896e12d44c5536b806200d47375357806203f2977ca9719ae29aa971c6d70d9a19ea956d12b18214a7e85486baa4d7108c84051ff93fe2d4c2ac8b50a347414c21f904aa2b345a40f14ccb894a332a42fc46d10bd1abe37786aea207064493548d3836a234a4f3c4bb13cd10e621c9102a1ef068494f4c698a9e31a20d1c52303452e8e25d8ba2819b00cc06650458bfa4d5a053c325014d405637a9014a08700e497741e383ba078a80dc54d0d75182601686088bc310b42f0425981920962379c6f323fd3c8e25d93268cab08cc32a4779867a1de26e5c1b52035366e25f89ac9a37265c4f3899e959310bc5644a1b943643dc68d4a1ba08a412421f8f328843286c78e84211ff12d0e77c82891ee12d063c09158959310d49564a1b883a10dc79145d78ba2175c45e49f9959227e416983ef143527e64fc82d516852b264eb83ef15912c7621391a320852c3e00b91368bff17fc6d9912691a316fc4684ab596822c3c55a8d9b15912c3e5878b1d22e22d0a587c2d305922c3a5a0cba515ca0b4c5a046d59b96223436a52bb81c6069a200c01d02aa1002933c7070cf9474671483bd1c6d27c61db900e851b0a347ff49e7898213145e4405393ce28d44ee8a3300a627c2641cb85130a2b646418b66a3772cec2388b32a2b3225495d44d7876e135a728c4b922b137b67288ded075e37d2728c3bd076239428c6d1bb231a47445e2499789be4b8c4cb518189be2c3259ad26716692a764318a9c932f09cc25a84b7132d4566377918122b14d9e5338a8105a6292a9b1c6331a954d6e44a86baa6b332ec0de8bd5014e44da9abc2f304f94b9604383a29f272f5489b4c4b862a312c1864a8b945e4a5a538ca7714fa11c454043ef85a20b5c56e4259a76608240fd8f9284af1bdc19541df95164dc453441a583be26e42ec85db0196175406380c907de069412c825703be4b949aa8a71020a4f84628919702e20c5418585910d0929c65388eb6a6ab11a489d8c7ea5cb4b9423e87aca5cb3e6c8c3863525c94d366288cf7238921fe43f831494e34e8c53882cb14c14cfe80f82091c614ce675a83bf2051385610281f91c294cde533937114f91eb65338a7d14f2159453b45918c7e12021f6d301082a343a109c1dd03e2078e03687ac834b069499c87010586077c12c83ef0baa0c2c19086990d0a078c31a863f2699078e171866b0d7106de161933e834b0fbc161825903be4cfc1f781b70586077c12c83ed0192031c2ec9337026605c40d38591034a) (q (ReplayFast.packedGroup 6 0x264a00ac363034209940c9801500ea0d8c05790b10dc245d4708813703420b9c8c386810a2234d407b81b504b64f241a0821b08ba087c166830c85cf28ac57a911b26c90b366a586170c621b520d0c0af0dc2064c8ba8e11216201d400a83090342094c18182cd0d0228f41128f22834302bc18486e1032645d470890b106c601d400a8303059a1a0469a91870e161444517825f04a218848c8852f10d20f0c4f789d70342285c50e84e114210b3630e8a2b00a60b342e989c8859b0e5c9ac8a27096a28ea12ec9e513f60b144ec40af80ea02bc69a86810dc209748cb82cd04b60d0418583150dfe185c9dd42cd826e01d40578681232e041c942810122da42cc8c38363002a03a48ba8253059a0c0418985a911c10b36166830523e2088a166ca3d18be03e212ec36304ca097c03a80af1a6a1b840c99175221e461c38581bf10e2094489e8363002a06fc9979188815f0d8c00a80af04ca465c082810704ba27144e489c7136e26cc4e082cd08de334a12ec0af06c609948cb8107020a00545158e8482cb086c18540af802a26e4057913d002a2c42057c1bf027203ec89e910f002a04dc0749175015e27144e4894f1366270437a81ad0c5211bc0b28253189a49cc6ca84e92326270a0b2c46f0c521bd44a780e911e233146ca880f13861fb442c844b07fa05941828697093905964e589bf0cae26c2057c1bf027203ec89e910f06c601d40c98015026e059412980af060a46cc11290a91a8502be09b8015032601d41b1910f227a06fc09c80fb02ca094c9398c4d016e0cd48ba80af07c24794997825d2236424c39691d523fe47b476640af837e04dc00a819300ea0d8c887913d027203ec0b2825305ce02bc519895b146e287c51d81ad0b5a166c25e85cc815f01d4057839685cf0cd4395938b0b6217143208d4282cb083c19a80e904be091418d8725060a46446fd8fc322a628cc4ad89eb11fe2b744fa81b1011a04fc13482e702c9454e51583969f871ad451793ca8e4b187451583971466256c51b88ff249228ea18dcfc31466256c51b89eb0e4a23fc50f81ad011a492418d809f14761ca4182813f13e93f0e51583971dcf187435a8d03a49e1aea1cbd11b1dce33321b1c07503261b8400a813722ea1e041b185b71a0606d470880f711960e5c7cd863124be0f6c0448f22872f04dc68181b50f0203dc46586e1032645d470890b106c60054515929f1d2a0e5c4e289c9136626ec4d889bf0c520b247e14d0380ea005468191531f3618cc79151539a0600544dc801522a63a52681c3630f0201d4681825b27ca1a047cd863106160c5410e888c9a0716dc0c986e1037e09546a18139189a018c1ed436380ea00541b18f9b0c663c8c1b18075026e1a040d287811a0606d407b88cb01120fcc93183c29a070d8c03a8f9b0c6234d4340878122ae096c68193eea2af1a040c986e1026e09548ab8011044e088c1828a3c86c706940c986e1002a45d41b190b11c2228ac94f8e95138a272447889bf136627044d881b10592182c661529f802a1b840c991751c2228ac8588075112e4a7c12d8af5046a446c718901f1efa408428b802b0a76012407e529f84aa1c3c1819273044a46cc94f436386c6096c2dc86e127ca094400a93fb13723a547d58a2b17c62bd29f2c36304b6090400a9353238a26e48a98e8595ea446a1b1c1bf002a09548f2910f1372064c8ba924b026e1b8406b807506c63a129acd08f04663b829aaca2b262518ee0838be30c7607d27cfc22d1f3d23865048a0b12a64fdc503407580ea00544709197020e3c8e4dc840b1d29238603a85d918261b84132825f037e443c09c810327e64d5412841a1942e284c2358a1080eb06840e485d91826064c370813722ea3c8c03a81bd26aa500c9ac80f7113a02241ed88e0a6b34d6460993e50a563f749eb8314a7cb4d648ba81931e4606f40d094030bb2304c9aa937b0dc2072446a93e507c20f6c629919121fe1bfc18a53e58bb212147918137232e04040d093e9271a4f929f4d19126fa467498053e58bb20f0c1f853599e4617649bd8137232e04041298225044e0c0c8f8c01101f13c8e0d085d9182604dc0c986e1002a45d4132825f037e0914a018f230a5a4624181919107860fea8c4c9b907f20f6c8c8830527c93c8e242937b0e1607242b788d50b82338417b86b5250a46449f441a18bb2041c89e919704c9064e0c981a10271396e2bf86549c2b27244d982c91361350e19a92730d75318e50689e105922752370c1912311174e4e58c63137d02be51580159cb6444400a8681230e384c0578511a2ea42c40da813910e2350c69040af9c2a096c00a81371cb61a047098241230e34d48889175015e09948b6807521664e0c18086ff062102be70a825b002a04dc72d86811c2609048c38d3522ea1c1c4d190b306020c2a00ace15222245d49ac81371c2a096c00a8e5b222245d40578243048a174c0da8e1101ee04e4a018511043e02241ed86e111c30fc48f883c28dc31c1c2b4856711c21b8433f40af815e06949aa93c88ba7444472d8e1504b6091418a830b0d321b6c9eb40af84b6099405785d304a1385672d911122ea06fc887870b1c2a461c4388e129c2b04dc99881bf227a443c09c81031c2a4fcc791830906064fc453e8a7708d629e29f8d3b5067646441e185d91521) (ReplayFast.packedGroup 6 0x309a700c24b04c118e62848639231537d69bb90029b77229409c4da381be09ea257d25b095d22864508f6096cb016496f4943928637ec5b2491991ca12ec48c4d9583824c1a6b1cf55212210b483e4239a1ce053c11c4c599882142462c4d1b82e605c402b4ce788a611449cd4cc38362330a671c2a905e61aea5e9c32104f518ae18783210c552e9e5b4855916d52ae61f28ce28c5318a455c462b834e32f435d44af974e12bc5e9444d8c561132669c1ad09d1333e0f582e2991b448c4c9925301f128de51b8b6c972303742464959a716187a3b9cb9112b21dca11cd19f21ce142411c4c5f83ba07bc03693b72245309e17e88bd034d2fa63b090d720fd2d965ba81ef23fa01741ed4b11815a358a0edcbf70a4e076c5f4800485830b0417142fd834e0bf468045fb8d2e17ea565c5290a4e14748294a65a2b244da23cc47906ed298606392ce93e729948cf48b793e62982384c709116d298681f842520a528ee84c904b0852420a384d2b1147610ec3844a3ba56249ac824477397221dcc5d04a3789462d9245bce91116e413c20e9086931f412c77483b120e125665d084a7098226a2139cd1b04e5220e5658cd715f1188e311827f020204ca3bfc0e527791dc63b881e881c7038c13f4751a67e250c6fd4709884a40ea2d1d28b0b4503c60f881e30d3203c22cfc4fd0a0e142464d92d281e3077403681f103de492c0f18017003203c214bd16b1c860efc6f541ff852e17640ff870709c20a5c2ec81ff12b244444ad801489c346e433e446782e246ba0ffc5d9052e005423f846903fe384c4f68a091406283c27089d483ff176414b81ff12b21a1400a832112b646e20ffc7090bb20a5c383801508fe11f41908751172e06943bf81b5060605341f985b704b64f7c05982f711062984552810124ca079423387ad1c3207fc2cf8b6c8eff1c2414b801508fe069490489ff136a26e43bf8a0e8e13176414b898f06061d445cb8708931f0a5c00a847f162121c604287448ea317647098297002a11fc2349395052e00540df8255063e176470985d510e20c0c3a8811510ae263a3a8c01508fa06fc18f813102021d446a1898f9f5626e23a8c62f0cba263c5014297852e1d4461380f701ea0c240b88a610eb302ac12d4751852e17640d28c2701ea18743a88ba914761d644fc9367146e02447798eed07723b0a3acc70f0baa384c3ac4a3b8ea20a5c61380f50bb2176c2ea8e1314761d6618f830318c61d2c8e247518c3a17643ac83ab17521d423acc5d30c3a1d643a8c751205e400c8168f851c72145c01680491b45309e14b8bf1836a46bc0ba4bbd9e8e450c7dd8ec29477005423485d9034a0fa47098a3a852f0a5c166887091ff4dc4764429790e20a5c2ec8e1318c6471491e8639278e227a47ac8ff11ea0b2447942978bb2384c4dc85d910e2384c0d28bbd136a283c4ff859f052d2ef61f48b11a4120f7c0d28b10911706c444542b7929a45bc15b4b1185ce4b52543c9971b762e9a438c5d90b8e384c2e98871034a0b9e17389b894c3005451fd1111eb128f612d85d504a128ee4fb8a0f1412391447b4851834e49940418850946f24bc48782d3123d17b695185ec94671bbc40b4a2783824f8250fc5430bd924165268a8d120a2a1c534885f150928465978b49124a2d4c5a5885f159d281612a8af493eb339c27949ef81022ef2320c6411c2927ae06d874a936b26d48bb42979dd63a2c6fa8eef1d8212fc14b49e586ea0ddc2838c2693af21a44ff49b59f9a3232246c451091907fe3c68e0103fe3bea3fdc9b3139626d44df89c30ff627024e4c019016a037a4e3c6312295263e8ce878c92b71ad455249598f0216cc2da9160929b3ec448f494b9c264c4a471c8e312aa023447c44e58362139224ec57f0939214e1de8e3e8b4316844294949947e304249ed1171e3a44547964933a3a237a2438c8711d6123862bf8cce8117067c04548719bd23a940168e810a763ac46598ea48ba7174c42cc85907760ef481348599d660ee475747998122024c476937111cd1dfe2cf89591dd51dd634c830a8ea340b47c282031c71168689085a08e5b167c3468e5080cf066403347259ffe082471447099c26079236aca0913ee254c50386b1894a10622e9d0011ffa0efc752449d8a461dd40ed43ef9c720a546ff439794ca10420e1c93d03862524236894c86b70a441428e268637003c1bd42cd87de27dc4ea82d31419070e238846b1295005618d89b9002a0b340e1849d072e384c09b81390ba632ec27e835a859b0b3400a826507d212748f781368b8b00645f8449d872e0c6c00a911122ea1b840e08c51093a1c242e2449d859a1b848ba80150382314418d8cd9093a0b3413285d3072e0c6c79c92b314e5195e129924b0a2119065308a4a8ba70fac00a45c5a30e21c4288ce131371127600a845d83821c342774397802a0e5c609445b95224ed2225c1a90ea10c6e18d8b2d00290b6616c879903b10e5e38482cd0bb249e4132436387d609921a0c341012602444754341931e0234499431b802a30841a08e9506760c6a1a0c0150dc2304c8ba81c118a2225c7098c631826005437091750382314444b911b1c26308418dca0d140a11b450142e791ee02344a942cd868e005210fca0f0d62281a0d0c1e31f25064e3bf8eb0815f116c8994075807e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1126083804112c9073e0de8131020e04046e391af27c202dca1b83c107c2125c5e7802d039e0d0e1948e132496094c3d64329939626fc4e2894f138212244e141cf8676073c5078a031412254c2448a06805b06f40988107179e46bc9f080b71802473c016865715c900b619d81cf13c227b45018a0912a6281c94887ea80034444063802d1eb2069400083290ae6158c1a1844888b7124c1d34449a22211241299123245d11268df91670b490d0e0d285730a8a44440638f59037a035c1a191bf0b4a1a5c34c815b0022264a1a1c253224644da0e7c33b039d0ca60d283292222031c0168f59027a03a40538a3306762a0c53b8a7d14fe257437684b5102d0ca60009111018e00b47ac80a70e3613841f091ef0a6211a4240845b221211240e38b7518ca07cc2a7834304a6163c194827906151c6e7ac93fb08d21384240844908b5138637f84e088b7448c0f78253239a0b3475b4001a222031c0168f59014e069438d8d0f000225dc1f0845b034a0f8499f8f0e92ef06941f88cfd1af9000605381a500020fc499f8976800300b488880c7014e1c6c68783e11eb206f405b9123132600447098acd1a7e27544dc89e11f560b240004d3f86f2141c1e18cfd23ed343e053871b2222031c0168f59027a03a49988e131467283c5048953021228ca641ce1326392b366868b9709011c6e0169111037a031c4c980111eb2035c38d83050e0a1c8c0ad4a59969229dc2ce8b6892ef384c787471b814e11a40d2871b08fa4c4c3d693912769230e16882c714b11c6e2b9894a860344cc8ca926480033eac559871d04160002016c0a7037a1e840988107020246bc9f09111018e06944bb870b005a0c4c18084852806038c8ce8d0f11864cec3b98b1d0e3629da461c3e1034a154c7028c8314ee29fc9ff895c8603315c78590f7060100b60de87a1034a031c4bb93e1235e4444129924b0e1604c408381010d4e0c1413d8d3f090a230ca01919d1cce010445388a5005a0fc41cf8773163a1c6c54289bf14be294416385d28e373eac38e826f1a222b34025871a805b02dc1d58b1d005a390c528402d8e3a09bc688804b0059399e05b933b075638145258e43a1461c5478089b9276a390c291927c9c8707ec1028e809c0b3eac38e820511fe275269fc1bd27c204c48d7924b0f42190c08380b71e164cbc7098001137125de12d8235003e25dc18a850d0a0212149ae441b89fa106a63dcab30e3a466c6884ae9919a256a572d3e1235e300443f4977a7c246bc071887e91071a5c7244677952e4dc45354449a73e4422000cab30e3a344428e80011a890bee66c8eb6839f2acc38e8d111c864c62053c3312222031c05383eb09d611fc12d884b0236049c0e79437008208d400f8ec8839f0c5418582f90d71029e19880a682ab09248da4151810a0bec7028d00814f046c12d80a706160be418a81510cee19c435c4151824e428c08d825b014e0c2c0aa8159062a1a9c17882f920f208d400f81bd1d22031c88882c308d202dc171926902a209241568041117a1adc44181cf07c21dcc1ab8cdf0a2a13fc28083a710c610b48428fb30d4249f20e7c31506160be412d824905c60ab445e86b702b20bc483c82c3034a0fc41d593950cea073c559898d0892335c4bb48ff9a7e3c02441c88325de2b3447f8b6692cb040c63d837b0a16229225cc2db238a48f42fc934c80034664000406b80d612e4733406b95d22594572402d805a4c0c0354f0f974227fa771cc631f5532960fc8f8a974327344a98a0b141232944dc438597420e12766c0650a9e0f841bc4d7d834a0f841e1937b1af9076e14581da9d9305441714ebf8cea4e52077c0ef1d7e3bbc1dc8ee881df03bc82883bb212d03be1df83bd2095039607280ee82a30c2c17a815102aa0bc4970926881df021c24780ee9d73409479481631d612dbe5b793ce85070bbc14190f882cb096c0b2887e9d370cc412d4d3f845a08bc69f460f8a32183a733c97109762c1a721cf0f0f9938ee29685631a3e46b49e44de3a6024644114869f09292bbe355927c959b3e7c7a246759c76335c9d641cfa14606942b980b71c762b344c68de30cea0bc47b588b5243a0c3c35381cf24f92b365778acc9c772e0c2ac8b809c17106459e4deb877e49f2559cab31f8132962d78ca483b307649c38eb88c1f192c3074de39cce0a54705421f9402282c4a9821f13fd2dbe0fc8f9481a303442378981094a2dba152c1ab05491aa62e486a89a7308bc74d4bd38066378a5dace431c760edc6f5410b97c6042a1a5c51b069526b65e98d3880cf01045e6817500ce35da4d4c4271ff126563b5875a8b83133c26984d51769136e44688d50b8112be31a8e14895b12bc26d8995135a12b44d44ec19dc608246f7496d83e247f48b4901a897312e4262896c947728ec57c8b07097e2b9251dca3b15c212d45744a3b896612e457e48b7916e28ea742c205040e397a5d1c3ab26512b2691d8e8486d71bb41b5474388d22b22257cba3095d135e2348742881f08cc26b415382a6103a748c5d91ab534760438d1c9d171b3c9274e85a5724aaa728c6ff250533361618ccc847308e4280919e9c8b43c470a442d9cee3bb42168ed883a700c40e94e3f8b0e1aea70cd0ab2005385604582bc920f023c4834863a586104420b8cad048e218a613c5c30166) (ReplayFast.packedGroup 6 0x31c4af40238002372c000802300cd00b627e802c8047008c23f8469000206f416182e105be19c40ba91e7272a09649d24023837a008c09981370662484a011c0010046019e8d792328047046c2348001037a031c198825b1532069c62582e30292008c004848100ce4d7c35b86b502aa32b2033c33105c618fc0d282c30002002475f83e104b6031c0de821900ce30c49fd815104a1019e2ff898d2749008e198825b023606f406381a705c60a74000814f0296312c54c82c30046224c1f284eb15264514180943708361ad455c815500cd0c060de81a5078e0d5c66f90a30a2a13fc28082291a020c041948f390c4723fc9ce43c7878e2c7415286b28047096c14e80010292052c23481a509020fc431e8dfb089e0dcc75f8023004a188ca1b80408c470694311835719be145427f832904520c0231ec14f029242bc81b850d261d188e43491ff151e2cfa210c171034d107e210871886ab0ae431e92428583148c90d8bec8003444400042538cde106c89a400181920002081cd13083d00060818001002905963408d4b0c41040e0d2810302ca14b486191ad0ae6004433192cd1c7505960648103037a094c0b280c700e9059600081bd026604148be923f0662096c11a801f05c6096c18a8165270a22441aa93d7113619aa129c33102060b041f28357037a000461984fd19ca041428091ef286e069431182fb04a622d4119921c85f726e412c8a4a8583040c0de80011866096c083819f06ae1404899819709fa497c67284ff21a600440d283f1267e37ec114930118a5096638a82091319040e0648001034a040c2b981bd090a19bc12c8113018e069c0d28d1f000215cc337916d22464fcc83c938104324f2212cd307247e44cc43b8ad314ee073450141038662031c00081bd034a09641608113034e0bec08981bd034e096c171907902050b060638001037a04cc8be8041020a059400081bd242604ca12cc0c7000206f40d282590226069c16082fba2da448c17d46758a8e0dea17dc25b06160c5483c82f90dfe47042de93c921c63e22160c0c7037a096408981a700020bec1718be321d218fc2ff82c118ca3b34185815910d20e1217dc2c3102e1fac58681cd274909661618001037a4c1c099917d0082041412c8165862a0594448862284b34d540d28b0d05f6096433a8ec1262e08b47dc4817a72637923f5ca711d6d15ae2b592968f5b37b45da4659a38619623c4d321127d113607f844c8e370a4c2f046b3931e4adc76a4673840e08147204669a246429232bc3cd08b5163e1ed845b810e116c45e455196260b2c599454f80fa5022244ccf30785115e4a989890ab2261a194c32921050f1e2b991ff151e2d22194cedb077e4222180c1a50ae602dc8ff8edb1f6a420c8458aef21110bde0fc8efa854b2e9c50142839f56081c559400181920002129c9ff13ee254c50082a51415087e0ac919082a305441604103862a0c2c38182f90205072679a8ff305123d9a09dc5290275040e178815524d1029e7d4822f204d02161048e0c8003069410f800108fe15ca000c21f0002031c0d280a7022a040c3308673010a0c7c1e34085a222096c9bd8f59048a02143a286ba820706942b940a7843e00040e480c7014e06f40d293e1026246bc95c87a10206041ca01866d0cc219cc5ed825326760fc402088a7011237ec242913310d21e22129c1a525720f8417b82531a8649b48d6421f80020a0c1f583e501b213ac23f80a71842031c0de821f23de21a418092852222035c7ac80851bc60bd40ad4301834a2d240de911123fe035c7ac88b7010a161c932421f80020a0c1f583e501b213ac0538c21018e06f40d293e1026246bc95c81010652094c180889724e6125c709821f286e275a10fc6b9043d0ca605381bd0262040495c93e100020a0c1f583e501b213ac23f8c21034a096c122926505ee50dc4348b4923fe278c6da42f7862a1ae417b830a85070ca48888001018e0a0c22b8f59010a161c9bf8aa488af444419481bd0506180400081c9014e06949f08131112e384c22b83e1286e0104453808910d226ec4aa8a19142e1acc5748a1c88af000444b86690cba11f488881a5179e115c129938b1a8646cc93688c888af44440e4825b048a2a942a8858b0893223418a4283a22200040638283022a3d6483c83c7837a094c82f42838652029c7858c5708fa444400080c708d206f40d293e1235e0a0c1f883c704a61c2c626932f07b50f1e44b8c82850706f49f088971c2604c408090a30c860f845e783c704a60a0c4ea898d0e2a269c28e919a878f06f49f0889712950e7e7fe92f11e4d0ca68888001018e029c0de87a11eb20ca4129907886534444194439b96724dc45c04329822a417a000c1a5000211fc2b98001014e0fac0d2832914e626e453b895d09820d0a194c33b13fe280c4a98a0b0982024c2ce8eea805b077403693e1235e2742000c1a5000200b40e7c66d0ae500b600080a7005a4c6c23481cf137229dc53e895d096e0d0a0e7d3a1034a02dc19d871d04de4c4c22b8253174100b600080a7037a04c43d08469018e44440e784490c86041c85193a1008212241e388a7114a00b41cf83e10ee62ba419483439d0a4b72016c1cf0082229c0de87a10c86428c9d084890262041c08191af27c206941f8839b005a0d0a244c33b18f5)) (q (ReplayFast.packedGroup 6 0x27464e8901708523ff24e8d0ab084a3fe24d0c7070cfd263e38692f892431b3c36b86df0649098e0008262914b28f413244a9978612a455347598066268234ec0012869100614782851e1a10747884151836a05445824321928245bc490415182a203dc07a8113153202ac74d415181ee03d43ac814d064206d400087811196005c4eb88a502a22e5c31a923b23f61a0a0a8c321029a275c44c81b50eb203d407b88cb060600043c08b11002e22944c7830713a210047ee869d02a110062008bff0bea17e48fd867e93af1d6400a49d18d02461c8c18400931f06d4190814d0eb203d407b88cb01022a7c00a48cb8f0221844654759829a0c84181898f01ea03dc3ac8f58939722ac8ee49c1840e3a624c7c14d223107de1708001172e475c44f8059159207dc2fa890580ee0a0245ec1970336417a449ce390516388a431c031045a2ff20dec6d70d9e078c0de4747a30e34d49c1473384a22f9c0c8819f11790de60c8819f02690afe20d83788117022c8c682be8adb01642a8c03d220d0fce2b991c903fd025e064878e80c301847bb809703f207ec0fe8fd51c4e2f447f84097812e15421c1c3c507e9025e751809707e64a8471340979fe60e0c3998523012e1d9488f876121b60f047f18fef00fa43844a584b128110fce39980970ec2436c01887690e6e1d9488f8ff30a461dbc7f1835f1fbe0fcc99d8ff08aa33a8c7ec80970ed21efc7f783bb182d025e7518bed1fe50196032856c80c315447f8809700c22f4471340619fe6018475140979d463f5404b82411f4208d44318e2700b21d1c7f948639fe601862a88ff1070601822a8cea310c6389c104851d012e09047d0822d08421d8486b85511fe5218e04b82411f4208d402c8ff31d462fbc1c18777220e1efc01e8c171fb11d1e883803b1d463c6c147884c88bf1474104845f0e3d1ab628e845f1a590fce28e81c78412012c1f94097838e096c04b8e2724724c5427e850705b64b4a04bc0971fe22dd47ef87330e3e28c43b180b70d591cce3998ea28d5b1c5c356473384663fca356c0971fe2082428e8b751fbe3a4c12f46a18c6a33c204bcea32476389c03083831fe501862a286a103e248bc04b80610d5a304a350cff30aa21ddc3df85d9182e270c7ec4097812e0cc498f40979fe600ac05b82330d42025c39990d71d36154611a82410aa11a8603e807b1fc632547d045718a86431a2a8cbef1f4114c609286808a27021c6d444a797aa4fca1f2c34f10862f4a1b1c037069700cc73e43258d762a9494d857085f734345ba8a4084bb154412e4179809207ec1f9414380ee04c2033d06108fe05241b183e920c20beca1b81a507c6050c0bc84ed02ea2e8c03389f900820d2c09788931f562412033c2fb02f20d8c0d2878120c213b46bb83e307d205d48a2814b03321ad42dc8703064a28bc0a1834b04a2078c02c806700f22d021a5c7810e0626ec4e042fb86c616e40bc906109da1c0c18382fb0f0a05d217dc2fb02760d8c19291b90fd2270438186b920c213b40bc83e3131e1a4c0d283e902861e042e386a70bb214c4289916305c62bd449e8ddb15c21d1c4c68fd306963e9463c42fb86c617641f183e920c20c948dc87e913821c0c35c84ed02f21a5c4c786930b7206940a18175033209445b282fb059a3eac171847b10c6284466f88ff0d422b4c2538ad686370d5c86984fd06350d8e1b183e503290d8e1b1893e938714b42b149c182f2418427689769377141c27f929b0a25269e26984d11735263e68e817492ef33740ba494f9136098249fc00107e916166fd933f0b8640f4802457594a224545558af715f615d45604179929e114c000817888a70f048f743a198a60f749be4179929e4184276870302e224fc0bc83090baa0f342c28e010742069c60f84531f2d05e64a7870320c205e460f8b911f2d24fe0368c0903ba049c09281fe82f305c44a7870320c205e48dc895b25360e841e78f58874300241d041798d7624fc0048178927f13b41ee83cf127e468a4b2c6930d7125569e08352929f418423f894f23de21a41848001112628424a7c3eb07d206521b1c30906c5252e018934f084124fe008895e920f4cac93d82a091a74b940ba48c9920e2a12081c103206122f601d81348eab06a40468754916f4f3c1038b6e8e13467438448ad86620052453cb7f146e2d9a452c11111a522765678091121d20667928f5b1eae1a0440c4891a1e64c049644817a59a4f5a3f5cd010502007418043f18b860982194c32907e11c8600082648e331be490286f2844308847524715a59a38fa10bc57f042d1bee735822f1cf519be9a086fa8cc73fa47fd45ff8bfe428231ec3311e5917fe2ff914f208d02f685d80bc8bff0eec1dc8ee48adb150c60644aba33a467c0708134884300c40eb43f380564dd21b5c92f011a2622194c1a507e501de009801900ed0c0602a80b4853b06a41b541bd855a07c2081c72102063b0a0aaca07140612ac4a940a5894a2bda051c4532265000688880008047227409a40018192055400a8001034a008c4568155014606f408d8dca8147000405180a5113a48fa0aac023000206942b9867908ce031c7ac923282a315b473f866727150526184825a804703240114067999e096a011c0670046031c00a8001037a046e089842080cf000401180f7037a) (ReplayFast.packedGroup 6 0xa4401546cb91fe1b2a4b2c305131a3b3c9af8964931b444406f807718b923368888bc5003a27223c9c27907d215ca365c90f15b6258c55f8793155119a63348a7e8d43292c79c898c8cd302344c3446794ee29e43658a7a84f3071423f8c2e83ef004486a406d80764312006cb97001a1c2c03681f71346078c13c8249247219a444f41f7837e1c2c0828b9723ae17f417e824703ed09e688881bf0e162e5c16f89a303c6092491c8467034101b6888800d037e1c2c0828b9723ae0b7c178920f034e078c446400d820a2e5c8eb82df0c6a0004006815104f2483c18a91c7165a01b48df86a080db1e0430b88cd00da0fe2006d111020a475c16f8001061a0c2c37f81b51582066400686d915721d2c03b93e0801b1bfc00686b89583444437f8d0105fa45ca0fbc1bf23ae326c0fb46a185be1a8457f8abb862a05441864ab9a2224a244f54663883e198a4f2c3cb13c92ac619486e307b52aae01e8096904b4444000812b135514f621a84370055002e1dd816300150db61c18ddc84d714841d78cff104903fe0fe853d00a200e42908339182e23f465593771ada1edc2c9822f21b243043af881506da35c40f49275059209ac07f907317b12a9e0348014951744445454a8f887600aa36ecd8b0db92a1e00089b487c30f841ef826094cb4444120927304b60ccc19a88bd03412326000825e86830d04464895c918f11149b0918e907b22fc8d393ec8ddb150434146bd918e3bda304c559141d16be1e183df26f9045e08b86bd087e109c8404439943610e43a1843d21210aae155924a863f46cc18f423f8792166c376883c82ef21a45a4415f866240aa079c5af047d033e8dc80f2817300640099106808f01ec29083390afe05840af8027193a168c42186090dda1edc05c90d717de16bc2e788450316033c0238176947b020c58883a488870eac22191ef1cf1110e4e1835f1d8e0eac9508df3009650dc66f90d306ae3bc476d8011002613fc2808295074a467477483c5088621cc6c88809146622d2439c7610ece4364424836f09ee21ca519cc951565270e4e183b3076e3ba24e1ced1077e41c2371c5d507f5066e0cd86e28b3f1b7c2cf416f8a4605ba45ec19911791b7628d9104897306fc25c42fd8dba0bf2057c18f015d26be3818722911b01744d7406d8f020774036870126b516fe2df8e14891b123493245ed8d6e17b22d1c5210b450c7e18f8d428dc70634676459f8dc63a2a17ec5fd05f9142e285859e815f067c057487589ae3cca3b8c771182120ae9bb8ea48eff22349eb474f8efe0f0a3a2c03f217d10b621687450056109c76f4745884a10fc739463d80020fea2adc06902710f965678a73039a27fa1b1c1b51aed0d2e1a586f50dee2cda1a5cb830dfa2cea101ca8704e5071e5588b9517322a1443a8b2a822f1af46b140ed95ba0b3c55d400b805e0d3c3e0874f1b8a002c076402b9ece071c79d8e7d07fe045c7b287450056383a08bcf67038e3cec73e83ff022e081c0fe8f2d1dfe080c19882628407071c79d82031ece148473e83bd069e1edc86b8a648407071c1a58f3a805707ec1028eff00563cb2024c0490a42080c8bf41c7838e0f047a48f611ece39f41b18d5702dd071e99d81c686c7071c3a28e0f0a5a045c0fd85631dfd071e73e81c71c1e0d8c7a4838f87824a821b1cf6706c62fb43b090db04663d9428e838e86c7071c70780c907c905be1db807d17da0d8c0b743e5838e383c7b281fd16ca3bfa1b1c57d076e08cc4a584b10581071e7b38e7d1eca08cc28b82090e3e1d8486d81c7147a3d020e3c517038d045e08b8f3b06c63d9c1ff8e7c822f0f947b38e7d0ab63c2411981171c1e171c519845f285e3d022adce7d1ece17647b2857f06c608c47b381171c1e171c7f3845f076e18f47a0436387ca045c1048e0e822f156c3a28f65022e016477f81fd00b63d0429c80430a3a171c7b38e7d0062195411980fd0afe15f411a882a822f0d8c7a08551022d20ae7848c4d1e910d8e0d2836325be3cea1b1ce7d06c60ffc7b343638e8a3d9428e81a50b8e07f4a118eff1e7650bc784855b06c63d9a2adcc291385045e79d80390e8a3d9428e81a50b8e14e408b9105196620ac3b5875b11ee024473e41178b8e1d147b28f3b0a720d8428e820703fa3cb477f80591e62270c60b87b90e2e156c321812f151e045c2328f5b034a2c341f48a1093873cec73e83bb1ec118f61af8f4887cb17647b2402b9d3617641f282e50e8a383c16182411e1218f47b382650056355c05b830d0d4e39f46f58f6087cb3d9c1f282c30c7a096a1f2c2411e1239f43a28dd70eee17643df89c31e7614841de83e4838f071c1198e7c953f01648834a8f84aa0b6c98a43638afe39f41b182310b451d163a293211e751d162ec80c9151e1d1412f4a8f8bb215cc24280c900ee3d6c54785d90ae603246b38ce104c92a3e1a48f4100e246747a98fd70aad1d1611a85d926f615cc24280c921f601dc1a48ca308fa11fc8ce943907f237ec1e785c31b5216947b38e7d163a219c3db90d717de1d147844a65848208d45f78f08947b0d7c7a4838f876e15f403e894b05820e3c2588f6094673bfc51981798a3a05e2519ce7d04663d9a50ec28500c128661e0933a814717cc0514a078e1e0954532410d821a0ae24ebc1ff04bd27464e88e192051))) (q (q (ReplayFast.packedGroup 6 0x42a1f9c0830a250e5e63380310466148c99a8dd9072e364c1af8d7503ae0dbe5b28cc683af14e426a84d303fa01440eb864906dd0e5e99a8dd918ce13541c687d90ed62d945f681fd198d0dd617791c484e309c400080090b2909c61ba82c304e22e8c4e083b9116d09c6161839706060f9c1118283149a0b1c16a8a5d04e22a321f3c00121f50c7e112831f10ae141c286810525d10e5e1f389f886eb0004a11933325be06d400484ff00aa015c8578ab084734ddc71441c78d422a2c30e414b824a0fca004c1b50002002411c83750aba0fd41f1814b2542434c1ab8bcd0262004427f83a71bf631ca0a5c239000206d4004898f08f613ac2ae839700ce11fc209861d163a0fd41f1837502ea0c0c0a581c7264a0e841d387850e26188c53b41c79bf621a40e3441387ea00046b543f580ce08e40da8175029a380c11c898f036a05d42ae800911a6000423d84eb072e11fc03391af2542187458e8176872f22841cb83d507ea16e4209455d84723702209c6e5216e104a1e3c64d0aba22c21bac98f08f606d41ba819907a630321bac239036a05d44c784eb08f6019c0a6814f078e0dd48b48884878f0f8c11c8197036a263c275847b00ce05340a78ae500b604c4004800f21a622844f2847f0c3a356c1e3423982e2263c51f80f701ea11ec0048781047228f42d98a070d3e12622d9c1b5131e11ec51e80f701ea28fc0008781162200248f7811508fe0fd427585b310a2309a51ec0010f0200244c7847b01ea03dc51f8239147a125c50391ef08fe309e4348a10940f03d407b80010f02263c51f8b11001247bc093812500ce06d418183f503fe264c5034239a33e08e42868a3c883f06bc9f14401a2aa1c52056c41f08020a146458f12804706d43c0819f00aa02b4011498f8002263c9ec4c0d80060dda5cdcb9b1381196e32d8e7f0a56199c2f8943108ad3026083846122060f6a5ffc46926e12ff622b869715492f6e4c989fc97b3166c2e64a8b8ad61c0454542538bb2094a5eac6b508ad2f4e1248260979f2f3c08b93af00552f4611986fa83b320c40ec47e18fc200ac14480608fc30a2c3f042eb827e0baa5e1c42d045a08cc5e147758eea1ae25e7c1171ac600ac2128f4a87d7029c1f593ea978b27bc9664bc39e0e3ef42138fb6976b2e8445f49c193823a625d3c3ab025e2e9c5da92a1138327046524bb5974e0eac09792a11d312e9e0978b9a974707e41038f98974307e41038e8897372e6c3d783bd117d2e6e0fc82071d120ef47cc42aba2220aaa376d1110dd92e568888db88147444405148cba222232a5c8d1111aa12dbe8888d1a8a27444428949efa22227ba5a0d1111dcd0c9688883248e8f44443a3424da22209323f5d1110fd5129e88884a68b0b44442c24715a2221c5233ad1110ce9046e888811a967f44446814075a22201d259dd1111b452c4e8888ce2960b44447c94affa222309a4b6d11112d92bbe8888ce693e744444f94ae9a2223232246d111091927ae88889ea92b744444ad4397a2220e5a2f6d1110bd921468888850815f444405741a1a2220682572d11125752b8e88893ca95c344449324ac9a2223402560d1112805171688885c4957f44448d140dfa222037a2c4d1110b112ae68889132955344448664aa5a2224e9a1d1d11107452a8e8889382953b444454e4a93a222417a547d11120b11246888849094db44446d44a2fa22243d24fed111238119ae888866a93b7444482049c9a222492a4d5d1111c21264e8888bd4800744440014547a222151a4c6d11115c525968888aa492bf44445514959a222257a2d2d1110b49212e888884a90af444442b4921a22227f2450d11115251d2e888874a913344445364887a22228ba442d11113b5218688889aa907f44444c947e9a222433a3c9d1111131150688885408e4f444444246dba222221a365d11110c1015e88880568d7744443f446a1a2221b6a06bd11101ad115e88886ba834f44440d342bb848647d2146c249278909e6888913882ab0e4c6fd40a7838a30bc03383eb014e0cc413c83dd07d211ec12f812501d20c14234857302aa0a3453b8a79149629fc53a883f150105561738154851b4fd4709415592a628044f688f70352027c09f8727017d050e21e8a8e814f029c38881c507d60fa413c83310f26259435080a70e22071435c89af07d60fa4033827906621e4c4b2830502aa188c0a18241259a43ec7094155a4e61b2a0a1c15505ce27549fe88a0814f444438881c507d60fa461783dd04f20cc43c989650f021ad405393230a5e498c94d895912420c9400887150492384c15d8ee31371029e0a18711038a0fac1f48067185e09e4198879312ca0c141d5929b014e0044114847b0786371c4c691c5051a28cc152939d08ae03ac0e682e70df50a3679c828d14960ae6142828f1e2d0a367978db50519029e13c81430e2207141f583e9185e0cc43c989651192444420d929b060a019c0e2871108f6371c15c93e1026246bc7738cbb0b52091470989b902aa318c05342b9823243ec883822900b20ae44c6c98d1496190479c8f2e931b0a0c7714143838a0fac1ee827906621e04009801d0032263435a926307864a6c1d488dd01c2050a0a9c01d2536187c0a983a8931b1c440e283eb07d209e4198879312ca007435c92cd0d42188e3118ab291ff) (ReplayFast.packedGroup 6 0x62462a804b0142109c21e8c49186e17cc227917924c5028662a804b06ce028461b436789aa075c5ab83ad0796310a0c4cc4f06ce30dc62a84330d9213540be81890d7e133c1cb80c916ce075c5ab892707c60ee48a88b68872f313c62a843301d2134c2678b671b2a2d8a1b3cc550866012c050c52f06ae0eac0eb4065882630fa025c0a118aa02842028c1d18c20d9c03284d509a610fc1cb8c4307820d7c50c92a1187a316c5f0804b283e0a544394405814210942028be0884b10941b380a118c2019495083c118aa0e5c6214425814201942028be118aa10c40928c4e880b02841b3933118b600fc630806509a2133c20283ab0782310c62a83890d561f643ea876b10061dec2658c2d02ba4312202d1ef06cf02841b38c36872f0ecca07436780ca028462a843b0072019429280a118c231541dc8955283909b61d787cf1b7d02861b380a104da0dbe1de81d789aa133c5a48b6707ba2d5a050c36704da01941b7851f072e0f0405080e908490286032826d06ce0dbc28f83970782360c4038805109e200c41986ab080a321499881d71b1235fc11980a10c1d0e5e202851f06ce09b403291ef072e324c355880710062014419884f164200146388c4718e90e5e032826d0a3e0e5c14a8428872f0d9c136839700c910966c18c85072f201c1cb8dfc880b0dbc1b3826d00ca10946bc84050fca20044038d82884b147c1b3826d00ca0f041af855d09a64cec9508cdf1b3e1094602455d8f9a1f243b587e7080a37f48f78c888a3f0dbc698836704da019426a8d410d560efca0e880310662c84668851f074226bc5cc83931761147e2678bc1175e0e4c5c9436f86ce019413683b709aa0e343ea8803283a35041db84d5071a1f54401941d0fce10146cc84d5071a1f643b58739076e00c41198dfd268a324c0ae874486cf09b403284d506ce0dbc2d9942b1a8247bc1e08d8309eb0e343ec876b0a3e08cca104475899e2d3a1c5c4d509a637521b7c38b06ce0194136851f1a820dbc01983bd2836366434f83bd006622cc1a78d830f6e039486c83f51ac911ce26a84cf16b90e2e1b3826d00ca0e2c306842989aa44b43b090d921b60e342148d8287170d9c032826d0a3e13541c58c93046637f460787611b064364214c3c106be28649508d651b8637746054425a63235721c5c4d508a610d46c1436780ca09b428f84d50d5610ec212843f06ce075c69b8c8908a610d46bc4367886210ec355851f09aa50a469e91ef078210d46bf41d784da0efc03286ab0a3e13540eb8367071632041af847287171354229938d0a02329c21a8d5886cf134c2678d2b18fa039422783c321ce2e744d78b9e83af1aac28f838b18fa0efc35584d509a6075c6a38e911a120a4489692250ec213d41b341d7846600c428f84d303ae32bc2149319024a2fe2214c7c7223e068c5328cd08717135421483c108a628649508c9907162f92214c4d5085211ce64284358466303a214d33109aa08cc6078d89024a300c1c5c75d0e2509b603284d509a2134c2148d4d04da36dc21a8dc9084a10fc6d28c9f271a114c99891ef0a02363c6e983ab194e01f41c584731add10d61368db70852353421a8d6f06be363c6e4807d00ca135426883b507220e2c64f87d5007e1f9c86184050a02509221ac4351ba609b46db84291a9a019426a8dc908ea363c1e08453193e0a549508c151bba192440e447589aa1344269807d076a0e441c58c9f08e71f443e29319024a30521c8c07d09aa13441c844358852353426a84d12662327c6e48a191b1e01f41c8c3b528221652136c4291a9a019423983911ade11d460a855d1ba609b429684351b1d157626984cf0c9635549a4447588e60e446b784d509a6133c02583690aba1f22239c065086237221c8c4291a9a0d7c6c783911556305221ac07d0852353426a84d126660eac1c58dc90faa200c2ca938d193d0e462148d4d00fa019426a84d109a6133c21a85150a5a374c325820908e61fc43fa90db104e0e4427a8560886b134c26784750fe2436ca0c9414885300cc2148db700ca10d426984cf25d62faa2aec7f508e910a6032852510a235bc2148da501ca363c2ae843b1b91039622783cb06ee170407284ed000510a60328429080a1f9c3de88a31b91214603284d1099e372445183bb08761edc3de90d910060fd42648c1502c6049464f4807877e5072389c2330e3d1b962b18cae8d3f049460545b3886a50b22cac4d1099e0ed4a09455d876250543e78c6e8a27113c4f24413a2564d221cbc76b100d0dbe21d8441192501966ef836f072e354c63383bd00ca35d466483f480cb319c1cb8d5306de148c1ff88b303f608246c98cc700ca37621fac4d509a6502a1d7c3af07110e5e63383971bb214b41fa8a191b250fd61b784d5071a1f642ec85630ed630ac663439784660dbc26a871f0ec2436486d8ddd071a35d41af8d9286df30640648c19072e0dbc6ec93211aa60eac633823309a6133c6e683f51b7a10bc9758c9687eb04bc0928d2500560a3c5f9436f98ce0fd46a983c11b9a364c0b781fd06dd0fd61d58dcd1c2e319c119852317da081c69281230056050c0054397872e37642ec8c13165a0fea1cbcc1918ce0e5c6a983bd0466062435f84d31c2e2fb460d81fd040e331c6928123025e0cc40158b2f051248640308935228e)) (q (ReplayFast.packedGroup 6 0x46ca024c1130222045400a40478092011a1c4c0490d510dc60248728831701240c5436f809220821b4c049103d0d9e024881a86a71adc5ea428ba6ce0a2c00688c3136e0b144d942bf849e068215bc99303e90a2e4d88a4926ce0b2c0068a4684db29a41628a5c83af40a41458fce82871d0c50d843902863d520becf0b154505a649182b722de2cf448f92cb111620340c0929c82972e144958985166e29f43788e3d03023672072c0a1170a26142618b6681434dcc9868b6c80cb08246ff404b80ee371a024c0a1029605a40248c93077609b40eb404984da052c050836f009209b40a584d1099e0dc46e48db7072e0da2024c26d0142052c26884cf00ca0eec1a9804902c613243ff88030fc61ef41b3886702fa35bc0728da4809305f40b4814b0096320463282bf18da327c5f28049143e32621a9c0a102960eec0b4804b075a0d4c64c8c9f10ce0ec43db43538142052c1dd803309a2133c0b184c910061ef41a6406584da05a40a580a119260d4c15f8d6500ca370c1c590d90f6e219c6e442bf857e13ac0be804b0796016c1e891f308f228bc4438bad0d2e18621a9cc0b02d2324c0a5852906a60e2468c820508ed0d4e0b48c9304da05f4050814b00661d843b490d90fc61efc1fa840706a635946cc83ab0a250e261c48e911b850e2605087131b9109b60a58389087a09b46d6842b1b320ebc6b284051b860dc41d6440582960e2421e826d1b5a10ac6cc8dd100950e2e025838b17ba32e21c4c26d02d2052c0508c93191e0eec2118c89075e32041d6838919310ec686c838b17ba31b21d7c0e502f90eb60a5851b014200cc209834e8713012c0b4826d191e0dce2f6933c84db05a41b9814a82fb05a40a5826d02fa0dce21b842f192505f6050838902fa505486d87b71182052a0bec26d08d20e240b4814b014213442678d83190a05f40b183698992200c3de87b484db0e240b480a102961344267826d1b0632140b1843d0992200c3de88671b1d09b61c481690142052c01994150faa200c1d7837304da0da21b9c0a10712505486d87b7075a0afc0a5804b087a10ac6cc83731b860ec423d93da86e70e241b943b18be613ac295933d0cda481c34b8883113211442eb43af82d2052c0508dad191e10f42ca43738296146c67c417d82d2052c0be8c84857f0afc1b943ad82d2052c0508c85193e148445942bf82960d2415f847307260f0a1cbc1690142327c0b18dc8857f133c1b88b4e8307176c22b417d886e35fa0b4c2bf071205a423a82bf02960d241e141698096135426884d3038205a40be91ab1766336c23d81ba82fb012c0e081830be6467c23d817c837730bc30e4183857e05a407480091e7a12541cb86d708f646120b4c1bb07ba002415f804b075a060c23d92851e7a05a20c1c1c1009605f6617839082d303a402586010d8a060c0be86bf09a62e3c4c88169173d0eb615f838883770f7400481c10002028402591ab037611ec8c286cf09dd0e260a580a107620eec6c142bf86e20e2415f83cb07ba134c6128b4a872f012c30086c509aa060c0be86bf09a62eac4cc8169176d0afe1c4804b09aa134c1cb82bf184a2d621cbc00922450e46596861c857f2cb415f4389899e0e2426a8b5c87130dc4267837307262d3a1b9c4d1099e2de21b8c14b01420ef41dd8dc886d3327c6e483911b1d0d9e213840686a31ad433541bb89a2134c4d289a7011e251a0a5c14b06ce31f405081bb1a82058c1a8837112f506ee1b38d410296028426a84d106d206ec0ba814f16b60f745a68371877e35321b4c14b09a2133c6e08b7886cf052c02584d509a2134c267852f06d20d9c1b98b7916ba2dc446b943b029e237c2dd817506e2485a1b9c369037605d40a7804b0a5e13542688b5b07ba0d5a1b3c3c106cd0da6050836707560f041b4835102c637246c194150fb21dac0eb80eb22590da61e083ab09aa324c64f8c8506a2075c261852308690d9ea1b804a86a31354267897d07ba26120a5c04b0142052c98d83511a8e14ac2b843518142012c0a5931b1a8235341df84d509a60d4469883c302de2d1c5a5820906e619145fc435189aa0f2c6328a0103fa32ba0a5c04b02964c6c695414b82960d441b487cd0ed60d9c6a6436989aa134c1fa836917f2010c3224367809614ac0a5836717f2048c6848523046610840fc85d90dc90d9e0a5804b0bb208cc2918421040a07ec6848caf0a8a44d21a8c14b1a8e4d243e6876b1a9a0d443898bf886a3351c9a487cd0ed6145c1198421040e048c684414ba636012a050c04b014230740a5931b186d052e0a58c55085e134c2678c390fea1ef4821414b98c2052c1dc8c548297313c0a5835117c1052e627804b02964cf462d8c6117ea01243db8c2321b2436c1fa83af187a319462143518142049460e414b8d4e052c26884cf17f61ef42638c548297012c1b3814b0a560d4462d4367809617cc1b3414b8692028460e804b06a2316c336812702950d461a883679892108c62a435198c214840508c1d194e30f49a490d90f6e210c0928be08313146c1a840a1809631540c480a118b64cf43538c6106ce30dca1b8a190756310c29190cb0b8e073a1b3c4d1099e10f401b852107724f0a050cc55014230f41b38c37087a01921b3c04b09aa4c8ca1b8be107560f046ee8c6118861f1c3e983888143) (q (ReplayFast.packedGroup 6 0x305c3db90d90a560fc20d1cf1d03464dda032ce6d084a3c9c795806502de3c841af8f1f03f60f041c141fb8b8e176479481fb08be37fa1c1cf2b1cda3c9c032816f1e420d7c78f8bed0ec24364212933b1e5207ec6ff8a311bba02dc1c1406580ca176421440659e5207ec03244298a5a158c99093b8884b08cc79541a38412068c79443f79e5639b41fb8407a24a143c5f743f18bb215cc2b1856f1dee150c78f8c11078a369a1f7c5c70ac507ee79592a11e4e0f0479080c916ca1af40b741a383f63c0c1f88f1d1e560fbc0d141fb94ca3bdc0fd84071e55104e17787e0880f3c74202c3ff1cd90fde5328f0287e3176403481cf839e00521f7c3b91e4d068e49e802b1e3a2fec3dd911f03461aac79340cd9e3a00ac29387e104660ef40668f0305de311c8c8878d1e42219c03e857d0f761d6488f815d0b4e1a9c3c540cd9e3a0ef4119802b0a4e1f842bf807b019a169c416883521ae1efc10b886705ca449c3c640cd8d4e18340668ed302ba0b9418943ed86a616c21f0cc5d266207fa1ebc5e300723f821d7d04523ce2f6a1d6c65f06a6185430b889a842707c44e48db104250dbe05a83ee86c709546264325831a437a191d3d120590bb67b781fd1fa1083620a8d0d21e5045e381924c81c706fc16d8135033e0ad487591a70a122ae42a684fd237a095403481dd01c6059458684fd0a12059420d8cbf15ba20643148117156e2bec4ec82cf04190b6e02c8644858b0c0c28542b5837e04143e542a98a72231a151c64b006a0a546c892710ece13dc4248e2084ef202c408879b0e7e4c14176426d80021e04083913b230a04d402d90fb0185098655c887683bf292c56f859b15b502f605e8cc483971ecc1b740b187b637ec05841878cfa3c2c31a821282ef14e472341538baa115a0a2c6d70c6619d2089d3230d01042e73782891d3d039e02a83da81bf1d9c27c910c819700d46c887690e9a1d843f18295030e051425890ec818f0f3c18040b5851e23fa00ec1130e9600741c580de80db4f9c12f405f8d6a017c03686b7134602d42fa86170396225444d825b235a1fca036c05f0c2e1ad42fa827f0026430c99686b7003202d48798cb708c619d418282ef112242cc0b98001249a01b426b80c71a22155c8118927207225fa063c95d14be2a545288a6b152e0b14358406d803a17fc74a806d19420f0c0ef406d800219ac065405f816a1adc2fa81cb00be4cb413f8891060e0c1400e806d0c3e26ec29785ff01ce09dc1e191f71942042c5a0406d8bea187c02f85f504fe007444890f3196e42cc05a86b709fe14bc26b924d161a11848fb83c302ed017e05a85f519ee1adc02f80c706a60aa496b84150b5200541b1806d02a649345864153882a13fc073895d14ee292c075846681cf3a54177935323c20ccc56440cb80ee04da063c05f00020c8c1b185f519ee10542d480c7060a09b2063c5f50502007465083c310d22c8c4928b4b12f62b3c5a6844b1691017e000863f06a602d45f190e9224e17d4073841724420f5c35a86b727f6151c02f8ecf188e229205ac001064602d42fa8cf70d6e072c130815307860044009935f09b23b3c00680c701960d4c31f82b31b8e16a41d6933f07c1093e159824e808328fc536804084db17541324261816a17d467b8261060a3b3c0df82db26d2004c41293e084c302d4006832306c617d467b86b726a60c2c06380cb06a618fc15983ed04ca07fc5368c35184d032e36f85d517a648f2063cb131096175470040b58bea09fc05a80cb018e037a0efc95d14d22a245268a8504da1a2205ac5f504fe004c996815303be0c1435a80b512ca098205ac5f504fe006400e80b50baa300427683f684c31adc35a835316820984612832884ef33644ae8a69151229343448a8484c3115457141df8bea09fc00e932d060a0bbc44886b70d6a072c0ef827707c6161413041df8bea09fc00e932d060a0bbc4488323039611a435b86b504ee21a40ef82a30b6e0fc2151c4690d6e1ad41a9896516822ad422a8fab1bf63a6a13bc3a7264a13fc1924153864617d41e183af09fe054c996827f11220c1400e82a30751054e1d7861706460f0c2fa8cf702a6489c1ee83cb258640d20a9c3af09fe0c8c1e185f519ee1adc0a982ef04ee10145898353091a0ad415985a917ce0ea404181a70256275a202c323078610140a9c6b70bea0a046e78152880b0ebc2fa8cf70baa09dc93683f9015613b462843af86460f0c35b86b50bea072c20283af25ae268c44d889507f213b48ae88cc880b0c8c1e185f50d6e1ad40e5827f11220074650832487eb40748108ead02de4032191c5f506460fd4140432386460fd6009926286470c1429785f503960fd44a783f50bea09fc18282ef0a5e33dc35b86b50396268c1a9832322be0acc8c685a9078230d42de826087eb17d413f852f0d6e1ad40e58895134626ec19143d18a5615042b743b183c644da0a9c01d07522f1c27f8152875f16ec1ca8322875b26ec1d440b5849602d4700438b8486088a1b1c30726d217d414080130032072c1b140b58b6e02d20b9c6150c2e0e2c0b943978f0222520b9c3970d6a185c1a9866b02e6184a1bed0c90026371a0b9c17302e203d407b88cb0f02235469d8049034d000e001837c872f1ad430a861712ca0e2e0a4801f846a007c44d4113848a) (ReplayFast.packedGroup 6 0x914114869508ad11d60d684bd0b362f643618d8488e705c40d3402d838247bc016835688cf27fc950933b1c26434c1ab800f09fa44dc120833b14e51196a1b8680828b051433d4437804210dc032427393ce366c13944639dd608b47de42bd8dfe1ad430b84da82c31b5c90789eb057903268fa8ae8816302c4064870b147102c659685d901920fe405883d10d6a196a058c5d9019202c417082648163112c0b085d901920fe41fd80b126f601dc3c0837909ba3f74368867f09fa268c4d68d6707b60dfc1c986130efe2f2c0eb891515f22bec57b896915fa06a437c8d068897032417cc07705d300ec8838b6f01f1058606485d90162121403b93210286048c3ed87088163176424280c900ee4c8423481250cda11fc33c811902fe0fe405885c30e9248ec13f846324764c840648553155e112c3f0816111f6288c3cf8a248163032403b85d9090a05fc3368125264211fc2d282e90d461a640a88b1d179611f4a1c83f90cf211a42a982f9079e02cc058844b172e26b40eb42f985f229b2174c5a5019211f42ec847f07f201dc242866d26f643ec14091d7237a119435282e9102e4cfa225c44b155d1196064943902aa097a231c78d02c20bdc4ea444b922a2be43cf8afa876702e43c08113004a2c443c9817101f10e3e27e85090c62059201ac03500c9044e089844b08fe428c9b592a107820d742809323071e4c84785847d1c92141427f84fd0efe118c5e5812b254a0b044bb83b288c700d40188e7682274dac8519321071e11a49b581132145112e01a8e74871f428c064838f0896369a1c7c46326d6428c990802508ca1e0403b8b111556119c1c783da88cf4c8c7c444658192428a231c12f2145113e3ba83148897428c9b592a121464dac99081a5004a04a48838055284601c4170812f05860f041f490c30a0214bc55c92e3179e1f0c24a88a6887309bc5598d11050614e465544358b7216d42db8b0f2415075e17b81d6886312345eb442b9bfe100e14484031c4510a62dc85b7216d109e378886d2169109655490a50762116c1ef8d1c882b0f0419440e780b6039a202c10704da1192201c5f500be18821fbc4032352410a1fac1bf056a0de460043d7908e248c4bc4021954e38c401080590aa22a9c718802101920f5c12f82411f4e08d48108ffb0a5200e475683f11fc90f5e0d28ffb154e38c401080590bb2176c3a383d70076019488d83f11a4e29cc1f483df27f618ec53e8a811206330c53c43d780422a9c54f8e3080432a9c71880211efa0324810852307ea407c58c911b07ae3fec1fb88af0b8e4f521ebc021154e38c406483f516320f5c99943f7954e38c4064825f046a3df401083f5203e14ec58c90210a460fdc01d910700863ab488d935687ef2a9c71880c904ca06fc01083f51632407c0028379064a1fa488d83f11e72198c69a90a704f10fd63c085d91826342c9bd807721f6097c85388d50e2a1cca1f8caa71c6200841d5933322250fbe891864487af0f041fa439f873e4bc44d4415587f205541fd43b380520e0e5e886fb045a3c1a014c295016a00a21bdd36f1b210db60b1897a86bf270c84b431b88ae0bcc3a540b79ac228d425f8a22812b4cec8f7831b06da50dc1bd8cdf211a422404a92a11cad025610485271dba3d4421f8163052a36443b4874d0e6e0d7c83483b51296025405b889c86f70c6c1b68cdf21090c6e227831a86db4a84a1b8cdf26763e0c1e2835709fa434c007837b089e0ecc8f7835f06da0e0c11983d720ce392c7a18d4f20ca1c4c21f8d9687070db41c143d7876e13d45a443b3a1163b7c72c871306be1d843f7906a871302246f18c5287073b7c7398295159d0db61b683b3077e0d7c765436d9db20edc1af9064864708bc24e42f785222872160c4a9188a2a5a151c02b0a7a1fda0fdc5c503e907664e4814f12d905fe23e919c82c30bdc0fc8c130c8605847b88ef90f0e3e320b0cc130c8602d401c852902c2018477a85e11ee5058629480b502c200ac8db8f9082c3304c32183d68037006c46240cb82fe33ea002c00500ca05840648b6526422ed47578eab084e032c9918028800b01940b080c916ca4c8499180291d6607643b388491d5e10fc35580051d3a4b0c20a92a11a1a17a20ecc295006a22fc0ec416181922d94990806900ca4c8c014852725420d741d583c109fe05843d7902703f640440b1894b1f5633748f08a6c82c3019414a802f046637f43b4873702c232c49a2843f201d05860328dfd0eca447c3b090db04660a54293802f02c6058475c8d171efe22dc807853b0afa103c7f6838d22520b042ef912f0b960e2439d41fba0561ebc15190208347148c119894a819b4aa41764029805238e403280cd205200d48178523264203245b28f85064634b43b0876921821cdc0d1901306be402c75a93391ae2058c11a932b189a3eb20d1d02f0a464c840648b650646068a014c065005240a40fd902d0a5a3ad406681631432404c1da93450e7220dc817852302de44a41f793aa83f740a4032851d041207ec80580cd03461c7c3568a3120261d842e380b7078243641b641fb86be404c0d1ceb5019a058c1da894a819b3ad4119902e80cb39b421280651e4e3c741dd81a31bfe032479584050a52305c92b87b70f76033486b911f03f60fdc35e41fb9e4e39b40328f1d0776))))) (q (q (q (ReplayFast.packedGroup 6 0x6720e4c39f00c906762ec81ce81c71e0446c86a081630dfc0ce406d965a29dc036830900062da40588a29144623ec90184a31b822882058c1cd15a501b6036895d12ae07344b4406d84be01b40ae8b2d084a2a6c4a28b69179248545e5808d035a003458f8a2905c2072400a80e301622ed20e4cbc916d211a423e8155177e0d84226406d965a057417081bf0e160c140e483f90b86256c27085c308fa003405885a500da074c8d7933f224647740fa406d9582129c03641c9965a0b8400a87810162072499182bd07f60fe41ca83c2884b2cb42128b66885309e4980442596d211d453b441d800646821fbd22124560c2a1f0c0030e890eee0938116832b016c33a417582ea06520dbc233085905d60018173036a17643e192e308d2138416183090d2e1a5437f85d500ce25dc0ba8199153a06dc5e1930a86db0cc401642cf8006372a0b4c1c108f64c1a040c08101120f6a0a5c0e5029639940b4841912e90ade1238c51056d0b265328e94858b06fc6dd41718e1605c20c1c3fb0dc6060a14dc29b12bd0aae001861282d712f40b542a388e22db214dc27b08522cea116c003287d074e2c5887083930b84006825f0e161a04785867d0dd2359c1fc93e701664cfc17a8a6c827702c429840d38056005a022c355262900ae1198d38802f005c2a88045024a04bc015902f016a034c82a8bdf0c05034e022812f205e081c1514017839201647ce805b20c60114097902f03f202d400b902f016a07e4015813b20aa11dc9e68761211a43040f48299053643cc0304017a5420f040e4802b1de6426c0b192a10756006400b907b00fa034c0e9908d045a0d747e284ff0a024b3466e849a83930494022c045039200ec88380591f3a07e4091902e83930724151c049213907260e49055008a42540fe82071f3a40bc02c910700260a8c62c80608393011401e9321220e427402c879c808b011499082ab024600ac84a909b0866280a022cef320aa01141dd909a808b41540228ef326ee35b41168fc5189a16348c8824319ba0bbc3c981c8808b3bcc82a813b212a41ec6608049213a121c9bb87b9045a1c5c7e28a651f3a30ec2af8045205d01262ec804885570fdc3408a0c840b081c1028df2852f110c777429192821f7447540f981b6000c07c42878db21c0402f86b884e7449c93f42118fc20a441434203932e09cc101417191aa1a0a016c1c50e2213bc0e28255005a04640d283e321f60c04549821107d205c2132c22f070610f41374211805a06940e282550e220d1c1f185d907d21754950812521f601dc1808009023e29b41329315247201641aa85090a9a109476782f126be21a458e897b155e2e345cc8a8504222caa132c8b7173611641b68bb483a34c541598354805b00240164171937227fc064c091045d02be2e283b0805b0fa412a80c9005a02bc0ff402d805a4cec70940c9838a095445680af03fe032444f847f141a27544a989e1059201940758a028193069403a83e3019102be0e282550e22130c44f8105224642940b083b0812305c40e3830902e2071c03381d11446128451080671446000447d8c1f029e1a5c4fd86fd04ca096c4df87010b72024422b80af0f4e026c0da81a683a305c40e384b300ce28220e3ca0f097e280a0b8c9530982280a08dd437135d03de1ef89bc81eb016445240ed898a363205bc30b05560c52055c2971be2214c7304049816215ca001c0f501ee01240018a9901560c0c12d400388e6046c02480f501ee06d40008171034e02ac18682c504be000c430931b03fd000e0018049036a03d407b8171034e02ac42b84f5045e11cc186800104be132408d82c509b64b1400482f7016e2b740e382cf01da2af425a8ab6838f014c9df89de816f0004933886107c1000e239830d009206d407a80f702e2069c055885709ea132408d82c509b64b14001861d05ee1b7c36b8049036a03d407b8171034e02ac42b84f5045e11cc186833502360024952841d086234ca001c6df0dae01240da80f501ee05c40d380ab10ae13d41178473061a0cd4000825f0992046c16284db258a1e0458880091082000c4f98bd7254a190c36f86d7039a0bdc0e880b7038e498c21c422f88c608bc1198e9689eb03d4024811b01ee06d40b881a7015611cc18682c50002097c43089b903fe4cc470944dba58e48f2239c04901ea03dc0da830904b602ac239411b866203d407b825b0156046a162c171036a317c1628b04883b03d407b8009036a4a9451d814f256a232a013c02709b50fde3278ccd00410aae8dc868483470edc0d140c7883a0fda062c0c5018d008e01186e0832f065c155445b8c621bb2126c2410499066e554845a81c306640cd407381c201ca1c5c08107151376297915e831b063445e4429834a10a2057c5f7015d136e118890689b306642c740d189be034226acba30f5d134e554865686ab04141aa411f95de09e2051c19f0145046e08f811a856726b4159831a89a32f2c45b445980ca081c0fc8efc850f00ac03082870fc1108e22c8f5d1e6e108c7a74459a7ba10f476b407388b2472c03944cfa68e40140ff44cb86623aba264c3311f55131e19882f71075130e078821289634374484809311dd12a6777844301dd05ae44592cb030205ac406449d811a484424ad1f925e9123672a913f111112160d8923488f3) (ReplayFast.packedGroup 6 0x1a04092817b0bb2044c09d417b83121764340812502560464933862f01ea0f7c0068023034a064c1218a6d02f6084410389d4832727bc1808a92831307540c481132646064c10780350312176407a83df0046081c0d2804b004601a450081e5141223dc04f82550362030471289cc8327176409dc283027506260d290fb006a008c57a8255037e062418f8227060a1caa0c4c035004617641418c62827700942ec80f507560d02045c76d0621016e73c82331ec500d62ec8025247a1b3c8e292ff020a476c14c8023009606943c085c7006a2acc141801b1a2207a486088230ee2441416683c50a2a4e8412a84b9082a47d4045403585de447400ec2ef003900960d28b6500b217642e380350c8603d404083ab00b62acc1378d110a72441c012823680b7069402c824121f637e201ac1a50baa176c03b81d10046095416640239f5600d41108023000a4c6c09d4035831217640c98a651ef6016c1d585c7209a2ed401180330c8608da011c05b034a43ec1ef85db004609540df831f0602063411387e918a21b4a011c1a521f64b342c385db08ae1894532805b04b6090c10f86a7004633741cf8a2c8047016c1ef85d90756008c02581a50b8e01a45368793000a00d4110834b04da10dc5da84d5129a168418b832b0af615e40e5421f8046012c0d2814a83130e7402d40819ace0f7c7cd847d20e9016e17c805b025600841d9805b025604740c8804b065216dc1e282f9004606941ed80051f56304c03289b51d4e3a947588c95006e10dc0c492ad1d01016e040806500b6012c19485b705f206941128119043e015405992df1f5647841c5825b189a13fc28683051bb6186c88b8b48843f0f6c0d38fab043e314a112c08100960be4010832506f21fa41128c51000a3eac51588970bb22e6a040c2f90101016e17c805b010304941b1802080b7012c1948023010200447d583d3259a016c08387e9026a2a4c66e82f508aa095435d831080b7016c2ed8674810306943c7402381024a8404080231f562994025832905f206d42048011259a0f4c205822514da1fa42218b9b14560fc2205c5b700060c942ed819488133eac040802300b60be40258329036a1e0446d906f189a376c1e9822594da1fa463b802081033eac11284ff06ba0202112c1b50096478466e8a6d0fd2015c0108b0d02a20894114801120dd02067d5858d0785008e0da800300960ca417c8023004204647d580050b6e0204025840901660f3c1118ddb06060c1c537861d082510260d3839f07b5008e001846900460c9420443b388d20d8c1bc832500960ecc204c9ab16190ece0d28fab14ca4bfc5558d5f00ee0d8c0328469073a26d475284370fee3a7417785db12410e760d290fb1f564b341ef805b0bb628ba1b1c1a500761e3c08e803b034a218403b811108d2012c3c08b0d2582118436f8637082e123c6048db306520f0c9c68fab09fe4aba1a0c4c515650be62ec80f485b31acc7388409198103d695080f503ab069417c40f581ea012c38382d9055625ec7cd8d670c5e18d48c393b3034a1b8c19485c7064a0de41ed90fb00ee1ba45a4919d0a6a21d424c80eb18a61dcc1d382650aee22dc0ea42d981ea2d2423e812500961c1c0d286e30652190c03b8ae1089e108c58e865d06824e841d9820705b206641ed934712b622aa16cca1700ee43ec5a4812b024a11a43c0806914da263424b80b323be23e45098a17139e28548f482d9051e3d321a0c3cf09a629b207ac0f504aa003498a886906c62e6c08fc091045e26e207ac04b0e0e069437183290c8603d4234812508fa04ac1a083cf14da047c26985d30dae19745658b1d0d7219dc1ce8799040639dc75e8eed1db200dc38d439d801a1c1c0d2815123221ba445243418c86171c3598ddb07664ea4103844d0a6614ec29c84cf1bf648e42318f8f077a3a0a07ac04b01ea4ecc2ff8869192a2e6c20540f59f36359c8c3870708b61a049d9804b034a1b8c194878101ea0c941bc83db0bfe0aac1a08411073a1122208cf9b0d0217bc9d984108683126426b877306823b642ab8ec481eb21a40e983cf01e913162e3826f19ea006a227c93d1b8e0722025c44f00962cb40ddc02d059a174a025c1bb089e049423d83e91692012c596802d13f1012e0d2893d0096072225ec1c91691113e1f492a0870300ec57441bb805a06ec59682cc84db283450089f7070223da0ddc26d00120fa4950802d0e1a171c22781bb0bb21e9434191870c622a1c374825b1d4a3ac4753883d1d0208d436e41bb838206ea136c1c107c636bc83a854b04d9113e386802d0012113a212c001170212f44c38175171210948b744bd970245bc25b8b68894f023c94644a1864e126e00483148923282456c81cd14f911be4c48981130a11bc454448780062fc223bc0031b8111ce0d481af12e9118e29c853b1f0d065622b84550329113628e92da805300a40324443836a26ac5604439961a1204010443383f2386a0bfc07702fd10c63268a0c885b03948b74109821245ba212c4b516d102160428f6287f7073c3414103a71208cc08143d18ba629ca1cfcfab05ea464213ac0d504e90d862a6888c857b1a6c46e425f807e03e2129c28f050a3c62102c20527d9074e08e803b024604943c08b91079e12420e7cc130bb2199c295856f07a21ad4455419d84a6)) (q (ReplayFast.packedGroup 6 0x106402d84df064e000409580e101a216e410c805f15424602068c4690e02137c34284570d2e2674068838521d20f7c13940e18e0217542348781020a06d411690fb00ee2c344c680e121d104ae0d986fd02960cb43d8881319ae11a402d84df000218fc15682af038604ac1ef8c771c3e11bc1838149045a36ac9f3415b83661bf40a5832d0f62204c66b846900b6137c000815b02d218fc0e1846f02561b041ef8c7682d311a40ad924302d20a1c342416988d233a48c0415b8bb243920a5c32705860b342ec86350295016e02d810501020b0c0a6c0530839052e5ff8f9a80b7016c26f8327059a039420c405b80021bf401a805b130645ba02dc0810586000437e8035248e137c3c0847700b618d45ff814a80b70c9c02d82cb12e5052e3838683134215a42b385d10d361a82040c4df0832052c0408418806b00d4498414b88ee039209dce3d14f904ae0898327059a2c3466b8b8316e22d9c42f93a4822706bc19382cd065a1ec43a083e90012044c5ab897f094e2d22089c1af064e0b3419687b10e8204440d281af064e284409584a702262d62095c98110be258a089c85f15a104464c48b53094e2d7a01aca0f006a0b4456f4035806a2d540d7832d0f621d040888b8524a22db2088c3e300122d84253898a806b283c1ef83e9170a044401a8b770aca2db201acb6100e2041c23e8b6d27f62e5c58d82cb006a1064034822d26e504460d78327059a2e2c19687b1102604441f48b8505464bca088c11117160c9c1668009170a0a8c66b411196aa262c08884c116d904460d78b55064e0b3419687b11cc6262a084c62708da35ca07ac1a507d2052a05dc1b108e6002459b408b81162cb405d408b817603d45c08001125a2da4088812b130e12dc0458b8909ca20343a98adb0cd205b2045cb8116d204ac4c384b7011602ec0848b73000224b40898305164e00343348adb162e393c3ca91e282572da405d800102ea2e2425a8151164e1a3449681b102224af456d411395b602ec50582c7001a2c5a084c1bf08fa0422088c1bf0176022c5b4846908d62dcc084c633080903d62128b3881772da45c380bb130e03d459c810923a62e02084cadb0176261c07a8b39000224b45c3808b16d203ac169885f00ca2dcc610803b012e309207acb8701ea2b6c16a8a0a81eb02ec4c38b8716d203d45c48109170240544068753060a2b6c45c8b26821303d45c480bb130e2da40538a7f16a2130404984ca81eb02ec5c3808b16d21a9c3038001125a19a430e8eb481772da45c38009170211c405d8b8906120e6a05dcb69170e00245c08471000224b425a8d2f23621a3459c8303164d022e5b480bb17020cc40458b8708e20e6a045cadb01ea261c16180bb17020cc459c909f0f5620e43d888130002022c0ba8b8881eb0b0c05d8b8106622ce45568b68817700244c380bb06622ce41618b690f022b6c18a830b0d122dec4d781592442017c1d68c4d10fd02ee05d80d380124e0205dc067130e29fc19883bb01a62e1c1618b3904ae1ec43a0875716d22b6c075885f01762dcc034816881a70004496408b800224b40048b8103622da435788810d1a2e1c0a88b268103267c51b404780f60ef429080471b89016e504810913ed014e02d8053000600142e9405380b60eac17c8053004a022a029c1a500a6020402292390a122412040c255004a0a2a029c0810292014a040c1a504aa020457a405380b60eac02581a500d209c40298081820a01dc26d4053838e28340d2805311ea1bd485e864080b7016c0d2802500ee034c045808081a7009402d804b034a034c0a8817523ae0a2c12a8841008a0aac23b85d908d21fec16088b681a7009402d8641051609541aa408b86060a2a040c02500b609ec14081051fb61b6c387828a80b700dc02d82ab034a01dc87d83df000600140da8781131a11dc1e1814d1a3a32841d4850d050208444b2929a80b701a40258025055611a40d2890114a6335c524830907be295442e8a4e806f0094539403583624a4c89740258bb2022c38380f507be00d401b80250046012c0d28ab301a6016c14785d5010211a408c812b178a064c22b896504aa18bc4e9825d02fe06dc5d14081806e176404580d30046016c14780f5010201c40258ad52761034e2ec80371566022c07a83df034a000c01d8111023a05ec0c9821d04aa0c2a045c5d9006e008c012808b024a016c14780d3046613544ea40d397422752045c0350bb200dc0d2807721f61e040458255037e2acc0c686cb06f2034a045c2cd004500de0c4813b0116069487d80370226008c01a81ca8117069403b90fb000600ec08e8861031a0bd40ad82550115072e1bc832515ea034e3878255037e0c7c11387e90da500de0c481d501a604940e581d504de0e0c01181130526193401281890396176456585c7006e11040f490ef0f7a212430884f7046d07a65d38a0c83ab072c092812b022606242ec8023034a0754536886104860e2c15d8c4d05de0f7c10882d9159d07560898023031a095401a8af4839704ac0898023034a00f409d803510c228140c6413b8bb2044c0c48023050610c40694113831217640d280f5010201c493386811e160f7c317811902560494089803d06ba0f0491884ff027605ec5e18a0282f727bc0c991e1043608a209dc28319ba2092089c1890bb2) (q (ReplayFast.packedGroup 6 0x1ad41438317003e0e5c5b48aaf0b5605cc35380af16ce1be418f816d065e223c337816b0f621ea428b809d26221d048a080c1047a0efc013416d8df2487c3d887df02f20a440b6930906fe0fda0bcd21f0f5245043d88741241a027471e87fd02f20c7218fc31716650a1e18b86150c2e007c1cb8b69155e07242d581730c861a9c18f8b2d015e2d9c8b782870dce179437c926f1112173490a8b4524220d9428b91310afa351441785a6863f05cc4bf431b8c660e640ea431780ee01b2183c1b500121e8210ec10509b5065e103830682c31b340b040c580060872041c0830189063e0c78196802f005c73440a3831e028a188c5730c4505f6383817c819708c4065424f8562093a183c519078d002e21e800a82c31b640b04301852a0dea17ac35b1125037e291912d01be4892134c383088200aa0c2c26903090bae05d8331043705440ba830c82a7176c0a94141800604da027c141094a013a057c21b015d0aee2529214815f211c05782ba85d30cd418d42e7866a092415942dd860a1c8203fc07f1d1d0b062e989d11691056e160897b151a02340ad42d98946480a068c0d1141d09b61368a80844711e411142d78e160fea169c5f127450b462e390011f46270472d8ea482ef05dc72f42cba6460f0a0d7c38b050504e675082891ced02be0d78138800300040574079800201e201ac00100690af63c082bc82e31e040b842c58f020b120c1c001030501b6000806c82eb00040ba429180020a42160c00109610aee00083d6855f000420341558002055214dc0010ae90a6600090a6850f0004190428180022292139c0010fd509c6000830084db00041b542578f023912129c781095d08de0008918845b000457442298002238a113c00105cd08960008a10843f1e047f5421d8f02368210dc0011245030e3c080c283d3000494741d58f0223520e5c00110c107263c085ba838f000491441c38f021b2a0dbc00107f106ce0008914835b000448641ab800224720d2c001121d068600088f083270004479418d8002242a0c4c0011261060600088f682ff0004481417b800224920b6c001127505ae00088ea82d3000449b415b800224e20abc00112250536000891a8297000449741498002244209dc00111c904e600088ec8257000448b407f80fe3aa2089c2092059044614a90028213384c0e793ab086638e2083d149077e27c2070c2532171037655483a907ba2afa05fcb85166e109c5bc40af86ee301c1fc409381ba0ba203cc4b111c6437404982d711cd01de12a80bf0662017c03b835504aa02fc02f833100ee18e418286b505ba0ccc1848701250207fc05781a10762055c007861f224601e203bc0bf039e03842f786df06620c243808255066603c40d2810712b64ecc00a93230956009403b82e9137229dc26b886e820f02fc07085ef06620c243808255066603c430f852f03fe041c1ef80250c820f42083c0e1017e167c198830904aa1c04083833301e217bc30f852f03fe069408483810269042619883090e02095419980f1017e03842f7861f0a5e07fc2cf805f005a1a9c2e38451024a0094525832926d6190485c83ab039227d45228b4281c31c0405f86b502a502fe2ec833109c20cc40df8255060a0c7c05f84c915660a0c506864d005700ac78240bf817e0cc4184836d037e0954182870101c2130c17d848081db448c285913681c31c040d28acd0536292c108812503fe00fc8f783df15d102fe1988309002a0fbc1988305002a06fc38082b5053608440128a4a81770e1c02dc00100b602fc1f183e906da247c5978b3106da02ec0048975011e4a3439e8753158e2ccc260816c817f02fc00680e113722a0416a8a4a81c302fc161800d059a06fc2ea870f020a009409c889f02c2164422b40d1800223dc4a98a0902d626e205fc05b017e299c02d8ac7039a27da05fc0bf066204aa05fc00d017e034419881bf04aa038453e40bf81a202fc19881bf04aa2574070c0ed099102fe0d680d100020cc40df82550bb20384405881122821cfc07684c91372240c521809d018202fc0348a8707be29d468a8e1281db0414532837510ad0386198825501c206b42718cd3096e1bd45b540e188d20054375802518fd034602d8001166e25d41eb80d10e7e2044076834b01c103b602d863505be0534234905d16650346000805b12ea2cdc48f80d116624bd40468a6681c346ec66940d180b625d40008b37123e0f7c597808f1f5e0604006834b2065016e07080d10586000416f805b01da23a4497890f0356128409d89271252182c08440ed80b60f8c1f480d105be038416181af01da04ec08986f7022104ee23d811681db0384193831480b7016c24840e180b6002424840d182560c9c0a48643059a1bdc070805b0002490c0a58267035e35a43d4879b01a226140768b5d013e04ea076c1af0b6e0f7c5a7808f083e06040768b850e021a1422b8b250d0e0baa068c3e907c6012c61080d08293016c0a44111a45a04420a4c327001a05220a6c70728850526166814881c3016c19380010c6a0b340a580e102932e0c1f4804b144e05245a9414b92560fa40258a27124a05268f785d281c30c9c31a82cd0c7e03841f18438825704140a640e1864e18d416686f70c7e03441f4843881a3044c194405b80b604140a6815a80b70b7c0a58cd708d2) (ReplayFast.packedGroup 6 0x3fd41e5906f000102263c18ea5011208d46268fa301860cfc26640c381263fe2044c031109a3e8c64a919101123de417280fd04ea010c0618ff881833a9404e87611ffe03147e390010e6a0a2403280931ff20cfc2f5875f0b0215dc7d191e119ba1e4a04ed001013a2fb203ec0051d4a00148008ff70afa0cf47e382210e6a3ffc6828031215a01f40658fa301be1d843b4876521b61cdc88f838d02c2026424191290b4e027c34581a90182172c2e488cf0e760d9c29c85e70ebd037e5f68a651381032e0028fc7005e400411087351ffe032c5f6912d13820a24032803b012601140628ff9046a17ac3bc40cb8ec21d9486b911f055d031629c80971fe9027654f89c0800b00bc0028125005e001401e83e7018a0fba026c29500c900ce26a8a0c805f38dc17f80cb009a067406f80331c5201342978de905fe38742bf807b005e08d4868884d0eee1f5c21580331c5247b41f083c11c6638bc58a8e2c805f387402680331c5200bc98d8064805f01340ce8e3505fe00cc7148de9005e38b41e0809d1a921da43b28737223e0784719402f809a067471a82ff019618040848b751c5614e40ee8de9013a35240178be8813b00cc714852f080500be1db857f00623524426840f1fda48941918769013a1a3c2e5873701e600bc8f5877c809b37a417f8e39009a01944048765223e03b470e8b211c6503b617f80cb01be01341b78e391bd200c417f80331c52286471989dd26a238b2026c0331c5200fc71c8de905fe032c2919331009a38d47098d490ec203e406f8e231c3a178c2bf884d046a2dd49a18e2a819737a429180331c5200c45f6816f0ec21da43b290db0e6e447c07690c90196060a0f0c57f006638a41df8359005e38e48f6806481db2fb43b4873701da38740198e29007e019471981db877e00ba0b7c0331c520f040b740ed9bd203b40ed816f9c5a05bc71941db806638a41e090c9019738e40198e2908a638cc4ee806506de0efc06540ed806638a401f80651bd203b471c81e11c5e311c71185e3060238ca0c1c76f1c5905861db854e81db00cc7148de91c6605bc71683c1286d037e5328e12819710fc06f402f82c600bc115404d81f20bd2019ce37069201346f48e330a420bfc01980cb13ba10ec45181db0f76388c88f90e105de464471640cb9bd204241ff404d809a38e470e8de90462067449980331c2608e2026cde91c3a38a40268e32806724cc6f480cb03ba38a40198521069e1edc3e090d70e7203b409cc23317de218c43e809d01e606a442a40cb926637a417f8e29019603b65328e1c819700cc290807b224a032c4708323105a057407590d700ca2fbc10b9123046a0b9407681ee821b041406981308217042c02d863c821700b40858a611191042e25c802d0e22042c08682f10f0a0924464410d838a00b408582b1034e091c464410b805a043446481eb0012042c2a8889e821700b44648249048e05840e28711021a2a1c0858573039e01b413c8bbc82172a1c01688c90492091c0b08a65038a1c44086810b165a4e7413c84a908462d22085c10b01c204e41dc8a5904ca29ca0b0c1c50e22043e884810f0c7e058417985fd19522bfc17d4161a212043c31f8457057e07cc1788a40821b043431f810f2212343406d81830e2207140b082bf05ce0bc417d4183821a043c31f81610305043611e802d001a043211ec0d30c79043624081bf221e00ec1f3910703962a7c468810d0bf233da055c0ab0416174a112ce4d1bde0edc72e411793860a5c1af83b520ed034e08a8127022e034c08a411fa882069a08ac44b184204541b6823d023e089211ec11506da002423f81bb8bb2075418a411f822a47bc0dd4115889630840e08009047a11fc08a83e5023e09745d48a8715223bca12ec93f23de13ac1a28869237208644f283cf04b9047e11e91ef07ca174c23f844b18424a142b58869015603bc1058389023d097626c81a6847b112c00a41d5803e1a0206ec0dd21520e9a0e4c02b045e10ec137404b825e012a0bcc47b249905ce23381fe82db1e5c6f086c70cb105ae24a836482cb174c25e40e38896448c20d931b03fe016c0fa40ad803e1bfc3914027949611a40ba801f0dfe06944b18ad9004e1ae434b8ad6809f09a41374027811a013a00fc01f004e005419880ac81ab0fac1ab40ad8e4202b430a8617072e038c00f93850cd60052056c6150c2e0e5c4ad401f803e009e4ad86170c2a07241cb8b2d036d007e01380d5004e185430b8397003e1a72013c1cf06a2009c30a861702e605949b1838f0c6a017c8d3816b00ee4c8c1f7804b0172371c22784d7015a274c45b89c1085e4f4a0b5c6170c2a05940ea8b2d036e18f41ca82ca81ab073c69a40278d6a1bfc01383171346097430b86b5004e19ac4b286ff08ae18c40b9863300be00840b58615233e448c0bc81d50aee1a840b690251f9e409c80b851701aa17ac11e8e330552271c803423d8042047401d883f047a0d747fe423d8bd60cfc82180c70f6e401c3af8c6919d505e624c82bd007645d20b6c173165a408a0b5c17315a61ad437f80270cd6115c3198b2d12ca017c0108631026e01940b593db05123f3c7e5816d088a4d1c7e4416d97762ee4252899a82d71ad437f80270cd6115c3198965064a185430b831b09322d241be85d2804f2cb430b86150392)))) (q (q (ReplayFast.packedGroup 6 0x257200cc331000e00641f182c305d625749738a4b14fa29cc4f48a66803707040984019807a0064194870d15520e9400890d28033006401e8329003600b40288314807b0064194802d000e0a2c00c800707a100de00389b880370024194401981b2006474d85b910f209440c8819f0652034c00281330b1202ea00cc43500321c3c19b8255037a063c554819b023d006621a803705c600640439145074602da00cc03705c6096c06c803d0c623cc4317801b0032310443f403d806e0b8c3838435154a2ff487f830c806f096c06c82ad054e07b400d81531a3a21fa00dd145036a0ada005c0ab01dd001e002800b000e096c11a85d9156600f432180371f56171c38e833b09e2208c41490c10e5e079c00d8c651a2201bc1c191ef17ee09bc0648de6807b00dc0058007059a3eaa01bc5db0016016c17182eb00862aea005c2551d3601dc003802d000a005419d8469141e03444ff8a090e5a0c0c4f64007989a0954005800701b20f8c2ec8c95006e0bac5434037800a05cc709823a8017001c06c80052322314c3518159079e360462682c3002a095400585a5192a384c0a88228801700141618015147e0c1c1148079272e056a003c0d9189a4d2c00380050586002c11a83c50bb2325410080911d8a2524743400b858600141208172800f001c002800b13fd001e00380050017176464a88b4800f313412a809101b20f8c6f2400580a6001401e80070016174c00382f9004a00dc0858640806f001c17c82cc801700dc003c3e700a6001401d803d025e002c194804b00c601c41988b2f12f60b0c034800700f901c6094870701522e5465a84d300e218bc32f82611691018e00583290b6e0cc40978053000a003c031807b0e0e02a42ec81451ace115c5ca801f197901fe2388b4880f70cc4025805312f6002c034807b00fb2cbc5d281690dee295c539407b8662012c597805312f60b0c00340638662012c597800b065216dc161806907b6026c054806325a205ea031cba525ee05a2025c053000a00f4025886880ab050c5bf404b80160ca41e78b950662014c002803d001e176c03184d31e620a02005c12f08b900162ec910700960ca42db807b0bb601f401282f9000a01dc0df810b03960f9c05c8cfd149626b41d384ad0e56075a002d10700aa434c025832900f601fc031879300fa0be401293a100d20b340008065000a002c732407fa20e016402a828080c7018c8c8407da20e01545ca833100b241e4140404b8096117203dc5b701cd014e1758052806b2cf45c286fd0069018e0ac85af18a5015e0839149076a4042028d4372371010e00f877480730bac243403183820432011cdf70466005a003caad169100160028fab0046001c7478ea90b0600e4758851b06920ce47598ddb04d60d3c41585a3046a1edc10285550b8e098c86b90db0ebe06fc8bd807f0bba011417283c504e5008e0028fab176a26e2002c0391d62146c1a48eb314ca2ed4740853b0062010c002875b00464db2021ceb32322313411a8043075616749a586dd1d4d010e47e85c70b360b745074031976a0d246ed83c313fd008e01c934b01b23a9c1e280ff00a220542ce89950f99001e64a803906923a3c7d580051d6615fc00385c710b2168a002ceb1075620ac1048004800f3ac431e8859165a47fa002c02f07820f9c00280231f564644464872114ca091412192cd073e0c0c1828335037e115c0e58041034e018c9268155179622dc0684005805e00041e093a1075600140458007078a0f741e583930062015c021800b0896019202bc3cf005e02e4000805903a60194005843d0fee349c74e8eb526be017c42d8a99179500c69d0800100720d3c3e087390f6e435c8138eaf0062401c9c78139192a3ea2003c005036e2cb40038f392049001e0178005036e2cb400083c12742001c02c910700760194005843d054a3ac2003c02f000a06dc596800107824e841d58043001601940928021068e10bc0f44005805e00041e093a107560f7c00280310086002c032803b023a001a021cbb51055001e1d5800107be00bc01c83c12742001a018c8b726ed001e883805700b20f9c1a787bb223e171c9bb84d50b4613cc2bb86a719fa0ea2002c02f00b2441c01d8e0700a60f9c000805b262a07d412a85070a9a0ea492b889104220d4c18a4001805e01240028ea5000e0004002802f2002088439a8031215a01ec5328fa300860164464825b00a6176c03b83b105e60c4a03dc007000a42b48008ff70afa088439a8f79138210840d181a10caa1d840d485c72182436c464838d046a35c446740078002001401780071f4601ec04185d31192096c2ed82d100b24c541d882b106660bf203dd0010afe3a9403d803104421cd411a821521ae1d845f689c10ba6010e2bf807b046a085486b882d0eee1cdc04c82a1224a057435385c70e420c4c19a833305e60bc412783ae800f3824000c005005e400411087351ffe3f1c03e8ea50062000401d8065051244b43b4873700863e8c64a8c4d1ef2270411a853b01fa001c7fe85d321f9010e75290011f8e000401d8065051244b43b48737008500067528fc72002088439a8fff013a1d843b490d7018200044e08c951f4631ac0224001818a1cdc8608ea5011201940008fa30087076c7fe40019d4a00c464a8c4d1ef208d407e8d710086) (ReplayFast.packedGroup 6 0x21a45a48b4101150156024802d04320f541e6872710d22d2402a8422806300b403880310b860062018c70302f200c45968b4080e307040698131020200c4008870302f2006c35c8219135e022c34c91d9169221a40698c5d07420944108807480231c0c9268179165a0fac95091ef286e0254869811b005a00c462e8219002203741ed4067803e138200dc08f0e06019c03886b503c627f43748d212246006a038c08f0e06019c35c89af0d2a1a643498017038a029c12680f103f609f4016875109fa498443283a701aa07dc16080710c81023e00b80a70215022e35c85fb163902267d5828f0705021e0019118810b00d40d58b071e2a2bca040c07d0b36001203ec05100fa126c5c2405186622b7c507807d170a00244c5818901022d54085808f16360b1c0288eb2810301f45c280091316283c0c483dd150602340408b2d171502060c4807d170a00244c581a9000a2d8404f914d0de501f626f807d01ca262c0c48005242a2a0a03ec1890362001403e84691bc2203c3c8808108fa2ddc0a88b29001a2b7c58d91e3058e283a03ec08100fa0214043916f1679021e17082aa810b06240428069000a01f4302898b011a2a0a03ec4df01ca0aac042806900fa2c6c04080050df2062416182e101422cf456f8151213e48640c28b28810b021426f82cf01c90216040808505860b847054085831206c4002915b10221cfc4068753028204dc4c580e902ce2a0a03ec08109be041416f807d010a10b459e408585be020e31a82d719c102065c582a3031200145c581b1010218240b640819716283c16a8ade80fb06d40018134800b0014045406d800a01b203dc005141501e60028a7e80ef00140ef4075800a0a6a038c0050621018e002853e80b700141524057800a3ce202ac00523fd014e002939c80a30014548404b800a071a023c005036d010e002896e807b00145614039800a2bc201bc005029900d60028b08805b001449f4025800a2b9a011c0051601006600288c8802f0014390400b8462011a003c63d000b005c00c800b000e00b4002870f00ee06fc12a8213021e1202002c25b000a008c00c800b0b7229941858315016e1a64071805f250d00162ed8019017200d42b6802d00a604949b580251c0e01a415980050756171c4ae828b062a00040328a4b0d4e03ac4fa80e0806b381c387825503a100b600c802d0e1e01dc0df8255002a2a7c109803b056900b600c800b000e00540298e07004a0c54185828b0e021a6434280210dd218fc63f4019802e002c00385d90032009401689b914e221ba016c0070016005c2ec8019004a014c4ae8069000a11a4092802d141a06844e286f524aa03da016cbb508b2058c45b40198bb2005c70989d5002e07fc00a802d000a0064001812104be00fc9c6807509fe06648f0887f04aa0f7c116402d8016001c002928124c6137428485ef2732003c75d4019816a005c01481fe802f02ec005c00b0662176400582550e0e005c00c81bf001a130a00cc7070016095400b8077060606e400681d8802f008c00380171c26002c03b80d0802f002c003800507ce014c2ec802504aa00341ef827113724c542ea8841037e01dc383831308521342005c21b007200d42ec801900161754120802d08d2005c003817d00b20cec99b4035805a17543328c908033002c01685d90baa1c1c00c81870cca063c02d81ef00ba04b4078862a8033002c0168707003e19c402d89cb03e1002e01680170bb21754003805b0016006470989db1c260b0c23493a5024e411412c4019805a17642ea8707000e02e40978b97062a009c4d68018801700b400b85d50bb2002c38380050ce2259432e8e130f120f9c2448965003e4a52016c035007a005432f801f0c0200dc2ea8707061e43fc01640358bb21c1c33d862f006a1a041619427006e001c5bf82c3000e050c8cf81031cc900f601b80350bb2001c01c86810586048c02a4039803e0c5201bc5d9006e007c0674037800e039201ac5d90e0e06ec01a92e30d720b0c07a8004806b06ec003800b082a180400f830f24422f2c016c2c3000e02bc05f803501022cd44ba402380a600e200cc1d5003e3944092865d0421005e00b805b03c9005e00b800713ee020450440178e0e001c00f81750e461b52005c3df0009001e1f48005801600141988007003e2aea005c00506620bac2ea80b6800f02ec002c007000a002c0b98019002e0ca200cc0050016119c016802309da006408a8b4902ca04c4051893c803311fc01889e28017001c00580188047001400a401980ae041c813400b800e002c434401780b6250a005c017000e4cec00c80230416002c048906d1dc20edc8474023a676001c08b4019a676001c08b801704160244a1b851d000a47bc85180950b8e02d441887630e2e0064882905a80330254a1b800523de428c00b820b0a3a024405a8019000e171c11983b708be415a00cc0190a723b1200cc8310ec61c5c5854017800a001c2e387ad2676140c7b6851d01220064a1b91ef06de428c41887610ed21d9486d8737223e00dc0cb80231bee005c3b78e52806f001c00287ad012a4cec0bb4019800e00143d6933b1eda140c112800b8ca2119450640078bb20064002803d006e002c0038a72807b00f400c8005090d00f600c8467000a001c8f78037040a0d0c1df808502c6)) (q (ReplayFast.packedGroup 6 0x2cc02380110012009a015c1bf1826003c38283051c26112c1f380b9050606bc966821d008e091420087e927ce0654192401b8036012c59680110102003c6098032803700ac00d81750102005c0118331060600f405c8003001a09ec070403d82ea005c03e8081000a01040c08a09257e01b200dc02b0086005c198801f060a013400a802306660a64007800d007a4b140fb84c70036089c11186611c2500f601e8c5d1675013600f80b90896003413d803c8087005c007808101a2010c170804909a9010e0688081002e01060078331276900d605a804d205d00ae5b5803500562e0c00b8c130662052c002800f061209b45068f810c0900d65c1814b000a4afc03e402b970612cc24f84b716a62df44c4869724b2011a013c227004d003e5328035009e00ac021800f165a304c020404f805618040078a65165a15b454f804900762acc027805a80870b0c00c8241006900ae0078a65005600441c84039802211fc30e400f802e0cc4011800f14ca022201bc031034d009627e85070a8a15242a6817107d9003e00b8331001e009401d8014804b003c00b833114ca001c01b802500a2106c021803880a3299401a802301f20bda021d29b01f235ec12b4025866a0cc401281e3010600e619891a70589003e00b8333066a0cc45328037001e00e402180f904a607d427e81e305a64772021c007006e014201cc0170666001c01b833114ca00e40218051807e0f0a021c0f90b7e0d844ac400f801e01744ac4039802e0ccc01c920103ea003c4ac4039802e29942a4841b0071010619d8431156500f61088022806f010401b83ab192a00d41c180430e3a428c1e0826f04ca005c6328d11069a1f04398806f007a28ca021c017192a010401b83c100920994559806d00b5010616d8037192a010401a83c1075631941378ab30e3a2fd43e0873117ee0b0c19d8cef1a21010664a80370782073c0e48017007b01b46094039866a00d4011803901b60bda01bc017066200dc021803d0032091c1248c9500820cec028861d002208bc0488a170006477a028c0170662006412483350666227c09891af19762f6c27e86b5151d010619a833100b24c8c085910713fa010436b819a808700f401b81cf192a0b2401a8ab30ca2081c506403d802e00dc0e78299007a0cc400a80590e8d00f65968299006e007c00c8249192a19740cd822f010e080a01bc017192a00dc19a83330032092412380d7007300d401182b305ed00de64a803500560e0c1498022806b132400b4031848e0062016c0b30031009e4a9807b1402283c14e818080472b4c0118b2d004e4404008861d1826014c03b909c804f008c008807c804b461c0e78fdc8047292c56c802302ba001423a802503560c4c90a806b094a2c0c911922115e60dfc24e40258046057400b8335060a0094013802d006205241c98055244e1c8c79e84dd0e9d00c600b8305005a06b4002802302ba2b6411b848c805b009c56c8005015a2b7434b8017066a1ae4300802d08d2014c329402d804e2b640118005242a12ec0568add011a009400b8331002a01a405e802d027a1d540748324805b489c0164027804a005c1828ad9000a1be40118035066a0ccc19881ad025604fc3488cd51996202c1bf879b24ba49040c6820f1bf64cfc3a8810f2009009600b800500460cc456c8025006216b401a812b0326129499385530ab22b7401381d4806b485425b80a48063055c15d8aec804b008c012808d00610096012803182ae005c19a8ad90046001402a8add0326156494c81b2804b2b640118005242a12dc0568aeb00a621ea011c01706662b640188051006e010c1848303006a00f43468485004a00640598023029e0e4c91b81a700e637ea011c01900a200dc56c80170662010c1848035060600f401880230946051c01c846909ca202c3cd87f925fa49044358267041e0dfc99f875124ee37ea01ccad900a2005c0218309006a008c2518037060600f434686ef007200c41988015000601a40a3801909ce122c13b837f056a083c3a8405180ce005c4b1830900a1019e01c803115b21a9c2cd8c8700ce480c038896b0626488c035407195b2019c90186a708ee4a92033c03915b2166c00b813b060606b43469165036500e656c81b1034900c600b8ad9006200dc0ab813b0b5a0c2418181ab035a1a3411f84b5036500c6018847712ce2b6402181b1002e0cd401c805512e20c4c2cd80b12441015600f87228073010c56c8add00721c644a8403995ba2b64238896880632b640d88017006201541848067007a00e401180350d1a051c04f86ef25f6128c643880b1ed208c496c406795b2019c57982d915d9019e2d68071108a019c1e48b0280e32b6437c81b110264a942734067813e16b456c86f903621e8c42283c925da173c45d8ac50b2e164c18c81470d22490488583690462179c29b808502d60dc427d8647088e0a7c316405595b2005c0d8803106660cc4189804312ce25ac4b086f90b5a051c18c895100aa21142e786f30aa6019c56e4055813e010c37c81b110261d040c584e9225e03ec234855a80630c0c182804312d64a9c4b8402d95b201fc56e401b85ee3eaa008c04b003600b41f58010805b471491e805f2371004601881c10e06493401680d3002205e4596805500e20f3c1f98a6d01ba124c59f89ae80e3) (q (ReplayFast.packedGroup 5 0x12c00a800f000e008c0018004800f00041038209005d00160028211039e001a002c009002e008c00280010662006c0018014801317d4002840d003e4a02002c04b000a000c00840058096000400a800b00be361c00585f519ee180400080050212005c1998335075e0ac401b400580160024006802300be4ddc694800500fa21642cc84bf051e3d7a006c00b06e60034007401180020052005c04b0002008c1b780b500ca00d414a81111d6a348c03283ff04124eac532800b1f5900360008018800f0ae47974001801e005c19880b900460734000855303fa081c2258065052a0a240068007019a3e12003c023039a000400680b9000e4de48d3400d801a015a003c28d000e04640118001089607340df8211008a091c02b800d034e007c4b28db1234d001e0118001040e07f4225806505120a542a980b9037e0c9409a8335000e0a340e8885b056e009410840079f0a0fd4176400181720f9c01181bf002600ec0e182db012e066425c91e7009200040fc8010800303a40348001000e3f4480480c701264062009c0230026019414a8289003a3f440e78060803b02e4024902d2552017c01640138172008c0fc8285051e02d40e783351dfa3c5c14682e703a1004614282f7039e3dd2007c0091371001e01080650007000c8918007075604940938023003a00fc013800f005629dc009803105ea00a4540860b05ee0042018c02300622a04014d1d70052296a018c03914fa000c4ae8a77004601e437c846902fe06a4274880d0ea622e453184b70c86469430e830514cd004e013800f14ee000c891802b003a004c09281270062005c0199369060a1872019c023001e2a04305803305aa044c0174033801e26e2018c00d1d1a09fa016c00d0c3900ae9f9800d1825009e00e801300060494093802308d20014015820d001225740bf8a770352009c23e847f001a29e453e90b304fe4b1452d86f909d245c428685010bf2203c53387ed0e163efc17882e9043e29ec51f824b00c60f64922402b8012049c8e2812514b6009c014c00312ba05fc0d48a77000a11a423e847f14f229f437c84e9101e20343f687531f7e3cfc45c8a7b07fa4c04531401d8242000c41f801d08fe00b4023401d803a0494093802798260024288401d8242000c018883e800f034c003401b816a00a200cc6730e4900460898df48013006400d8643002e00240408011003a012c015401d802e0024040801114120604002830912a6485425b8a028013005c01380090662008c0df83351d663eac113801d00060382013c01b0c86005c6098005001e15645d1815e8013006c32180171826003c5d18c630972) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32742 : (runProg 6 (evenMask 217) (s32742,get4 s32742 0) p32742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h70 h76 h82 h84 h86 h88 h90 h94 h100 h104 h106 h110 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s32742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R Z7650 u118 118),(R u1 Z3 1)⟩,⟨Z979,(R (R (R Z5269 u36 36) u84 84) u100 100),Z979,Z979⟩,⟨Z2095,Z5998,Z2095,Z2095⟩,⟨Z2965,Z6738,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4018,Z7836,(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6135,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3121,(R Z6920 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4785 u86 86) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,(R Z5578 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z6444 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3292 127),Z7069,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5151 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1873,(R (R Z5783 u36 36) u100 100),Z1873,Z1873⟩,⟨(R u49 Z2712 49),Z6612,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3543,Z7340,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R Z7680 u118 118),(R u65 Z30 65)⟩,⟨Z1069,(R (R Z5293 u84 84) u106 106),Z1069,Z1069⟩,⟨Z2140,(R Z6038 u70 70),Z2140,Z2140⟩,⟨(R (R Z3016 u90 90) u106 106),Z6792,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1363,(R Z5408 u86 86),Z1363,Z1363⟩,⟨Z2350,(R Z6164 u118 118),Z2350,Z2350⟩,⟨(R u127 Z3165 127),(R (R Z6967 u70 70) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4852 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5653 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6488 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7110,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),(R Z5176 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1918,Z5807,Z1918,Z1918⟩,⟨Z2774,Z6664,Z2774,Z2774⟩,⟨Z3594,Z7422,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3829,(R Z7757 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1156 88),(R Z5315 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2156,(R Z6070 u70 70),Z2156,Z2156⟩,⟨Z3068,Z6845,Z3068,Z3068⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4454,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5525 u90 90) u106 106),Z1393,Z1393⟩,⟨Z2366,(R Z6286 u118 118),Z2366,Z2366⟩,⟨(R u63 Z3237 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4885 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5721,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6555 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,Z7144,Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5202 u84 84) u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z1951 104),(R Z5843 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z2850 127),(R Z6690 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R Z7486 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,Z7795,(R u65 Z128 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5350 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2237,(R (R Z6095 u70 70) u118 118),Z2237,Z2237⟩,⟨Z3105,(R (R Z6879 u110 110) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),Z4646,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1439 76),(R (R Z5552 u90 90) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2475 u40 40),Z6338,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3258 127),(R (R Z7027 u70 70) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z682,(R Z5103 u90 90),Z682,Z682⟩,⟨Z1765,(R (R Z5767 u36 36) u100 100),Z1765,Z1765⟩,⟨(R Z2671 u36 36),Z6584,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3488,(R Z7169 u110 110),Z3488,Z3488⟩⟩,⟨⟨Z924,(R (R (R Z5237 u36 36) u84 84) u100 100),Z924,Z924⟩,⟨(R u104 Z2060 104),(R Z5955 u70 70),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u49 Z2920 49),(R Z6712 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3688,Z7606,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7657,(R u1 Z9 1)⟩,⟨(R u18 Z986 18),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2107,(R Z6014 u110 110),Z2107,Z2107⟩,⟨Z2978,(R Z6744 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z239 65),(R Z4210 u84 84),(R Z7840 u118 118),(R u65 Z239 65)⟩,⟨(R u18 Z1296 18),(R Z5385 u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2318,Z6147,Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R Z6929 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4797 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1542 94),(R Z5585 u90 90),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2531 113),Z6455,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),Z7081,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5155 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1892,(R (R Z5787 u36 36) u100 100),Z1892,Z1892⟩,⟨(R u113 Z2743 113),Z6619,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,Z7356,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R Z7684 u110 110),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R (R Z5297 u84 84) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2144,(R Z6044 u70 70),Z2144,Z2144⟩,⟨(R u63 Z3025 63),Z6819,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4298 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1371,Z1371⟩,⟨Z2354,Z6244,Z2354,Z2354⟩,⟨Z3182,(R Z6974 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4862 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5671 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6534,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3345,Z7115,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z760 15),Z5183,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,Z5816,Z1923,Z1923⟩,⟨Z2779,Z6672,Z2779,Z2779⟩,⟨Z3614,(R Z7430 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3841,Z7762,(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),(R (R Z5329 u86 86) u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2210,(R Z6079 u70 70),Z2210,Z2210⟩,⟨Z3082,(R Z6854 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4498,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1398,(R Z5533 u90 90),Z1398,Z1398⟩,⟨Z2370,Z6292,Z2370,Z2370⟩,⟨(R u63 Z3244 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4890,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R (R (R Z5754 u36 36) u100 100) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6560,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,Z7151,Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5206 u84 84) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5849 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,(R (R Z6695 u110 110) u118 118),Z2860,Z2860⟩,⟨Z3647,Z7569,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7806 u118 118),Z141⟩,⟨Z1236,(R Z5364 u86 86),Z1236,Z1236⟩,⟨Z2242,(R Z6100 u70 70),Z2242,Z2242⟩,⟨Z3109,(R Z6883 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z459,(R (R Z4758 u36 36) u100 100),Z459,Z459⟩,⟨(R Z1469 u30 30),(R Z5558 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2479 u40 40),Z6404,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),(R (R Z7031 u70 70) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5108 u90 90) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1787 u36 36),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,Z6590,Z2684,Z2684⟩,⟨Z3495,Z7295,Z3495,Z3495⟩⟩,⟨⟨(R Z941 u17 17),(R Z5244 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u104 Z2070 104),Z5966,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u49 Z2929 49),(R Z6719 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3706,(R Z7623 u110 110),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7665 u118 118),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z5278 u84 84) u106 106),Z1025,Z1025⟩,⟨(R Z2130 u106 106),Z6020,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2989,Z6764,Z2989,Z2989⟩⟩,⟨⟨Z263,(R Z4238 u84 84),(R Z7845 u110 110),Z263⟩,⟨(R u18 Z1303 18),(R Z5392 u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2340,Z6152,Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R Z6936 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4817 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5608 u36 36) u100 100),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2538 113),Z6472,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),Z7101,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5159,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R Z5797 u106 106),Z1897,Z1897⟩,⟨Z2756,(R Z6624 u118 118),Z2756,Z2756⟩,⟨Z3575,Z7387,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3813,Z7743,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1086,(R Z5307 u84 84),Z1086,Z1086⟩,⟨Z2148,(R Z6054 u70 70),Z2148,Z2148⟩,⟨(R u127 Z3049 127),Z6824,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4330 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R Z5474 u106 106),Z1381,Z1381⟩,⟨Z2358,Z6256,Z2358,Z2358⟩,⟨(R Z3201 u30 30),(R Z6979 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4867 u36 36) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5709 u36 36) u100 100),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6539,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3359,Z7131,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1931,(R Z5822 u106 106),Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z6678,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,(R Z7459 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R Z7766 u118 118),(R u1 Z104 1)⟩,⟨Z1181,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1181,Z1181⟩,⟨Z2218,(R Z6084 u70 70),Z2218,Z2218⟩,⟨Z3091,(R Z6861 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z414 1),Z4522,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1405,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6311,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7013 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5059 u84 84) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R (R Z5758 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z6566,Z2645,Z2645⟩,⟨Z3451,(R Z7161 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u18 Z881 18),(R (R Z5222 u84 84) u90 90),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u104 Z2009 104),Z5859,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2891 104),(R Z6702 u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3663,Z7575,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3881,(R Z7812 u110 110),(R (R Z166 u12 12) u36 36)⟩,⟨Z1248,(R Z5371 u86 86),Z1248,Z1248⟩,⟨Z2254,Z6111,Z2254,Z2254⟩,⟨Z3113,(R Z6893 u70 70),Z3113,Z3113⟩⟩,⟨⟨Z484,(R (R Z4768 u84 84) u86 86),Z484,Z484⟩,⟨(R u94 Z1479 94),(R Z5563 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),Z6416,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R Z7035 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z5114 u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1808,(R (R Z5775 u36 36) u100 100),Z1808,Z1808⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6596 u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3505,Z7322,Z3505,Z3505⟩⟩,⟨⟨(R Z965 u84 84),(R Z5254 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5978,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u113 Z2943 113),(R (R Z6727 u70 70) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3725,Z7631,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7675,(R u65 Z25 65)⟩,⟨(R Z1049 u17 17),(R Z5282 u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2135,Z6027,Z2135,Z2135⟩,⟨(R Z3012 u106 106),(R Z6777 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z272,(R Z4262 u86 86),(R Z7850 u110 110),Z272⟩,⟨Z1341,(R (R Z5401 u86 86) u106 106),Z1341,Z1341⟩,⟨(R Z2344 u110 110),Z6159,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3154 127),(R Z6943 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4822 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5615 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6479 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z7105 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),Z5166,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1905,(R Z5801 u106 106),Z1905,Z1905⟩,⟨Z2767,(R Z6659 u110 110),Z2767,Z2767⟩,⟨Z3582,(R Z7395 u118 118),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3823,Z7747,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1142,(R Z5311 u84 84),Z1142,Z1142⟩,⟨Z2152,(R Z6064 u70 70),Z2152,Z2152⟩,⟨(R u127 Z3057 127),Z6828,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,(R Z4406 u90 90),Z354,Z354⟩,⟨Z1388,(R Z5515 u90 90),Z1388,Z1388⟩,⟨Z2362,(R Z6279 u110 110),Z2362,Z2362⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6995 u70 70),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u76 Z616 76),Z4874,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5714 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,(R Z7135 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1941,(R Z5838 u106 106),Z1941,Z1941⟩,⟨(R u127 Z2841 127),(R Z6684 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,Z7480,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R Z7789 u118 118),(R u65 Z117 65)⟩,⟨(R u88 Z1228 88),(R Z5341 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2230,(R Z6090 u70 70),Z2230,Z2230⟩,⟨Z3096,Z6873,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4578 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1420 u12 12),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6328,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7023 u70 70) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5069 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5762 u36 36) u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2665,Z6571,Z2665,Z2665⟩,⟨Z3458,(R Z7165 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2019,Z5890,Z2019,Z2019⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6707,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3670,Z7596,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z7816,Z194⟩,⟨Z1274,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1274,Z1274⟩,⟨Z2274,Z6124,Z2274,Z2274⟩,⟨Z3117,(R Z6898 u70 70),Z3117,Z3117⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4775 u84 84),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1483 94),(R (R Z5568 u90 90) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2518 49),(R Z6436 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7058,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),Z5144,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R (R Z5779 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),Z6607,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3525,Z7333,Z3525,Z3525⟩⟩,⟨⟨(R u18 Z972 18),(R Z5259 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5991,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2953 113),Z6732,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3733,Z7646,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,Z7651,(R u1 Z4 1)⟩,⟨Z980,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z980,Z980⟩,⟨Z2096,Z5999,Z2096,Z2096⟩,⟨Z2968,Z6739,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z233 65),(R Z4126 u86 86),(R Z7837 u110 110),(R u65 Z233 65)⟩,⟨Z1287,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1287,Z1287⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨Z3122,(R Z6923 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1529 94),(R Z5580 u90 90),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2528 113),Z6448,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3293 127),Z7070,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5152 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1880,(R (R Z5784 u36 36) u100 100),Z1880,Z1880⟩,⟨(R u49 Z2719 49),(R Z6615 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3553,(R Z7341 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,Z7681,(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R (R Z5294 u84 84) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2141,(R Z6039 u70 70),Z2141,Z2141⟩,⟨(R (R Z3017 u90 90) u106 106),Z6806,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4282 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R Z5411 u86 86),Z1364,Z1364⟩,⟨Z2351,Z6166,Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z6970 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4855,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5663 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6489,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3326,Z7112,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z753 79),(R Z5177 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1919,Z5810,Z1919,Z1919⟩,⟨Z2776,(R Z6666 u118 118),Z2776,Z2776⟩,⟨Z3595,Z7424,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7758,Z88⟩,⟨(R u88 Z1158 88),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2189,(R Z6071 u70 70),Z2189,Z2189⟩,⟨Z3071,(R Z6846 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4470,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R Z5529 u90 90),Z1394,Z1394⟩,⟨Z2367,(R Z6288 u118 118),Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R Z7000 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4887 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5723,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6556 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,Z7146,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5203 u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z5845 u106 106),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u127 Z2852 127),(R Z6691 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,Z7487,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z7796 u118 118),(R u65 Z129 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2238,(R (R Z6096 u70 70) u118 118),Z2238,Z2238⟩,⟨Z3106,(R Z6880 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z449 65),(R Z4751 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5554 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2476 u40 40),Z6340,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7028 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z689,(R (R (R Z5105 u36 36) u90 90) u100 100),Z689,Z689⟩,⟨Z1782,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1782,Z1782⟩,⟨(R Z2672 u36 36),(R Z6586 u110 110),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3489,(R Z7170 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z934,(R Z5238 u84 84),Z934,Z934⟩,⟨(R u104 Z2064 104),(R Z5956 u70 70),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2921 49),(R Z6713 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3697,Z7611,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7659,(R u1 Z12 1)⟩,⟨Z990,(R (R (R Z5274 u36 36) u84 84) u100 100),Z990,Z990⟩,⟨Z2108,(R Z6015 u110 110),Z2108,Z2108⟩,⟨Z2981,Z6745,Z2981,Z2981⟩⟩,⟨⟨(R Z244 u70 70),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7841,(R Z244 u70 70)⟩,⟨(R u18 Z1297 18),(R Z5386 u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2319,Z6148,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R (R Z6930 u70 70) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4799 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5589,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2533 113),Z6456,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),Z7095,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5156 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R (R Z5788 u36 36) u100 100),Z1893,Z1893⟩,⟨(R u113 Z2744 113),Z6620,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,Z7359,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3800,(R Z7685 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1075,(R Z5299 u84 84),Z1075,Z1075⟩,⟨Z2145,(R Z6050 u70 70),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6820,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4299 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,(R (R Z5424 u90 90) u106 106),Z1375,Z1375⟩,⟨Z2355,Z6246,Z2355,Z2355⟩,⟨Z3194,(R Z6976 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4864 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5673 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R Z7116 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),Z5186,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1924,(R Z5817 u106 106),Z1924,Z1924⟩,⟨Z2806,(R Z6674 u110 110),Z2806,Z2806⟩,⟨Z3615,(R Z7432 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R Z7763 u110 110),(R u1 Z92 1)⟩,⟨(R u88 Z1165 88),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2212,(R Z6080 u70 70),Z2212,Z2212⟩,⟨Z3085,Z6857,Z3085,Z3085⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4506,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1399,(R (R Z5535 u90 90) u106 106),Z1399,Z1399⟩,⟨Z2372,Z6298,Z2372,Z2372⟩,⟨(R u63 Z3247 63),(R Z7010 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4892,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1733 u36 36),(R (R Z5755 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6562 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z7158,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5207 u84 84) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5852 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2870,(R (R Z6696 u110 110) u118 118),Z2870,Z2870⟩,⟨Z3649,Z7572,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3878,Z7807,(R (R Z163 u12 12) u36 36)⟩,⟨Z1239,(R (R Z5366 u86 86) u106 106),Z1239,Z1239⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨Z3110,(R Z6886 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z478,(R Z4761 u106 106),Z478,Z478⟩,⟨(R Z1470 u30 30),(R (R Z5559 u90 90) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2497 104),Z6410,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3265 63),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z5110 u90 90),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1788 u36 36),(R (R (R Z5772 u36 36) u100 100) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2694 u100 100),Z6592,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3496,Z7304,Z3496,Z3496⟩⟩,⟨⟨Z960,(R Z5245 u84 84),Z960,Z960⟩,⟨(R u104 Z2071 104),Z5968,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u49 Z2932 49),(R Z6721 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3718,Z7626,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7666,(R u65 Z21 65)⟩,⟨Z1037,(R Z5279 u84 84),Z1037,Z1037⟩,⟨(R Z2131 u106 106),(R Z6022 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2990,Z6767,Z2990,Z2990⟩⟩,⟨⟨Z267,(R Z4250 u84 84),(R Z7846 u118 118),Z267⟩,⟨Z1304,(R (R Z5397 u86 86) u106 106),Z1304,Z1304⟩,⟨Z2341,(R Z6155 u110 110),Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R Z6937 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4818 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2540 113),Z6474,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z7102,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),Z5160,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1899,(R Z5798 u106 106),Z1899,Z1899⟩,⟨Z2757,Z6627,Z2757,Z2757⟩,⟨Z3577,Z7389,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,(R Z7744 u110 110),(R u1 Z42 1)⟩,⟨(R u18 Z1095 18),(R Z5308 u84 84),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2149,(R Z6056 u70 70),Z2149,Z2149⟩,⟨(R u127 Z3050 127),(R Z6825 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4378 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1382,Z1382⟩,⟨Z2359,Z6260,Z2359,Z2359⟩,⟨(R Z3203 u30 30),(R (R Z6980 u70 70) u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4869 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2594,Z6540,Z2594,Z2594⟩,⟨Z3372,Z7132,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5195 u84 84) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1932,Z5823,Z1932,Z1932⟩,⟨(R u127 Z2834 127),Z6680,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,(R Z7475 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z113,Z3854,Z7767,Z113⟩,⟨(R u88 Z1216 88),(R (R Z5336 u86 86) u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2219,(R (R Z6086 u70 70) u110 110),Z2219,Z2219⟩,⟨Z3092,Z6862,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z415 1),Z4538,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6312,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1737,(R (R Z5759 u36 36) u100 100),Z1737,Z1737⟩,⟨Z2647,Z6567,Z2647,Z2647⟩,⟨Z3452,Z7162,Z3452,Z3452⟩⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R (R Z5224 u84 84) u90 90),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u104 Z2010 104),Z5865,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2892 88),(R Z6703 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3665,(R Z7576 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3883,(R (R Z7813 u110 110) u118 118),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1259 u17 17),(R (R (R Z5373 u36 36) u86 86) u100 100),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2263 u36 36),Z6112,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3114,(R Z6895 u70 70),Z3114,Z3114⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4770 u84 84) u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u94 Z1480 94),(R Z5565 u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2510 49),Z6428,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5117 u36 36) u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1809,(R (R Z5776 u36 36) u100 100),Z1809,Z1809⟩,⟨(R (R Z2698 u84 84) u100 100),Z6598,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3512,Z7326,Z3512,Z3512⟩⟩,⟨⟨(R Z966 u84 84),(R Z5255 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5980,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u113 Z2946 113),(R Z6728 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3726,(R Z7632 u118 118),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,Z7677,(R u65 Z26 65)⟩,⟨Z1063,(R Z5283 u84 84),Z1063,Z1063⟩,⟨Z2137,(R Z6030 u70 70),Z2137,Z2137⟩,⟨(R Z3013 u90 90),Z6778,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z300,(R Z4266 u86 86),(R (R Z7851 u110 110) u118 118),Z300⟩,⟨Z1343,(R (R Z5402 u86 86) u106 106),Z1343,Z1343⟩,⟨(R Z2345 u110 110),Z6160,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3162 127),(R Z6945 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4823 u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5616 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6480 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,Z7106,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z749 79),(R Z5172 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1906,Z5802,Z1906,Z1906⟩,⟨Z2768,(R Z6660 u110 110),Z2768,Z2768⟩,⟨Z3589,Z7396,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,Z7754,(R u65 Z63 65)⟩,⟨(R Z1151 u24 24),(R Z5312 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,(R Z6066 u70 70),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6840,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4419 u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1389,(R Z5517 u90 90),Z1389,Z1389⟩,⟨Z2363,(R Z6280 u110 110),Z2363,Z2363⟩,⟨(R u63 Z3232 63),(R Z6996 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4876 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5715 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6550,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,Z7136,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5199 u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1942,(R Z5839 u106 106),Z1942,Z1942⟩,⟨(R u127 Z2846 127),Z6686,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,(R Z7481 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R (R Z7792 u110 110) u118 118),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2231,(R Z6091 u70 70),Z2231,Z2231⟩,⟨Z3099,Z6875,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),Z4630,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1426 76),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6330,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7024 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,(R Z5071 u84 84),Z669,Z669⟩,⟨(R Z1761 u100 100),(R (R Z5763 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2668 u36 36),Z6572,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3463,Z7166,Z3463,Z3463⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R (R Z5230 u84 84) u90 90),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2029,Z5906,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6708,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3680,Z7599,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3982 u84 84),(R Z7817 u118 118),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2275 76),Z6130,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3118,(R (R Z6899 u70 70) u118 118),Z3118,Z3118⟩⟩,⟨⟨Z512,(R (R Z4777 u84 84) u106 106),Z512,Z512⟩,⟨Z1490,(R (R Z5569 u90 90) u106 106),Z1490,Z1490⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6438,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3273 63),Z7062,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5148 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R (R Z5780 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2705 49),Z6608,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3536,Z7334,Z3536,Z3536⟩⟩,⟨⟨(R u18 Z973 18),(R (R Z5261 u84 84) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z5992,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u113 Z2955 113),Z6733,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,Z7647,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,Z7655,(R u1 Z5 1)⟩,⟨(R u18 Z984 18),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2104,Z6007,Z2104,Z2104⟩,⟨Z2972,Z6740,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4150 u36 36) u100 100),(R (R Z7838 u110 110) u118 118),(R u65 Z237 65)⟩,⟨(R u18 Z1290 18),(R (R Z5383 u86 86) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2300,Z6139,Z2300,Z2300⟩,⟨Z3123,(R Z6927 u70 70),Z3123,Z3123⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4790 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1530 94),(R Z5581 u90 90),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2529 113),Z6453,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),Z7079,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5153 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R (R Z5785 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6616 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z7342,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R Z7682 u110 110),Z35⟩,⟨(R Z1071 u86 86),(R (R Z5295 u84 84) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2142,(R Z6040 u70 70),Z2142,Z2142⟩,⟨Z3018,(R Z6814 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4286 u86 86) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R Z5413 u86 86),Z1366,Z1366⟩,⟨Z2352,Z6168,Z2352,Z2352⟩,⟨Z3175,(R Z6972 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4859 u36 36) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5668 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6491,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z7113,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z754 79),Z5178,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1920,Z5812,Z1920,Z1920⟩,⟨Z2777,(R Z6667 u118 118),Z2777,Z2777⟩,⟨Z3596,Z7426,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R Z7759 u110 110),(R u1 Z89 1)⟩,⟨(R u88 Z1159 88),(R (R Z5320 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2191,(R Z6072 u70 70),Z2191,Z2191⟩,⟨Z3073,Z6847,Z3073,Z3073⟩⟩,⟨⟨(R u104 Z386 104),Z4482,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1395,(R Z5531 u90 90),Z1395,Z1395⟩,⟨Z2368,Z6290,Z2368,Z2368⟩,⟨(R u63 Z3239 63),(R (R Z7005 u70 70) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4888 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6558,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R Z7148 u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5204 u84 84) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,(R Z5846 u106 106),Z1977,Z1977⟩,⟨Z2855,(R Z6692 u110 110),Z2855,Z2855⟩,⟨Z3644,(R Z7488 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R Z7804 u110 110),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5356 u86 86) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2240,(R Z6098 u70 70),Z2240,Z2240⟩,⟨Z3107,(R Z6881 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z450 65),(R Z4754 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R Z5555 u90 90),Z1447,Z1447⟩,⟨Z2477,(R Z6344 u118 118),Z2477,Z2477⟩,⟨(R u127 Z3260 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z5106 u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1783,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1783,Z1783⟩,⟨(R Z2673 u36 36),(R Z6587 u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3491,Z7171,Z3491,Z3491⟩⟩,⟨⟨Z935,(R (R Z5240 u84 84) u106 106),Z935,Z935⟩,⟨(R u104 Z2065 104),Z5959,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2926 49),(R Z6715 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3701,(R Z7619 u110 110),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3759,Z7662,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z995 u24 24),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2109,(R Z6016 u110 110),Z2109,Z2109⟩,⟨Z2984,(R Z6746 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z261,(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z7842 u118 118),Z261⟩,⟨Z1298,(R Z5388 u86 86),Z1298,Z1298⟩,⟨Z2338,Z6150,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z6931 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4814 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5598 u36 36) u100 100),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2534 113),Z6460,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),Z7097,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5157,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,(R Z5789 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2745 113),(R Z6622 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,Z7361,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,Z7686,(R u1 Z39 1)⟩,⟨(R u18 Z1082 18),(R Z5300 u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2146,(R Z6051 u70 70),Z2146,Z2146⟩,⟨Z3042,Z6821,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z341 79),(R Z4306 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,(R (R Z5464 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2356,Z6248,Z2356,Z2356⟩,⟨(R Z3199 u30 30),(R Z6977 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4865 u36 36) u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1629 u30 30),Z5699,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z7117,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),Z5189,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1929,(R Z5818 u106 106),Z1929,Z1929⟩,⟨(R u63 Z2814 63),(R Z6675 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,Z7433,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R (R Z7764 u110 110) u118 118),(R u1 Z101 1)⟩,⟨Z1167,(R (R Z5331 u86 86) u90 90),Z1167,Z1167⟩,⟨Z2214,(R Z6082 u70 70),Z2214,Z2214⟩,⟨Z3086,Z6858,Z3086,Z3086⟩⟩,⟨⟨Z406,(R (R Z4514 u36 36) u100 100),Z406,Z406⟩,⟨Z1401,(R Z5538 u90 90),Z1401,Z1401⟩,⟨Z2401,Z6304,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z7011 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4899,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1734 u36 36),(R (R Z5756 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6563 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z7159 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u18 Z875 18),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u104 Z2006 104),Z5853,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6699 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3651,Z7573,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3879,(R Z7808 u110 110),(R Z164 u36 36)⟩,⟨Z1242,(R Z5368 u86 86),Z1242,Z1242⟩,⟨Z2245,Z6107,Z2245,Z2245⟩,⟨Z3111,(R Z6889 u70 70),Z3111,Z3111⟩⟩,⟨⟨(R Z481 u12 12),Z4764,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1471 u30 30),(R Z5561 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u104 Z2498 104),Z6412,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3266 63),(R (R Z7033 u70 70) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z5111 u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1789 u36 36),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2695 u84 84),(R Z6594 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3498,(R Z7305 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z961,(R (R (R Z5248 u36 36) u84 84) u100 100),Z961,Z961⟩,⟨(R u104 Z2072 104),Z5970,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2935,(R Z6723 u70 70),Z2935,Z2935⟩,⟨Z3719,(R Z7627 u110 110),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7673,(R u65 Z22 65)⟩,⟨(R Z1046 u17 17),(R Z5280 u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2133 u106 106),(R Z6023 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,Z6774,Z2992,Z2992⟩⟩,⟨⟨Z269,(R (R Z4258 u86 86) u90 90),(R Z7848 u118 118),Z269⟩,⟨(R u18 Z1308 18),(R (R Z5398 u86 86) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2342 u110 110),(R Z6156 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3152 127),(R Z6941 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4819 u90 90) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z5611 u36 36) u100 100),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨Z2541,Z6476,Z2541,Z2541⟩,⟨Z3318,(R Z7103 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),Z5161,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1900,(R Z5799 u106 106),Z1900,Z1900⟩,⟨Z2762,Z6628,Z2762,Z2762⟩,⟨Z3578,(R Z7392 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3816,Z7745,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1129,(R Z5309 u84 84),Z1129,Z1129⟩,⟨Z2150,(R Z6062 u70 70),Z2150,Z2150⟩,⟨(R u127 Z3051 127),Z6826,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,(R (R (R Z4384 u36 36) u90 90) u100 100),Z349,Z349⟩,⟨Z1383,(R Z5512 u90 90),Z1383,Z1383⟩,⟨Z2360,Z6272,Z2360,Z2360⟩,⟨(R u94 Z3210 94),(R Z6981 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u76 Z614 76),Z4870,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5712 u36 36) u100 100),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2595 49),Z6546,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z7133 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5196 u84 84) u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1933,Z5824,Z1933,Z1933⟩,⟨(R u127 Z2837 127),(R Z6682 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,Z7476,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R Z7768 u118 118),(R u65 Z115 65)⟩,⟨(R u88 Z1217 88),(R (R Z5339 u86 86) u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2223,(R (R Z6087 u70 70) u110 110),Z2223,Z2223⟩,⟨Z3093,(R Z6870 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4554 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6314,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7015 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5064 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1757,(R (R Z5760 u36 36) u100 100),Z1757,Z1757⟩,⟨Z2654,Z6568,Z2654,Z2654⟩,⟨Z3455,(R Z7163 u110 110),Z3455,Z3455⟩⟩,⟨⟨(R u18 (R Z886 u17 17) 18),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u104 Z2013 104),Z5871,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6704 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3666,Z7577,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3884,(R Z7814 u110 110),(R u76 Z172 76)⟩,⟨(R Z1260 u17 17),(R (R (R Z5374 u36 36) u86 86) u100 100),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6119,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3115,(R Z6896 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z486 76),(R Z4771 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u94 Z1481 94),(R (R Z5566 u90 90) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2514 49),Z6430,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z7055,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5138 u36 36) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1812 u100 100),(R (R Z5777 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6599,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3517,Z7329,Z3517,Z3517⟩⟩,⟨⟨(R Z967 u84 84),(R Z5256 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5984,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u113 Z2947 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3729,Z7643,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R Z7678 u110 110),(R u65 Z28 65)⟩,⟨Z1064,(R Z5284 u84 84),Z1064,Z1064⟩,⟨Z2138,(R Z6031 u70 70),Z2138,Z2138⟩,⟨(R (R Z3014 u90 90) u106 106),Z6781,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4270 u86 86),(R Z7852 u118 118),(R u15 Z308 15)⟩,⟨Z1344,(R Z5403 u86 86),Z1344,Z1344⟩,⟨Z2347,(R Z6162 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6959 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4825 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5623,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6482,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3323,Z7108,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z750 79),(R Z5173 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,Z5803,Z1911,Z1911⟩,⟨Z2769,Z6662,Z2769,Z2769⟩,⟨Z3591,(R Z7397 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R Z7755 u110 110),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),(R (R Z5313 u86 86) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R Z6067 u70 70),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6842,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4422,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R Z5520 u90 90),Z1390,Z1390⟩,⟨Z2364,Z6282,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R (R Z6997 u70 70) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z618,(R Z4883 u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5716 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6551,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,(R Z7141 u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5200 u84 84) u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1943,(R Z5841 u106 106),Z1943,Z1943⟩,⟨(R u127 Z2847 127),Z6687,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R (R Z7484 u110 110) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R Z7793 u110 110),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5343 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2235,(R Z6092 u70 70),Z2235,Z2235⟩,⟨Z3100,(R Z6876 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z441 65),Z4634,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1427,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6332,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R (R (R Z5078 u36 36) u86 86) u100 100),Z671,Z671⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5764 u36 36) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2669,Z6579,Z2669,Z2669⟩,⟨Z3464,(R Z7167 u110 110),Z3464,Z3464⟩⟩,⟨⟨Z917,(R (R Z5231 u84 84) u90 90),Z917,Z917⟩,⟨(R u104 Z2058 104),Z5918,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2912,(R Z6710 u118 118),Z2912,Z2912⟩,⟨Z3684,(R Z7601 u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3986 u86 86),(R Z7833 u110 110),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z5378 u36 36) u86 86) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u76 Z2278 76),Z6131,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3119,(R Z6900 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z524 15),(R Z4780 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1492,(R (R Z5571 u90 90) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6440,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),Z7065,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5149 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R (R Z5781 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6610,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,Z7338,Z3538,Z3538⟩⟩,⟨⟨(R u18 Z974 18),(R Z5264 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6735,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3739,(R Z7648 u110 110),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3749,(R Z7656 u110 110),(R u1 Z8 1)⟩,⟨(R u18 Z985 18),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2105,Z6008,Z2105,Z2105⟩,⟨Z2977,Z6742,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4190 u84 84) u86 86),(R Z7839 u110 110),(R u65 Z238 65)⟩,⟨Z1291,(R Z5384 u86 86),Z1291,Z1291⟩,⟨Z2303,Z6140,Z2303,Z2303⟩,⟨Z3124,(R (R Z6928 u70 70) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4792 u86 86) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1536 94),(R Z5583 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2530 113),Z6454,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R Z7080 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5154 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1887,(R (R Z5786 u36 36) u100 100),Z1887,Z1887⟩,⟨(R u113 Z2739 113),Z6618,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7353,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3797,(R (R Z7683 u110 110) u118 118),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R (R Z5296 u84 84) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2143,(R Z6042 u70 70),Z2143,Z2143⟩,⟨(R u63 Z3024 63),Z6817,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4294 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z5414 u86 86),Z1369,Z1369⟩,⟨Z2353,Z6242,Z2353,Z2353⟩,⟨Z3177,(R Z6973 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z607 76),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1606,(R (R Z5669 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6492,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3331,(R Z7114 u110 110),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z757 79),Z5179,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1922,Z5813,Z1922,Z1922⟩,⟨Z2778,(R Z6668 u118 118),Z2778,Z2778⟩,⟨Z3613,Z7429,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R Z7761 u118 118),(R u1 Z90 1)⟩,⟨(R u88 Z1161 88),(R (R Z5327 u86 86) u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2197,(R Z6078 u70 70),Z2197,Z2197⟩,⟨Z3079,(R Z6852 u110 110),Z3079,Z3079⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4490,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1396,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1396,Z1396⟩,⟨Z2369,Z6291,Z2369,Z2369⟩,⟨(R u63 Z3241 63),(R Z7006 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4889,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5753 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6559,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R Z7150 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5205 u84 84) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5848 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z6694 u110 110) u118 118),Z2859,Z2859⟩,⟨Z3645,Z7568,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z3874,Z7805,Z139⟩,⟨Z1235,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1235,Z1235⟩,⟨Z2241,(R Z6099 u70 70),Z2241,Z2241⟩,⟨Z3108,Z6882,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),Z4757,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1468 u30 30),(R Z5556 u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2478 u40 40),Z6348,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),(R Z7030 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z693,(R Z5107 u90 90),Z693,Z693⟩,⟨(R Z1786 u36 36),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2678,(R Z6588 u110 110),Z2678,Z2678⟩,⟨Z3493,(R Z7172 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z940 u17 17),(R Z5243 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u104 Z2066 104),Z5960,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2927 49),(R Z6716 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3703,Z7620,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R Z7663 u110 110),(R u65 Z19 65)⟩,⟨Z1023,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1023,Z1023⟩,⟨Z2128,Z6018,Z2128,Z2128⟩,⟨Z2986,Z6747,Z2986,Z2986⟩⟩,⟨⟨Z262,(R Z4234 u84 84),(R (R Z7844 u110 110) u118 118),Z262⟩,⟨(R u18 Z1302 18),(R Z5391 u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2339,Z6151,Z2339,Z2339⟩,⟨(R u63 Z3137 63),(R Z6934 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5599,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2536 113),Z6464,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z7098,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5158 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R Z5796 u106 106),Z1896,Z1896⟩,⟨(R Z2750 u118 118),(R Z6623 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3574,(R Z7368 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R Z7687 u118 118),(R u1 Z40 1)⟩,⟨(R u18 Z1083 18),(R Z5303 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2147,(R Z6052 u70 70),Z2147,Z2147⟩,⟨(R u127 Z3045 127),Z6823,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4310 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1377,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1377,Z1377⟩,⟨Z2357,Z6255,Z2357,Z2357⟩,⟨(R Z3200 u30 30),(R (R Z6978 u70 70) u110 110),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4866 u36 36) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5708 u36 36) u100 100),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),Z6538,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7129,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5193 u84 84) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,(R Z5819 u106 106),Z1930,Z1930⟩,⟨(R u63 Z2815 63),(R Z6676 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,(R Z7451 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R Z7765 u110 110),(R u1 Z103 1)⟩,⟨Z1174,(R (R Z5332 u86 86) u90 90),Z1174,Z1174⟩,⟨Z2217,(R Z6083 u70 70),Z2217,Z2217⟩,⟨Z3087,Z6860,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4515 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R (R (R Z5542 u36 36) u90 90) u100 100),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6310,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7012 u70 70) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5057 u84 84) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1735 u36 36),(R (R Z5757 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6564 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z7160,Z3420,Z3420⟩⟩,⟨⟨(R u18 Z879 18),(R Z5213 u84 84),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u104 Z2007 104),Z5858,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6700 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3661,(R Z7574 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3880,(R Z7810 u118 118),(R (R Z165 u12 12) u36 36)⟩,⟨Z1247,(R Z5369 u86 86),Z1247,Z1247⟩,⟨Z2248,Z6108,Z2248,Z2248⟩,⟨Z3112,(R Z6891 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R Z483 u12 12),Z4766,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u94 Z1478 94),(R Z5562 u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2503 u110 110),Z6414,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3267 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z5112 u90 90),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1791,(R (R Z5774 u36 36) u100 100),Z1791,Z1791⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6595 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3500,Z7320,Z3500,Z3500⟩⟩,⟨⟨(R Z964 u84 84),(R Z5249 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2076 104),Z5972,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2940 113),(R Z6726 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3722,(R Z7629 u110 110),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R Z7674 u110 110),(R u65 Z24 65)⟩,⟨(R Z1048 u17 17),(R Z5281 u84 84),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2134 u106 106),(R Z6024 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3002,Z6776,Z3002,Z3002⟩⟩,⟨⟨Z270,(R (R Z4259 u86 86) u90 90),(R (R Z7849 u110 110) u118 118),Z270⟩,⟨(R Z1311 u30 30),(R (R Z5399 u86 86) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2343 u110 110),Z6158,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3153 127),(R (R Z6942 u70 70) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4821 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5614 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6477 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z7104,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z5164,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1901,(R Z5800 u106 106),Z1901,Z1901⟩,⟨Z2766,Z6656,Z2766,Z2766⟩,⟨Z3579,(R Z7394 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R Z7746 u118 118),(R u1 Z44 1)⟩,⟨Z1141,(R Z5310 u84 84),Z1141,Z1141⟩,⟨Z2151,(R Z6063 u70 70),Z2151,Z2151⟩,⟨(R u127 Z3056 127),(R Z6827 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R Z4390 u90 90),Z353,Z353⟩,⟨Z1387,(R (R Z5514 u90 90) u106 106),Z1387,Z1387⟩,⟨Z2361,Z6276,Z2361,Z2361⟩,⟨(R u94 Z3216 94),(R Z6993 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u76 Z615 76),Z4872,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u88 Z1649 88),(R (R Z5713 u36 36) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2596 49),Z6547,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,Z7134,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5197 u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1934,Z5827,Z1934,Z1934⟩,⟨(R u127 Z2840 127),(R Z6683 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R Z7477 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R Z7772 u110 110),(R u65 Z116 65)⟩,⟨(R u88 Z1218 88),(R Z5340 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2229,(R (R Z6088 u70 70) u110 110),Z2229,Z2229⟩,⟨Z3094,(R Z6872 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4574 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6316,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7022 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5066 u84 84) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5761 u36 36) u100 100) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2656,Z6570,Z2656,Z2656⟩,⟨Z3456,Z7164,Z3456,Z3456⟩⟩,⟨⟨(R u18 (R Z887 u17 17) 18),(R (R Z5226 u84 84) u90 90),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z2015,Z5882,Z2015,Z2015⟩,⟨(R u104 Z2902 104),Z6706,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3668,(R Z7593 u110 110),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3885,(R Z7815 u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨Z1273,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z1273,Z1273⟩,⟨(R (R Z2266 u12 12) u36 36),Z6120,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3116,(R (R Z6897 u70 70) u110 110),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u94 Z1482 94),(R (R Z5567 u90 90) u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2515 49),Z6432,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7056,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),Z5143,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1813 u100 100),(R (R Z5778 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z6600,Z2700,Z2700⟩,⟨Z3524,Z7331,Z3524,Z3524⟩⟩,⟨⟨Z969,(R (R (R Z5258 u36 36) u84 84) u100 100),Z969,Z969⟩,⟨(R u104 Z2080 104),Z5990,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u113 Z2952 113),(R Z6730 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3730,Z7644,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,Z7679,(R u65 Z29 65)⟩,⟨Z1065,(R Z5290 u84 84),Z1065,Z1065⟩,⟨Z2139,(R Z6032 u70 70),Z2139,Z2139⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6791 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1357,(R Z5404 u86 86),Z1357,Z1357⟩,⟨Z2349,(R Z6163 u118 118),Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R Z6961 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4849 u36 36) u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6484,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7109,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),(R Z5174 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1912,Z5806,Z1912,Z1912⟩,⟨Z2773,Z6663,Z2773,Z2773⟩,⟨Z3593,(R Z7419 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7756,(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),(R Z5314 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R Z6068 u70 70),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R Z6844 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4438,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1392,Z1392⟩,⟨Z2365,Z6284,Z2365,Z2365⟩,⟨(R u63 Z3235 63),(R Z6998 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4884 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5718 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6552,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z7143 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1944,(R Z5842 u106 106),Z1944,Z1944⟩,⟨(R u127 Z2849 127),Z6688,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R Z7485 u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R Z7794 u118 118),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5345 u86 86) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2236,(R (R Z6094 u70 70) u118 118),Z2236,Z2236⟩,⟨Z3101,(R Z6878 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),Z4642,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1430 76),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,(R Z6336 u110 110),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z7026 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,(R Z5083 u86 86),Z676,Z676⟩,⟨(R Z1763 u106 106),(R (R Z5766 u36 36) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2670 u36 36),Z6580,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,(R (R Z7168 u110 110) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z922,(R (R Z5234 u84 84) u90 90),Z922,Z922⟩,⟨(R u104 Z2059 104),(R Z5954 u70 70),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u49 Z2914 49),(R Z6711 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3686,Z7604,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4010 u36 36) u100 100),(R Z7835 u118 118),(R u1 Z213 1)⟩,⟨(R Z1285 u90 90),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u76 Z2287 76),Z6132,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3120,(R Z6917 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z531 15),(R Z4782 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1493,(R Z5577 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z6442 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7067,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R (R Z5782 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6611,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,(R Z7339 u110 110),Z3540,Z3540⟩⟩,⟨⟨Z978,(R (R (R Z5268 u36 36) u84 84) u100 100),Z978,Z978⟩,⟨Z2084,Z5996,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6736,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3742,Z7649,Z3742,Z3742⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32742 ok32742)
