import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s25403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 101166412513444) (lf 8264961092519480180776) (lf 101166412513444) (lf 101166412513444)) (node (lf 1053962173196812426) (lf 1004418176631062564) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 7231970434992514236436) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 1080956280485314600) (lf 13892968591) (lf 13892968591)) (node (lf 837769598262853778) (lf 9298113871936450363438) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7852433429) (lf 1004418178778546244) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 91264834207782) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 1135043456478969976) (lf 10537361555) (lf 10537361555)) (node (lf 66524279119913) (lf 8265096213702441074752) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 90169885884436) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 8707691962986127622194) (lf 2023663) (lf 2023663))) (node (node (lf 15100813469) (lf 1117009263874179096) (lf 15100813469) (lf 15100813469)) (node (lf 516155) (lf 1004411577682149384) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 129754720993336) (lf 16443613413) (lf 16443613413)) (lf 3440943))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 7315267627) (lf 8855364989270316662824) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929465358) (lf 107764957872176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 1098959680724336660) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 113260637044788) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 1116992771199516724) (lf 33538930286613) (lf 33538930286613)) (node (lf 990909030104334484) (lf 1099000918181838922) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712122552) (lf 6936804527508742930474) (lf 16712122552) (lf 16712122552))) (node (node (lf 10478164998020038606868) (lf 981877083783626776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064487979) (lf 9150539936938691559502) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 101166076067876) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162371) (lf 8707809059874974351416) (lf 3162371) (lf 3162371))) (node (node (lf 125905424130181) (lf 7822203199355556839452) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115624304824) (lf 14966669354) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108016365720617126) (lf 134153572876356) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 102265520603160) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 9150666016837537234984) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 882810542271004722) (lf 7584096337) (lf 7584096337)) (node (lf 68727329415253) (lf 90165322580004) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980840616371454885892) (lf 927843788759089210) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424633258007) (lf 981901273039798324) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167513) (lf 91268592222216) (lf 5839167513) (lf 5839167513)) (node (lf 2072701) (lf 101162049536048) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 100059182432280) (lf 270351) (lf 270351)) (node (lf 9224227824150620029082) (lf 8265123247394833252438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321745) (lf 129753513033766) (lf 6510321745) (lf 6510321745)) (node (lf 3522833) (lf 134148204068944) (lf 3522833) (lf 3522833))) (node (node (lf 100617059360903) (lf 8855301932278463594524) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295801989) (lf 1564776) (lf 14295801989) (lf 14295801989)) (node (lf 16040943787) (lf 738671705970737172) (lf 16040943787) (lf 16040943787)) (lf 3293511))) (node (node (node (lf 92368171745412) (lf 864780749122306076) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362477609) (lf 7600923345159537033262) (lf 4362477609) (lf 4362477609)) (node (lf 8929206034056095482002) (lf 1004423675531460664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 846766895268331556) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642887) (lf 1008919577168183374) (lf 14429642887) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 8855301946572114755638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 738665112659066888) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104127525053) (lf 1098986069003108400) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564823) (lf 954868679756480536) (lf 1564823) (lf 1564823)) (node (lf 4362575901) (lf 1004384089891045384) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 655408) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 57727112241161) (lf 7084333443002902364200) (lf 57727112241161) (lf 57727112241161)) (node (lf 13289160840) (lf 1099000914557960212) (lf 13289160840) (lf 13289160840)) (node (lf 1135039063399416036) (lf 882786895388868628) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8264979106917989695528) (lf 1400875) (lf 1400875)) (node (lf 7315529803) (lf 1098983323445657636) (lf 7315529803) (lf 7315529803)) (node (lf 62129722695761) (lf 8707709960891962720276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5436219401) (lf 837765199141748782) (lf 5436219401) (lf 5436219401)) (node (lf 8929061901273685835922) (lf 8265123225404600696878) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 909835989198389318) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 828753596270444582) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 864776894657298456) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023577) (lf 8265105220901695832128) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057693) (lf 101165002326036) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 8707854092572713254962) (lf 1958079) (lf 1958079))) (node (node (lf 319523) (lf 1117010363385823256) (lf 319523) (lf 319523)) (node (lf 1564859) (lf 990896930509520904) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 111063291478076) (lf 16443547813) (lf 16443547813)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 4094042149) (lf 8855392010868080934952) (lf 4094042149) (lf 4094042149)) (node (lf 999912930287337614) (lf 122609103093808) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 7231871364596804927524) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 136347495333923) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 1116994970222805044) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 1004423677276291154) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615723) (lf 9002857878166480322602) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730843) (lf 1134999473395925016) (lf 121508719730843) (lf 121508719730843)) (node (lf 94902964506261946789871642) (lf 8855446074954330406990) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9298167940976811344028) (lf 111061680865316) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293443) (lf 9003074058645175894072) (lf 3293443) (lf 3293443))) (node (node (lf 125355399856260) (lf 837755296490618908) (lf 125355399856260) (lf 125355399856260)) (node (lf 565315) (lf 14966734898) (lf 565315) (lf 565315)) (node (lf 13282196222757368004648) (lf 129755928952906) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 116561319460888) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 954858784151732270) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 1004413779524010034) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329300565) (lf 1098968476816900132) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954848892909928580) (lf 1008908582051905594) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 1008923970718318644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967253) (lf 101164197019656) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658288700) (lf 891816085010481200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778263) (lf 123151745187864) (lf 778263) (lf 778263)) (node (lf 35738222026805) (lf 9150666042126304673878) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709958095008) (lf 103365502009386) (lf 123709958095008) (lf 123709958095008)) (lf 3326229)) (node (node (lf 8486322021408760414342) (lf 8855392004271011168284) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504854511682) (lf 15838576735) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 7231862348601457147924) (lf 1941613) (lf 1941613)) (lf 3359055))) (node (node (node (lf 11476885643) (lf 1080953531236483100) (lf 11476885643) (lf 11476885643)) (node (lf 7583834161) (lf 8265006131814288850990) (lf 7583834161) (lf 7583834161)) (node (lf 7852433491) (lf 1099000916973879352) (lf 7852433491) (lf 7852433491)) (node (lf 1135041812513980628) (lf 9002893903664964468772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759285257) (lf 1080981569252753494) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813337) (lf 8855401025763917086774) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 882780298319101960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548160517701820) (lf 115454224498736) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8191210140627507527822) (lf 1080969471201902616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8389107765) (lf 860280996443275272) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 15838576688) (lf 1990819) (lf 1990819)) (lf 3260709)) (node (node (lf 31338833158153) (lf 8855220874082240544808) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 122606552743972) (lf 1663051) (lf 1663051)) (node (lf 138554573168868) (lf 990873288056373268) (lf 138554573168868) (lf 138554573168868)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 129204361715851) (lf 7822284270745919422504) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241787973) (lf 860285396771553322) (lf 6241787973) (lf 6241787973)) (node (lf 111225898279995991999184976) (lf 9002893894868871446548) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1225023082331373582) (lf 963865988708352046) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 64325255864371) (lf 9150593962542034059310) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 1098987173548294214) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131065) (lf 91266445082662) (lf 8121131065) (lf 8121131065))) (node (node (lf 14698373275) (lf 783718697226534936) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297257) (lf 8855446067257749012544) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890978005) (lf 120956211920916) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067553) (lf 8707709980683172020280) (lf 8658067553) (lf 8658067553))) (node (node (lf 1368227) (lf 1117015860944044056) (lf 1368227) (lf 1368227)) (node (lf 35738222010417) (lf 1099000913752653832) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274567) (lf 12617318460) (lf 7047274567) (lf 7047274567)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865974057386020) (lf 9150548923247225389096) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 7583965263) (lf 122610311200816) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 765702099828031524) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 138549404860468) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 1116998268757737524) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 120959097700444) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 891810587452260400) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730837) (lf 864786790262095896) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399648939) (lf 8265105231896812109908) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 129753378816036) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 909834882237677636) (lf 3211529) (lf 3211529))) (node (node (lf 56628540153895) (lf 1008892084880834588) (lf 56628540153895) (lf 56628540153895)) (node (lf 1614019) (lf 14966882372) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 15838576720) (lf 7315742795) (lf 7315742795)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 136350381572120) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 7822239238048180518958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211795902611) (lf 1062972119552196658) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676543674628493180980) (lf 801730898994544676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237015) (lf 927847087293972544) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 1080983764853276724) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549304248956272724) (lf 134149546344456) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 139105067245805) (lf 1062952873400696880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319055) (lf 954863182198259736) (lf 1319055) (lf 1319055)) (node (lf 33539064504349) (lf 9298239996915272777818) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 129753781469226) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 31338833174565) (lf 8265123215508996046876) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503843527) (lf 860277698713649172) (lf 15503843527) (lf 15503843527)) (node (lf 7584194661) (lf 747678905225494548) (lf 7584194661) (lf 7584194661)) (lf 3539279))) (node (node (node (lf 1171471) (lf 819747502097350696) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 7822347324439237607470) (lf 7583834161) (lf 7583834161)) (node (lf 64327135158341) (lf 1004411581171810364) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 1062939679261524004) (lf 7986896951) (lf 7986896951))) (node (node (lf 3825410057) (lf 1135026963804553306) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023607) (lf 7822284280641524072506) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 1062924286098276360) (lf 1810525) (lf 1810525)) (node (lf 1056879) (lf 134148203872304) (lf 1056879) (lf 1056879))) (node (node (lf 6509830173) (lf 963883575726948376) (lf 6509830173) (lf 6509830173)) (node (lf 139101174472891) (lf 860285394489851912) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852597349) (lf 11946229810) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 57728186064937) (lf 864783491727261736) (lf 57728186064937) (lf 57728186064937)) (node (lf 6107521035) (lf 860290893927120932) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 7231925398996240449556) (lf 7449731119) (lf 7449731119)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 8855301938875533361192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1495254456089575498) (lf 105015708942384) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16175186156) (lf 8117513229723985657876) (lf 16175186156) (lf 16175186156))) (node (node (lf 3422724115) (lf 1116988376039227438) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 9298276001523035996206) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 1004418179181199434) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554745) (lf 93463857463338) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478020867438799962132) (lf 864783491727163416) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 136351858475176) (lf 9298239982621621616704) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 91270471270436) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034753) (lf 9002893914660080746552) (lf 8658034753) (lf 8658034753))) (node (node (lf 3557105701) (lf 8264898035527627112476) (lf 3557105701) (lf 3557105701)) (node (lf 96718788228421268288176160) (lf 14966620196) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 13153992772) (lf 16040911015) (lf 16040911015)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 95668450738200) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 9150566937645734903848) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 860288695843356722) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 828752495148138532) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465157) (lf 1080963977066709046) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 981897974504865844) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1099008064269221996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 846777889042399280) (lf 16846315739) (lf 16846315739))) (node (node (lf 990895282651873428) (lf 1008901980485435416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 138001394393259) (lf 9150593983432754987092) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 101166210285606) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 9003002007648207601732) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 8855256896282189807644) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 14966931530) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 15838576744) (lf 16846266603) (lf 16846266603)) (lf 3342661))) (node (node (node (lf 2751668233) (lf 783715955829489692) (lf 2751668233) (lf 2751668233)) (node (lf 7583703087) (lf 7822257252446690033710) (lf 7583703087) (lf 7583703087)) (node (lf 8929206034056162730178) (lf 1004406083345154104) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028069) (lf 828752496758816804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 1080969474624847936) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 1117024657037197364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 9002677715489687502856) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067180221) (lf 107757508788272) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269903) (lf 954865381221548056) (lf 1269903) (lf 1269903)) (node (lf 68723570860061) (lf 9298276029010826690656) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 12616958000) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 26940786663433) (lf 9298167905236374257692) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 1004410478975811604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1024109) (lf 9002776801278559600660) (lf 1024109) (lf 1024109)) (lf 3293523))) (node (node (node (lf 11745222795) (lf 963862690173468712) (lf 11745222795) (lf 11745222795)) (node (lf 63225610018867) (lf 8043735274921919152174) (lf 63225610018867) (lf 63225610018867)) (node (lf 7852499029) (lf 105015977771068) (lf 7852499029) (lf 7852499029)) (node (lf 16712130791) (lf 801731996492890150) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 1135030262339436640) (lf 1946378251) (lf 1946378251)) (node (lf 35737953542185) (lf 9298167921729048674362) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555816989) (lf 828737103596027912) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 1098999263142838320) (lf 2056439) (lf 2056439))) (node (node (lf 532513) (lf 963886874261880856) (lf 532513) (lf 532513)) (node (lf 138551351550138) (lf 1004406080123928584) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693637) (lf 111063023042616) (lf 7315693637) (lf 7315693637)) (lf 3457325)) (node (node (lf 101716168335525) (lf 1116985074618105896) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314768011) (lf 891817740586237988) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194287) (lf 6936804515414115024916) (lf 16175194287) (lf 16175194287)) (lf 3211625))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 92919873962120) (lf 8855256902879259574312) (lf 92919873962120) (lf 92919873962120)) (node (lf 8634058124478159274122) (lf 990896932388569124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 7453331363877431509012) (lf 16040714415) (lf 16040714415))) (node (node (lf 927837190347636870) (lf 1134999476013858856) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1089973376620322978) (lf 8265105211006091182126) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045637) (lf 107764958167108) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 91266444820518) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 756690501989793816) (lf 10537361547) (lf 10537361547)) (node (lf 66524279119897) (lf 8855392024062220468288) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321749) (lf 91269397528596) (lf 6510321749) (lf 6510321749)) (node (lf 2023647) (lf 9002857882564526833714) (lf 2023647) (lf 2023647))) (node (node (lf 15101075617) (lf 1135023662652096536) (lf 15101075617) (lf 15101075617)) (node (lf 516151) (lf 909832137216704520) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 134152767569976) (lf 15906676933) (lf 15906676933)) (lf 3457327))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 4093992997) (lf 9150512894450206359592) (lf 4093992997) (lf 4093992997)) (node (lf 100949364644900102929432590) (lf 122608700391472) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 747687701318516772) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 119857706909748) (lf 12013707411) (lf 12013707411)) (node (lf 64325524332597) (lf 864793387331960884) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653364884) (lf 122609640030288) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712106168) (lf 828755795293700138) (lf 16712106168) (lf 16712106168))) (node (node (lf 10478164998020239958036) (lf 1008898681950502936) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 32439015923739) (lf 8265105228598277226574) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053717661) (lf 103365099356196) (lf 139103053717661) (lf 139103053717661)) (node (lf 3187075) (lf 9002956965054864048184) (lf 3187075) (lf 3187075))) (node (node (lf 92370051022980) (lf 8264925057125391384604) (lf 92370051022980) (lf 92370051022980)) (node (lf 869299194305118368) (lf 1564720) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642281) (lf 129755660517446) (lf 66528037642281) (lf 66528037642281)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 105564055535640) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 9298239969427482083368) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1004410480989077554) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 990882084149395492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117108525670547) (lf 954865386523361338) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 1008922871206674484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120967255) (lf 93467615510536) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366109) (lf 1062950674377408560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221207) (lf 105557411659800) (lf 221207) (lf 221207)) (node (lf 9224227824150619963546) (lf 9150566962934502342742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 134151559610406) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195157) (lf 9003002015344788996178) (lf 3195157) (lf 3195157))) (node (node (lf 6715398561535624495238) (lf 9298023790048298139676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276495052932) (lf 1826920) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846250187) (lf 6567779561946705330196) (lf 16846250187) (lf 16846250187)) (lf 3342663))) (node (node (node (lf 5033517067) (lf 927831143905607708) (lf 5033517067) (lf 5033517067)) (node (lf 401449) (lf 7822284274044454305838) (lf 401449) (lf 401449)) (node (lf 1744981) (lf 105015709335608) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863588) (lf 846766896878944292) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 1080977171206242382) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 9150449851752004452406) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 747672308155727880) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054703836) (lf 1098987168514752560) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1826967) (lf 963875879145439256) (lf 1826967) (lf 1826967)) (node (lf 8389140541) (lf 860277697908342792) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 14093533232) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 31339370061861) (lf 7600842277067709333544) (lf 31339370061861) (lf 31339370061861)) (node (lf 13289160840) (lf 1004393987374891044) (lf 13289160840) (lf 13289160840)) (node (lf 131957302051044) (lf 891794094777827348) (lf 131957302051044) (lf 131957302051044)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 8855274917277769089064) (lf 3959808043) (lf 3959808043)) (node (lf 6241738821) (lf 1099000915631702052) (lf 6241738821) (lf 6241738821)) (node (lf 62129722695729) (lf 9002857866071852417044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1225005489071439880) (lf 864786796906020910) (lf 1225005489071439880) (lf 1225005489071439880)) (node (lf 33538930286643) (lf 8855419035764380090414) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330785989) (lf 122608834707526) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 828753597881057318) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 954848888546885656) (lf 14698111123) (lf 14698111123)) (node (lf 66524279021593) (lf 8855401031261475225664) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369941) (lf 103364025614356) (lf 8389369941) (lf 8389369941)) (node (lf 1126035162746568894) (lf 1098976173398753330) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 352291) (lf 1080983764853276696) (lf 352291) (lf 352291)) (node (lf 1564855) (lf 105012488110088) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 12617121852) (lf 15369543845) (lf 15369543845)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 7315267621) (lf 9150539916047970631720) (lf 7315267621) (lf 7315267621)) (node (lf 1071978770998050958) (lf 12818448432) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 747687703466000420) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 136350381572148) (lf 14161436819) (lf 14161436819)) (node (lf 33538661720085) (lf 954868679756480564) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 115461539561554) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1098971775352045610) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638229) (lf 95661001654296) (lf 103914654638229) (lf 103914654638229)) (node (lf 94905178124558541550665770) (lf 9150593980134220103758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520860) (lf 11006509092) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326211) (lf 9002893916859104002108) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 864776894657495068) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 14966784056) (lf 581699) (lf 581699)) (node (lf 13282196226605860044840) (lf 14093533264) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 123156241842200) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 1008901980485484590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020455122562727954) (lf 122607492530226) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 6789203550022498926628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116558702747794) (lf 1080966176089964602) (lf 116558702747794) (lf 116558702747794)) (node (lf 93696104730988573316399126) (lf 1080981565829988404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510256153) (lf 103363220307976) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 103359462211632) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 131948911951896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4362575931) (lf 8855446081551400173658) (lf 4362575931) (lf 4362575931)) (node (lf 15101313184) (lf 107763548586026) (lf 15101313184) (lf 15101313184)) (lf 3424537)) (node (node (lf 8486322024707295297670) (lf 9298113862040845713436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736546106338197510) (lf 15839518828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 738671708118220820) (lf 68727060930667) (lf 68727060930667)) (lf 3408207))) (node (node (node (lf 13624369291) (lf 1134996726765027356) (lf 13624369291) (lf 13624369291)) (node (lf 925745) (lf 8855301942174068244526) (lf 925745) (lf 925745)) (node (lf 5704933397) (lf 882810542942093372) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982748884) (lf 90166933454884) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1677893641) (lf 1117010363385823267) (lf 1677893641) (lf 1677893641)) (node (lf 66524279136309) (lf 8855446061760190873654) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 74772159791112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139544861982818492) (lf 120952453726256) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2214830105) (lf 1116998268757737496) (lf 2214830105) (lf 2214830105)) (node (lf 68723570810909) (lf 1004396184519131144) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 16375513136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 57728185999397) (lf 9150368779262130241576) (lf 57728185999397) (lf 57728185999397)) (node (lf 6107553867) (lf 860285396368900132) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 81370840170516) (lf 1957999) (lf 1957999)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 7896071247040891846696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315529797) (lf 1098983323848310826) (lf 7315529797) (lf 7315529797)) (node (lf 111225898279995991998988336) (lf 81370840432660) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10035389090458612383752) (lf 981880387217866798) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 33538661834789) (lf 9298167915131978907694) (lf 33538661834789) (lf 33538661834789)) (node (lf 117112149942421) (lf 1099000917913403462) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658034793) (lf 1098969576328790054) (lf 8658034793) (lf 8658034793))) (node (node (lf 8043618171440365453450) (lf 92362466721816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184553) (lf 9150593972437638709312) (lf 136902151184553) (lf 136902151184553)) (node (lf 139103322218715) (lf 9932963860) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 9002857885863061717048) (lf 8658067521) (lf 8658067521))) (node (node (lf 1400995) (lf 1117024657037197336) (lf 1400995) (lf 1400995)) (node (lf 96716463925156082222497824) (lf 12819005460) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274535) (lf 129754989428796) (lf 7047274535) (lf 7047274535)) (lf 3506487))) (node (node (node (lf 13221568645) (lf 95668450910254) (lf 13221568645) (lf 13221568645)) (node (lf 1351139265865973796) (lf 9298122875837170237480) (lf 1351139265865973796) (lf 1351139265865973796)) (node (lf 663631) (lf 12818645040) (lf 663631) (lf 663631)) (node (lf 16577880275) (lf 6936741473815424745508) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 864791194952532022) (lf 29139004497941) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 1135012667535654964) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951430) (lf 1062972122370768988) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 97861903990832) (lf 16980599019) (lf 16980599019))) (node (node (lf 846764701413228692) (lf 927837185984806936) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 103916399648923) (lf 8855401042256591503444) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 134151425392676) (lf 778327) (lf 778327)) (node (lf 3260681) (lf 1062957271447371844) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952419553314) (lf 1080949679992504348) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 13289119814) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 16375513168) (lf 7315742763) (lf 7315742763)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 136352529055768) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 8264961095818015064110) (lf 3288719401) (lf 3288719401)) (node (lf 133605361361107) (lf 1098983324385181746) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028083) (lf 801730900605157412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691192343) (lf 963875884313002048) (lf 3691192343) (lf 3691192343)) (node (lf 101717107859607) (lf 1117012562409111604) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248285167640) (lf 666607514862911496) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139105067245789) (lf 1098981670956531760) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564833) (lf 1080963973643681816) (lf 1564833) (lf 1564833)) (node (lf 68723570860085) (lf 9298276025712291807322) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 134151828045866) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925)) (node (node (lf 22542605918217) (lf 8855419025868775440412) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 1004392886789505044) (lf 13893165191) (lf 13893165191)) (node (lf 8389533805) (lf 6936723450620822208532) (lf 8389533805) (lf 8389533805)) (lf 3162451))) (node (node (node (lf 385039) (lf 837761900606865448) (lf 385039) (lf 385039)) (node (lf 1466419) (lf 8265069182209072152622) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 945860937725395004) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 1098968476817358884) (lf 7986798647) (lf 7986798647))) (node (node (lf 84626873552489231146975240) (lf 1080987066810892384) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772715033) (lf 9298023806540972556346) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555817045) (lf 1098953083654111240) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 990907372917112880) (lf 1007727) (lf 1007727))) (node (node (lf 270361) (lf 1008919572671741976) (lf 270361) (lf 270361)) (node (lf 139100906021021) (lf 1004400582565707784) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 129754318340146) (lf 7047258181) (lf 7047258181)) (lf 3408169)) (node (node (lf 57727649128457) (lf 963862685005807656) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033081278475) (lf 1004406082002976804) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 801722102901522452) (lf 16175194347) (lf 16175194347)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 8633913991695749628042) (lf 9150449844055423057960) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495254456089575492) (lf 122607894986800) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 16175186156) (lf 9002956945263654748180) (lf 16175186156) (lf 16175186156))) (node (node (lf 5570207763) (lf 1135002774548742190) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412517) (lf 864791188308672564) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 111063493050442) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712122612) (lf 1062942977795948586) (lf 16712122612) (lf 16712122612))) (node (node (lf 10478164982626875818004) (lf 927833887449874456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1116998273120780456) (lf 9298276011418640646208) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103053766813) (lf 93469494558756) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 101162049732664) (lf 8657969249) (lf 8657969249))) (node (node (lf 2751766533) (lf 8855193845887406506012) (lf 2751766533) (lf 2751766533)) (node (lf 96718788228421268019740704) (lf 12819152934) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781959) (lf 120959433146436) (lf 16577781959) (lf 16577781959)) (lf 3440955))) (node (node (node (lf 882795696851320965) (lf 95662008287256) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 91276186993368266130636814) (lf 8855446054063609479208) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7584096337) (lf 1004403883919212594) (lf 7584096337) (lf 7584096337)) (node (lf 16309182643) (lf 846766893926055972) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 1116992774085738550) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 1008919572671742004) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1099008066416705644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 882806686598234160) (lf 16846315707) (lf 16846315707))) (node (node (lf 990895282853224596) (lf 1080959575597105176) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 102816351084699) (lf 9298167936022699835476) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 103365233573926) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 1098986069003403332) (lf 3408145) (lf 3408145))) (node (node (lf 96218610196615) (lf 7084387479601361141788) (lf 96218610196615) (lf 96218610196615)) (node (lf 5704818693) (lf 1826896) (lf 5704818693) (lf 5704818693)) (node (lf 15906726091) (lf 16375513192) (lf 15906726091) (lf 15906726091)) (lf 3162439))) (node (node (node (lf 9740061028098481635332) (lf 89620667072540) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288719401) (lf 8264979110216524578862) (lf 3288719401) (lf 3288719401)) (node (lf 8043744303020015894674) (lf 1004410481391730744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028053) (lf 828752498369429540) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159251) (lf 1080971125838446656) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1135039055815114804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978075) (lf 6125057697579801018376) (lf 67626206978075) (lf 67626206978075)) (node (lf 139104664527069) (lf 990899676335603760) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564827) (lf 1080966172666970136) (lf 1564827) (lf 1564827)) (node (lf 4362575925) (lf 9298276037806919712880) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 13153894448) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 57727649128487) (lf 9150666010240467468316) (lf 57727649128487) (lf 57727649128487)) (node (lf 13356277897) (lf 1004411578487455764) (lf 13356277897) (lf 13356277897)) (node (lf 139104396091627) (lf 801722100888240148) (lf 139104396091627) (lf 139104396091627)) (lf 3277145))) (node (node (node (lf 13892706443) (lf 1008898681950502947) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 8265096203806836424750) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 1062972120223285308) (lf 6241820693) (lf 6241820693)) (node (lf 16712130775) (lf 828753594659766310) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 1117024659922944112) (lf 3959660571) (lf 3959660571)) (node (lf 35737953542169) (lf 9150666026733141884986) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241869909) (lf 828737105206640648) (lf 6241869909) (lf 6241869909)) (node (lf 2056431) (lf 134148204068912) (lf 2056431) (lf 2056431))) (node (node (lf 794657) (lf 981901273039798296) (lf 794657) (lf 794657)) (node (lf 138551150198940) (lf 882810539452432392) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852564549) (lf 12348686392) (lf 7852564549) (lf 7852564549)) (lf 3506477)) (node (node (lf 92919941079177) (lf 7084369471799921393704) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398212802) (lf 1004411579561197604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943823) (lf 828743700665794580) (lf 16040943823) (lf 16040943823)) (lf 3260777))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 101166412513416) (lf 9150404808059149271080) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436432453) (lf 105014367158308) (lf 5436432453) (lf 5436432453)) (node (lf 1974385) (lf 846758099175309332) (lf 1974385) (lf 1974385))) (node (node (lf 3288457225) (lf 95668450787374) (lf 3288457225) (lf 3288457225)) (node (lf 1089971177395601554) (lf 8855401021365870575662) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995510293) (lf 1098986074036666436) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 1098969576328527910) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 783712100156669976) (lf 12550643867) (lf 12550643867)) (node (lf 35737953443865) (lf 9150539929242110165056) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389402717) (lf 93468420816916) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 9002893911361545863218) (lf 2023615) (lf 2023615))) (node (node (lf 123158188531868) (lf 1008923970718318616) (lf 123158188531868) (lf 123158188531868)) (node (lf 516143) (lf 1004413776705437704) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 107764756545596) (lf 15906676901) (lf 15906676901)) (lf 3506479))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 7315218469) (lf 7896161319033439420456) (lf 7315218469) (lf 7315218469)) (node (lf 131405532717199) (lf 108864469516336) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 6567788577942053109796) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 123156241842228) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 954865381221548084) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 122610311200848) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 9002839863767970807850) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1080956277062172696) (lf 103914386186389) (lf 103914386186389)) (node (lf 67623924949035) (lf 8855401038958056620110) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232520916) (lf 107763145932836) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3219847) (lf 8707854095871248138296) (lf 3219847) (lf 3219847))) (node (node (lf 125355601207458) (lf 8855220867485170778140) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115624304800) (lf 1826864) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282196226605860044900) (lf 13556645962) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 113260637044760) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 9298275998224501112872) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 891817741525762098) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 90166933192740) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117108525670533) (lf 963872585778118714) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 1080980466318344244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272537) (lf 9127198728) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366077) (lf 1098979471933243440) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221199) (lf 116553870114840) (lf 221199) (lf 221199)) (node (lf 9224227823600260169882) (lf 8855446079352376918102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101313244) (lf 11408900138) (lf 15101313244) (lf 15101313244)) (node (lf 3277077) (lf 1099008059235991656) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707362447522) (lf 8855364982673246896156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 15838576703) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 6789140490831622602772) (lf 16846250155) (lf 16846250155)) (lf 3162443))) (node (node (node (lf 11476787339) (lf 981874339434151964) (lf 11476787339) (lf 11476787339)) (node (lf 7583703081) (lf 7896071250339426730030) (lf 7583703081) (lf 7583703081)) (node (lf 6241820755) (lf 1062972119954849848) (lf 6241820755) (lf 6241820755)) (node (lf 1135043461982863572) (lf 9002857874867945439268) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 963870385950048390) (lf 1135020366734786638) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 8855392018564662329398) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 747672311913824264) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054703804) (lf 111056043720752) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1564815) (lf 981890277923356696) (lf 1564815) (lf 1564815)) (node (lf 68723839311901) (lf 1004392885984198664) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 14764703792) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 26940786647049) (lf 7822203205952626606120) (lf 26940786647049) (lf 26940786647049)) (node (lf 1622152) (lf 860280998322323492) (lf 1622152) (lf 1622152)) (node (lf 138554573168874) (lf 81369229557780) (lf 138554573168874) (lf 138554573168874)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 9150422822457658785832) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315480645) (lf 1099000915765919782) (lf 7315480645) (lf 7315480645)) (node (lf 62129722499121) (lf 7748515297854340235284) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1225023081257484296) (lf 927837191689322542) (lf 1225023081257484296) (lf 1225023081257484296)) (node (lf 31339638579237) (lf 9298140893534214635566) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206611) (lf 945864786217418822) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121131113) (lf 8707691956389057855526) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550627467) (lf 1080949679992307736) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719529) (lf 9150548936441364922432) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820701) (lf 107762072190996) (lf 6241820701) (lf 6241820701)) (node (lf 8658067577) (lf 846777890384609336) (lf 8658067577) (lf 8658067577))) (node (node (lf 417827) (lf 1117012562409111576) (lf 417827) (lf 417827)) (node (lf 1564847) (lf 1062954524547579912) (lf 1564847) (lf 1564847)) (node (lf 1099008066820014244) (lf 115461338054716) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 7315365937) (lf 8265105207707556298792) (lf 7315365937) (lf 7315365937)) (node (lf 1071978770998018190) (lf 14965932080) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 747687705076613156) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 136347495456820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 1008911876090232884) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839151175) (lf 1062972121699680338) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 828760191729549360) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 819750793317302296) (lf 121506840682645) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 9150666037728258162766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 120957285662756) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3350935) (lf 1098981670956695612) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 927827290380206108) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 14966816828) (lf 614467) (lf 614467)) (node (lf 13282196226605860028456) (lf 14764703824) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 131952334995480) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 1080959575597154350) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 1004418177570586674) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 6936777502612443775012) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 116558232961156) (lf 1116994973108994106) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 1117010363385823284) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120868889) (lf 9127657480) (lf 8120868889) (lf 8120868889)) (node (lf 114852565098911132447113276) (lf 990895278289027120) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319067) (lf 136347495333912) (lf 1319067) (lf 1319067)) (node (lf 68723839311931) (lf 9298167939321234718810) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 11409162282) (lf 843877) (lf 843877)) (lf 3490073)) (node (node (lf 1384489) (lf 8043744272225569259548) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 16376127604) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194667) (lf 738671709728833556) (lf 7584194667) (lf 7584194667)) (lf 3457359))) (node (node (node (lf 13624500363) (lf 783718705078321192) (lf 13624500363) (lf 13624500363)) (node (lf 4362477609) (lf 9150449847353957941294) (lf 4362477609) (lf 4362477609)) (node (lf 64327672045651) (lf 1004410481660166204) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 1062939679261327396) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 1008926174237950042) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558569) (lf 9150666024534118629430) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 990866690986606600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 6979977264) (lf 1056891) (lf 1056891))) (node (node (lf 270365) (lf 1135012667535654936) (lf 270365) (lf 270365)) (node (lf 8389107741) (lf 105012487651336) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 101167015591986) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 57727112224777) (lf 9297942731852075089960) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 1004400584444756004) (lf 7181295691) (lf 7181295691)) (node (lf 7584211023) (lf 1098959680723877908) (lf 7584211023) (lf 7584211023)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 1053944579064422562) (lf 8043645199630836695080) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315628113) (lf 105015306240048) (lf 7315628113) (lf 7315628113)) (node (lf 111225898279995991730552880) (lf 1062930883168305172) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1225023082331373576) (lf 1008901984982138926) (lf 1225023082331373576) (lf 1225023082331373576)) (node (lf 33538661834773) (lf 9150666020136072118318) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470319253) (lf 122609103142986) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121032761) (lf 1062940778773151782) (lf 8121032761) (lf 8121032761))) (node (node (lf 1286173) (lf 819747494782369816) (lf 1286173) (lf 1286173)) (node (lf 105565532897448) (lf 9298167925027583557696) (lf 105565532897448) (lf 105565532897448)) (node (lf 123709890977949) (lf 129752305074196) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 7748515317645549535288) (lf 8658034801) (lf 8658034801))) (node (node (lf 1466531) (lf 1135039055815114776) (lf 1466531) (lf 1466531)) (node (lf 96718788228421268288241712) (lf 14966489108) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912794663) (lf 134153036005436) (lf 6912794663) (lf 6912794663)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 92369915805720) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 8265123222106065813544) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 129757338239024) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 765702101975515172) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 927841589735833654) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 954876376337989684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917328870719638) (lf 1099000919389798492) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 1062947375842476080) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084564) (lf 954858784151683096) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138001394393267) (lf 9150548947436481200212) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 93469628776486) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 8117513256112264724548) (lf 3293449) (lf 3293449))) (node (node (lf 88859811084653856798556166) (lf 1116978477548339228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 14966898758) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 129756465823826) (lf 7181262891) (lf 7181262891)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 138549404860440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 8855256906177794457646) (lf 4362477615) (lf 4362477615)) (node (lf 133605361377491) (lf 1099000916571226162) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 9002812838871671652388) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838675991) (lf 981890282822516800) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669479) (lf 1080987063388209204) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 7231790284410349322248) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 891820483057057840) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826977) (lf 1116992771199516696) (lf 1826977) (lf 1826977)) (node (lf 4094124061) (lf 9150666047623862812768) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 11945787440) (lf 1892581) (lf 1892581)) (lf 3473693)) (node (node (lf 57727112241189) (lf 9298140883638609985564) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 1004393986301149204) (lf 15503909063) (lf 15503909063)) (node (lf 8389533805) (lf 6567806583544469602324) (lf 8389533805) (lf 8389533805)) (lf 3195219))) (node (node (node (lf 647183) (lf 864783498371137576) (lf 647183) (lf 647183)) (node (lf 32439284441139) (lf 9150512897748741242926) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 1004418178241675324) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 765703199339659302) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 1080987068958376032) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 8855392020763685584954) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321755) (lf 801715505831755784) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 1098993765584617520) (lf 974959) (lf 974959))) (node (node (lf 4362346521) (lf 1080977167783411736) (lf 4362346521) (lf 4362346521)) (node (lf 139101174472861) (lf 1004403881100640264) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047258149) (lf 103366441533496) (lf 7047258149) (lf 7047258149)) (lf 3457321)) (node (node (lf 57728185999369) (lf 1008898681950601256) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 882810541331480612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 801722104512135188) (lf 16175194343) (lf 16175194343)) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 3288686629) (lf 9298023796645367906344) (lf 3288686629) (lf 3288686629)) (node (lf 1695823) (lf 105015977410608) (lf 1695823) (lf 1695823)) (node (lf 1974510) (lf 9003001981259928535060) (lf 1974510) (lf 1974510))) (node (node (lf 5570453523) (lf 102265520603188) (lf 5570453523) (lf 5570453523)) (node (lf 64324987412501) (lf 954863182198259764) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 1062960575552520266) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437688) (lf 6936777505910978658346) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85837127663781805736280084) (lf 954855485616750616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136352328261800) (lf 8265096221399022469198) (lf 136352328261800) (lf 136352328261800)) (node (lf 139103322218709) (lf 11006246948) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657969217) (lf 1062950674377605176) (lf 8657969217) (lf 8657969217))) (node (node (lf 6778331173) (lf 9150341751067296202780) (lf 6778331173) (lf 6778331173)) (node (lf 106115557171361) (lf 14966636582) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781927) (lf 13154189380) (lf 16577781927) (lf 16577781927)) (lf 3473723))) (node (node (node (lf 1105927) (lf 10939170840) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 9150593959243499175976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 794705) (lf 860290894866645042) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 882795691481890852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980732527781374738436) (lf 1135007172595253302) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 1080977167783411764) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272597) (lf 81372987424776) (lf 6510272597) (lf 6510272597)) (node (lf 16846250203) (lf 101160438923312) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 1116988373152940056) (lf 270363) (lf 270363)) (node (lf 7010609527555859234970) (lf 9150666041026793046100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 11140726822) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 990902974870585418) (lf 3457297) (lf 3457297))) (node (node (lf 127005338443943) (lf 9297996768450533867548) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940565910645915652) (lf 14966997074) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 134156257230956) (lf 15906726059) (lf 15906726059)) (lf 3211591))) (node (node (node (lf 11342520455) (lf 819744752848519196) (lf 11342520455) (lf 11342520455)) (node (lf 4362477615) (lf 8855274920576303972398) (lf 4362477615) (lf 4362477615)) (node (lf 8929188018558074372242) (lf 122607895183416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 8707691955289546227748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642899) (lf 1135012670153392192) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1135043453861691444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 738665108900970504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 107759119401008) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826971) (lf 1135009369000722456) (lf 1826971) (lf 1826971)) (node (lf 35738221977629) (lf 12818907144) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 13288128560) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 31338833174537) (lf 9298239962830412316700) (lf 31338833174537) (lf 31338833174537)) (node (lf 1622212) (lf 122605479264276) (lf 1622212) (lf 1622212)) (node (lf 139104396091621) (lf 828743699055116308) (lf 139104396091621) (lf 139104396091621)) (lf 3359067))) (node (node (node (lf 11745222791) (lf 1008898686447255592) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 8855392014166615818286) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433477) (lf 1099000917242314812) (lf 7852433477) (lf 7852433477)) (node (lf 16712130743) (lf 846767993437683750) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 1117024662070427760) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023605) (lf 8265069192104676802624) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369947) (lf 8707691939896383438856) (lf 8389369947) (lf 8389369947)) (node (lf 2056415) (lf 1099008059235991600) (lf 2056415) (lf 2056415))) (node (node (lf 6510092321) (lf 1008922871206674456) (lf 6510092321) (lf 6510092321)) (node (lf 138551351550108) (lf 1004410478170505224) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852564517) (lf 120958627840056) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 101716168335497) (lf 7600878305864728363048) (lf 101716168335497) (lf 101716168335497)) (node (lf 981897982089117834) (lf 122606553006116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943791) (lf 8707691946493453205524) (lf 16040943791) (lf 16040943791)) (lf 3309929))))) (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 101166412497032) (lf 9297978760649094119464) (lf 101166412497032) (lf 101166412497032)) (node (lf 6241787979) (lf 1062972118612672548) (lf 6241787979) (lf 6241787979)) (node (lf 62129856946281) (lf 8117414150532183326740) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435940873) (lf 819750800632234030) (lf 5435940873) (lf 5435940873)) (node (lf 1089973376418857106) (lf 9150548926545760272430) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045589) (lf 1099000917779185732) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 6936804525309719674918) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 85765396856856) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023593) (lf 9298113881832055013440) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321693) (lf 9932505108) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 1098976173398556722) (lf 1958111) (lf 1958111))) (node (node (lf 303139) (lf 1080981565829988376) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 1004418174752014344) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 108864268189756) (lf 16443547845) (lf 16443547845)) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 7315365931) (lf 8265096200508301541416) (lf 7315365931) (lf 7315365931)) (node (lf 1071978770998051014) (lf 111063492804656) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332435) (lf 6789149506826970382372) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 131952334995508) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 1080966172666970164) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 134155384815696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615731) (lf 846770193803214890) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506572230805) (lf 1116985074618007576) (lf 121506572230805) (lf 121506572230805)) (node (lf 67623924883483) (lf 9150548944137946316878) (lf 67623924883483) (lf 67623924883483)) (node (lf 1008927827197329564) (lf 108862657576996) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3285391) (lf 1062950674377801784) (lf 3285391) (lf 3285391))) (node (node (lf 1026913085091496068) (lf 9150368772665060474908) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115624272032) (lf 12819251250) (lf 106115624272032) (lf 106115624272032)) (node (lf 13282160193960349040680) (lf 120959835799626) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 116559171977240) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 864786790262145070) (lf 131403384971407) (lf 131403384971407)) (node (lf 102157552558725185994768402) (lf 1004411580500721714) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305913909) (lf 1062939679261065252) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85771907383428) (lf 981886984287633466) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 1117009263874179124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120885273) (lf 97865662087176) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419772) (lf 882808885621522480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 188431) (lf 117653515960344) (lf 188431) (lf 188431)) (node (lf 1548349) (lf 9150593984532266614870) (lf 1548349) (lf 1548349)) (node (lf 123709958095008) (lf 101166478721066) (lf 123709958095008) (lf 123709958095008)) (lf 3293461)) (node (node (lf 8486285992611741450374) (lf 8265096193911231774748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151012359) (lf 15839256684) (lf 56630151012359) (lf 56630151012359)) (node (lf 15772246187) (lf 6936714443421567451156) (lf 15772246187) (lf 15772246187)) (lf 3391821))) (node (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 532529) (lf 8043645202929371578414) (lf 532529) (lf 532529)) (node (lf 5704933445) (lf 1098983324787834936) (lf 5704933445) (lf 5704933445)) (node (lf 1117027414004498644) (lf 882795693897973796) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1677910037) (lf 1008923975214694486) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 9150539923744552026166) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 828737101985349640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 1062960569982206000) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1826959) (lf 1008911876090232856) (lf 1826959) (lf 1826959)) (node (lf 4094074909) (lf 1004393985495842824) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 852016) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 57727649128485) (lf 8264925063722461151272) (lf 57727649128485) (lf 57727649128485)) (node (lf 1605768) (lf 105014366699556) (lf 1605768) (lf 1605768)) (node (lf 138554371817700) (lf 945837291111579668) (lf 138554371817700) (lf 138554371817700)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 7600923341861002149928) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315628107) (lf 105014769352746) (lf 7315628107) (lf 7315628107)) (node (lf 62129454063665) (lf 8117450179329202356244) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1225023082331226120) (lf 954858784151683107) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 31339638579221) (lf 8855446057362144362542) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330785941) (lf 108864469794886) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077753) (lf 882796793409601574) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 1116978477548142616) (lf 14698111115) (lf 14698111115)) (node (lf 136902151184567) (lf 8855419045659984740416) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369885) (lf 111060607123476) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 846777891995222072) (lf 8658067569) (lf 8658067569))) (node (node (lf 1351843) (lf 1080987063388209176) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1098983321566609416) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 120958896275516) (lf 1892455) (lf 1892455)) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 7315365925) (lf 8855401018067335692328) (lf 7315365925) (lf 7315365925)) (node (lf 6510223439) (lf 120959097602096) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 8707610890496253411364) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 136352529055796) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 1080969471201902644) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 1099000918718709842) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 846774590507466800) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719763613) (lf 837765192095219736) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550600218) (lf 9298239990318203011150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 11006705700) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 1098981670956892220) (lf 3178761) (lf 3178761))) (node (node (lf 30239321546759) (lf 954848888547082268) (lf 30239321546759) (lf 30239321546759)) (node (lf 680003) (lf 13154902084) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 852048) (lf 1925227) (lf 1925227)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 131954482479128) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 1116988373152989230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092925651) (lf 1062954527366152242) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434528969722038816768052) (lf 7231925407792333471780) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 116558702747780) (lf 1135009371618508858) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107957911) (lf 1008926169741606964) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967193) (lf 129751499767816) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792886373586534460) (lf 103361072824368) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 864791188308672536) (lf 1319063) (lf 1319063)) (node (lf 4094124085) (lf 9150666044325327929434) (lf 4094124085) (lf 4094124085)) (node (lf 876647) (lf 11409358890) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 26940786663461) (lf 8265105201110486532124) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430101703) (lf 16376389748) (lf 14430101703) (lf 14430101703)) (node (lf 893035) (lf 9002749779680795328532) (lf 893035) (lf 893035)) (lf 3490127))) (node (node (node (lf 909820593553129611) (lf 92369915904040) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7583703081) (lf 9298023799943902789678) (lf 7583703081) (lf 7583703081)) (node (lf 51132995624981) (lf 891817742196850748) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 1098968476817162276) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825475609) (lf 1080983768276009050) (lf 3825475609) (lf 3825475609)) (node (lf 35737953558553) (lf 9298239977124063477814) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 74773770403848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 129749620490288) (lf 1056887) (lf 1056887))) (node (node (lf 4362346525) (lf 954876376337989656) (lf 4362346525) (lf 4362346525)) (node (lf 106115557187741) (lf 122604673695752) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 103366038880306) (lf 7315726437) (lf 7315726437)) (lf 3162407)) (node (node (lf 31339370061833) (lf 819747494782468136) (lf 31339370061833) (lf 31339370061833)) (node (lf 7181393995) (lf 860288694903832612) (lf 7181393995) (lf 7181393995)) (node (lf 7584210991) (lf 6936777493816350752788) (lf 7584210991) (lf 7584210991)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1053937981793255562) (lf 8265006128515753967656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7315628101) (lf 122607492284464) (lf 7315628101) (lf 7315628101)) (node (lf 16175186156) (lf 1098959680724140052) (lf 16175186156) (lf 16175186156))) (node (node (lf 1204243) (lf 1008913530592428078) (lf 1204243) (lf 1204243)) (node (lf 64325524299827) (lf 9298239972726016966702) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206597) (lf 945866985240674378) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943288) (lf 846770192460939306) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569877) (lf 837761893560287256) (lf 51131384569877) (lf 51131384569877)) (node (lf 136352328261814) (lf 9150666030031676768320) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053766869) (lf 134150351650836) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 8707746009480191049784) (lf 8658034785) (lf 8658034785))) (node (node (lf 1351717) (lf 1135043453861691416) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 12819136548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 111063828348996) (lf 16040911047) (lf 16040911047)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 95660598911000) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 8855419032465845207080) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510223439) (lf 134155384815664) (lf 6510223439) (lf 6510223439)) (node (lf 16846315731) (lf 801730896981262372) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801155093) (lf 1008906383028650038) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337364) (lf 963883575726948404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 134153237332072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 1098976173398310960) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224602) (lf 963865983540641816) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 103916399583387) (lf 8855446078252865290324) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 11140464678) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 9002956971651933814852) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 1134992876326256668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 13557555274) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 129757136912476) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 1122313) (lf 756694358065217564) (lf 1122313) (lf 1122313)) (node (lf 401455) (lf 9150404811357684154414) (lf 401455) (lf 401455)) (node (lf 120410953375891) (lf 860290895269298232) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 6936804524210208047140) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691175955) (lf 1008911880586788928) (lf 3691175955) (lf 3691175955)) (node (lf 135801968320663) (lf 1117015860944044084) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978123) (lf 666607517010395144) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067180253) (lf 909834881834975280) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269911) (lf 864793387331960856) (lf 1269911) (lf 1269911)) (node (lf 8389107771) (lf 9298240000213807661152) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 12348489776) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 31339370061863) (lf 8855446047466539712540) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430036103) (lf 1004400583371014164) (lf 14430036103) (lf 14430036103)) (node (lf 925805) (lf 765693305882492948) (lf 925805) (lf 925805)) (lf 3277139))) (node (node (node (lf 5301985295) (lf 927833893154439208) (lf 5301985295) (lf 5301985295)) (node (lf 30240126951443) (lf 7896161322331974303790) (lf 30240126951443) (lf 30240126951443)) (node (lf 6241820741) (lf 990896933999181884) (lf 6241820741) (lf 6241820741)) (node (lf 16712130803) (lf 6936741474914936373286) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 1117015863829921888) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136281) (lf 8855446063959214129210) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 6936804508817045258248) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 1062970465587003440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830169) (lf 1117005965339246616) (lf 6509830169) (lf 6509830169)) (node (lf 105565801365660) (lf 860290892048072712) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852630117) (lf 107764488110136) (lf 7852630117) (lf 7852630117)) (lf 3391789)) (node (node (lf 89462576903014139050622984) (lf 1080956277062271016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410416439435) (lf 1004410480049553444) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 9002812830075578630164) (lf 16175194319) (lf 16175194319)) (lf 3178857)))) (node (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042155) (lf 8265069178910537269288) (lf 4094042155) (lf 4094042155)) (node (lf 44535523139655) (lf 122608163455024) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974508) (lf 1062930883168501780) (lf 1974508) (lf 1974508))) (node (node (lf 10134659219) (lf 105564055535668) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 1080963973643681844) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653364932) (lf 1062972121162809418) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708437688) (lf 801734197529428010) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10478164998020239958042) (lf 963862685005709336) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1531963) (lf 8855392031758801862734) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 97867541135396) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657838145) (lf 1098979471933440056) (lf 8657838145) (lf 8657838145))) (node (node (lf 88255274414891845003001860) (lf 7084333436405832597532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 869299194305118368) (lf 12819185706) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 129755526299716) (lf 15503777959) (lf 15503777959)) (lf 3522875))) (node (node (node (lf 2617319431) (lf 100066497314840) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 9298167911833444024360) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 925777) (lf 1004406082942500914) (lf 925777) (lf 925777)) (node (lf 2007157) (lf 891802890870849572) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 864793393975787578) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 1117005965339246644) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120885333) (lf 90169080578056) (lf 8120885333) (lf 8120885333)) (node (lf 16846119099) (lf 990893079265738800) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 1135002771930857496) (lf 270359) (lf 270359)) (node (lf 9224227824150620029098) (lf 9298239993616737894484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 11140923430) (lf 1843297) (lf 1843297)) (node (lf 3490065) (lf 1098999263142838352) (lf 3490065) (lf 3490065))) (node (node (lf 100616656707719) (lf 7822284264148849655836) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369674949) (lf 14967079004) (lf 15369674949) (lf 15369674949)) (node (lf 16040943819) (lf 6272631656766815633428) (lf 16040943819) (lf 16040943819)) (lf 3260743))) (node (node (node (lf 11342520453) (lf 837759151358033948) (lf 11342520453) (lf 11342520453)) (node (lf 7583703087) (lf 9150422825756193669166) (lf 7583703087) (lf 7583703087)) (node (lf 8929206032956583854226) (lf 990896933730746424) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461525) (lf 9002839860469435924516) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 981897979403911246) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 6789140484234552836104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 1062957271447273520) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 927847081589604376) (lf 1237135) (lf 1237135)) (node (lf 68723839311925) (lf 14966390792) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 13556596784) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 57728185999399) (lf 783718697629237288) (lf 57728185999399) (lf 57728185999399)) (node (lf 13289160840) (lf 1004418175557320724) (lf 13289160840) (lf 13289160840)) (node (lf 1135039063399416036) (lf 846758097833033748) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391835))) (node (node (node (lf 13892706439) (lf 1008898681950724136) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 9150539919346505515054) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704818709) (lf 891820491177246788) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 882796790993518630) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 1135039058432458864) (lf 6107389979) (lf 6107389979)) (node (lf 31339638497305) (lf 7896161332227578953792) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869853) (lf 8707709954294892953608) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 6936804531906789441586) (lf 2056383) (lf 2056383))) (node (node (lf 12953329821) (lf 1080980466318344216) (lf 12953329821) (lf 12953329821)) (node (lf 532543) (lf 891817738707189768) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 12348883000) (lf 6778560549) (lf 6778560549)) (lf 3408175)) (node (node (lf 101716168319113) (lf 7896026211044618059816) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053955576127045770) (lf 945860936114782244) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 9002839851673342902292) (lf 16040911055) (lf 16040911055)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p25403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13762978f95089a12e42218ad3079e03f426e8abf0fba10dc4148fe4a08317e430e4cd5816a2b1a0e3c1c720811f865638cf319a91dd602b86ad19e63ea456b852f04c607dc2628775159a20247ca844d0fc2110c56984f701fe1372824c2631b8203ac66e4cd589963352820c9f9206b098c68e4fe58fca150a3a5c8170e9533ce29d853720822b32674cf95159a131466ac54b15ad071e824894d11563f944fc8add19aa118c0d181a5004200c42c4858519e2293c0e3825319d133c67cf8ad904ca175402c8cf099d33a148238e7e99b3092403e80608ebb1d740a54cd5929a22ac7f289f90cca2b1c0d1803119aa098c02c8cf3091233a20e3c555206a071a66ac05919aa11f466c504d898a2b32824c8ab2091412e01583bc8f23205c3c85049806a068a0d3c1c3038a002c2aa81a6a08f193c822c3bd0f6e204a821c09915c541062628ad6a07f05fc1d247478e8e204a81ec04d20623daa81dc59d0d3940e62c183c2a06f176c2ee856a819f043c06750358092014c1f1503380a6167c1ec503180fa01e400f43bd87520ef22a3c51d0a8d40be8128616a05b11a4240847d1c1940ae0c78031201a155400147598f5e1d62814c6b7067d409e26684c9097e2612812c5f50be615aa4a7c94f204a24641788914a04b0c2417b89fa929f0c2c17a8307129d2c3e5818b0b088a2c3a811c049005e01827eec58b1fb94086708846b1e6d407e37c86e295c70ea401580bf1fbe0ef24aacae312a9407629d868307aa12e280dcbe1195e11cc64350199dc237b42398ef4a02f0ed42e3856a86830e241a04ae395c60c141778a0495c7286c1798ae2a02b00e41e1495592aa249c176896aa027029422f5011a0124032807c01500c1403602481c8a01714e429d8458a01316742cc870aa00f08b468e50058d6e0d0222ec3b708b9400e2c88041200316a402d87358ffa1f8c39a424180e609021a1c38906853ffe1c486b706853ff608281369ff7171c0368218849f0e341274ff9870e05fc1cf41a9831e16240d44f499ff23d246a482211b253d267a4821f1aa13fe66a28d59044e35a27fbc5730b513fd61258fef8c0217f42b544d3895a134a6d3cda71fde366c2068db69fdf369c7f7840b1b3d3fce2b983bc9fe3063c0fc82dd03953fbe2078da79b52369c20b8d969fdb37740758ce695373d947f68fef15360c245504fef85de0bdc5584fed9eca25344a082f112853fae01a80c69fd31be43504fe783e6076469f47b78fc61eda7f2c58b0072069a7f1c5890cc51d1e3f187469fc3160436e86629fbf1ee43a4c7a10e913f7601c80029e67167c79943a3870e060c1d14fdb83060e927ecc5ef070a097c039823e9faf1c3c35585d309fa1b2c309881f104220127eac37507490e66388837f02fa0d8c1cc4fd38bde17543094fd18e260e5a7e7c52f0e3611042a14fcd9f7a1c2a7e5c3b30a7a14ec1ec4fc9831e00d40d34fc78a6e060c2a54fc58ad6194c2ef4fc381561182163c383058d3f0639887b29f5b0dfc7d6404f8766013c04083d89f7f1e8c3bec8290ef9046e297854302361f163f3875190421d4230ac71b0a5e17b421186150f8a1f227dec6b30d6215aa675ce411d02074c6754f6b8322071a799c1911ed53cc6777840d1dc90e9e1c3830f074d36667de8f331b323cc27decda5081a36c27ddc387074d3ee60a280909f6f1ad428d86e89b3310346cc4f818a7a02047c0442b8766093c215805307b13ed635c845309d53ece6d884171b313ec6297817d1f5a150c7d7c7ab0fd71fb43f54fad82fa0e6a7d5c6af01fe0cb27d4c5370a3e151a7d3c183074d04ee31d80ab050904e609c814d02753e9614e8489013203027d1c575033d3e862ca80430799206e3b3873190361cc27cfc5f90c353e7639187b09f371b842f24f998d0e038c16e4f9788ea026c0604f958d0e038c25b474590021d127c9c5f70c353e460a8814f049e1c0416f4f8f8bf2093a067c6b509d5032e067800f01953e3665f822b199d3e2e29b854a9f0f0ed47c34f899f0a031a7c3c5c700da0ffa7c2c0a1013e05a27c1c18f03f2068a7bcc6dd0bc91dbe7bc876e9f03180c215424d871a09327abc1951ead1dc629e842a8e5b1cb43b847c18fc61f02043c085010e35823e2c82910051eee40c87c48e471c8c3dd4003831e069a000c0030002164c0da4f7f8f763de640c87f68faf0ec47bc47278e4e1f5a3fcc59107951c9639287f88f7b1c943de4f7d8d1a35aa7bdc58b1ee93de62c3849d078509261c682489eef20643b74f75831e06a27b9c5930b513dc60bb852f087a01642a1873d812a1fa42f4c8090e79038606e80e1003d17962f485570bc9037e06f80db003d0e961c383a49edf1ad408384ea9edb01cc12e80929ed7014c0e44f6986de05fc1d24f6786fe0e62335c0a30509199633585590cc93d967b28f6706060bac4a74f679eca2b8c174896a9ecb0bf417282fb12a93d8e6a28f61845608746a84f5f8322090c1094f5d845635aa7adc4cb099212f44c44af1869e2bc27acc60f0c1a3c9a7abc0a30c620a127aac14f02ae04da7a9c15102b204da7a8c2cd062d3d3e7a782a3053e39227a7ce39055a3b127a6c04d00a205a270cc46708ee38627a5cf4b1e9a00946804f4d997a3d2e0118029197d3d2611682271a8938c6113822d045e38c27a3c17d072d) (q (ReplayFast.packedGroup 6 0x137639387b4838f253426e8ab1038e3fc226ec1c7206613720e3c31d09ba2b744fc836f1552071c7a381a5034615542ab85850016003401882191f461f74678894c8fbb293c7b5820b1ce9071e17184dd038e3e943ee44dd89ba26d46698ad715ba390c4fc82631541390e4a689f915ba13744da826319a6390a81ec6cb1f2320443f344dd89ba2532320c1e11c8913767c8831d073a0c644da81c709ba1902669c37d19a640e61c38fa699a70c741ce8f8a838f25346698ab1038e3fc64fc83051f2234827e2c1811f1533b63db876099a7071c56e8ff1206627e44da82631f76060c56b8aa18a1227e44a680591eda339c67682f3099613140768aa1158e2b347e28cd29fe3071c7f8903382fe3eea39ec17b087a1cf42a15021808a011c0b450118e521d82803c14b0fe53fd604886130e8220327f8c9f915ba071c4da8263129a3eec0c18e4395ae38e428482f31c863fc45504ff38bee10b27f8c4cb098a03b45638acd1f8a37027f2c145023d3f4e00980609fa315ec8234fc5891e22aa0e3c1c706393ec61e784b8812701d404947738bee18720e3c1c70ee63e8c7b68fa593f206ac131836f1f6225347d283189f6319945638e4908f2120472181311b813e967d48ad7098a2b3407186871156113c17080ab050d3e8e4fc82631ace078466247738ee63e466798f6d8062068a26ecf8b15ae1374262853b159933ce7ee83e699d3201c30947758bf2092a3b9c319129a26d41ce8cf31e8e13740658ac7016a370226ec16b15ba3e2c56b87110a12131456680e30d0e22ac26e844d0d562b4a324c209065d07de055863b050d071e0e3856d034a07da2a5c059129907de0fb839d05c61dd20fbc9b515ba25340fb866501962b1c32480b51b9d07de4fc8fe513f22b744da894d063233a402b8cf3073a0b8c1a3804900c200cc2a58ad70e2214247a38e3d03ee15e42bd877310221b3a7a3c26313f133a61ce826319e633740758dc11f1633a456b848f0a12390a215c38d085525567f88f6a929f16047e24831871a3fd2417c1912021046e0b8811a905b40b4810482b8e1e3f4a414c37f1f6120867d98dac8c2b10d430a45478a6e151a40fc0271fe52066117900684830e141204817929e2552404c37f1fa11fe60a98f908fdb0eac3fc47e3830e3e8a1fac02b1f490e6e1bf839a847f0e1411f43ad875a0fd23e7c1791ed9150e297854287930eac1e443cd87560f32164c383059106de0c481b6836706240d941b5831206d211dc38504750b2e1c182ca858b0e0c16242c387060b0a195c381065508f61c2823c833f061c0cf47af86fe3d1a1cbc37f072d0e561bf839487270dfc1c94449875e11221e5c3ab0795111e1d7844689bf14c426f44218a6a10823afc7af0ebd1eb63d787ac8f3f1ebc3cf47958f5e1e523a0c7af0e81052e3f6814a8eaf1fb43ab47a18fda1f3a39fc7ed0e7d1d363f6874c80131e84004476d8f421db239bc7a10e6d1ca63f187288fb31f8c3ec48079012201a3e6c8090f991e0e40487828ef320243bc478b902e1e2a408c821103d1f7e41087de8f8f20843e3479990421e623c4c8210f111dde41087768fe320a43f8472b90521caa3e4c8290f911e5e41487968f1b20a43c64801900220423edc8010fb51d8e40c87628e43206439047d390321f4a37bc82d0ded209e41886f68feb20ac37b47f3905e1bda3f8c8270ded154e3f985528ec71fc42a947618fea154a0a5c76102951d7e3b1814a8eb71d7c0a5472b8eb6052a004c72b00111ca639480088e431c84004502b806e12641e1432987020ca2196c38106590cbe1c0832e884714d4211444b875e112a70cc47f1c3140a61d89038819f14e4067501d83f640aa80bc389205140360c8900ca02b0ec480a50138326405a802c3892009402e1db90129ff705ec7e74fad8e3e3eb27e1c63b1f853ea60c08fa89f570e047d54fa187563e827dac5391f693e3e1c68f8e9edf146c7b74f83806a3e0a125c38d049509461c682508347063c0d141a5831e0692109c1930425085e0c98216842b064c10a44e78a72139a1e1c3b10785100e1da840287fb0ed41fe43fb876a0fea335c1950cd510a629e8428884f14f4213442d8a7a10b216dc38b05b50b7e1c582de85c30e2c1704459876e11621a2c38906890cfe1c4833e867b0e2419e41c9832207220e2c1910389072e0c881ca8433064c10c4f5f80ca3d7a140c19505010a160ca828488c30edc230445b876e116a0e1c191038512ee29d84ba897314ec25c44b78a7612da16cc38b05b10b761c582dc9ed30e247b44289832a0a22141c19505050a1e0ca82868437064c10d43d987660f621ffc3b507fd10061da840088bf0edc22f44b38a7612ca25ac53b09690e861c383a0873f0e1c1cf44ef8a7213ba275c53909d513a629c84e889db14e427645458a6e15122a4c5370a913f561d990329f930edc8054f9983263fea7cac5891f9122be0bf8fd4915714ec7ca413b832a04ea3f0c38b1f311f5e01b87d68fbb1f741ce877595ba25343f0894d19e60c641b78aa9073a0e1c45788ab13f23ea43ba8ad704c6412471180c3018a049416984c502d22b3480e903c8fbb25343ee8641936a2b743328ac7019602d43208dce8fbb27e43ee8fe584c6388a3eeccf3063226d40b5839d15ba1a9c16a82d30a962b5c3888509209a) (ReplayFast.packedGroup 6 0x2a47da4ab1889a22aa07bc08119e102c605880f68f5b1c943d94087810e424c69640878f5a10f456b8fc5010d2aa61c49068936b00bc810801e929b00bc8108060810f1eb4043843d0a8a2b5a043d093156226d41b08aa90f5a10f456b851d158e26d4043894d019602d46854aa9a1262ac44da808715ba0d94554850f1d992aa684a8ad7136a424c558816f15521eac3ab836509e2047c09180fd15a625342888cd4a12f0f4c2145095887a1eb2849c7ad2126060c21e8ad6a127021c1d2501982fa4062848c0a301993cc67988ed8a11f155c2b28666a11b16240d2508b806242262c28f74a10f0f4c21647df8fbe1f9a842cf67023e1d5c3d5508380ea0242566cacd077942062f6907f80ea3fd256cceef045e39023d6d07f0f5a2b6283fc26b1ac141f60e0827b003d41ee0808103003d1f2e3ef87ca9007200c3095079820a3ffa3e3c7c70fd141de37c86e8a0eb35946ad840b1abd41ce3e48420a0e3082c74b506f8cfe1c2a836c3eb20d717c421050698d760d0431ac6350e1508fe2f8823e9fe300d47ba4fa38b521c943b345ef80e617bc7fa4aa986ca1c4c7b343ad8a121c442a140e78b7a0852043c087075a039c7e28aa89ee320443d24abf82f2099c3ac4aa995ae2afc5548d2d84ce2ac255fcaa915621c7c0bd83471a5a2afc03a87589a5b1dcc0434aa982f6039c1a3837506de41a456e408795b210fc0434a4f8a2a1522043cad904d62b640738347149e0dd4558871d02f2418c3ac87ab0e7e021c04a4a4f95b22b742e986a98bca35a2324c3e90841184638e8610883306ac10143c78492093c2fe821881cf039c32483c681cf10640738ad70c922b646b0826704ae2ac452781830a921b847cf46498832039c56b85d70d52066e370854481cf10f420c8fa315b226d40b6819b068e141c073826704ae2ac452783710bf22aa407d811f0e9e1d443cb87e70a861bb41978209043a3e7c126824b0dc2054469681f91f75039e4da85071f462b640b68419068e3dc407390190dda01c40a2807500e62ac408f8abf149e0dc43a785f70c922aa2073c4190a5e26d40b6834701221ce439d85e90ea21ea482d8ab106e22aa44a6838101f61cac07381189f4726d420c826b08821c6c7b84acd8eda1ee24fcc77d0e7122b635783eb09bd22a606f82de8a9703f42a5411d8a121fba07bc0f702391fbe0b8844104d63fec7d187e9028a1f1e2f480908f77037c16c4755888209c480c441988321d543d6cd6104ae410452747779a56353410e8d608ebb097403987599ece08ce11980908eab2b7456c85d3083217946d846a984d635a2308c6110d4f2034309454b8ea21d7220dc7591049106621f83c795b20eb6219906a838f03fc357832e833741b40cd8ff115ae27e41a381c7136a0dd4558817d04c22b320e3d06d038e3fc456b89f9068e05c428383ad15621c7c80c854303c61fbc3d687ae875b3fc456b850702e241b42a5819b038e0d1c1b88aa901f6047c3a787550ea21e5c2f487e70a861bb41978209043a082c52785f9049a01c4048419ba0da3fc456b819b156205f456e89f9068e14141309018833b09ec16c419b95ba41b40cd836f1fe22b5c1a38aa90d5a1ddc832419b915222b41a38ff115ae2b7483689b5038e27e40ce819b0e2205c428485430fce20443e387510fca1f242ec90650836047c09184190d9e1bcc35486ab0d4e051407b80f90912193c40787bb0ec61c841d683c7084541b62a58ff115ae10bc835c773157d41a655490678d5a419638885050bb240f681e85429f733ee408f4ff1a0ca3f1c4fc8ab120be3fc2832cfc51f8e0df27f8c9b502de0d1c131894d1fe2413402c87ab0e7e1d5c7f2808aa0af16140d25053820e13b2324c24d0f2e19227d1c17120ad20ae356882b0bde082c401877d0f2e3e8c11f505182221afc2765049879e10b438084b88c2305bc831454b95b2071c4fc83470a962b5c38d843b0c222b741328f71136a0dd4558817d159b406427a850315a62b1c29c8f6f089a2b34262894c9ee30d1c0b885070a86406482987e68c2310ec38d83470ba6141430885430eef05dc4a646118fce1fa440888070d961bcc30981e70c21152e56c89f90eee3dc42a5905f1369152e1a3816d087e152c39d85e90ea21ea48318ab106e2060c554904920a1418e38e8f668a97152c04a4f719f8a2b6456e85d30e1e1ddc4fc8347136a143c4a6816b087e016404a873b0e7e204440586cb0de6184a3bbc26f13f108ce39f87aa838f0d1c0e38f7106ea2ac44fc826120be2b5c0be871f1ece1e943bb87ab0e7e411c56c843d012208cc03985c91f3e293a830c53b089a3dba82fc5211f4941767b382330ef21ea282dc71f1ecd41660188002a0af3fec3e2811ea0331c7c7b38faf9f5e150a7b8c9b520322b5c28389f9038e26d480c8ad71ee2253282ac04500c13dc6131805902e20d1c21e8f71012a1c7c39d905395621d441b88aa920a303ec08f504f8826356a406c7ad1019406680c904d89e21512824c5470a1a2b1a823c5d7046540660e3894d13f240640c18ab1063a0c141368ebf1c721b7c28e8fdd1d8a2b1c23e8ebaa03325344da854701962b1c05a82631a0d3fc6182826d07253e960c085489f4705141974f478a861fac4054e438bf20932678c6030499334e8169018954302543eec5e90ea9))) (q (ReplayFast.packedGroup 6 0x314c1c483872216304411182f318791fb62da829b182a08748858c108fc72fd414d8c408ed32b340cf464f808203a402d45b587120e2c1c685b385060a042b0821b802a072a0e2ccb707160e342c78591039601245bf4063972e018c5d7418d804a16441c583870f721ecc3b687250fc6169c2d4828d04d61a2c18b8c1880c7018c5e38225173d018e5e3840d00c601b45db406387120e341094021973632dc1c4838b071a00842aa856d0aae15642c585870b0607140e581cd007a004c00a804904360a2456e83bf00c6302465c82251825018e1c4838b05120e3410d806317d630441128c4e80c70e241c5828902c21c140c6862509721a6c22e80630b66193c2348c8c8b671a341c4838d043616443b485a917ca16cc3fb40638c4a323c6028cab004a0a6c2568469013a067c03184488b6716441d587230ec61fb42da85b3083a0ffc64e4add971e2e345bf8b8b16c62da45b885b30756164434681870c4a2b742d44b938b661d8a3b4c5910b521ffc3b6838b070e009480187e301e20a6c5c9464f991e2fe46228c91004a189414d868d0c9e1da43f14ba7801e0f0a5c9c317187100860108b9a97131c9c3df4b5d8aea3e8c3f1402180421c241c683870c3a30ac394c26704ae09ac53543d1895a26220e1c31518c50596075805a80c71f643b54021996e0e24384816507160e3421683d1202a0f0c005800d001e008401b80330386072c0e6855f0ac2086c1ff828917822e4c5d98ba7176e2d745cb8b9f0756063414c80990082018c3f187290ed50f4665b83d11712444c62f86ff02b6124424b84ea9713054c63385491712101c65b8c891936058438487050972317c2a08491192e187461384ad0c1e2d1265bc38b071a32c62cf80530395319e1e881610e0a125c24584b71faa317e0a98f8b07a21c1434d83e521d607f485f8c2f985e1a543488cb6985f318c3468c6697130e2c5c48f3321d60f925c4ccb102a615241e88705185e2e240fe86a118be1a5485f4c2f811230ba889c38b071a0fec1fe91118abe0f4e00981ca87a31c240b2838b071a10b41e883d30395443e2dd85dea21b095c536510b87120e340735109817e1d1c327510787120e1c1bc5105806a06a2881c019019944061c58387062d43fe557825d149943f62c190ec869b26ac4d4834d136d43ee3468086a1f31a2c18b50f78b2201041e650f58e0a1a82879c5911fed43c6314809d089143be05280cc8ed320043b450ed80660f0a179c6dd06f10bb687682ed05e6250a876c91305de27c2001c0310b12000a875c38b071a43a602481c2a1cf0d7c40447598e3a05e413887588c73064c0c8824a8c6b18e431a50e58cae197c7f750e39f1605443b850e18b7a177a835c07720d5437e3808618a1bb196c34f40f981f2047a86dc1830a91436638884f70a853cf627a83eb085e3cf2841c17b086e420a86bc3131f7543563c8879a8feb1e643fa50d39252175449250d183d23912867c57f077933ee7c886ce99bf337c67d8e5b03ca3b0267dc1f303da38e266fcce719f6079c66f50cd81c212e2865cd67045634ba864cd5704563482863c5d70bb22d5a7a2d0c71e4e1a447a250c78d1a1a547944b31898e133459850c58baa1b3a81ec6ab20792756282850709ea2752861c44d0965430628285070a06272a1cbc17506be1c4c17d83969f4f0e2c1868fa6a17f10f42198b2aa10f01fc2fb9086a17b04141a14b21886e2c8285dd0bb215b42b45aa50bb888242e621c8b2aa16f180c040842ca0d3036483450b58696071e10581c6a16704ac7c250afa15e417c84050b18b7a085a83cc37320f1416e0be905aa15f417c21e84330ee62caa856c42f165942a60829004a10310f421f8b549fb318c43334ce98a4206047fe4cd58d5e33a2401c50f0ba61c3c0b8843b075a335481e47f18fe2200a7dcc16d0e7e1d5c7dc4f0982da10f47844fab80ea05b421b8f098f8e0eb277bc71b02f642025e4c44d096d2a8655081188e9703ec1c0816d02321d4c3a7874b0e56021407946ef8dde042c14046cb97921b2a5e2c5810cc506de01f81b6969f179477b4ac78c063f62527c24902be0b82377c13b21520a0a365cbc5162e3da436585050a162d547d48b3c8d97021c57d90ad070e3e9c36085e50bb242bc576827505c61ab44c980d3149e1b2c36686ef0c960b1c59e878f0a3e1e647848fab158e2d3a527c81d0f2e3eac5278b4ea15f0c3452082631ad142b657d86ad16aa05ec21e9064a157050c1974bc5978a2c5c1358b170ba61b043544bc5978a2f2636085e504d6174c6b44bc5870e1b0404389db02da143c8558b551f4e0b8c2f285d917922f146b4826314820c344c98aed0166034c0918d150ea61d3c065874b01e602143958db70a2203f45a750ab93b6143c0b6843d075a1f9c3a881230166264a854c63909d5429e124820d01bd429613d9030a1471f343f441018202030c09a50a184ea3eaa84dc0d92135427e0518280a13b038c25c509b8a660e0433a8275058e42663ca8826a12b01d40398a74a07b1c4481e41c1849e06ec0e08318a12740c41274fd98102093a674c20b1fb233a419750698cea0b1a766cf811f3203da696c015018d33c61868fba99d31e643bf4cd58fd21bcc6744add8e4a154a569c1b9049609243808ad295af06e41278ad382be0b7a563c2830502) (q (ReplayFast.packedGroup 6 0x1f5c6194c7f8dbe149263cc0430b2a0f2a63bc6230e8e3e5a639c4cf164d31be0258fca98d7124461c47678aaa1d9a633c5832055318e009895498bf14e429e806d0b8e100a62bc6df0a51314e3188286988b14e429e83fd07f600342ab83c2984310ec4ba4c198a7614e46134c1385c20c5a5fcd1050dc52b361d283168e8f1d1c32847f59f763d9211fc077047d1abe7ef80bc8d2710f429b853b0a7a10cc59144a18d5e1fd485041378e3a0e5208bc17d0e3e1aac27b835f21ce3dc436440bf8a7614f42e48bc30ae602fc2508c1318322fe434586950d262eac61083bd0f621ee47bb876d188a2e640cf8117026e2d7c5668bb51faa2e745c182b906312b363dc8737159904de2c0802f026e2ea41498bad0dba3f842b285e6826f16040aa815d014618c47ec80c71fc2126c09b411797321ecc3928bc30d2a2eac2c085c918a607f45d28b9d043a08a42c98ba1175a169c2de86dd022d314e3dc873717861a4c29d853d16be080c7ea8bb5159b2b341f64c458b023fc2610c02d004e2e645af8bff83fe3e525fcc0bf183212846098bc30ae60ea43818bff0ffa1edc1de881f005a2d7c5cc8c05184a2fe40ff8bbf0d421b6c24d86649833118c2338c2f1779304e5e181cd1f2a3062250cbc3179e11f434684a08c4314ec29c86210c462ef45c6c0a508c112862b98c2117fe1ff43db8c13077902fe5e185730e062e54015847f077a1ecc39280bf179e1a6c3468bff039a021c1589057173102fe5ca8bc308fe02fc345802b0ae60ef43d9872518422ffa08bc6050bc102fe5ca802b0ae611fc1de87b30e4a1ee43a483b9017e2ffc0e68087022e2eb47f090570c622e6414c8ba8817f2e54015857308fe0ef43d987250f721d243d88f7707721a545d58b95188a02fc08b8bad1fc218c45d482991732415c0e68b8c822f2e542508116817f14dc29d80bf099e313e2638ac889432e5429d853905560a545cc8ba90c623f8c36d84a101561182622c53b0a72025c04d8099177a2ea431d8460822f160433286670db618bc3188bbf177a2ea408b809b052a0302617c53b0a7230ba620c0a31fd530f6231848908e62f3c5de8c398c5e3f22619c1330a4d30be052845a984f0edc7e14c258b0a4162610c1cd20ae30665cc81e717492e362c281a503fe07e45d28b5f173a164c01f8b6996d2169a566c7b30e4a1ec43918591159a2e342d385ed04d605cc83f4c15976a3f545ce4c13805a00ac5cc8c11972a30262c28ff0980b14e429e8c038b760fea5ffc5730a7614f48798bb51faa3dcc5ce4bf988162ee25fac6bf02220d0a5f7c191031e08025f5c7ad0b4d2f962b9869503be16a25e8c04303692f363cc832c978f112400283cc978316f42f34bb78b7a178a5d9c5bb07fd2ebe32685d30b492e7e10b855f1ed52e6e2e38400972f14942968b8f820e13ba5c6c59100820f2a3f6c5910fd92e2e16681c89707164c0db4b7f859a0a125bdc3d900960f9a314c37319d106c601690ce835f06240d781b12021112e0b7908485e70e241c382f2813b0274314844a96ef1b6c2c0866896e316ec2f34b6984be06d25b1c59319d92b761de84dd08912b362c880410b4e10e41e547ed80821fb24f7c60f0b4d1fb620f83ca8fc703b405f47c18b22169a3dac25f04e224c23b4c49d0199070e07883ec80c700b43b4402180422e6c0e180628ec31f043b0476b8396002c7ba47678abe179a3b2c2152222084a0e1c1c303f643aa031c02100c61d942ba857317e91d96641857f1809018e010806317351d6e3c8875a85db157c2ef40c982620322144c3890716028c14441c58c0a169a0adc5810db61982031ccb700c62b741f1406380c643d40ad416185da27ba0adc38b070e2a6c18b8bee80c7018c0b0815b03891bfe2449042838b1c140e2869b22010fb6020805a838b1c1434e8c2f010d056e031816102b6015c0e1ccb707c5056e2c08cb70386056c5bf87e3184a1b741148c6e838716045c587e318661b741148c7882b71ed40ad81eb0385056e0e2802d075216040c386ff02b60e2c1c6819f0eca1dac3b387230f6e1c941de90f308c61a2c33286670db6158431085650c5e072c3b184eb007a004c02483cb08020fb45c147b58f6a1b74635822918411ed66418cb718fe16043f18b7b004a1ed23f1c38b0e0a0e340248add0396158435086628f6b16442c081ed033e1d9c39285a70b52181434585b58bbe06362b2866282c30e241c385b502c22fd462087e3052632141798c6a82c316d41c58387031a2fac5668bef15ba2d8c01381611812189414b8bf1220e1b043708c0309060ef43da880121f219320b0c18d0b6a2fac5668bef07120e1c0b08bd1052a1fb20b0c581196e2fe456e8b630082009c602859102c21c1425c8b690db6300c23b83bd0f621c8c1e684ad17fe2db631780a5092a11725b4ccb717f22b745b18041004e30142c88b7116da1ec424a872317fe12b41e64acd87120e1c148828b18121fb61798bf0831b0e241c387ed159a0a4c14681c3179a16045b4837903192dc65b6846307792db61c5838d0cd215840e5800b002a03320c6c02d196e31e46378c5715ba2ddc0c683bd08c6119c334862f18e52da60168cb70dba1b6c63c8c6f18ae31dc23b83bd031a2ddc56ec1fd21d5070e0e690eb039a0e2c1c381c303ce07b45b64acd8b6a) (ReplayFast.packedGroup 6 0x39b4738507f8c1639aa83ec33700d20f1a836c33704310cce3848707050a0a0c19980a702d1416609880caa0970dc41434d719b76344c14e8d70a087164c2d3503d8b160f9a815c51d0dc54056380869aa023099c1318a18a01b18347a05003848a08027fdca1914820c244924f959f2a2c5c12a8a949f2b09a412c8a6c9ef73e0c7ca858b1ef53fae6c4840d1b093dee1168d8508263dea7e4c4131a493f0e0ff83e69f2b3e542c48f829f2b1bec3728f951b2539b63078e6c9f7f17645214f9584d63e527d1c02b091218947e84f9794860d8c50c4f959f2a0da41b1836d136640fc5574f9595b60d9c1ad89dd207e2c627c1cd23045a34c27b7c5570aaa3dba5b4c03f0f621ecc7bb872516d13dee6c5822d1b613dbe1228f6b0026085a7adc245042910ae027842a838301f40e04f0b832a41f22f7c25f0bdd30e60bc8c388367076c0d94f0789ee40f277bd0cb1b713a9e38790c49c4310e477b482b86ae20aa3aec1790eb920be875882e9beb11f464f4b47a04e2d1a3e3c17b0f8d2e8627c8ba08e8715d43a1419f8052067a6f9c57320952f962c98be480ef01dc83648ad81fe22b208ec36d02391d560bd8754834f063c0d34ba788c62e9a5c1c1e117050eb60b883ac903f0ea440f47af8e3e1eba676c0af017d32d629c8f6e996708a410e8ea6995b022465f4ca986fa04141a24b1b88ea2c6a652ccdf03c607c46704ca188fe0ef264fc57b0779326e2708400993300d40644c778d0e4272627c519189d31ae33782c698cb14547d24c618a86428c2114c4f889a311608384ea987f055c0a78134987707bc0fa90d0987309741c98fbf048106d62c981b4986b30d414c82b11e0d30d670b829b1be530c66188f0b056237d2618c29b05323882614c17d02ea26425a3cf5b13223d6c2608b46856f09d415b4c1b8b8e01b428d8400982b17ec2b547c784be01cc22087c71ff520a638f882898231754387861297f301d421c85ed08452ebe37d86e2974f11ac240847f190e30e46404ba181fa2d060b8811e963700a41588c76939f0ac414e8bec939b2c6c63589cd139e153c65449cf939a2a2c58d84ad0a9e1a4c65249cd95162c6c29b853b02aa057429c84f1174212b43eb8135139a141c27f8b40939b14dc29d8539139a13d44e74ba1963631ac5de4add805a2b725c9cced07792e06318866296cf0cc416e419f854a067a5accb5917da0aac61f4b5985320a545f94b53963e10dc59b4b43801a3dd258dca8b097f0f141ee445b88b612fc23f8481190d12fe235845b08c630e423f8c8088b7116c23185591f92160c622846b097d116e231845b006640a4622848108d612fc61c8ca1193632ea25fcc9919461024656445b88c62a2c29d853916362d0c25f8ba708b512fe25f8b8708ea153c5c844bf815e3d2c25f846b180112fe0208a8d0aea07b407583ed20061cbc39184bf07992d0e2318b43187211ec2408cb4968711ec2358ca88c9f008c3274b1b88c6405201cc0391ef5154629d853d0aa12c3e1b986e68fc7026c23587e28e8707b40cf47318e621d0a54bc53b0a7a2e047ea8b66951b164c2c88a8b8a7614f460a49ef83fa40324a3c1d503da2d9a475c5650ab2179a407c0bf17311b16362828d053e30fa362cc59052630ea310c5370a76136626c8c4f1291136626184cf128d103e7ca8b94875f0b34141418b8aea079c4f740bf881e2f0c3818b95017e2f2c2b7818b176a44145e78621075e1a6c34684d90c162e921d7d105179e2f0c0c58bb5178e2ef429d87030d361a3425684691669062e05f8bcb178e2ef45e1870702ce14ec0aa85390a7a3f545ce88eb03162f3c61983a5174a1864127860b161e09745428a7d088a2a2a0c5c53d0a763f545ce88eb0ade2f1c5de83af0c4211a40c5880f0d8a1a3432646c58a6e14e436086c50a5204c45d648eb8b2615bc5e38bbd075e118c24d8bcf0d1a18840c587f70b63203c5d7418b8b2606242b78763031616c45d08c5f17711b0e3fb87231f4113662c88bc7177a0ebc29d8463095a169447587f70e461f4c26c8762817f02fc6338bb08317062c2b78b92881f1bf46088b9517f2103a0d9c593046e0aec0d9440f972a30442078bbf17961b0c8828bce881f2e5460887070c3200d45e185370e0614e40d4840f0d3a2a3454b8c3718361a3c5a98b58952f05547dd8a970c1632ec632868f04d22c6a54bca8d0a6e14e45a884f516ad2a366598c31196a3184305868f16b5103e38381671f063fc412785570ab22d0c2078cb31862182c26ac257152d103e0b38707049e14dc29c853d07f6103c54684d509ea431a26acc9f09aa32b2546cb5104b22a32207cc29081e30d27cac0bf0fae2ec25a9c4f516a53dce30e85e49ecb123461c45cb8b961692676c7ad1fed33a63238b3e9973028c0634cab8b16405263cc6e10a55107e20f8c78993b1eb41de4c9b8812329a64bc3db17f531fe017900f0199315e2c9803f03c206d2619c1310a6e14e424d8c56985f16f410c4bc7891e30ba2a8cbe31faa2fea2a7c5370a72125c63f8c3289b315442a78bc689af136426b900699233f541f14c0d8a7614f46068fd519252d0e29d853917192c9e5a183eb164d323e01b9028813b135404e4c8d81460a1a628cf5718a132262c48c8580623dd2641c5370a762cc62678b30986714dc0aa815d0a72)))) (q (q (ReplayFast.packedGroup 6 0x10dc2f288af121a0d9c2838d8b0dc236b25e4c509075a0dac67d499b84c6266a4d9c263148502d605a8bc9136502d605980b515893dee32380b71a2d2f2605b89c8969744e47ed433381b6179489883331fb644dc06d4333a262036c2c08333214644ec8a54333a262036c2c0826b06663d6c89d8dcc866709ac30191252262036c2c091531652098c57585351476034c174913b16aa156c21983328ab719bc1c185eb1ed222bc57b8b5704ea1ab4386909918d50cce892826b22a62bac06d85812262098c51d913b16aa0ba406983830c062ca403a853502e615742ad85590df6275c05983670e962bdc26390a7168a2d2c0ab814f02be0e9419983451ef608348a64b4b8a6a17ac38084b917920f145a591470845454e06d85810e021a6c8a94a21886e28828a9d131224a180c135838f2232133c57680d322a6455681f88af02fe0d1c3655153a17614bc4ed80b306ce1d2c7e48afb16b645461b88d8aa29f015c101514d80be0382250c3830941451e3e880fd0ebd449689880db0b02451c892914b84d645068a084cf1529449606d85812262451c2c2914b04d6098c892514b861a45260dc8200a28f1c0489ec30f0d3944968688a3a9ca309948924dcda14a021a618cc350c1e30c46e6913d1ce530d661a8e6f1b960a747284a31898a28c28a2c26314813d6e1318f5aa287348410e8d46a283095c54749a584ae269289fc04b085144f614e82b11ca544ee38083130d3944e62f291378dc2436a89ac6450d8d44ce2678a3aa26309ac89780db0b021c0434d826704d6444406d9131099a44ac5815131a222133c588512f84ce25a2896c51d095144ae89385e4a2530c5c10051278a3a1512890c0dd08bd447e0ab82e0a23b034c6354faf8a0e3eba88dc71f1f5f3ebc3d74dcd9862373288bc51309d9441e10181b9062e081a7bdc0db1edf160c1f34da38166048206dc55d01b5315e2628b3296cf3e1407245958e121c1c38082e1067605a224acd811aee10346bc43d383720c5a084c1110212117a06dc49501b6065c7b08c5707a616541008b67048a053c7dd87288b2b08ac0e69085032e3bdc7b083d30ada07f46a085930b4e1fdc3fe8f770f6e095c62b822b0b2a00046d183db1b3e0ef4231847708fe36dc82c8d1487a7155c2aa8203040e09143948217061a0f4a6d3c0e305bd2f4637d8a0b86e61ba22cac59517a10486090813d0245125606d8495039e08ac7b08f6f1a81125685190111ef6369c842822904563d8462b8f6f20fa3d6c24a8fbb1b021fe488b4495848e1c24383839d02d203441718603144214d44cd86fb124a02cc3a58d151416032c24a83710866126c27590db220d42160cb822b1dee183c6d84fc982da07c26d3cf7b0b0e40442ac8557207e3da47ad822b1ec208647cc8019050e35cc14c8d150262369a7bdcc571eb608ac7b08f7b066236f414d8d729ef715642ab822b1ec208646de801905360a1c6b94f5b84d627da62bc2290456364a0f8c509075a1f1409140db9ef63f2462b81f101b63eec0a79085218a08045b3c5570aaa1c0402482451eb62d9c0e550859f76053c81c87010b1207ec34e82df200642125a4cb55132613145a450858e021a746bd8c632101400e135911881b73dec7e48c5703e2036c86290030e51036e38085890d3a07ec018872920fa036c3c5911a81b7156c2ac87010ff20b7c84280db05b51e2e13591210f15446e380869d1eb2318c888503d84d644420f8cc571f92404481c8f6d223e1c0477b8e6d03e2249451d84cf0d422902631cd830d1a35fa0ebc1f103ae38b262bcfc91ef6446c7dd814f18ae081438082070b121a74631911d04d644640dc909d149a0c0c54ac2571529318e2ab85550e121c041228c631eb5315e85182350ada40f47c690c51dee447c0f78f6f1a32315c2c98f770fee09ac2d3512584d62902891ca41060627da631c33118c6085a890c267162e0bac570511da23a360288fd0c91cb944761108d46a23740443948205048a40f48625119a232021c54f82f71295446688c830305d6254a88ccaed05d2264a88bca0313ee0ba4492511592d20c0c58b4f599eb23c743058f1aa2270c2c4b45101924a28641778a02a18b431469850cf841a0de27e4d0cf220243e47369113062634ac7e483bf1f8e429c8405113a19e43e473687011dee34ac7e485871a661a6c346911184ce2c5a883c92514863efc51d8a3702ee3c1a514c9251452132c51d50a384d6428a808c26b2021440686790f91cda404469591011dee3f242c38d331f8e1a3484051018e021a6c2c38d2b1f933f2469850f983fe3db2879c451003d0986130826904b209944f050eba14e264c59e84cb16a9439e0888344a1a3133c520426184c2286412a89e899c3014c7b54cdb99b6076c67050cfa07a32b66568d2aa18f098c514476f8b26315c3b785a6a18b088468d502b8df640aa853d0a7131e13244bf50a7899e133459b50a595aa133c4a54ce98c8a33a283ec15920fa0922365c6cb16b5428e12b826313d1427612b893a949b095c5265085a10a057c85350858e121c1c3808169214a0b823c5c267155d1d4e3c5875294d7133c547426184c2094c5354e1f87d636a270ac4cf010d384e49884cf14d11836709860f0c1a387a709ce150c16384a83fc7010d41036e06d82869cdb39b4306907e9cdb) (q (ReplayFast.packedGroup 6 0x453457d40e5808e039207cc4db04d603e42a5855b115e17e456d8f69154e1ab41c0870d0c062af429a85eb11ea2a7c0b980750cde034c3f9814b01fe3194568455b84d603e42fc8085115e44c426d854b115e3ea43328ce9099a2cfc2ec8dbc8a9717e43018b290a6a152c5758ce51695152e56a817f1f760b8c069855a81f309ac26d85f901f2152c56a81830a8e23f22a5c0f904d6136c2fc854b11fa436c28886030bfa0fec2fc826b010a44c455e8adb13722b4247ec4cd158923d66728f5a8a9717e456a40f984d6136c2fc86031336339407c854b1fb6060c2a38371016a23d406988fd099a272247ec303099a23f24e2c22b1a2923f657a8b1f0a6a453247ac4cd15c9152e18185f90c06021437d88f513ae23cc5948aeb1fde02cc1b3853501a61d2c57b8371074a05348028631205503e64cd8ce504d6136c2fc85fd0c0602148988b571fb60d1c68b90db09e214441fd88fd0706034c2a5870d01f1152e4ee8b2f16a201d40b985350a96368a07cc64501f227144e989b98bb2387a47ec9b911fa2bba68bc0b5019633a43328d1696af17e44eb8b57024702cc091499b84d6136c2fc8b4b0306266c2a384cd218d266e4cd8367136623f638688fc93c7147486d48fd8c8a03e23fcc4c3130d1f3612287f88ebf43246c044538a32114a26dc53f0bf2180c3af826b09b644448a290bb1f760e84672817f13b6264c57680d3068e05ec888852f2006021c05989e30e962d6c1b88afa8ebf23f429f852f0bf2180c04282e322c609ac26d911121762bb44c980d3010e1d7c4ed836701661d2c7e48afb16b60dc41d2814d200a18c4890475f871e455226dc71704d6458c47e853f0a5e17e430185eb0e0205ec267895312ea0e0c337843700ea130c853898714ce113c1e284b70846318406881570fa21f34278875f0dee3ed426d898aa2c7458c2fc8ce5207a458c67285f904d6133c89751638bf209ac8b1916584c624928b1c5f9099e394247ec5f9010a458c7f788fd0bf2459247ec26b11f9459613584cf109d458e8b19164a2cf09ac13388d8a2cb09ac47d516384d6133c42648db84d6099c46d516182a20c647dd4a4f832606440ca8a4ea2bf09ac4cd4e519ca245124d9c26b1365431e13590c696f72dec1ee445588aa18f2748c5151d21457604291578be6455a8adc14f096d456628b8fb4a2af179c30f5153821a085a8a6c3510e95452e0a683a4a28f141c2a151398396081289ac65b0d3544c62db85e0a24b06440ca82daa2431bec81550c583ee22aa84cc3b907c540ae3728faf8b6e178a60ac5ff18293d860c190d688a7114c6224e9188aa3112735d0e5205538b605d8d169c57151c1be4e1383720c441024db3876e0ecc2594cf1832a0edc31d856a99cb0c346788ca583721fe254cc27d068129a636f866494cf113c2594a61889e22aa0f7cca503de337a4f6c25714d127ae0be835d1f5d277e131825713d524fe17d8086915b0dcc372483b8972448425947cb80ca085a03bc8ad0f9601da41bc6430c8a2512325c64b010d2096356832a8fcf160434d47218a16192c36741e583ce073c6724107820e39ac0e78e90820f079c0ed8e2a81b707cc0ec81e51c59021606d8107010a17e4133825712621c8452347e59ec24312390c5f90e42449453747218bf21f943908a6c8fcb0da4386864501f23f144cf4721a02a160430f4107810a036c2fc810704ce106e12b8a46820f021406d85f70bf21c0420d826704ae24c45368a6914c2041c4f68a6e820f10dc03a81730df617ac1b487111b5a1764282899f1e0e150c53387e50fce041c3e4881108421b3c1f4864b09da1464531441b810a036c2fc826704ae384a1f6c51b20a503e605980b8810b095c06d80850bf217dc7e380b1887a10cc539408584ae036c4ef85f9010a02c484c893c8163095c06d85f9010a24ac4ef81cd011a3f1c49c408d8bee17e44998837107617ac0bd87170162023448240b1a07e3da44578347125e419c49f408d82f601d41b3850718c2150c3f387e90ea217a407c80b10119021612b89df01b602141f68fc70bf2426454843ed810a095c06d85f907da3f1c52543ed810a095c06d89df0bf215641f6903f1ed222bc0bf83471f760c3414191310606294c52d841b01a631ac3ca8a930bb21ab4412870d22690fb6042825701b617e489283ec8837294c13a8a5a87db0fb47e389a287db02cc0918fc71525048e1b3870d0c8a02e62ec850f0242106c367408582e6095c4ef80db099e02e409180852132021a05cc5f9207e3da4457817f068e02e486b906714bd02160b982570bee17e41b380b3010a278c05c8db3212a141c04687dd0241021605981730bee17e42f58057010a278c05c8db314ea141c090874f0f92108c1e284cb07c60efc53f41238bf242644d340b98bf2426454c40b18082048c05880b90e421cbc1f65131a07e187c86d85810b0a04c461a50998e024262892c5dd0c3d426618986a09b67196489d4dad82e6278e05989e293c3098c133825713c133ee07182e093bf036c4ef861e93db196434d49e386d607c24efc0db0bf2278c131825713bd278e06d85f90bba16042fb89e304c617e412b901513d5278e13189ed0c8a095c4f184331b6527b612b89ec9697098c51d433386e2179206dc33304d6252c89880db213a180c5a58975131e) (ReplayFast.packedGroup 6 0x38e209fc13f027a1e520a1c7a70f461e443cb8143058d345e37d861899df43143f04ce38df21a6a670c23f20d61e843c246a78e3a1a9c1ca4ca19f7605447c74b1b80463282415c57d1635096612c882a966b1f9459a4cdd8d6a445a66dc2f72239299e33f8a669967009c6fa4743804a1d0a1f6c6b507d9315e3438da6979b167c6704b5786e642a226bc53109ad074674181d11c892d460ea8e7a965f366459784130812365a5a5cd811af6104c6bb4b2d8c060ed459688da96931a4434a8efa94bf297c59c4b3594d635a257dcafb1b612a26544847d08fe37b2598c5bf07f52cbe6cf84051b512cb600d8fee963f041c58f4a2d947a28b42638922905b20b4816847f08ce386a588cb11166d2ca60248aec964b34ac2028d28890b359c0ea8d36890712146f684831bc1121624384851dc12c7e7208eed03aa3a02588cb1112fe2c6625e89869623132c62b4a6d94da2c4a320c71b1e8e184a06dc0db0c8128c651889270986247a518c4cf14612c2e2608a2c95f734ac1128d4c94d734741128f62901b418c4068a6a95ef088c69a40cf819e2eca0f2c5831f5d036e06d81e519b52bd62bd8e7290f313145924835906a21e4262887c95df026c2398ae295db16647b54ae58b262a9e0ea8b5c952718943284a899dc212046f046418c8233bc5448cdc8c832a4c3208e22952707b40e98e82951f33bc0f58cdc951307b40ea8ce2950b09143f9499b805612247e8463b8c76266a53acd2b045636c2539ca7514e52a0e20484131dad29d67188e9b0446391a539ce971da2089471d439b8e3a0e6a536cb09098e259a535c71d0c2529960758df894bf2cd426289808ab72cc4813855b12f9296e80b9153200927b605584a4904f10ec856479f8b022e023cac9ed18d50e061c0866f05d609d441387950f3e294e635814382860cb2523c5170dc527b65e6878e93d73c9424d8dfc93cf147437349dd86a20d4c4e145158a2a414a4ebc7490ffd274e2198b2893930c341d049c18556385a4decf1b0d1a3c7a4dcc71f13d5269e1e78c769347131c4ad499b8156117a4cac14d0a91262e87f827104be291a4adc95b04be0974585495b94ca09c454247b58f6a25a412e893a926724e412f898e925f24b454884c5150d24b626784c715052426052849e920b139c08948fd8b02177a47ac1ff03f60b7a3fccb4911ea1fe44c748f5899e131c5a2474b8b2e0f6202ac0170026002c0df80df00a90d7e4a1890906d625b21aecdb321990d261a4835d06be26f2384c7090df61c1c3a548db8b7e0ffa44bc6311fc5020e005800d01051fce2e082168e9f01a40b4474ba012072a2adc4c312f112ee2f985e6876f0edc87944a1860627c2229ccb31cc2087c71a412382b20d1207cc193032a235487388be811b095c07c812304fe021449e826304d6244449d808d12723f6c81c8fa7068e0b8c496892b22ae22bc1b88905125e05b44f1855b1269023613f826304d624ec49585f7126610dc046427f84ae099c498412381f209ac13f84530246457454a4453a2ba1ca213fc0f904fe0d0c12b826708a6133c4f64453948e114c82f899e88a704541b380b3224e032c5318d0b0c8e38b428686df1a210d0e12b826714d909fe13580f90bd61c044578123152a17dc13f8173010e095c4d38a7515220d9c05990950a6a10dc1a18fbb0742053c1b88a5f070203ec08c874f0f921cac21180d501a60f145438a570fc207dc25d43438bee29d421b853513be021c45789a701660d9c171830d14ae034c3a5915114bd09fe07c826b02462a547ed91370c3d048e7e38257024609ac07c8085099e2a3c44a8897149617cc2fb85f50ad60c0c539853508a6294c06988af1346292c05983670df6453452d8371074a0534802834304fe085c00680c71a15114e07c84cf04d62a3c2fb8123149602142fa85f30e0229cc29a88af134602cc1b3830304c6279c1868fbb0742053c1b882dd14b633c43a580d511562a0a091c26b01f2021437d85eb0fe6236c0918a6b0bee133c44a88971526268c5398a53204a1c347b4903f0a6a19bc2298a5b14960d1c2508a888247133c54981231495236e0428a6b099e225444b9025098e298454147f381f21fca427c2211a9d1fce2668753899e29ea26dc5c1042903e62fc80f909b6152e135912e89b717e413580f922221d4c26d854b0d950f1e009807d078d152e2fc916711b602142a582670bf21fca3a9c2670bf203e413580850ea644c44278b191f5227041b685d906fa364a427c5f904d603e488887f3899a2c0a3a9c26b01f2136c2fc86cb84ce2c422a5cfaf1cd5151e0428fae81f3151c07c84db010a09ac0bf8fbb05c640fc1a38f69115e17e430186fb0bd6213c426899312ea263c4a5899512b63fbc29a82630e1a1ab44928ce512a619bc250909b13163a444c3454781f2136c2fc826b1326263c4868fdb030640e40b68263068e0b8c4928ce512a6252c2a5837112b6156c2a3897e8ab703ec32380bb056e1d4c08c454b8bf209ac07c84db131e180c04285fd226226542a5897521b614442ec898b07f6387a2a5c99312962654322890d12fe032c3328e2c81f30e3c26d85f901f209ac5aa8fdb03060d1c2a588af0d95152e2fc84db01f209ac5aa90391fb6060c3018b2d0a6a276c1718347071e39446728aed010e1b2c06980b306e2))) (q (ReplayFast.packedGroup 6 0xdd43bd896a8f03141c0b8808d0bf2264c3018977086a17ac2eb86408ef7264430189770bf2264c21a85eb185220342fc85d713251de62548c9b09491d6607186870fc20b840dc831c8deb188c04d91088ddf265c287890e8c2b125c26fc587078512c625883d8812b00bc84a408f811e050404a44af88f611e46f643af875e263c2188972875f10bc610432f8e2603f4280844a847b01d43ac41a78d020c7416f41838a861f7c26f407d80fa242c197891d04c6069c0c1894506ce35620d3c32f123a098c03e890b1f8e25f44c185090a5a35920c1c32f123a098c03e818312fe08f44c080cb128a12bc1d78615034a068c2ac85dd0b12003c8258d7103ea07846ab8d371f3e0c3c0d34615865e24744a28199206912be197891d128a06647b69034875f0cbc48e826319890cbe0c1897f047a260418990d702a2211c424832f126a3e7c6508e43037a39cc5e085810d450cbe7e3897d00fa242c283818312fe08f44c08313074201cc12b8f091aca260c36f86e1227618620c1c07d121608f44c0832f12fa060c4a2836721ae24740cc818304d601f4485843f208e1dec2a484f11f710cbe03e832f1215094e03a8614847b094c4bf807d121608f44be832f8a0e1fbc1b38944847b094c4bf823d065e24742d18dae865f094c4bf871504d608f403e890b02da175c2f7893519ca3f6c6b485e50dba032c4a286e106e235ac6838d65053a13fc6aa86ef12f5094e7e3807d121605b411e897d04a61fa42f482c9208224d2196c4af07c50b2612b80730121094e38b9146847b3f1c21e897c84770a747244231a0ae186a0a3c08d0c3901f60bf823b1302435c48e8263115e260c11d898102fe435c48e8fbb05c60e9c4a88f6912b240fc1a3894504ea051c49a86ad03320e1c118820901ee25bc11e832d2142051409e897b0a72094c4bf85f9049a092c03e81c9075e15540d28e3684a71c3c2ea85ed087e3fd211ec8af130608ec4c0817f21ae24747dd82e3074e25447b48959207e0d1c4a28275028e24d4118820901ee25bc3ce8807047a25fc38785d51cd508f611d8981128a3da44ac817f074e254413a8fbb05c61e6c3c8906912f222bc4c190d7123a40fc1a38147126a17e4126824b02be3ccc70f4231915e260c11d898102fe435c48e83a712a23da44ac903f068e251413a86ad03320cac3ce87790bb208c20a3c6ad04a606b4105814706561bd43ce8783047908ee4578983128a08ec4a880d71ed2256211dd033115e260c41b868b0cca0c3448e82631ad5035e1a980d6828f0d5c356820b047605140a3832f21aa0b223a7c21300ca1d3a11dc35704161ab411d87810efe1e443cc90ab0591369e1878c6b8cfa1a825b3c4151b3d2cfe2dd8400962f2d9c0b44af58ace15742f34a538826181a40ac3fd165d20260cb8dc91e0a0a64708478d8ae62bd23c3c30722250c164c98305162d1cc62eb85d9167d177e2b3855d0bbd1b260c98da68d4f31dc5e68c568d2f0c44350466f8cfa0b72303c3b9104210446db42c59f0a00bc06642b58e62016a112c4ad21ed052636d86dd1b1d050e38982690baa39ec353413f8b06443a06bc2eb04ea1ab438686450f1a1e1c40e82b50d8e035c3cd82250655035e32286ad0e1a09d4175878d103a1b1c2e486c909e219bc40a86970ade1e1c15b82b50052050c09f880905721a2c3c882c519b631ac0ea85930292035c1c085eb0c0e43cc52990ff0c32263a87fc1ab032e436c8944a5394a6436c48c50f388f6142405e89d70b4d294e30c8a3a827f0bac13a813e8f1b1e343cb8a52a1db053c7dd50e78cba19542b550cd871a18043854cc7998e334414d8cbe821f144c2a2410b821e042a863c67b0d4143162b28668a093409430e43c98e460f22622cf8b029e0544824462d8c5a18bc62250c38cf63ec2856c3dd21da0f92409c43f14750ed61da85811025337601b83c28217042c00f43f9889a299c86184b50df21a0c0ab80e10ad60fe427749959f1619ec8ad46bd8a26265466e46b98d721af42b550a98bee1dc2409c5bb0ad51f663ec8812a14f157c2f147fb8fb61fea84dc04b07b9123e247900aa12b029400f502d8396158414141bf802a06fc140502b8e36150a813c17d22353f46825808d0c693f26329865918293ed61c5867d0e152e6e0368b9a9f4f19ec34e4f4d810a1872727cd33043a354a6f8cf4d039537266e482b1053637c21d7c635075d37266e4829d1c9d3d9e2fc8f8f1da33b441254f638c6a0a0a325c24b049a01f40e446438c86192a319c6370c661c2a7a3cbb31f0e3b5e03c824c9da301e410c4e9b8c5a18ac3854e9182da0db408f4e8b8b1219a255bc6b706892ad606180c52061111629d85390a7a2adc55c8445156909062f881ad04813a0e33c86770ad539ee37986c69ce740dc33b86530d3939ae2f684390c25391e33d869a90771ad435886f90d36196c32c883b07aa3ef2718c3cf216d347e680829d1a3d38b6329869a9c3f19ec25c4e1b8af60fd431287468f2b3be423b8ee083a31e540e881eb03be388a6fac59b0e1536ce31c801f206201241274da9839e078c7454da7832209426ccc1791019365e0bc8f669607099c5814af195e20d6c1a58aa495e32bc45554b0384d62c0a5a8c26704d62aba241c4831db63be42448de885db1554176475988721d623cacec116a2) (q (ReplayFast.packedGroup 6 0x100c2bb8607015a187c06481b90e510326064880b05de0ba4557476d89962d12326c60720fe1a8c0d589cd1fd23ed4799460788060804215c001001e181a0f8c0dd0c99078e317845e839f115c40a419f8ca619642b540ad88060f6c02583b31f8e078c0e6805f17de08042cf8fcb03e21a2c35190d702a205fc1d08da70d4232c4380867b0cee10ac126806d0b8e404c00f90e70ada196405680cb0a5a2d2c0e78a530c1e16b43ff876d1a1a067c69240ad82fe032c0a7814d06f60cc4056845909c220823ddc1510499183621e8ad483e30e8420181f10aef421473641f183c63f1c201861f03e215dc54a8ce51d9a446485d8e5904563c722bbc4030aee078a0f8c34706de0dc40f18fc70806187c2bb8993010e276c5aa8b5b02e602cc0f890bb079e1fe22bbc2010c3e1d7c88c81b9149a095c181893a83c7012c3dd8f331b4e187c2018fc70c0e078c8b2857722461d7a2bbc75f05fe37320f1c02f080639b47ac860d03c60a940768912880743e4018818f0096242c0fd80010806254c7ac857710922a6a2bbcf590032187c1d98c570aee22a4051859b0c1a0f640768ac70f69254e201890b03f6000400c90f90062063c30f804b0766254c4b08c571152166c1ec8ac712d33e544d187b492c3187c4a9911921f20f6c5a54953a1f2214e01888489017252c172896888070f6c01890f9121607ec4058b4b1f8e187c429895315aa100c1748da715d5254e30f84cf098a254c201808692a7369c350867b15960ba457448538c3e252c4248402901721247ac8fc70c3e3dd42c488531016243e67290029017243c62b825f1015243e043825f127a0ba452b490b8062181a429cf590d2a3d14348900c84db09b44fb485190a2380423e8e0a90a311fc2408f2a908f3e1c5974805946228b23ddc001001e0182303c04b00c115de00e8019001e1eea206cf1508d23c62064ca9f12a60bec57040679c2211e4707400190a2019c20980011a622014033860f10a215cc083802d081a0ef4231847f045227146c98607005e0322206c7b30e4a169c2c98d4080cf29d4000c06710a2104c00041b38b3619ec1ec4001900a06cc00086950d1a3a240018e92800306cc40280670c160ecc025818f0062007c4288573020e164c2d3800104421a54346847f081a375c7558bff1d4510361ed884683672014033860b020e21442b985ad00020f6c23381b3165e20842a98daa8367214440280670c16041c2b985ad000211f423b847f08c63cfc70b8c99045a3cb2000c7fd0f6e1fdc7bb80670766012c0c78031003e20144288573020e0ef42068d3d1b4a000403682371a99019e6d88d41100a183c1d9804b031e00c400f88510c3e041c1ed85730b26169c3fe87b70fee3ddc597860700da019c6a88249046e27a400081ff077a36042318467036636d42bb8d7290a30f6c6cf83db045608846a583db00960ecc0c98d250062211c00f484983521a8a423c06d165d000e0ff8002900b0f6c0e747df810a3dd20e7cdb9039e36ba201d11918ae1fe47e3911504ba0bec17e81411279073e2098d9c820f0f6c3ef8847020e201420981ce83cf0f642af8402839f073c0ed81e71c5d073e73881cf1d2919468228650908f07347b647df839a30943ef4837a02a187240cc4e10949202e5438a91098a24f2404c08522611cd62de8734900b201471481db1ccd20160f381cf1d1d1f7e3ef81e7039e34fa400c43315f91f7e68c81db1a5d1f560af824e8f7b0544127479d8866287a3cdc4cf13a51e063bd8e2703b6396a3bdc1e71b511d6e03e89608e971c0430e4735985e0854032824e80c715fc03147218e423f1c852472184de133c48946ef8bee1d2a374cce30dc9193633d84b68c930d1c32482291f05192640c8d688c831a1c67d45cb9d6e0a646f645b1901239a22bbc4e10c75154e246864089cb1cd42d443fd8b86139420043cd973603dc1fe4007895a16441d5868d08d2188c2bb8007000a0f343df87230f7a20043fb85530b9619322bbc6230b2215dc256868d08921f543e987250b611906317862d89c2117a309c29b055a0ac46f746118c220a641558f028c23382c1498df68bdf034c3ad8cda86b305b42f7411f81f60d6408f45d38aae43121a6c49714d10d261a6834913ba26ea0a0c14104d6264a28ac9cd1d3513ce29d906e82831874046851512d6050427989910bf2264c30885d30bae436c3708eee8c2317e44c98603086225da2e9c997010e13cc4c881410bf2264c2f586111326265c38783470dde3f5c2e9898d0c2620144088721130214445a74611868e17ac7eb8c65131914560a083470bf2264c301823d12ed050627989910bf2264c30189770c5a25ac32089970df617ac04683630baa184448784311fae3044406898d1016050428a87a10c9118462ea836308621842320c4f31322417c2fc85fd09e62644316896b121e264c38e86fb011a190437486e70b02178a320c36109e2144c4c680fd089518b62798fdb132113ce27989970a0a13cc4cb808d0bf2264c3018977086a17ac0bd85d30c8113ce04685f91326180c4bb84350bd613cc31685c902f61902316c781121e1dec04685f91326180c4bb85fd1f6e26341fd83eb0bae3b9a279c77b0f02243c37d885310a213c437486e70b0243947f789810c5a13cc4c6477b8f02243c046853f068e) (ReplayFast.packedGroup 6 0x6440c982710e3a05e47598e991d020c8c19282bd057e401a309c19103261dd2137c1990322064c3ba819905ee1bb413785df086e238a137c195033218e437d8193032209240ac83450e02293c0e6818f00223364675826f032a232c45c884d0c26229a376c199039a0b9c0c7819103260044479826f0bbe336467546c991ae210c26288d28c2709d402c8cf48bbf0b9c0cc82f7088210e447043f191ba0d5c45f43ef91b20d2c465436b832a064c19e833f02b21bec36442f78102180c36442e7832606440cc824902a21dd40c7854905ee147417342f7802215741e181990322064c3ba86390ad22cb4597855d0ace178a173c5df166906660cc81af8ace15742f182e6833306640d78d6083330664133888a835f0b9c0d78895085e1dcc44641af835e066c57a42e7831e064c59a41af835e0ade0c781931ab2348c13bc21d1a9106be0cc888b06b622120ccc88507de0dac44388390332226417b82e704ee06bc444827501ae336c44d878f06ea1e2442c80b3056d0fbe1b5888705ce06bc4448195031e064c44282751c9a3a7410e8eae83330664436818f032225ea0ccc36b110e06bc44483ef033222121f7c3ef039a0fc444243fd832239f21f7c1cd06d6221c0d78889110a0c640cc436b907206540c8864111220dac18784c711310dae0ca819106a743b416c43518e1e1754363419984ea0662173c1af111222141a8835306d6226a13bc88507de226c322889904ee0c4c1f8427784ee40cc42c4199832a063c17381991c950fc64368199035e22240ca818f03220c3c44382751c4a38dc0ed8e5287df09dc1b5c8af10b109de4428839022a00740c780110166031c6808193032a18fc0c789a3053608746ed41af832a064c4c98859110a06bc0598838835f06540c989930dda405c19e814d02b2057419f839f04ee226c309819102ae1be4170888710b222141b586bf112614040d74277870e00447c441af910a20cc2b48195031e157400d81910022381c7058def1b8e374c1fe86630c2a09e413b8e03062638041f783f110da00b42bf81ae8c272164442836b032a00740c780111072031c05986131b8d1bb61b8818f03261b3e57a8b348d7f044435f42518bfa094228fc1810a3e04d2366c6cf0dda1b32543c60311b529ae32d8ce294d30ec48174a578b2615d40ea85a8948315fc2b98e448d5f00ac3574a3188822b0a516c4af1bd1168633c85a08d5f1abc1de4a2188fa11a479a446588f211dc2328f368d7f06540c986bf068913a627784e90d6a14b24fdc20b1a8927e637d86e693ef19f416f49f186de3fe24f4c6f90dcd112e07e84ff06c2112a4eecaf71a3101de217807693b7148c25349bb86ce368a4d1cdbf1baa0a6c6ec499386de25ba4c6d1431aad261e17f830b010d260e70c8e0f08d63cd24bec4651c191036206847d08ce3c8a4bdc31304010d6621f835892f3126c06649758cfa0b6a4b7c10506791a5e33e869692d33e741de46e58df21b921d9c5c914d507460c681d080ef13d403b43b187620ecc1ee46118c2618424b0c2d50391256e0bf90d692a71f745d0493b82fe0dd41cf493386e2452c802490da10627e411f48a9861e0e8243bc30f0cfa0b740a783a6909315542b0902e8f033ccc563477b9e3e39bc14f8f2c8c9b193415686108c9b19346e782971b85193614a82af1ca916c636b870a88a7160442341d78db21d9a0c6c77b03ae1e02083cdc90b610006000864d10921874380869b0b0216dc1d9818d020e41fc00185e70bee17d42db819f0db61b740c988770a8a114c217887c9093428c3268849031a000402583b3158e06cc34d8e2d0b021b4436e9011074a01840a881550022433442347bd85f60ba44fd47218b6e16e4385464d84d606340838147124a29048088fc7226509b63de83a4831b2f34820901104da2f344869041009601840079023000230942cf8fcb1e6632dc0c883db1f8e369c326872118620632390c6dd0da20e8416a808d0e1519361668fd107410636875864d0ff20ecc343870b0b6e0632136cbcd20823ccc1368fc71b4e021c4548720921b2f3482088498bca0002136c84904d9242e317866884db09b455747219f8e1c8456a48a98e4209bc4fa484984e209bc4f848479fde15ac2de824c83e313240f84815816a243405d894a8f6b02347b9464d8da21b5c25446078cfa4372132c7f904ca20122bbd1350bc910ae82085e48807248c51e84cd144d07c648e84cf145506362fc808d010a44c40cf869a815b2b1c46d864c8157155c0c64001880629d430f80ab20223f1c05684031dee183c000859f13de0c3c3fc83cf04c6073a000c0010c3e041c56381cf944228ea055c3db080602b400081fd158e211c59a4001880615dc05686070002003c0258061015a187c1ed83c5085602ac4c3893b0f6a0f3c0398fc7062625d449989930be210dc0bd87171f663182055c0ad01560c4c7e3861f228102ae056861f0856256c0558317015a181c00083cf00320f6c0e781f0885702b430f842b06261ca2215c4ab0c3e205421587b4902b12ac2638f9508573f1c3fc40ab815a181c000861f015610ac186831112d110ae0568607085502ae32080ab1155181e0fe8bcc815b187c0568729102a100c10081b90c0e02b41ed8a9b16952056056880b8c3e4042326cf870495181e1ed8b4b0c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0404982b70a85024e0c781910fd217a48a78092802f01c4367801710d2092447f811f22ce096c81c832f11020c4c18688cb11f622e406b88a6823f23fc434832f119605b4038807301221cec3a8850f023d0cbe0b680710d7e23bc07e85011d221f741644249802e1b3c434816d11c6048c1a38071031e095c16487390bd21df43d4823f0416232c1b888d90492229c1c98d1d054a341a00bc0170326063c57d801b024606542b381930db21b841ff854921b61af40a6834502460d1c03881931a9a082c46088bf04d2231a00bc6cf002e216c458832f106e021c2468fc7113d12363868123068e1d74038432f916201c42b4855d0cd215147e38511113e228c12e832e802f15a400b855d0ac620ec33186690a8a123424b899507b20f7241dc195031e092461a46cf831e064c82f86ce9073156c5a38a5e826f1c3c32282fd0d8e3dc409b46f18f0a04d22e3c06d0b8e085a134c07504ce05e455f83eb01221bc4839873884ab17b413482548ec3399414e8e4c8b5b01fc00f4183887626e20b8c0fd02e2060a259c4b318ee19fc14243cb8ec20f2a2d5c7010d3915362d6854d0b55059601181648b2f165c6fa43b18762211a229c3b108a5067e1d8819e90670ec442448318762424a04ac3b1012920361d890e68d730ec435c43f987620fe2085c3b102151ebe1d890488f430ec46d9478d87622ad23c2c3b120f51e0e1d8883a8def0ec473946ed87623a0a33ac3b11f9101561d880548c9b0ec460a4613876243922f7c3b11fdd177e1d88f0a8ad70ec44da4535876240da298c3b1204914561d888308a130ec47e644d78762253a25cc3b11f79037e1d880de81c30ec4070401f8762007a258c3b10ad504663c987570231108e1358a9487030e0469943cd9f0e0f345988ed68843136404343fd9a0a0ac46a943f19a3e34ca1f7c2450fc90e061158dbc847708ec71b40b986da02e21b5c47914410d960178978869f0d1c326432f86ca0cba193c0210a290c9635a8a468483096c12043218b3612c218fc57f0f190bde33b8e2c85830ec411a807120610af63888bc8857710f46d642b78a0a2372137c0710416227207fc0ff19a9048e09182b684ab175c40641999a8a088c68e41238332048c4578255032a064c091901704de0d6c44e426f869609560ca81930246405c45f834f113d092600e8011018d052e3c2878302960b0437b4199832a064c091901703320ada11cc25700e105be11c850902dd08e643284f710cd05be28088ec82470adc0b78123032a064c1b1836d07e225bc430416f824606540c988dd02de0d2c1b088cf12de21aa0b7c0710246237412a819302de220c11c81ad117a092483888ce847301c409188dd04aa0ff20b7c0710ad206540c7855d032622c40b788cf04163a747198275053622f4754826f0cc505be038812311ba09540c98e9705760b8c09188dd00e209540ca8193067a0414435816f07261eac35f88f10a62092445e80f502462374435816f116201c41c2801d0322004442a80c701a602cc0a582391ba50aee038812311ba09540ca81930576082c46786bf067a092408288f101ea22f4435853102de22c417282bd0f560e4a15dc12311ba06540c881931cee3a7475082bb117a09bc480830910a90b9e35286ab0d5a03e215ec071070a06540c8819305ca3bfc7438ea1057a08e40a542bf8d4a1aac3568c4f118d09be0ca8191062225d2113c1950322089a124c1950322064c19f833d0df2447a091c3a102460924189855d0ad2198c137903f10b60db415b426f832a00740c78011207e031c32682b68493048c42a824912023f6c26788f884930c4c1d04227861e25d2091c2b7024601c40ca818f0322064c4c9833f067a1be40ab89dd05c2089c44181ad1179089e038822706da06b442e4227832a064c1b6835710e6264c42b419983320d3c1b3885e833322741aa885a8247048c44e83571161048e1b4834f119d01c60cc82e700e2177c21b832680e309bc0cc81950322064c31c877504921c0437d8159149e0d14038888110e621c4091886e80e3066417380710c721c045278193032209240a882271166435c41f84cf1175089e0cc82e700e2065431c86fb032606441248159068a1dd411388d9117e048c44f4227832a18e437d8193032209240ac834502a21dd486b82271c2a20f2113c195044e23ec09188cc844f0654267884d1082048e13a826b1d6501c6173817b0a5e066417b81910326048c1138271063e416c192863904921c042f58071149e0afc45a431f83320b9c091822704e206540c98eb306423a62113c31f071e0c9c30983ef00ea05ec0c881930c72092438085eb0df605640af8a4f1172089c177884c844f1c7c1bf87af204e1eac27887a1084610841e283e9097213b447488ef0cea036426b412383320b9c11381950322064c31c877504921bec09188ca864f0bdc0c881930eea238a113c17b05ee065413882272032416c19288c10d7e237c27c84f710c62d5c47243258f561e8439f827101262fe402b83c507c9089e17b834706d623040c781931c42089c1178e3485cf0b9c0cc82f711c209bc43e861311e617b429a81950322064c31c82490bbe1c0437d807102b205445278345116e23241c182bf11ae0e9486b8347109623dc45281730e2a0e0413a8e9f064e17ba15fc383032a) (q (ReplayFast.packedGroup 6 0x273454681e1007e1234235805b0e5e1cdc7bb87b9036e207c13a8c6d092e25620eec1dd053305545d541dd82c60a6404c80af04e6096c5df85370a722f0c0ee83231eca1b7c4e68c0108d614fc1e88b6507d2008c01f80eb02ca1ccc39b87450f7202f440f811517ee125c29443d197f6096c5df8f65180211ac36f8a8d192e31bc5fb85550ac200ac2b983bd0cc61ecc34587250b5207340008be883bb43e40b181dd0b1206940b189cd178607340f4828d16be0e7e1cf857317610e7e5d8829b951a2da458d428d97862dbc611803f0ae62c6c0facfc102c907a612d854f177d077614e8bce82c72eb40b18b948387002c696416382c60a6c12d8bbf0262077461981c283bb096c5df85370a7231e20e1cc370e061a6c5e187070a6e14ec65d86190c161fe20b1c25b177e30cc381869b19da2f0c38385370a762fa45fe861d0c1e1fe20aac155178633b405f82a90bd227345ce845b02c61c0c01c8c871be61ee439b81c3203a23d47b641c385c6158c0fa8b9082ab096c5df81dd1eca070c17181630a761c0c29e815503d20e7c146829f0ace30cc63a82df095a3f54638428d84b62efc0ee8f6502aa070c0f4839f054a14ec29e85f11faa2f7c2568bda83d3077c5e1415583860be417f82e30a7605547dd896283bb162c14681dd005e0b8c0e182ff05f20c04381869f03d232e21cfcc01095a15420f4c25b177e0554098839f12d507760e181e916ca07742a8825b177e162c5e38c0106020bfc171853b0e061a7c1e841e9854e07a45c841c38c66162c12d8bbf0386302c1518bf3026217a42a88bc718020a34171853b0e061a7c25686910c9e2d940788988838718cc2c5828d04b62efc2f482e30e060a9c14f8c0d18fa04c434f855d08c61264643857f005a0ef43dc873703862e44327c02f1971157629b853b10710a36146855d18a918ce2f489cc8be32f541528be28bd30b8c381816303560b7c0aa86a10fe9162e2c58c0b05522f4a2c5c2a5054e2f822b3c2e304b62efc7ab8c330d8a2fb41458bf2870b0a7437f41f583ea008c02d864f0709158e6348be101d22e42013c5630056009c5b0456397b2008c5be455d854e2fb2146c291051a302a29fc4ad0a222e24878452f805e031a28ccbdb0532311a203c4070b5114462568fa0865f14e429d8323184e0cbc5ef45018afa0a6c54944b38c4618946008c1917d9124e14e8e1a891b03ac5bc440783b607545f4440383b607845b7423f847e2c721f4c1ab128e07845b243b380522a9a1d6cc4d095a311a1c2c03f15150dd63b381c8865f32bc1588c0086470c8c5f08bd305362f5a191c9cf18aa0a6460542e78aca15642f1425b84b62ee42038bba84b7301412d42c98a6e14f407583ae857f160c2f142b7807e0104545426f947e191451e42698ae215d4605425d99023064621425b979610545dd424989ea3f3a120c00d1fa508fe21b8439166d08e629f8826844f089c49a84cf14fd089e26484cb127907c620181f11456132c493420b870e18ca0e3c1c712ee130c4b841c7898a31ca0d7c58b1fe106b604d84730891063e2bf802d08e219420b7c493191d052e25980dd0969048621e811e81f33acc778829b1c8103d668e8d55053635aa00bc1af0ee6005a00dc17b0121005e00b801b024210cc7e388d0803703d400b855d0036159c00883ff0242417c7d48af507862cba07ac07104ba03e407a8017003a00442198845018e02cc68340f981f2005a090c433087a238207ac0f5002d03e6219886281eb10cc45040bb8fa21d040484017802e18140d740939bda376c14d8dc0802f01c4039814b0126005c0918347017603d407c81ad10c103e60bd8123068e01c40e38257059217a43f487a9075a416c46e88bf0d6e03e207ac123068e238446488d70d7e09a447640bb8296024c00b812300e202ec46488670d7e0dc40b682c911da23e439d80fd02de1d4474840bb812601c40a58123068e063c0c9817b0176217c12b86bf06e2219443583b31e0d02ee0bd8071038e095c16487390e7617a43e487510fd20eb410588c1119e231c486906b04de0fa428386b502460d1c5a0812101ea02ec27685171185082e09186bf06e223c20e3c17b02460d1c03889530591052e11c8071032627ea049c017024601c411c809306de0dd40a588cf11ca23e4105890c8297048c049836f0472005c0388347032a06440a588e111922294105823f0efe1e644128275116e190411388e71096131c47b414b82460dbc0a58241118a071c15f88c309962102120c12306de052c2b4801d0036159c25581c70d4a1aac46383ff20a62e3c28c845c838f05ec091834720c9052e0bd8123068e419a049c239002e048c03880930296071c47c88e106e623241058ce1047e0fa43bf83ed0f3242d447641c780e201cc0918347035b1c7c55f414b82460d1c03888d111ba0dcc45f820b19c208fc1f4877f07da1e640e388d48127024c0a581ad116606440ca86410d9106b60918347023d052e091834700e2235c389875c8127048c1a380710126235c47087131b2e1eac3d1873f0efa1f3c120805710fa063c0c882028127048c1a38093023f141480c409382f6234404988bf0d7e235486c87e90bd2420a049c0710be20b9c388817b0a5e01cc1c281950322064c0498875035a090473a8e790646052a049c71102f6) (ReplayFast.packedGroup 6 0x7840fa403f8e6e059201ec02b00062dd45c38be513ae1f8a016c0030a6e14ec01f81cd178602fc5468041005615cc016846309b22e4a016c25b177e00b47b2803f039a02fc0fc8b9d0082025c5e181670e0e093c0018539007a2e1c23984451582292411b8b6b18be0fac5c2403d8ae60a6a016c03f039a02fc0fc8b9d0082025c5e18573151a02f40168c3d007900b65c8848901362e442b98003005a18941c28c83133502f601f81cd017e07e45ce8041012e2f0c2b983b9151a33b40018463007a2e4425284430d1a3e8c016409b8c46026c2b9802b00060ef4571899b0f621f4c26381ac812f0ee4146404180722ec201fcbc3017e33b47ee80410ae6009c5d3803f077901065e180030a6e14ec3818b7d09b203ac04389130d3607844e6403f8f5a3f7429d853d007e32445ce403f800618845e18a8d08063fda004c0030a6e14ec21040038532002401f80030e061a6c5ce81f906320b3414a403f8a7214ec0aa803f182e309c0048ced000614dc38180bd094a1a6c41c403f8012025c01c800919da076401f8b950006055429b853b0e0601045e1869b10720594252873708861ee440f825c812f02f40208096817b00e40044097801200e414c800919da000c0aa853b0e0614e45af8bcf175207fc6138bc30d36129434681db145501060048ced0006055429d853900823154613901a808300246768b9502aa11d4244825c807b076c0ee402d8a7614e45b98c27170d00260018097001200b4020803d017a302c5b2855117a6008c0758bc3151a09a40f0868d200101060168009012e000c02080bd812e00b40c3802500062f0c5ca8a8d04d207b415b80eb00b61cdc3ff80bd038a0b22020cc0b17f62d942a88bd31f96163c5e1826903c21a3427282b8805b2e6404b800902c6096c5df90590932118c001804117222df40f3857d005a3272020c0970012000c29b853b0e062f0c34d81ed15161064402400985262ef404b822f001201040b8418780062e441588b6082e3000c12d8bbf0a6e14ec3818bc30d36089441c8b9116fa0ac424c8b60817b074c5ee4041878a4262004c22f02c6096c5df87230f62002482c834108c606c2004c7bf0fb61c9c3e18749095a08bc0c383ab012e000c12d85370a7614f41b28be11722026c23580eb004602f402080090892111c4c2897109a60fcc31384370e2e05c21b2c2b117290d060b1825b177e416424c8bb0845f0a4c001816304b62efc60584b3180212b4234834117ee08bc3df87270892026c5e9849920b108be04b8b65052608bc6004341812e2d941498c010006302c65987b10e4608be1128bc283cf2a5c5e1868d14ad025e0f3822f172a0a4c001816302aa096c5df8131005e41640638cb908c6126404b8c5517da313462186230afa2b720f3c29302c6055412d8bbf0a7614e429e8341026200bc82c80c71972070c24c801918860eb40f38c49080a312a1a0c22f1729074e00181d2845f000c381869b0e0e18740e985370a7a0ebc84084c70d25074e65382b117f9000e0b1825b177e3d9436f822f03a607a414a8bc3139a2a340018c0117ee11cc0158573077a1ec43dc87b30e461cdc392851117f60ae4637855506810ae61f48b65056e0592001c29902c6096c5df86df052a2f0c54689cd0c6207a41178c330006225c74580270d16118c15c8b7d16de15cc0ed8b9285732f0c0f0839f0519074e0e982b9139a2f0c0ea857502c6096c5df86df1866055424b85870cd218c41978b7283a708bc5e189cd057215d45d88b5f01d62c6c7e081d28647206c0e942b985722ec40b1825b177e2f0c4e681d50aea2a3436f8c331eca05541a684970b0e0f6c34586690b5218c43fb8c4d0a321c8c28842b9877227345e18575045e00a40b1825b177e1b7c7b28ba7077a1ec43d987230e4a295c3458295170215546378bbd0a222ed214ac155175108be0b1825b177e30cc5ca416382aa096c5df8295045e058c15c82ab172a0d940518ba885730ae40b18c7b0456307a15cc163052a103c1558bac82c70a541178bc3151a27340b1829302aa096c5df8bed1802203c23582b9092e2fdc0158573077a1ec43d987230e4a14445fd8c6f0aaa0c8c60386db06832e0434584068647058c14a825b177e0ae424b8bf708262ff215cc163052a08bc0aa8bed0c62203c14989cd1786096c5df8b7703d2301c2b78c0108d62a345fb82b900560ef463787b30aaa1c947ec8bfd0d1618242d242b998022fec6038bf70a2215e40158968845f2d7c5e18295139a07840b1815504b62efc191822f17da203c31880af16ee0cbc2b78c06845f0c8c5e18295139a078454681550aea0cbc0578bad081e0d042d487f71eee2e0c15c822f18a10d0629b853b0ab50cbe5e182b7151a14dc29d8b9502ca156c272432397860a544e681e1056e058c12d8bbf08c6126c24b8b9502ca1cdc3dc881f17ee0aac6364295979e0a545d641d3804a00fc0e9805a852b058c1568b988527096c5df84431eca2f1c197416382aa096c5df816305263d9460c8c548527058c14c8bc3017e2a345e780030b1227340d281cd174a2d7c5de81e9176215cc23981dd96d2207a0dbc54f16f9058e05f82af1759057600781a882ab055414a8293101d0556139815504b62efc37e815d02c60a740ee8c5916b20d0463e8f65000631d45bc80231786))) (q (ReplayFast.packedGroup 6 0x12b225fc26704ae29bc1b6899e897b35d41168d80896705242f044ad9aea087c6a340c984d60322246ca6519ed11ce65883e288e33fac6c9445b83f23dac5cf85551685112601c83e6888f00543d044459f5e092a221c6f90d3900fe01f836306c2272a20fc3671eb500fe583836d137d001623f80eb16361abc3dc8005007d101e5188ac484571c04042808d0b6e44c40cf869c830f19f434d402d871a107a004c02d080e061c0048f830b7a08ac1f34009805a3e0c20385bd030e08ac6928009005a101c7c181871a560f6c6928443158e10147c38d28888700046978d2b0c1e048c12182450b3e06e40fe9041071a107c69086a32231107e0ec84528457160c114d0410bc500b61158229005a364a0f9c26b03e5106602783e2881f3c4c1588df8858b160c2f3402d830e41040164277858a3cb20a4c6ed02c900b611482770b7a061c6c5802d057e3612016c02d158e10147c38d88805b16f41c68245081e101420885e505ce36246c781490d8207bc1d0806d1f32326c6ca82d51266363401682b10cd6342a207c5bd080a10442f28d891b1e05245cd806d1936365428b8d8d08e22c0a13bc22904ed069e0d3831a8317076425841878316061c7c144079a46087c68d41f383e615cc2034187830e062c65641b58aaa072a0c3c1b50886062c0c3821f1a3642c42de8019042a090420c83130f6906d64f087290886087c0c581b50406346c85885bd002601a42078214836b27840c381fd039a110c10f818b1a5e346c6958d190b8e34a45928d2507b6349c021841f0f861cb412b81b48887062c691441986260c340468387038a24ca203c2570edd062e0c38443045209dc6c58d910b8e362420c81fd1a76164c203818a888708ac11482771b26362c858824108330224665440f881e1872203c7f70e46107c6c383db080a36121f4c2a91cc9061e1d0840708863e0c2de81871cc610641f444438742101c115818707d236446c985bd083310642214407888a061c1f58e63040e080402e83a1030e11145f8840707d511160c38276880f0fa420384438d2a0d0a20dd07f0c39101e7f4869707eb05a40e54187843e08a468d86490b7a085485880692216048c1f583f50832023420386b70bba08040c381690961106609184138d421a8c2c086ec881f048c37d80850a622a643844407874219242de83e9072208a48868d2f0d1e34cc201c5810bcd0fd61d0872887e70a8420d43eb874227821f4cd75045234821b2c0a3003d08ee1b2823a87a3011489f43b98b0e124448543ad854a0aa4724439f9c923d7477e438594ea35821b2c2b10b950d068648ec2865f37ec24e8f1e8647038425a42c9803220c2162c2b11c0907160e2828485732b44567843515710ade15582ad1bd90ad67988a831dce101476f429b99520cfa14cc6110ec2371a14ac58307610a4e19881f680a3014402680bc851b12241fa8fdf193d09a6017816284bb1adc1b886e684b703840628c3e84731b642f3423780d202f2105c67d227904160bf810506de04ca001c003041508be0018596844b000c7b141f580061c820f7c0030b6107a60018b1683cf000c3a741df800643320eec003058907660018e9a83ab000c6f841d380063ed20e2c0030c6906de00190b2835b000c2b5418f800625320c3c003155105c6001902082d3000c8044167800620ba0b2c0030a11058e0018f8882ab000c7c240bf80061c2a05ec00302d1026e1718c3b03de2a3a04bc967097a258a01ec03d012e289c2628a24812f132c585403d923a247c25e8922804f1bb434f40259a7607ec6654003807a000c2028bb9007a000c2098c05179500261dc83dc8007025c6458bc3151600f42b98009004e000c5fe80bf004a30b4076800103fe3172001c03d000607540314097807a0ee425f4027807a0ee412d8bbf004e119c7b28ca28083132c564403d8012096c5df853b0e0614e429e803d00820f6c019809b180640a42458bc30d36025c6538c8b192a328c34684ad164d025e01e87030d362f0c29b853d0d26025c34690be812f096c5df8041001200cc04d902909160f6c01e80971925001e2b88006813700f4381869b00062f0c04d90fb194d026e01e87030d361c1c30b8bc30a6e14f404d860919761a3411c90b8813700f4381869b0e0e185c29b853b0ff1025e2568cae80b7110450f4041807a1c0c34d803d190e000c87d8bc2807b07a45d8402d8c46063a012c00304b62efc5778ca31eca3064653802d189500265af80250011009e12d8bbf174e009c6438be108ce2f1c6574027974e096c5df847d08d22f645e38c80804b1a2c013800304b62efc3818bc30d362a344e68f6507d20094600880f01d611ac01e4025804a2d7201ec25b177e3d945e18003128a00f424b8bf71802203c2b98aee807b000c5e189cd06461d0a016c57b0709009e013853b0a6e000c26c40278e0600b4013869f0006021a013cbc304b62efc7b2802d0006273405f8ced007a010424b8c5b004e2df464080ed0fc6077c15b82b4808300b405f8ced007a096c5df80410a9e316a020c02d19da02fc01e804104b62efc7b2805b1956320202dc9cd03c202fc07482b70046016c399874500061f8a020c02d017e33b401e825b036e2efa01ec9cd04b62efc7b28041007a15cc0f0832e8083273412d8bbf1eca118c01e82b7103e) (q (ReplayFast.packedGroup 6 0x2fc00f868901ba12d41e783af14e9052633282310701042e35c810b09d901f603e80cb04d904060808201037200b4064875e820307a45a8854b029207f4016800900be0fbc080813104da02dc5818fa9066610f453a4101846a01c47d2833309962c0c1fe824f1062054408043fd846a01c430085fd07e7203480a43ef8fca08d4038800906fa0ddc107833907d6405434d824f0dda05442c683bf1f162c0c265833287d708d4038869903be067a12dc5c3017d07a6016903d1dee07a434a875e83d302340a481fd049e002483e903d046a01c42a581e9099a133c58183330f1a147a0f4c1490a9602340fe824f02a240f400484cd099e2c0c7158332829300b41018207037a06e40dd8f8d0fca0fbc12191070a961f9411a8071071a00240a480eb04da0494098812b1f4a02f40f483330cf6132c581825b226a433a0a4c7e5046a01c41c6800906fa0ddc35b820f017e099c0a4901f0b1a0efc075905904d90cce13586ca864f083c1bd427f810e25142678ac282831a34075814084db271468042678d3202fa03cc019185d00b611a807100f200b418990d7040203a43518151035606f41938452805b01e4133802d07b6160c004826d0bca09fc36e901484db06f40dc89ef04da03244c6427f846a01c41c6824b0bca16842de814880f3099c0168583001202342f2827f19ca0dc48018321037a27bc03c43218e6a092a13fc08d001200b42c185e50db20e3405f86dd04ce40f415c823500e207f418b824b0d0a1a04083c5bd096101e65db898c805b099c01680790012179436e86a280f300242f286dd001207f418985e50dc2017c11a8071020e01e42549015093e029441841078a8e092a03cc54b001217943709015020e1cd41b980ca805b099c02f823500e200240468079040206f40dc827f20062634121802d1b060c842f286e106e222bc6178019018e12a2190c231115e01f40658d088573318c34a86911b7509fe046823500e240f43c5898d048600b46314079811a099c00481fd04961cd4199808d04ce07f412580090e6a0cc4127807902be08d4038805f1062017481e854b062e2d4417086811fc209fc7bd8b031f3612a213fc009012a09fc24f80c30dc20df213fc00901960dcc2f2426787ce160c10181bb037a002413385e50dba09b480a827e851f08741fe427f81ee08d4038838d02ca06cc1f2426d846a01c41c685bd048a12ca133c2030372081c1c68009011a179436c86e10dba099c07b824d02b2054418b8371044a3d1c27687770a9209b40448cc684db0ae41358ad51e7a2af2133c583176d08c6118826704d62cf2133c26b19d22b12118c643046209ac5ad42318c8e190c1358ada820f2d4400484a9160602dc4168293020e11f423b8e1c80fb09ac05a881500f908b636c80be84570214127421f845a1a543488f2e81831d1c06041058bce1ac42584025815a2cba004c009004a3f740d28f6d0b0a0412012c231043e08ac7fc80250012081401887291eea161430f4231843e08ac7fc80250012048c102823100623d2425e8f750aae02140ce828e8463048c133824f1f1e03a2116cf130d1a3c3a115c21f004a00240ff8039020a16147ba800d045a1614133824f1f1e3eba114c32107c5087e11483a1001200e4012831303fe0234082821f0b0a3dd4006826d216104160128104845300940048123007208a401881ff1eea155c2c280851e9212f4147819d0e52171c1f9419d849e20c40af8065033a0862114c009007200941148105845608a40048039004a2b1c7a48f87020908a60048039004a16147ba800d045208b6858821f843e332c69d8d9103e6361210fc21f1a6a353c66181f31a9508a60048585004a048c114877505ce1452114c0090b0a08a2115cf490b8e0416238822d199e36e46a081f31b3d03a6300822a804b0094118800901d23d240d181a5001a00d42ab8219020a202a074c00920ae0096118800903f207ec7fc80251e9212f420f87290b8e00e422d827f07d63fac074445b9fe2021430c441f801207e401284bd1e9208c47fc81b9048a0a3a074ce0901d233fa1f5c22d1a2a03a4667402587d6002411881f91ff200921f5c231037a410409180090b0a099c17383b084cf05640a88c09026508c600482670462428c1f590571e92186422d80130fe508c61338009095a107c2fc8230883f457c20f83a0897f1614870441f8012415c7a4841f1366068c0d2800b001a15542ab8b8b1266086220fc41f0012068c0d28f5b001615542c481c9115239443228d94895b099c808861f0012099c82b435f8b3a2582133c00903f20e841338f4906be171c00481f90072048c39483f3872212fc23843918c32021404685310ca616aa1afc00903f20e841338f49048a06e400481f9097a0a3e30c80c884cf00240fc83a104ce00960048c090b0a3dd400690b103f212b414781ab004a342c074827e851f087c1c883f31a09099e269835f09b217e40dc81bd001230242c281ab0042048c0128d0b01d2099c27285e684cf00246048d0b0b0a3dd40078565050a35bc14782671285136600481f91ae90d7e26985f9037206f40048585181207ec0fc81ab0042048c10f84d907220d7c2ed84e582922a6a1afc5e70b7a341466180e906bd13660048585095a08a62de822889a700242c281f909a606e406444d3976e) (ReplayFast.packedGroup 6 0x84c10a800d0aae3dd2042c009020202141b880252146080c0e181bf205907a610e8328819309ac10740b7804a428c0808085044200241b88387062602342118225038600e40fc81f3016e3fc48828557019208540f441f380121b842c28c090bc6344468685bb0816343a0e1c02521460404042800906e2090c1c38203046a1d9436e86d902d2072c0e1828f07e1021601290a303e6081c01c808483e70094132800906f6179412190a302020e1c1ce831304220234211803903f207cc32280c884cb09ac26a40b5816a20544bf41e98d1a07a2131c26b2139090e1358a4c847333bc7ea41b59fe2070c0da422184d6088211ac02504061d943f2420d840a05a410642318626009a04fc0351fe2310406385570032027c050821702ce0d12110ca4d213a02cc4d2421182020e1c012800904061f9419b833901d1083e12b8a54841b081c10285850ed507ce0ec8fe283d3213c6dc41c9861a081a026c0090db20132080c0250e5103a60b481d4810b11cc102404d8356008416a8311011a02fa012d041046207a4012808d01d20c3c0e44025809a00947b681010fca07cc04241e98202013401285e51eda1f92026d041009a090c0f4832703e704041c680090db21b74105808d0496093405f815105aa3eea0f4c02519e604042f287e48347176c2ee86d90343050405f41678df20cd416e40858012068436c81a2809b0404012800902ce02143f281c90bf21dd472181a3009a1b641ba41c98202009404287e50012068436c86dd202a068e1c6824b049a01340f94085834a068c2aa80850016072412541a185da20243254167804a04040b3808d22c209320b3c101004a002480887751c8601340e485550abe059c10882391f3d059e01288170636040480887751c8601340e48555034a2632080c025066609940f4800902020b240468167011a18640048e5100c20034017803104da06841b788af1eb608644d980ab0c8a0e020d0c1a1053a457a0d0c26304410406004802506660404132836f034217f41208218834300941998001041a059e00981a0820300941998f6d004a0ccc000826503d200241a68f9f00fa0ff4080837b14d6059c1e3820d80c200cc1ee4101846a01c41c6820f041a0ce40d08167017e01842d086ed006604021a6c1e9004a0d32164c87704160e9c164833102fe1b541bd434d811a186480183190ebd0cce0f48327804a33cc7c6808914e90b261d3830f0f9a074a14ec0b31eb5099611881e90c3d09162eb8fbe81d3180407441e9804a0e3400485bd08561b641218371185e004c00c81e905ce2edc8258085017e1cd40f9835f10ee1a1c81c826484874104118c025202108ae4898e1513e908861358924842317e411a8071071a1bb405f41e9846a01c41c685f90bba07a47b341f382d207220f4c0bf02d205040e4414b8276052a0ddc089197e087466141b78b721aec25841a18016111a0c5c4f30d0612c204bc09715fe2c04262875a812f025c26584c11611009682080248313160c5e0402d9d4a08847944025805a00e401283e7006207ec3ef824a81d308d4038808d0bfa067c2d540c99a8636846dd81f319a100960128ce501d200b4004803903160684102803104223dd406481510ada162419890d7039a400c6c18d391ada35dc6bf8d810312164c31283a90c16169c3fb85cf0ec5068601681fb0891013e1c6822f009d067626887fb0a99062e01690f9089102de05b8d0282931ae422a4025805a03a40c5802500120dcc7cc8039165d032611a80711eea155c04282c9043102de65e8d0d03e6344a012c0b700120de4106802d01d200e401240b780120de419b820f0316152c5a8802d046a01c40fc81bd037206ec12180c9033a00d40d08d09096202dc581851f029219540f4419d841a00241988b51046a01c41c68f75003e16240db822b1b05062e016803900120ddc1be8331041e0ce40ce800b006206840c58205158e08c418b83eb053908c611a80711c26050404687d505c1062e016819d034200241bb820f046a01c41c681bd048a062c118419d805a00241bb820f066208d40388f750b120214118832703fe06740f44327805a3dd404285890462093c11a80711062005456385550072081414e83170eb2106214ec69b03660f8a118c02d03f206e40f4422b9a120a746b64211806207ec1158f7483d31a8c81e878b18c505262a5903d099e0cca074c149005a161411a807100123dd400681e9042203a43dd8fba842307e4189808d049507a625f8371185d070668480eb1991058e23f848108f63ce20a4c02d001230242c2823500e20e347ba800f029207040748ad3049a05640a881631f3604d20e0c149005a16140fc844482c70ddc1be81c5156d05260168585176d0506342868109610406406858c805b050410081bd020200b411a807100121f940a4895b00fa1a8c32d8327101905260a0802d0ebe243c0804141805a04040048313028207f45638ef7073a29d47c583af2102183c3cd414182020c4c04681c100120e74016823500e23bdc7c68163115e05247d483e707821e140f4826d026a050424b838083d312741c0868d210229d20b1c203005a1f941218f8d1dee06f40808313011a0704004839d19ca08d4038838d00fa0f9c1df83c102c609b40a080eb07020764248834d0cc612c486d84b90422)))) (q (q (ReplayFast.packedGroup 6 0x30bc0cc43b18aaa429a1d4c00f201d0e9e5db81988673000c83a418f867204940c7439f829e04ca14ac01705290e061c0839e873b0d8455f4255886209521ccc01707610a36001873c84af0d6c12b40b78bea02da015c02b05190e5e001844a872b18e4418437d8912124a1bdc00314e50de60018c1086ef13842458557080200642ac845e86eb017c02e8017003d0d7e001839886a717742ed8017096100860d58020868b16ec3bc432988ea1bd20a1c363028509c61b98ffc846309c46cc41a78e96187c6128241002e0ca41a983db0066160c1e1806106ba011c843804904620d147e381a70f5d08c63a580170d3619541184355811a0572194c74b0c3e3094120801706a600cc20d8061008e011402482df1f1e07441aa903906510d5640b89e11aad0d4e120861d0bee236c1a6c00302b90d262c983b2868b201458f8343886610f485f8973098e2c8a19cc52f0142063a0aec15d1ac10aae15582ad1bfd058e0018d0680fb11dc03e406782c6019a03ec47d00f90b667708e3d056237820c8c2dd224a037a089c11303220b6219bcd69209e358203bc96512ae259c498807712bd0cd61818b0486670bf417d8980864b0c944ec850b138d0ca640281f106ba12dc1eb83b6864f02a405e43258a1a143c59d431b940228fc4fa8a3d01ae2822070c0e1096d070641986190be60702183c5dd0a6a12e427942f38c3a187c2fa85ab0dee1b7409142ed861224fa11dc8eb0f5d062e0c580be815f02bc11d42c9915e0c5a159c6ed226903ce37680f30da202fa14ec37d1d710a6e35a80be851f1c641ca416980160f62010c02102d109b638986c71ee20e5a085c3d507ae042a135c15700de037a134c1f313560d8c4db426586aa26aa131c5810cc1095e1a583611351090e1c580df003e02f405482e08387160417981c284733c1c50a409f813e285a11aca331252131451f41c38386099a118c74b0fce1eba04dc09b19bd088e00990b081bb261c06e82f9060225aa06ec223010d032606e80c88453288c79e8a3884470c2c1838942844317e4594421d890a347210dc3d7003d08462e28214841f244c48c82fd124d08361a4836106da0d54579420b9bbe0ac476941f98006303c1118be683e70d6c1b38369138507a60018d60833307a4001819883d3000c6ac41d78006355a0e4c0030c9235620e1c6d90b72179a0e0c19f202906ee2ee87ae836b000c5d141a5835600840e581d707e905766ad84051abd04f60158dc08227050416e406980d241b2069c14105c1032622884b4813f24642628a12810b24e44968a90810728243568a3e80fb058c70e404d83ea178a012c5d51e0d002681d869d0cfa072a001c025009a000c30f90a28007013430f800301060094394831310a600240128729010a0dc4041831312b6013410087e500fa181c3b240858106000c01287290626256c131804d0012090c1bd885300121f943af833105d221dc0644083809a009404680830c32428a041c08d009a186c0418003009a0094004872904c6108c45783710486088418180d3061a34243af864f03f60d4a041c08d0c3a000c026802504ca098c211808304861914181875f1912360a041c003004a1ca41c3842304ca013400490f9061a0e74064824301ae191404f836f04422cd41c0826d01561f2c134404d802e009400480850dba020c85185dd0bb603cc0128009010a020c4f0837101ce000c61286dd0099020e00480850dba000c012805d0106044c189820b21161a7410086790395044e0418009010a1b7400b80250e5217742ed80f38dda1a6a041c00300ba002404286d90dba005c012808d01e6044c1c38371017e422c073820102d2072c34085350106108a079c08d001202141718113115e0dc4186861d01a7000c02b802500120d1c13184230486088406480d3013e09d466d87930f1e1d343c4879901e60acc09e81e882270234012861d0e5104062c085b4810b02142f2402d83b22f12001c02d0006187a05bc5f307e5000e01680b70bb60094004800313c20dc410a85dd034a06ec3bb404d809a277a041ce4f02021a3c4c6404d82021a347274003805a01341c38017004a002405b86dd0db217742ed8231011a02fc0a0820d005a013400b80b70bb6177400486dd046202341c383710db202fc01288af0dc21dcc1ce815d040600e47ba800b001a003c0418229176602f408984e7000614d42cd83e282bb176c2ee8387017e05040b480e90a6a072c0018013002a2ecc48240b7810a00b2026c449040606ac0108207002e00b40128009016e1b7436c85dd0bb601340b484b10396004c8588e4f05ee0d0c34681019a5e08746a740b7840e080c00b802500120de43b383e70b0606242f381b70aca0a6c5bf82cd0435021630e8f4d097500b60128009020202140bf836f115e179405b83a72146090c1328423061a072432281bf04c60c0c01691050381031e11c83e2816f040404288af00120dbc01290a304860324132895b0846035c04fc26b04ae2972042c101004a002404290a304860c340e4809f0442098c05b8303084621dc105863102ba412a05bc0391a12302401a8ff1220a031c06584950aae00641928400813f040404280252146072418680090bca0dec13285d90442027c68a4085804a428c121822104c603241748085016e34240da8204837f) (q (ReplayFast.packedGroup 6 0x8d41b4803d0cba1a8433b80170c7e0364077c92302f629a438885c90a0a10f42a18f910d9903660c786a30816431c11a80d90bb2360206cc18f0d46431c01e80170d4219e433b8003076a3fb404fc49b093a0bd2040c18f0d46102c31f8117013e0914040409f813e248c492891912520d6c1af87a50f5220444038ea70a820de204fc2bd01de0bec04f8a19142e28744d384cb06d217545078a11086a2ac411c408180061a8c205863f1b4e431c3508401106a0ba411a891f0cda1bb44918925122a0da4387853301b210ec1c1825b13e2245c356827504b21fc41a889110bda208c40e891b0f221e5c04082cb065606ac1048250822f1a8c0c78117048b1974863803c822f1a8c31f818f04f2045c2118922822f09e400186a30c7e3fa40c78083098a09145148a191f2e290c5178117146e313c14e42458d4618fc0c7840f0cf610bc122817f80063b0a041c0030c7e28ec50b8a3f0baa0d6c0ba839b04da1e9404186ab102228d4753811109e205fc1f342798d4618fc87a907f031e369c86382350bca09e44918925122a247c21d85d504b627c4112891704ea3c0213cc6a3218e063c01e85e5046a118c6d38279098a28bc2ea82ff19fa03ac6fe8f5716da12747808f211e2e43c426e881e84f31a8c84690c7031e00f435085e5106a1bb42d7823508c6369c1c7887b10fe101451d85d505fe33f472e80eb0aea37f47ab849d1e020f8c78b82791e66207c5b18e8c85ff179479342bd857a0bfa174c2e9140213144ff4423924a050e48c81431251103e04f81430469063e20786a28287000c7d687a510220d8c0a185411d4d00b61c385f90c32063c016440fa11a026a205c6a10cb619ec01e437986d2102c1bc4405880a285a205c6f306a110166d38a008803100417490d28803280c2ea8a0687fb103c72b43f3854e38ea053c0a7050d0fc67a78eb880fb38644c1847b12f9019e03e806687df0ab44e0427784ee39821a7c82114a60d3a1e8c43f13a50f2621e8800869f2d9c6cd43498d1a0d2214cc34f05310ee6599897f098e2cf21d6c6d103410ea64b184c312d50e7e0ab839e83d712a40f584a4868b08741a0c1cf010d0c9e1e88dc0814f029c193433180c638e2015cddf1d8e3b4c0158eae861f3b640318e408617131453b42ff922a0b9448c42f59afa35dc2058d78857f0c2c17a42bd85fe1ef2130c3f11621096e26282bd1205090664d85650c5908a67ed831c843b0eb471c8ddd05623b120f5c4e308c1074612d8400834f261c1748a04831b356c6b284171ad104fe59a8331039101862c883c90f61013636d85e4808b0c7406e8d568003000c6b08229034e01340008fdd00660184022410fa1a22492030c24100c201240c680ad07f240e41304045800200cc7ee804d0452069c1208061009207441fc9039008a0d0409f810f167d05fe1dc84ea808f16ec15f404580023f7402683db0066018402481d1008a011c0d380dd080a41fc4fb842d08720fba000c1a702fe07ac00090b7214507ae1208017009a08a40d38d57066e359c61285bb167e34740f583f92072114c06e854508560d14225856116ed063e36e83a082ff08a41208bb300060cda026c17f009a00cc1ed8fdd0452005c120806107e601140c7404d82fe01341878fc70452069c1208f6d07f20fcc21190e907ba000410e418f885a063c26f9014868b16ec2398819095101367b68241062a05fc11481a707e60d141d4804d07b600cc1e180610b0e011423843a9800242dc130404d866e19f41c5804c868b005c114834507b600cc0c783a8868b08a40d3834520220cda1a2c2410b7611cc1a2802f07f911ce32d88fc82ff0c747e383190452069c1208f6d07e605fc23b8473134e20e223bc3db18ee10c2239c1a704523f1c1208f6d07e6005c23983370862000463b447388e60d121f9cf8717662cd212dc5bf04b50ea682a842c831f16fc2ff83f282ff0ea41c3852f02fe063c81f44738b7623f42c086570da219340d04471a02a10b2223cde31dc60abc76443f9887a204a1d6c3ad1b820a9c6f643d1855e3922176c4471c89083e2e988fc81bb037410782ed0942286a1dfc65b0d45082e1058e3a86db0db41b08ab2875f0294297435d814627b2114cf6d000608a2020c4c1008108a60d3815d0066018402482291f8e114c1ae8fc7063a355c0e8820f060a10fc0768de486bb151430a844a845310240d3815d07b600cc030804907a2011c00b822906ba0ebc6b042298b06005c1df83c318ee12d41fc83190922122c0e881cf045228f222dcde505623bc222ac5c50b82099a229c3a918fe3ea4297444ba02a1a8c67181d306290be617c82ff0eb50bd617a8940888f37ac1588efa888b1b6c08040af871619f40fa4093815e024a026c04d0d3510be350869b062a0e2c02644099ac235a42048d5e875f0ebc21f842f13a510c621f87f8885f10bc43c43bf900a1fe458f8d67077e10c42d18b2a8857135c35141a187160682211c781216d107e38a83588833146c09c4405808e01244fb81d122010c167fd878706090ff684d806087e30fc458c898e87e313043b6435d8cf609041ae43ef923627f41778a0e87d71e5423e84791db50f662578a2d09023be21e3c1b5045a06621dfc435038d073e5a48ec10d1a3b1202dc1cf0872016a1dbc5ef049d01362c0804c8767) (ReplayFast.packedGroup 6 0xa7c180829f010e08040dc82a085570b042f7824c8543262c0e7429f85560a7c15083e91b8d0a8615182a11b9d0aae1fe82ab1cbe0abc6e242a7887a0442064c0c90ef60a8c1538e6085530aa44de43018456000404d40c98ef6032472c42a98d221a547a042a58fc21082137c2a904dd0a7e152829f054e382a14bceb91d8a0a5c75642a9855237b41508ed285530a8c1548dde84df3ae476282af1bb9040e287826e80df040c03742ff87160b440fa42f590563ba2178c25302fd09667c08bcd04b10926124864d0ee10bae6e882b11c450ba66f28ef11c823bb474082b106910b861298c2a85973bcc6f484751df10afe7be8d6682e304ac0928170847308e418f8e690ae2399a15ec24908590ab61c48280827b06c409e83bc853b05740698513167d09e621f83b88487127c13c846080ab0154121426f89fe2d32042c085125e09bc49e428f87d641645444279921212a213bc0db100909ce0fb84a684df130c267893684db021c52589b1083e2b52135cf8104a5096e16a831684b310a4213807f15d9095601a909084a710f41e842518372080a069cd651ab610446b040ab8f3e02ac0698316826705640a8813281bf091406680df01460b82124c07b0b59033e0678c028317062c25b4245801a440a11cc31f0afa15d479d422f88ca08ba11bc4f5158108d6455883882132fd431d8108845f0dac79c84671e85042619f833d0c6e0422104c50309f62b3a0d3c63b17ea07da0c5c6f90e021c140c5418f845e12c20bfc17f04ed062680a81c5053101062038261008211044a44183887e18320bfc3ef1cde0abc6e5417d8d7213ba0bbc131203d05d60bb817505fa0b94573417782ea2b7c1758b0482eb021c55582f1153905ae032823682cf26043ad82fd12890586377861c82872c541a58af8822f057c1354111822e050c088896682870c0c17d8b12826f35dc6c084171af904662ac8f74822f021c55683091291044617e8990821f08140124081810225b41ab89568217195c32f84b081df113c25240d9887a1e7206bc087099213344a4409f99f203ac6fd4025813e1a8483f86a3004a0f9c2c18fdd002e1bb42de861d1ef20662012c025013e33cc04d903918d61d7c15e8160813f035c04f802520720f9c7ee80d9131a3f743bb801701de10fc18240ef8b0615143d786e111d5027e00183e71fba026c3af8ef70d2a027a06cc19b0311035e01283a301ba075a05dcf4f07e20fcc76940b982820b7a04fc92701e23312040c36306962572016c10b2015009600180250102027c06e80b9005a02ec18082bf0d4e108205dc80504561a9c0ba402d805a073a04fc09f07ce3f7404d8923087a35ea05cc09f0102035c493409f804a020404f80dd130e0e1c402822b02ea1a1c35380e311561f842fc81f7017e059c1d0409f800602e404f809b0172009404084cf03e220141f380bb143e10cc78d8cf90d1a03ac19740b98172035e679809a8173020405c8d7a81930ab478640bb802e421c2fb83cf085a03241ef807b0782007a05cc43d1479027e84681ce8107175c761402599e6026c0018081100a07c4115802501ba05d40c789a718ee2ac408783c500b602e4493891b0d2a094a012c081045607c44028083134e31dc55883c5013e045c08780251232246c1ad817d04a900960018177099e035c50d8a23147229141ad84350049027e02d809f021e1c6c05c891b124217b40bd807518c213dc27c89291276240a05cc71b02ee133c5118a390bda01d463084f709f2291449d899c813f248c51d8a1f000605cc02d8bf900ea02ea041c081045607c4402800301b2027c041810f0172035c493891906b60a3c0be87ab0fd6060c124890320c2248206bc1f1100a05dc2678a1b1f5a1eac3f58183049226748308a388173043c31f810101de050a041c22b03e220140018a3d124628ec50b8a010e2a0d6c14787a70f561e443ab8cdb04e609d450480830d6e2d5c4cc8397137628d4278844d022213aa041ca1706b628ec0018a3f010617543528136813f0364040822b03e202e408780d71276195c32f809f12060d9c28387ee813f0204087822b03e2133c4ce83670166175c283809f13d5035e04080b9021e036411581f1000604040778927125224541b485d501ae3c4448b836f1006240a077c4cf148a175467e80eb1bfa126c2828f2481730364040822b03e2248c51d80b91276195c32f899906ce175c6c0809f9fc2178c24685bb013d02e651d8a3d0e2a248c31f822b147e0c6c08083690baa3c4467e836f01d602e44cc40d98006073c06c808101de0464087822b03e220140018a05143605ac1ad8fad20c21e8c51c8797214228341b98eb881b3020408c810f01b208aa08cc0810006073c51e40ef810208ac00180ef021e046449d81cf02d7249c4ce81770a0e10ec81587c51375046608780d98bca036452285d502fd03be51e8923140203bc49d899906ce02cc0b5821f06e2282413a80fb0232336a077c5e501dd063e51e8303124505d60ba892705d624520bac303034d045e4918a3b142e287c1ad817504a9036626789251252191406c40ef947609bc51f80d98baa3ca2041c083124502060c7808113ea244c26290c713e502060c786a3081618fc04090c70d42005c01e82350cee19f432e836901b20ba407740d9831e1a8c2058081218e))) (q (q (ReplayFast.packedGroup 6 0x18402781ad07ce07fc02f81fd039a005c01580a9051e03d40a583cf0336026c03140a9835a0f9c030802b0006013c0ff81fd039a118c07a83dd03360f3c129806385d203e40f7864e80c306b40e683e703fa07fc00180a9009e005c3a5805f020e01842c080630b0219947ec90410dba08d2031c7af0ca623aa030c0ab0e96181434d8a8900c60b6403087fd0f6e04f2055ca411c7a15d476e4063847212ac0d8818902a6018c1e7868d16420672031c18900c63b540a68e7e8153013c0d683e703fa005c0778185016e160418b80e314c202a40554185809e000c1ee83cf01de20dc18b8ab11806057207ac08703121a340a940ef802e06b41f3805f009e1d2c07081cd03fa07fc302800308c606c41ee83cf07aa0e1c18683131f8e07d407780f5030903be054810b115e14bc07740f591d62f1407a40e18032114407040f5850a03d20d8ceed1d023b64720859314822fac0d840639482018c71f814d1c45062672280631db9054e77080631c91053636187c082970154049824521de0c8a02acc770295013e0d683e703fe07f40e6804f04560c4418981f107ba000c0d98f8b0a8a3f140cd814d02a6032c02a85e50db6062400c829c80ab066c2e485e50db601520d9c0030d16005c0e285e505ee06cc2c086990dba1b440c7910b03d506ce17b81b3087e09820e2c18304123bb47408ed91c820eec57241b39c8203e4335845a833f151402ec6db033d013e0d683e703fe01740fe81cd002e07e4893822b06220c4c17b913514d6196c1ee80a90e0206cc02781c50e52118c00b8209012608d4370849f048602541d783f707d908d60368198845707e40d683e703fe01741ee816104561b742c083a6845706b41f3805d03f20f740b0802b0dc208a600180d28413060c18741f98bca07c60d683e700ba05841ee41ef8262034a030c06120860bb20c5c5650c5e19040c5814f159907ae0fc8c1c8337066c2f241e183722b1a022c04503bf2aac4148ac283af414480541c586ba07120e5c36d04d1071615681c4831f07d40c740b7816e18720ddc2e71919013e027824e836f16044758662835b00041f341a7935a10dc4d8419f8dc200aa0caccc503c234da0c9c70104990616219843d157505fe0cf86ed03bd056e01081ca80f33d4c03c40dd81ba27544ec84fd13a104ee21e8433163904ce1a182e8824f09bc04340c985520324043410d88ae0dd2083c24521de0382081c3e1179a043a076c49702b501be099806e81bb141c08140db802e0eda03fc07f212d035e0ca8364818b064c08340ad87560f2a054c1bb0c3d026e04d8b52814f0a7c06b40a1836e42f204dc441047d01e6037801f818a030c00f406d8b7a296c073403b81da03c466b402b8076302401585e500da193c2978019014240141d9406d8076302403683e680ab01e4416885102764014053403b8076015404d8fdb0006021c18e81ce813700ec82b829f0452015602a803b20ae035c14c829f06320b3400080db03e101861758e8480ab179402a89e300aa00ec01583b105ce172403083a500020544054829507cd018601d905705320a7c18c82d1059e0b341788fb1000209da02ac4630076415c808831d01ba01b40008ebb053e026c198403b80763f6c001806100a902a6043826d0e2e133c483894b06b224aa030c10d0076049c1c3802b07620b9c2f28299053e0c3414282830276003c00c80a904ba3ffc8148bb70b7a085c2b68fdb0a4e13a45438f87015a0a6c20e81fd0d123d2c25583cf00060b641768cd3088e01841de4127870e0ec417381270b0a00e484585e303ea2724344832d0949049e2f282e705320a7c1868285050604ec0548fff176e160c252403b807604368458448807700ec036c583074d00ee0e6802b0b9200ec0368003151201e2053c25704ca2a8a03cc003135e2b14555816d0e3a0d8482e80631b0901b62f2912d0076019600180558306358201dc02b05320a7c7a883170076015414f83170532179416882e700ca27e437386b7050e006461783c680cb0a64289863b02fe20b4455827880ab00ec14f829905a20b3c17385e5030a0154036806500f20a1a032c38b067609ec05e806506ea080a036c5e513f20f1a02ac2d1059e0e2c29381ef05fe01540d38bf5050e029c00c80a909d210941ff403b8bca44b414f829905a20b3c1c582e70bca061401d85bd00aa07bc2544055871601542ca80a680ab091c3e5403b85320b9c2f2803b06ba0a1a01dc29f05320b4400b8fff04f6056408683750076007c02a83d703d501161048237158500ae2f2806d16ae01140158c09000606645db8f990b0641d2036c0450bca22bc0158c0905ce323483c862900da4044000831d0176026c115406d976e160c173866b191a3024036800d005e075a036c3390b8e01b42ef80ac808b1794457802b1812005c093812d0a46091402281ad16ae0eca0d6cc0905ce179464680a30cd60a2483c81ad03af09448584045a0220112015c11505ce179409c81330832148c0eb85851eea00e42f18bb7001e157c83c845f050e40fc1cc872919a62bc401541d78bca08d416481d681af035c13f41d7846a179449d8a9b03ad08d62f282a1046a22bc18e42358bca04e429085230832066411a81b9158e0b0600182af84a6358211ac2e72162006422f82348543179409c85211276) (ReplayFast.packedGroup 6 0xc5c5d780110c36030c00f83db057a094c1c2401f82622ebc01780910022030c1ca801702e2007c1b988af03d6022c1498f99042a19041f685651719026634d809182ee1b92047c037011e1ba401b80ef011f0f9c01b808f035e0722045c24b0115023e01b8131011e00e41a7408f806e04ac1b98075115e080c18b910705a6079c59a408b8e52063201bc04f035e160c633803700ea005c82f86c1191e05bc231805301860b9c0238bb7049241e40018253191a3bc47208ee51d663bac77485010fb2027203ac0cd115e0c540c3831c80e339046f282f51de100a6014809880d718742dd85f70bf20fec03584e1035a179c027858500e207b40814071809e17e42fb83dd0336054a035c1ad045101662dd80170bba1b8436e861d0bee17d429883fb11b601ac0678cf101be456400981612159015e2ed841280ab106c41b80550d3207c42c080170ca614c40794055906e1a640f884028087000c49a804300aa298c17d8a4880ab24d40218a4905c6015c49d89a10166032c02a8367030a0dc452c80fb01e204f202bc04305c62a0402b903300b2279417c8a4880b326845408a7d044e04747b08a7a80af010c0808a7b00ae26843b98fab14e1015e171903280ab0b8c49a822700aa298c1778c6b14a101567e382368087015453d843d0086298c02b89a100b222bc540405980aa29ec0218a63126a1c44282807113ca0164146407192b6089a02bca4900aa29ec283804314c624d40b9822701660aec5408057011e024402c814513ca046c083871b14f9015e49a85070e761d444dd405580863f1c5314043808601546228a710866010c02a8c4514e201d4109893502e608cc1c94055808624d40b9821307261eac39f87570f460dfc02a904d1f8a3ee44d04055926a29dc06a853302e63f147c58545134205442788fe50e5603f453c8513087e10cc53e8a7101163e4c8548057035a0f9a021ca4914f61c7c10980430b9208ac53b843d00aa10f4113867b00e2430c1e7815f1fe629f40908231150217ac3c180be808724d41858213047213c411380710cf6010c068812115021adc3718675017d0346116871f00a9010e109822d0e3e2964021805594e201d455f4043844e19ec49a817304260e4c3d38791111e10744d38f931f620f3c5288a7d01a2015413a8eb5058e0b0c75885d10b9a19cc3388042845b11041164239842620a43aa822d886e29f47c98a708457131449a4227926a089c5318a7f1f8e1d4a113c22b14fe089c53d822d126908ae03a8433044e29ec53f8719073a08aa11bc43d14f508b62638a71188a29da115cfc51341089601c82068437086c4a882e51289086e17d82ef1539084e1ad8a48841f2c8459c41338596083c6f3846d0265036e0de80da841f0b2c23784871de906d60c68c1b056905c60da8170816f06d405b41a3836a068a0e8c1b503a1082e0da8454841306d418341f9836a08b2079c1b501e503a60da80e883eb06d41334051836a01420f9c1b5044907c60da81f483cf06d40f341dd836a07720ecc1b503b107560da81d483df06d44aa4165836a05920aac1b502a902fe0da80be817b06d405e40db9da2036a0f6c5850b06013c1034021804208120edc61f04a506560e6800103da06540f781db198107be66681ed9fce06560ca8d66833732c44558fd4830b000c6ef416b87b6013a056c1b502d501ce0c2819a8087010c056401b84be01cc00d41eb8a5e0914098849e832f065c01c8d2e83970ddc24583c3001a003c1204197832e432a0e2c5230a3618ea0a4c0370ed1038600780e081bf15a40a440118022037a0d9c3c7166906c600b82aa829315840a4417f8b020eb20b5c16b042d01862f98060811b023408c402782fe009a0d6c58316e104ce0018dec80a7014c02785dd0bb6005c1f381330da2042c0108c8502a5067600181188267014c027813280a7014c63385450bb6005c2ee82b3093a051c30e85f71ac20afc85f4133a24e176c2ee80170566051c3b981cf217e3582029c05302660f042ee8f750bb6005c3d79041033a2984658405382660f042ee8f750bb6014c0cec0170566051c1f287af03fa195c08c405380a60582099c5dd07823dd410185db002e177415983c11eea0f6c0a391270ee61ebc32b8a670265052633f814883373abc76982911d71061614b828b054606120c9c0031ac903ae0758328831f1b7c34f41058b7204120c5c05707cd062633e869e830b000c75b417b84160adc1934061858a01820b3c16702f60ccc19a417b810e0c24555417981c2086a0b6c017001e005437841358d6e282a034c069026903fe5248ac1158a03fc5524153840200020a6c2190426157c2e0838d02c9052e22186e2827b05b4550409b8136087a08cc6a30689030610380248133189404c80c0820f0c4c179410185c640e2066c00100490046008801d019903e645584b7032632c207acd1d198a07b46b340ef8262338c37140e3803e20e205bc0bf05aa0fd2055c0391f8502a61408283001e0462035c06b07fd026e0f981ca80c705cc0bc817b12cd013e00b81ad07ce07f402780610006018c2c0809b015219ec1ee83cf041e0bdc36d87830a8a0b840c740a98b0204047ec86670dba062a04dc061009e026c33d85768137018c0018061009e005c22281010cae0f741ea83b520e9018e0278e470006)) (q (ReplayFast.packedGroup 6 0x1400b88af20be08642af85570d66423c105816503a619ec014c1930ebe058c23d821b012d009e09f8b56802b007c0048005115e44141228015004e423c59a8219042e01041384027800a005c32c869903ea04d40a686d506f500560029105039209140029105001222bc1b986d5025602fc59a801504023d7c0aa83748043000c56c401f8012001436980bf03b2148c00f8589007232147ba866700161a640e9820502b60114597401f800a1b7c0e44015840e080c0fa825a8013001400b80090bfe17ec0858015003e1f5c1a7401f848a000c38080050a3607443eb82b4802b001400b8009002a18c432685890b0e000c0da8b34802b00140108017001217fc33a86030e0222bc5ab84db003e2cd46428f75001600540f78c1280430e7c36f8c3e802b002430185ff0e02001400a82050dbe0e7c0f7401f8b122cd200ac0050b12441400186fb0e02005c4578bd1187e32240d48021040a002c0078c5305ba07bc2fe80270055004626d8b348013417c0ed81e8800b000c00280090262004401c8c670391004600a8005001204c429180110176095403940158012004400a8c090122007a00ac005001204c40328015005200bc2b28031042a0662018c5650012028c002812d00ca004403a907904fa02b40728206805f148c646907918360ad483c8245216100a611a81c8802b00540028009025a04c42918065002201d4014802f16ae081c0ee815f03ce0662017c8ab0cd500a600a80050012148c03285650d6219fc31e802920f2091410b40299156427a00ac005001204c428d8065091e07142b2855916ae08547f8819880130014291851b09e201940088075115e417c360811500121ca401486e10dae0b9c1378183005e00c40e2845908be1f8400780152112056c100403199a600e4038402f958a010c3e38ac280530044351802900ca22bc0048729002208740028523195600444578a8900f500a60028029025e04a41b9834700ca22bc00487290a46146c008807501fe0d040c781891f4e19e433b81d508b208046558cd2805300240088065115e1ca413786e5003f1a7c1a04009802201d417980050a46146c0328017115e0024655801f006e186486f8391037e17dc598802b0052043c16f8031022d00a60fd80c6803f00142918075001232ac00882f30a36019400b86d70b0a176c844908b00160034102815b167e0d540d0400980220672002c065002201d400b801f000a002401482f30402081c0248139034a02340d14029800a007c0088065115e1ca408c4009800a007c0328011115e417c3758baf02960dcc30d8729043a002401481f7054900a60088005003e01944578baf0dd6186c394821d06e60d1c65a8133094603fa004c06500ea1bac1b98011000a00242d982008013001400f801100ca22bc5d7861b0e5208740a586c1022a2a6c75f8ec51c723774756857d090e00a2002c01f00ca004445786c1022a001400486eb175e052c01c83730c3602a43948483005e12a40ba402f9d763b146ee837d1d5900260328005002201d400486d92112422c00580212271002600f8138800b007c01c800900060012004c3730271001600f8483005e16140328011002e22bc844908b187e002c007806913b6022c1438565017200240b380048117120c337807b82ce355a034c1f70fc20b7408986810b7601a2002c0750022073408a8ebb1d8a3774673857b000900be00f8065002222bc375901f175e052c01c83730c361ca4017406987da1182017c483187e355c0b3827305b900ae54d8d56803f007c03288af00d21ca482f82ae803f007c3758011175e407c03288af00d21ca4045802f02e2023c015807b031a0f6c216408f811e007c375837300ea00445d7901f00ca08043b281b2811f007c03288af00d21ca4028408b803e01d40088065115e01a4394820700a300e40c6402b81ae064200fc06500d2004403a808b0056049409586d9181208040748189003e014400b905f0d0e0b5c05e807b01c500ae03480110055022e049806501ce01a482f825318121dda034c61d00ea2ebc2ee805319ba08a2032c065002201d40458701175e17e42fe89f90126023c5698ca5037201a40dd82da811f022c00880030c0617e4457905f0b562a6c1298ebc81170194047808b0132345c371409980ca0044047808b012601d4179801720be014c19081bd041220e2049c6b7161d023e032801100ea2b5c0dc901f13d20dcc190408b80ca0044045814b0116004403288af153604dc01c875e8117022c1b98075115e07e419081bd011e2a6c17386890022417c718825300063af2047c0110d45022e00880650dd600ae4f4869f0055019682080451f02417c16040458a36306c07b83cc808305441e9824e803f07e400186e103ca034a008c0110006358415f90ae8023007c0088039009d0046001801f0022417c34d82f70cf20d4c02086e102f60192020c01f009e007c34d80750cf20bdc1a9905f0022405418889e906e607cc049818307b219ec45782e3008e0fb4020846109460112020c183002a05b40a88295034a0ba201bc6b71159007e03a831100220b8c00b88af20be405434d81c10dca407c33d837309e2148c0f980ab0006058c1c08093090201040ef4011806e01d404781ff039201d401b808f013207fc0fe802f0122005c457905f0262) (ReplayFast.packedGroup 6 0x100060cdc00480050b92002c0cb856f001e35ac15f8d61081200440e58d6308d2001c0068d5d09320f6c6838cc50026008a007c7d71a0e00540058615001e17246b1855308110056002800b092e11ac00680111ac1002e6b284151ac100266b4800180063584004800100160ec40ae80d30b76006c00b842a802318240cb40098002007a002c61f00031dcc0f4800100160f7400a8055007242fc0018011039d000630e8001001617dc3778fd50096043a000c015004a002c86383cf0002051c6b083a1000a42fc1e4802906b60d840d34001879e002c8638015004a23ac0008263001214b40228019003a0e84013401d91d6002c64783a11b1e00fc106801d045e3e1c084401d807e08340eb822e80330054022852d11d6009400b85851956179c2dd801900ce08bc01a802c8033002c6c783a1007d002600083d5002a009400b80090b0a32ac5e081050bce16ec00c813900de0f9c5cb8525021a309200ccc090013009400588eb218e00041318015014e00940058ff911d6431c0008263079e0f5c00a8c8f048a005c02183e702760a9c04a840c80030f3c00590c7002a00940008c09036e010c01890be80030f3c0178c03002a00241ed80010a560ce2000c00b218e009400085850b020a7c0188086800300240008bc10012017c00b8025079e00bc601806f0e9605e2004c02f11d63dbc015803307ce002400e83c103610026012800b002a0f3c1d083d51ede00f447583e70032179c60183d7218e000c01b80ed00110066040802100320f2201bc037043e42fa019c02f002a14ac06e8192805f0f5400590c7002e11340178f6f0056179c2dd817d02ae0564020810e805f0f6c0db84a4804b009400b800b006600541ed803b00ae1b743708053028e1dcc6b083eb005d00763a5801c807701ac01983db069900de01082a9132201dc08f899680670f9c0058224804b00040058024805f0ae4107401f8bca0054005801f005e0efc218401f802a160c0058253078632ac00f8033040e00da018c00b057100462c1800b01820f6c3a586a1006242b40088053178900c60058001018100b6052802d08b900ae0058bc100a60092006c00d0006032c05a8d06801b000c00287310d51002e018800b00c21872005c04f007200c42c1802b05c6014c1e18773001a017c10181ab0016187482085eb00063584542801501620f240cc83471871002e018802b009e00e42c180530786017c101800b061a18748208708806307a40278039008e160c00b80150056094c1d881e5020a007c03f8f8102d602dc101402f84a60f3c00f402b802a07a40278583005600bc01d825300620fe201dc04d0056013c2c1802f0092000c7ee86050c3a17dc06c8195179a088401d402b809e01342c18fdd074e01442fb85f50056088c0cc4051809e3f742c1861d074d0136820804f008e09aa024c6dd0bce16dc36e81c3036d01168608324803b007407040438d460322011c02301d5010607c84b4807b048c050402b9ed600aa01dcd5f198a359c6ae8d6b01ea15c43e08f7f0fd900de1ed8024806309640ca402f8b76179c02c85e28057065406c40299d721a5476740218076027a00fc04703ca109a00cc363087a050a00ac545002a013c00c80470b06005c0108f9b07ca1794026801b0762079408289e71c8e438c0b483c28033005402785830a8a410400c86e10a3a0f0c655800d2162066200ac0290c3a15147c587730e0217d40a7801f002a06b46018b7b09c212da00ac01f0052000c00a8018803f15147c58181003e000c0e786a30dc2147406581268053007c351819f0bc9007e2c0801f0032007c2f24027853e026c0434021a25643f200fc6db0a89006e02e85e48033005c11d861e802b160c0ae40138562004c68e80891a55004e01c818a8023014c47540098272048c03c908e800b22bc0048001004a0c7400a80111f6e0014329865b062a417c0098b5704f618ec5bf88ab032a00f2009c011001222bc0008025063a005400b81c12022004c00c80211d95006645780090002009418e80150022001434c801320be006405f801b1d9a08441bd401b802e070402d83e50f063f540ca4019915e00240008025063a001400a801720be19d40ed4011801222bc0008025063a001400a80170ca6196434c801306e600642f78010802b00240008025001200142c088af062a0c7405780550bc5004e004908d0009002600280090db61b7400991050271004e00280090b021b7436d801702723d540cc85bd002618c47ab80a3018a05fc0a081490b32013c16f4013801216f400286dd0da2005c5ab806d0432004c05f86130489004e2de85810e0218ac06d80c4801300a40028009002600640e440138052000c00a80050026196c457905f0056006c3438a9b0ebd006e82f88af000a007c009865b002a000c83b802b068e018c3fc802f20c61eac39f80830222009c54d823d0036071c0f0808480570c5c343802b0ff100be53683a9098a133c586402b8bae35a2014c003003e0142013d0af08820c2417e894a80331b5405f40158012186a009c01f000601440018015003e00240028017115e417c013802b001a004c00c8b351f3204e437883ed0daa078c0ec80bf005e1a640e990c7005100be8478667042a161c020914900fa05d46ab402b966a009c00a801f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25403 : (runProg 6 (evenMask 217) (s25403,get4 s25403 0) p25403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h22 h38 h44 h70 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u38 (R u22 (R u8 Z263 8) 22) 38)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5243,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z1922 u102 102),Z6212,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),Z7118,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4242,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),Z5493,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u44 Z2152 44),Z6548,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3057 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4730,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1409,Z5734,Z1409,Z1409⟩,⟨Z2358,(R (R Z6884 u6 6) u70 70),Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7576,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z5040 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5996,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z6980 u6 6) u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3539⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u22 Z1080 22),Z5289,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2001,(R Z6362 u88 88),Z2001,Z2001⟩,⟨Z2912,(R Z7171 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R Z4390 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1300,(R Z5519 u90 90),Z1300,Z1300⟩,⟨(R Z2184 u108 108),Z6628,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7423,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4932 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1452,Z5821,Z1452,Z1452⟩,⟨Z2390,(R (R Z6905 u6 6) u70 70),Z2390,Z2390⟩,⟨Z3317,Z7676,Z3317,Z3317⟩⟩,⟨⟨Z906,Z5095,Z906,Z906⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6044 u6 6) u70 70),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2645 u116 116),(R (R Z7000 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4074 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,Z5310,Z1154,Z1154⟩,⟨(R u8 Z2050 8),Z6410,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2971,(R (R Z7208 u88 88) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z484,Z4482,Z484,Z484⟩,⟨Z1357,(R Z5567 u90 90),Z1357,Z1357⟩,⟨(R u44 Z2246 44),(R (R Z6715 u6 6) u70 70),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3177,(R (R Z7509 u88 88) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4966 u76 76) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1496,Z5853,Z1496,Z1496⟩,⟨(R u44 Z2465 44),(R (R Z6930 u6 6) u70 70),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3399,(R (R Z7831 u104 104) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z960,Z5145,Z960,Z960⟩,⟨(R u100 Z1753 100),(R (R (R Z6090 u6 6) u70 70) u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2739 113),(R Z7039 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4146,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u22 Z1193 22),Z5456,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2135,Z6480,Z2135,Z2135⟩,⟨Z3012,(R Z7241 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z556 79),Z4634,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1393,Z5605,Z1393,Z1393⟩,⟨Z2326,(R Z6761 u116 116),Z2326,Z2326⟩,⟨Z3223,(R Z7530 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z752 79),(R Z5005 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u22 Z1514 22),Z5960,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2531 113),(R (R (R (R Z6952 u6 6) u70 70) u88 88) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨Z980,Z5211,Z980,Z980⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6168,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2801 u86 86),(R Z7085 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5254,Z1023,Z1023⟩,⟨(R u38 Z1927 38),Z6230,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2871,Z7126,Z2871,Z2871⟩⟩,⟨⟨(R u8 Z372 8),Z4322,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1287,Z5499,Z1287,Z1287⟩,⟨Z2156,Z6570,Z2156,Z2156⟩,⟨Z3068,(R Z7336 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),(R Z4910 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1413,Z5739,Z1413,Z1413⟩,⟨Z2364,(R (R Z6889 u6 6) u70 70),Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z7628,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5045 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6014,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2576 113),(R (R Z6984 u6 6) u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1087 22),Z5295,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2025 u104 104),(R Z6372 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z7178,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4413 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,(R Z5530 u90 90),Z1304,Z1304⟩,⟨(R Z2188 u108 108),Z6660,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3126 63),Z7443,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z707,(R Z4936 u76 76),Z707,Z707⟩,⟨Z1468,Z5832,Z1468,Z1468⟩,⟨Z2397,(R (R Z6909 u6 6) u70 70),Z2397,Z2397⟩,⟨Z3325,Z7687,Z3325,Z3325⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5103 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6052 u6 6) u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2671 u36 36),(R (R Z7014 u6 6) u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4096 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),(R Z5424 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2107,Z6420,Z2107,Z2107⟩,⟨Z2982,(R Z7214 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z507 u76 76),Z4498,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1366,(R Z5573 u90 90),Z1366,Z1366⟩,⟨(R u44 Z2254 44),(R (R Z6719 u6 6) u70 70),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3200,(R Z7513 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4975 u76 76) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1501,Z5860,Z1501,Z1501⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6935 u6 6) u70 70),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3420⟩,⟨⟨Z967,Z5175,Z967,Z967⟩,⟨(R Z1786 u36 36),(R (R Z6095 u6 6) u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z7043,Z2753,Z2753⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4178,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1197 22),Z5460,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u44 Z2139 44),Z6492,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3016 u90 90),Z7256,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z579,Z4682,Z579,Z579⟩,⟨Z1397,Z5640,Z1397,Z1397⟩,⟨Z2343,(R Z6796 u88 88),Z2343,Z2343⟩,⟨(R Z3227 u128 128),(R (R Z7546 u88 88) u104 104),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5009 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u22 Z1518 22),Z5970,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2538 113),(R (R (R Z6957 u6 6) u70 70) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3493⟩,⟨⟨Z984,Z5219,Z984,Z984⟩,⟨Z1871,(R Z6180 u88 88),Z1871,Z1871⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7091 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1065,Z5261,Z1065,Z1065⟩,⟨(R u38 Z1935 38),Z6298,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2880,Z7136,Z2880,Z2880⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z4346,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨Z1292,Z5504,Z1292,Z1292⟩,⟨Z2170,Z6598,Z2170,Z2170⟩,⟨(R u44 Z3087 44),(R (R Z7380 u104 104) u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4922 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1429,Z5747,Z1429,Z1429⟩,⟨Z2375,(R (R Z6897 u6 6) u70 70),Z2375,Z2375⟩,⟨(R u63 Z3267 63),Z7641,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5052 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1617,Z6028,Z1617,Z1617⟩,⟨(R u49 Z2597 49),(R (R (R Z6989 u6 6) u70 70) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1098 22),Z5301,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u38 Z2033 38),(R Z6388 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2947 113),(R Z7188 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z465,(R Z4418 u90 90),Z465,Z465⟩,⟨Z1308,(R Z5540 u90 90),Z1308,Z1308⟩,⟨Z2235,(R Z6690 u116 116),Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R Z7492 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z716,(R Z4955 u76 76),Z716,Z716⟩,⟨Z1478,Z5839,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6915 u6 6) u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z7741 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z926,(R Z5111 u90 90),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6064 u6 6) u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R (R (R Z7020 u6 6) u70 70) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4114 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z5436,Z1181,Z1181⟩,⟨Z2113,Z6444,Z2113,Z2113⟩,⟨Z2990,(R Z7220 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z512,Z4522,Z512,Z512⟩,⟨Z1371,(R Z5578 u90 90),Z1371,Z1371⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z6730 u6 6) u70 70),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3208,(R Z7520 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z744 79),(R Z4984 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1506,Z5867,Z1506,Z1506⟩,⟨(R u49 Z2518 49),(R (R Z6944 u6 6) u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3452⟩,⟨⟨Z972,Z5183,Z972,Z972⟩,⟨(R u100 Z1797 100),Z6102,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u22 Z2766 22),(R Z7054 u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3688⟩⟩,⟨⟨⟨Z300,Z4202,Z300,Z300⟩,⟨(R u8 Z1202 8),Z5481,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2144,Z6500,Z2144,Z2144⟩,⟨(R u63 Z3031 63),(R Z7290 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4706,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1401,Z5656,Z1401,Z1401⟩,⟨Z2348,(R Z6804 u88 88),Z2348,Z2348⟩,⟨(R u63 Z3234 63),(R (R Z7551 u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z5030 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1530,Z5978,Z1530,Z1530⟩,⟨(R u49 Z2543 49),(R (R (R Z6968 u6 6) u70 70) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3506⟩,⟨⟨Z988,(R Z5224 u90 90),Z988,Z988⟩,⟨(R u38 Z1880 38),Z6190,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2826 63),Z7097,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),Z5265,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 (R Z1948 u6 6) 38),(R Z6354 u88 88),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),Z7159,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1296,Z5508,Z1296,Z1296⟩,⟨Z2180,Z6608,Z2180,Z2180⟩,⟨Z3101,(R (R Z7404 u88 88) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R Z692 u6 6),(R Z4926 u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5751,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2381,(R (R Z6901 u6 6) u70 70),Z2381,Z2381⟩,⟨(R u63 Z3271 63),Z7651,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u22 Z875 22),Z5069,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1630,(R (R Z6036 u6 6) u70 70),Z1630,Z1630⟩,⟨(R u113 Z2633 113),(R (R (R Z6994 u6 6) u70 70) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4062 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1141,Z5305,Z1141,Z1141⟩,⟨(R u8 Z2040 8),Z6402,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2956 113),(R Z7203 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z476,Z4458,Z476,Z476⟩,⟨Z1341,(R Z5561 u90 90),Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6710,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7501 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4962 u76 76),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1482,Z5848,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6920 u6 6) u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3392,Z7765,Z3392,Z3392⟩⟩,⟨⟨Z948,Z5124,Z948,Z948⟩,⟨Z1712,(R (R Z6072 u6 6) u70 70),Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R (R (R Z7034 u6 6) u70 70) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4130,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u22 Z1186 22),Z5447,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2130,Z6452,Z2130,Z2130⟩,⟨Z3002,(R Z7231 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),Z4542,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1388,(R Z5584 u90 90),Z1388,Z1388⟩,⟨Z2304,Z6747,Z2304,Z2304⟩,⟨Z3212,(R (R Z7524 u88 88) u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z748 79),(R Z4995 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1510,Z5871,Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R (R Z6948 u6 6) u70 70) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨Z976,Z5189,Z976,Z976⟩,⟨Z1817,Z6132,Z1817,Z1817⟩,⟨(R u38 (R u22 Z2773 22) 38),Z7081,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,Z3704⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4230,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1239,Z5489,Z1239,Z1239⟩,⟨(R u44 Z2148 44),(R Z6522 u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3049 127),(R Z7307 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4718,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1405,Z5704,Z1405,Z1405⟩,⟨Z2352,(R Z6822 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z7563 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z5036 u76 76),(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5988,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),(R (R Z6974 u6 6) u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3531⟩,⟨⟨Z998,(R Z5233 u90 90),Z998,Z998⟩,⟨Z1917,Z6198,Z1917,Z1917⟩,⟨(R u127 Z2841 127),Z7107,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5244,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1923,Z6218,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z7120,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4250,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1283 u90 90),Z5495,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2153,(R Z6558 u116 116),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R (R Z7317 u88 88) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4904 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1410,Z5735,Z1410,Z1410⟩,⟨(R u38 Z2359 38),(R (R Z6885 u6 6) u70 70),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3258 127),Z7587,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z5041 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5998,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z6981 u6 6) u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1081 22),Z5290,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2002,(R Z6364 u88 88),Z2002,Z2002⟩,⟨(R u49 Z2920 49),(R Z7174 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4402 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1301,(R Z5521 u90 90),Z1301,Z1301⟩,⟨(R Z2185 u108 108),(R Z6632 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7427 u104 104),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4933 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1464,Z5824,Z1464,Z1464⟩,⟨Z2393,(R (R Z6906 u6 6) u70 70),Z2393,Z2393⟩,⟨Z3318,Z7677,Z3318,Z3318⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5098,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1655 u128 128),(R (R (R Z6046 u6 6) u70 70) u88 88),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2665,(R (R Z7007 u6 6) u70 70),Z2665,Z2665⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5311,Z1167,Z1167⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨Z2977,(R Z7211 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z492,Z4486,Z492,Z492⟩,⟨Z1362,(R Z5568 u90 90),Z1362,Z1362⟩,⟨(R u44 Z2248 44),(R (R Z6716 u6 6) u70 70),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3194,(R Z7510 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4968 u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1497,Z5855,Z1497,Z1497⟩,⟨Z2478,(R (R Z6931 u6 6) u70 70),Z2478,Z2478⟩,⟨Z3413,Z7839,Z3413,Z3413⟩⟩,⟨⟨Z964,Z5147,Z964,Z964⟩,⟨(R Z1763 u102 102),(R (R (R Z6092 u6 6) u70 70) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2743 113),Z7040,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 (R u8 Z1194 8) 22),Z5457,(R u22 (R u8 Z1194 8) 22),(R u22 (R u8 Z1194 8) 22)⟩,⟨Z2136,(R Z6482 u116 116),Z2136,Z2136⟩,⟨(R Z3013 u90 90),(R Z7245 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4638,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1394,Z5606,Z1394,Z1394⟩,⟨Z2328,(R Z6765 u88 88),Z2328,Z2328⟩,⟨(R Z3224 u128 128),(R Z7538 u88 88),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5006 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u22 Z1515 22),Z5962,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2533 113),(R (R (R Z6953 u6 6) u70 70) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨Z981,Z5214,Z981,Z981⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6172,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7086 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1025 22),Z5255,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u38 Z1929 38),Z6232,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2872,Z7127,Z2872,Z2872⟩⟩,⟨⟨(R u8 (R Z374 u6 6) 8),Z4326,(R u8 (R Z374 u6 6) 8),(R u8 (R Z374 u6 6) 8)⟩,⟨Z1289,Z5500,Z1289,Z1289⟩,⟨Z2167,(R Z6576 u104 104),Z2167,Z2167⟩,⟨Z3071,(R Z7340 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),(R Z4914 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1414,Z5740,Z1414,Z1414⟩,⟨(R u38 Z2365 38),(R (R Z6890 u6 6) u70 70),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7631 u116 116),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6018 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2577 113),(R (R (R Z6985 u6 6) u70 70) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1089 22),Z5296,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R Z2027 u104 104),(R (R Z6374 u88 88) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7181 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4414 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1305,(R Z5535 u90 90),Z1305,Z1305⟩,⟨Z2189,(R Z6662 u116 116),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7473 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z709,(R (R Z4952 u76 76) u90 90),Z709,Z709⟩,⟨Z1469,Z5833,Z1469,Z1469⟩,⟨(R Z2398 u102 102),(R (R (R Z6910 u6 6) u70 70) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3327,Z7696,Z3327,Z3327⟩⟩,⟨⟨Z917,(R Z5104 u90 90),Z917,Z917⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6056 u6 6) u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2672 u36 36),(R (R (R Z7016 u6 6) u70 70) u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4106 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),(R Z5427 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2108,(R Z6424 u104 104),Z2108,Z2108⟩,⟨Z2984,Z7215,Z2984,Z2984⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4502,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1367,(R Z5574 u90 90),Z1367,Z1367⟩,⟨(R u44 Z2255 44),(R (R Z6720 u6 6) u70 70),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,(R (R Z7515 u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4976 u76 76) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u22 Z1502 22),Z5863,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z6936 u6 6) u70 70),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3434⟩,⟨⟨Z969,Z5177,Z969,Z969⟩,⟨(R Z1788 u36 36),(R (R Z6096 u6 6) u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,(R Z7046 u104 104),Z2755,Z2755⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4186,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 (R u8 Z1198 8) 22),Z5461,(R u22 (R u8 Z1198 8) 22),(R u22 (R u8 Z1198 8) 22)⟩,⟨(R u44 Z2140 44),Z6494,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3017 u90 90),(R (R Z7275 u104 104) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u44 Z580 44),Z4685,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1398,Z5647,Z1398,Z1398⟩,⟨Z2344,(R (R Z6799 u88 88) u104 104),Z2344,Z2344⟩,⟨(R Z3229 u128 128),(R (R Z7548 u88 88) u104 104),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5010 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1519,Z5972,Z1519,Z1519⟩,⟨(R u113 Z2540 113),(R (R (R Z6958 u6 6) u70 70) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩,⟨⟨Z985,Z5220,Z985,Z985⟩,⟨(R u38 Z1873 38),Z6182,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,(R (R Z7092 u88 88) u116 116),Z2806,Z2806⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),Z5262,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z1936 38),Z6346,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2883,(R (R Z7155 u104 104) u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u8 Z378 8),Z4350,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨Z1293,Z5505,Z1293,Z1293⟩,⟨Z2171,Z6600,Z2171,Z2171⟩,⟨(R u44 Z3088 44),(R Z7382 u104 104),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z669,(R (R Z4923 u76 76) u90 90),Z669,Z669⟩,⟨Z1438,Z5748,Z1438,Z1438⟩,⟨Z2377,(R (R (R Z6898 u6 6) u70 70) u116 116),Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z7642,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1627,(R (R Z6030 u6 6) u70 70),Z1627,Z1627⟩,⟨(R u49 Z2598 49),(R (R Z6990 u6 6) u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 (R Z1102 u6 6) 22),Z5302,(R u22 (R Z1102 u6 6) 22),(R u22 (R Z1102 u6 6) 22)⟩,⟨(R u38 (R u8 Z2034 8) 38),(R (R Z6390 u88 88) u116 116),(R u38 (R u8 Z2034 8) 38),(R u38 (R u8 Z2034 8) 38)⟩,⟨(R u113 Z2952 113),Z7191,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z471,Z4426,Z471,Z471⟩,⟨Z1309,(R Z5541 u90 90),Z1309,Z1309⟩,⟨(R Z2236 u108 108),Z6696,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4958 u76 76),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1479,Z5840,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6916 u6 6) u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3355,(R Z7752 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z939,(R Z5112 u90 90),Z939,Z939⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6066 u6 6) u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R (R (R Z7021 u6 6) u70 70) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4116 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1183 22),Z5439,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2115,Z6446,Z2115,Z2115⟩,⟨Z2992,(R Z7224 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z518 15),Z4530,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1375,(R Z5579 u90 90),Z1375,Z1375⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6734 u88 88),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3209,(R Z7521 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z745 79),(R Z4988 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1507,Z5868,Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R (R Z6945 u6 6) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3454⟩,⟨⟨Z973,Z5184,Z973,Z973⟩,⟨(R u100 Z1798 100),Z6104,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u38 Z2767 38),Z7057,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3697⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),Z4206,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1235,Z5484,Z1235,Z1235⟩,⟨Z2145,Z6510,Z2145,Z2145⟩,⟨(R u63 Z3036 63),(R Z7291 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z586,Z4710,Z586,Z586⟩,⟨Z1402,Z5662,Z1402,Z1402⟩,⟨Z2349,(R Z6805 u88 88),Z2349,Z2349⟩,⟨(R u63 Z3238 63),(R Z7553 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 (R u8 Z763 8) 15),(R Z5032 u76 76),(R u15 (R u8 Z763 8) 15),(R u15 (R u8 Z763 8) 15)⟩,⟨Z1536,Z5980,Z1536,Z1536⟩,⟨(R u49 Z2544 49),(R (R Z6969 u6 6) u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3509⟩,⟨⟨Z989,(R Z5229 u90 90),Z989,Z989⟩,⟨Z1886,Z6192,Z1886,Z1886⟩,⟨(R u127 Z2834 127),(R Z7100 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1075,Z5266,Z1075,Z1075⟩,⟨(R u38 (R Z1950 u6 6) 38),(R Z6356 u88 88),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z7162,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4366,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1297,(R Z5510 u90 90),Z1297,Z1297⟩,⟨Z2181,(R Z6618 u116 116),Z2181,Z2181⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7409 u88 88),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4929 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1445 u76 76),Z5752,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2384,(R (R Z6902 u6 6) u70 70),Z2384,Z2384⟩,⟨(R u63 Z3272 63),(R (R Z7670 u104 104) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u22 Z876 22),Z5070,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1631,(R (R Z6038 u6 6) u70 70),Z1631,Z1631⟩,⟨(R u113 Z2634 113),(R (R Z6997 u6 6) u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3593⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4063 u76 76),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1150,Z5307,Z1150,Z1150⟩,⟨(R u38 Z2044 38),Z6404,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2958 113),(R Z7204 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z478,Z4462,Z478,Z478⟩,⟨Z1343,(R Z5562 u90 90),Z1343,Z1343⟩,⟨Z2241,Z6712,Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R Z7502 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4963 u76 76),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1490,Z5849,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6921 u6 6) u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3393,(R Z7767 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z949,Z5127,Z949,Z949⟩,⟨(R u38 Z1730 38),(R (R (R Z6076 u6 6) u70 70) u104 104),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2732 113),(R (R (R Z7035 u6 6) u70 70) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4134 u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u8 Z1188 8),Z5450,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨Z2131,Z6456,Z2131,Z2131⟩,⟨Z3003,(R Z7235 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z550 79),Z4544,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1389,(R Z5585 u90 90),Z1389,Z1389⟩,⟨Z2305,Z6748,Z2305,Z2305⟩,⟨Z3220,(R Z7527 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z749 79),(R Z4999 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u22 Z1511 22),Z5872,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2528 113),(R (R (R Z6949 u6 6) u70 70) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨Z977,Z5190,Z977,Z977⟩,⟨(R u100 Z1848 100),Z6136,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2781,(R Z7082 u88 88),Z2781,Z2781⟩,Z3729⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4237,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z5490,Z1273,Z1273⟩,⟨(R u44 Z2149 44),Z6528,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3050 127),(R Z7308 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4722,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1406,Z5705,Z1406,Z1406⟩,⟨(R u38 Z2353 38),(R Z6826 u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3254 127),(R (R Z7565 u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),(R Z5037 u76 76),(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5990,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),(R (R (R Z6975 u6 6) u70 70) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3533⟩,⟨⟨Z999,Z5236,Z999,Z999⟩,⟨(R Z1918 u102 102),Z6200,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2846 127),(R Z7111 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5245,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z1925 38),(R Z6222 u116 116),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2859,(R Z7121 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u8 Z359 8),(R Z4314 u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1285 u90 90),Z5496,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2154,Z6566,Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z7319 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4906 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1411,Z5736,Z1411,Z1411⟩,⟨(R u38 Z2362 38),(R (R Z6886 u6 6) u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3259 127),Z7596,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5043 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6000,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),(R (R Z6982 u6 6) u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1083 22),Z5292,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2019,(R Z6366 u88 88),Z2019,Z2019⟩,⟨(R u49 Z2921 49),Z7175,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4406 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1302,(R Z5525 u90 90),Z1302,Z1302⟩,⟨(R Z2186 u108 108),(R Z6640 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3124,Z7433,Z3124,Z3124⟩⟩,⟨⟨Z703,(R Z4934 u76 76),Z703,Z703⟩,⟨Z1465,Z5825,Z1465,Z1465⟩,⟨(R Z2395 u102 102),(R (R Z6907 u6 6) u70 70),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3320,Z7683,Z3320,Z3320⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z5099,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R (R Z6048 u6 6) u70 70) u88 88),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2668 u36 36),(R (R (R Z7009 u6 6) u70 70) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4090 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,Z5312,Z1168,Z1168⟩,⟨Z2084,Z6414,Z2084,Z2084⟩,⟨Z2978,(R (R Z7212 u88 88) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z503,Z4490,Z503,Z503⟩,⟨Z1363,(R Z5569 u90 90),Z1363,Z1363⟩,⟨(R u44 Z2249 44),(R (R (R Z6717 u6 6) u70 70) u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3195,(R Z7511 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4972 u76 76) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1499,Z5857,Z1499,Z1499⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z6932 u6 6) u70 70) u88 88),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3417,(R Z7852 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z965,Z5169,Z965,Z965⟩,⟨Z1765,(R (R Z6093 u6 6) u70 70),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z7041,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4170,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1195 22),Z5458,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u44 Z2137 44),Z6488,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z3014 u90 90),Z7247,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),Z4646,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1395,Z5635,Z1395,Z1395⟩,⟨Z2329,(R Z6776 u116 116),Z2329,Z2329⟩,⟨(R Z3225 u128 128),(R (R Z7539 u88 88) u104 104),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5007 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1516,Z5964,Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R (R (R Z6955 u6 6) u70 70) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨Z982,Z5215,Z982,Z982⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z6174,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7088 u88 88) u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,Z5256,Z1063,Z1063⟩,⟨(R u38 Z1930 38),Z6292,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2875,Z7131,Z2875,Z2875⟩⟩,⟨⟨(R u8 (R Z375 u6 6) 8),Z4338,(R u8 (R Z375 u6 6) 8),(R u8 (R Z375 u6 6) 8)⟩,⟨Z1290,Z5502,Z1290,Z1290⟩,⟨Z2168,Z6578,Z2168,Z2168⟩,⟨(R u44 Z3085 44),Z7341,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4918 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1425,Z5741,Z1425,Z1425⟩,⟨(R u38 Z2366 38),(R (R Z6891 u6 6) u70 70),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3265 63),(R Z7636 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5049 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6022,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2593 u116 116),(R (R Z6986 u6 6) u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1091 22),Z5299,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R Z2028 u104 104),(R (R Z6376 u88 88) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),(R Z7185 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,(R Z4415 u90 90),Z455,Z455⟩,⟨Z1306,(R Z5538 u90 90),Z1306,Z1306⟩,⟨(R u44 Z2191 44),Z6668,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),(R Z7489 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z710,(R Z4953 u76 76),Z710,Z710⟩,⟨Z1470,Z5835,Z1470,Z1470⟩,⟨(R Z2400 u102 102),(R (R Z6913 u6 6) u70 70),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3328,(R Z7717 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z5107 u90 90),Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6060 u6 6) u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u36 36),(R (R (R Z7018 u6 6) u70 70) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4110 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),(R Z5428 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2110,Z6428,Z2110,Z2110⟩,⟨Z2986,Z7216,Z2986,Z2986⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4506,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1369,(R Z5575 u90 90),Z1369,Z1369⟩,⟨(R u44 Z2258 44),(R (R (R Z6728 u6 6) u70 70) u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3202,(R Z7518 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4977 u76 76) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1504,Z5865,Z1504,Z1504⟩,⟨(R u49 Z2509 49),(R (R (R Z6939 u6 6) u70 70) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3437⟩,⟨⟨Z970,Z5178,Z970,Z970⟩,⟨(R Z1789 u36 36),(R (R Z6098 u6 6) u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u22 Z2757 22),(R Z7050 u116 116),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4194,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1199 8),Z5462,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2142,Z6496,Z2142,Z2142⟩,⟨Z3018,(R Z7276 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u44 Z581 44),Z4694,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1399,Z5650,Z1399,Z1399⟩,⟨Z2345,(R Z6802 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),(R Z5011 u76 76),(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u22 Z1520 22),(R Z5974 u88 88),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2541,(R (R Z6959 u6 6) u70 70),Z2541,Z2541⟩,Z3496⟩,⟨⟨Z986,Z5221,Z986,Z986⟩,⟨(R u38 Z1874 38),Z6184,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2814 63),(R Z7094 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),Z5263,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z1938 38),(R Z6350 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2884,(R Z7156 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u8 (R Z379 u6 6) 8),Z4354,(R u8 (R Z379 u6 6) 8),(R u8 (R Z379 u6 6) 8)⟩,⟨Z1294,Z5506,Z1294,Z1294⟩,⟨Z2172,(R Z6604 u104 104),Z2172,Z2172⟩,⟨(R u44 Z3091 44),(R Z7395 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z671,(R Z4924 u76 76),Z671,Z671⟩,⟨(R (R Z1441 u76 76) u90 90),Z5749,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2378,(R (R Z6899 u6 6) u70 70),Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z7646,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1628,(R (R Z6032 u6 6) u70 70),Z1628,Z1628⟩,⟨(R u49 Z2610 49),(R (R Z6991 u6 6) u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4054 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨Z2038,(R Z6396 u88 88),Z2038,Z2038⟩,⟨(R u113 Z2953 113),(R Z7195 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z472,Z4438,Z472,Z472⟩,⟨Z1310,(R Z5559 u90 90),Z1310,Z1310⟩,⟨(R Z2237 u108 108),Z6700,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7499 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4959 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1480,Z5841,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6917 u6 6) u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3357,Z7755,Z3357,Z3357⟩⟩,⟨⟨Z940,(R Z5113 u90 90),Z940,Z940⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6068 u6 6) u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7025 u6 6) u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩⟩,⟨⟨⟨Z139,(R Z4118 u76 76),Z139,Z139⟩,⟨(R u22 Z1184 22),Z5440,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2121,Z6448,Z2121,Z2121⟩,⟨Z2994,Z7226,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z519 15),Z4534,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1376,(R Z5581 u90 90),Z1376,Z1376⟩,⟨Z2300,Z6738,Z2300,Z2300⟩,⟨Z3210,(R Z7522 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z746 79),(R Z4989 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1508 22),Z5869,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2525 113),(R (R (R Z6946 u6 6) u70 70) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3455⟩,⟨⟨Z974,Z5186,Z974,Z974⟩,⟨(R u100 Z1799 100),Z6108,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u22 Z2768 22),Z7069,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3699⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),Z4210,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1236,Z5486,Z1236,Z1236⟩,⟨Z2146,Z6512,Z2146,Z2146⟩,⟨(R u63 Z3037 63),(R Z7293 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z4712,Z618,Z618⟩,⟨Z1403,Z5690,Z1403,Z1403⟩,⟨(R u38 Z2350 38),(R Z6811 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),(R Z7556 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z5033 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1542,Z5984,Z1542,Z1542⟩,⟨(R u49 Z2545 49),(R (R Z6971 u6 6) u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3512⟩,⟨⟨Z990,(R Z5231 u90 90),Z990,Z990⟩,⟨Z1897,Z6194,Z1897,Z1897⟩,⟨(R u127 Z2837 127),(R Z7104 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1077 22),Z5267,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1977,(R Z6358 u88 88),Z1977,Z1977⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),Z7169,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4374 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1298,(R Z5514 u90 90),Z1298,Z1298⟩,⟨Z2182,Z6622,Z2182,Z2182⟩,⟨(R (R Z3119 u116 116) u128 128),Z7412,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z694,(R Z4930 u76 76),Z694,Z694⟩,⟨(R (R Z1446 u76 76) u90 90),Z5819,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2386,(R (R (R Z6903 u6 6) u70 70) u88 88),Z2386,Z2386⟩,⟨(R u63 Z3273 63),(R Z7671 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u22 Z877 22),Z5071,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1644,(R (R Z6040 u6 6) u70 70),Z1644,Z1644⟩,⟨(R u113 Z2635 113),(R (R (R Z6998 u6 6) u70 70) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3594⟩⟩,⟨⟨⟨Z88,(R (R Z4066 u76 76) u90 90),Z88,Z88⟩,⟨Z1151,Z5308,Z1151,Z1151⟩,⟨(R u38 (R u8 Z2045 8) 38),Z6406,(R u38 (R u8 Z2045 8) 38),(R u38 (R u8 Z2045 8) 38)⟩,⟨Z2961,(R Z7205 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z481,Z4466,Z481,Z481⟩,⟨Z1355,(R Z5563 u90 90),Z1355,Z1355⟩,⟨(R u44 Z2243 44),(R (R Z6713 u6 6) u70 70),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3164 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4964 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1494,Z5850,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6925 u6 6) u70 70) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3395,(R Z7799 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z950,Z5137,Z950,Z950⟩,⟨(R Z1736 u36 36),(R (R Z6080 u6 6) u70 70),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z7036 u6 6) u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4138,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u8 Z1190 8),Z5451,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨Z2133,(R Z6468 u104 104),Z2133,Z2133⟩,⟨Z3005,Z7236,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z551 79),Z4550,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1390,(R Z5586 u90 90),Z1390,Z1390⟩,⟨Z2318,(R Z6750 u88 88),Z2318,Z2318⟩,⟨Z3221,(R (R Z7528 u88 88) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z750 79),(R Z5001 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1512,(R (R Z5954 u6 6) u70 70),Z1512,Z1512⟩,⟨(R u113 Z2529 113),(R (R (R Z6950 u6 6) u70 70) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3462⟩,⟨⟨Z978,Z5191,Z978,Z978⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z6144 u104 104),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨Z2790,(R Z7083 u88 88),Z2790,Z2790⟩,Z3733⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4238,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z5491,Z1274,Z1274⟩,⟨(R u44 Z2150 44),Z6532,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3051 127),(R Z7309 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4724,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1407,Z5728,Z1407,Z1407⟩,⟨(R u38 Z2356 38),Z6827,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3255 127),(R Z7566 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5038 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5992,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z6978 u6 6) u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3536⟩,⟨⟨Z1004,Z5239,Z1004,Z1004⟩,⟨(R Z1919 u102 102),(R Z6208 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2847 127),Z7116,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5246,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z1926 38),Z6228,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2860,Z7124,Z2860,Z2860⟩⟩,⟨⟨(R u8 Z360 8),Z4318,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1286 u90 90),Z5497,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2155,Z6568,Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z7332,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4907 u76 76) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1412,Z5737,Z1412,Z1412⟩,⟨(R u38 Z2363 38),(R (R (R Z6887 u6 6) u70 70) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3260 127),(R Z7617 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6008,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z6983 u6 6) u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1085 22),Z5294,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2024 u104 104),(R Z6370 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2929 49),Z7176,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4410 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1303,(R Z5529 u90 90),Z1303,Z1303⟩,⟨Z2187,(R Z6652 u104 104),Z2187,Z2187⟩,⟨(R u63 Z3125 63),(R Z7437 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z704,(R Z4935 u76 76),Z704,Z704⟩,⟨Z1467,Z5826,Z1467,Z1467⟩,⟨(R Z2396 u102 102),(R (R Z6908 u6 6) u70 70),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3324,(R Z7685 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R Z914 u90 90),Z5100,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z6050 u6 6) u70 70),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R Z2670 u36 36),(R (R Z7012 u6 6) u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4094 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,(R Z5420 u90 90),Z1171,Z1171⟩,⟨Z2105,Z6416,Z2105,Z2105⟩,⟨Z2981,(R Z7213 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4494,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1364,(R Z5570 u90 90),Z1364,Z1364⟩,⟨(R u44 Z2252 44),(R (R Z6718 u6 6) u70 70),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3199,(R Z7512 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4973 u76 76) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1500,Z5858,Z1500,Z1500⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6934 u6 6) u70 70),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3418⟩,⟨⟨Z966,Z5174,Z966,Z966⟩,⟨Z1784,(R (R Z6094 u6 6) u70 70),Z1784,Z1784⟩,⟨(R u113 Z2745 113),Z7042,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4174,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 (R u8 Z1196 8) 22),Z5459,(R u22 (R u8 Z1196 8) 22),(R u22 (R u8 Z1196 8) 22)⟩,⟨(R u44 Z2138 44),Z6490,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3015 u90 90),(R Z7254 u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u44 Z569 44),Z4678,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1396,Z5636,Z1396,Z1396⟩,⟨Z2342,(R Z6794 u88 88),Z2342,Z2342⟩,⟨(R Z3226 u128 128),(R Z7544 u88 88),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u79 Z755 79),(R Z5008 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u22 Z1517 22),Z5968,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2536 113),(R (R (R (R Z6956 u6 6) u70 70) u88 88) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩,⟨⟨Z983,Z5218,Z983,Z983⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z6178 u88 88),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7089 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z5260,Z1064,Z1064⟩,⟨(R u38 Z1932 38),(R Z6294 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2878,Z7133,Z2878,Z2878⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z4341,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1291,Z5503,Z1291,Z1291⟩,⟨Z2169,(R Z6590 u116 116),Z2169,Z2169⟩,⟨Z3086,(R Z7359 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),(R Z4919 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1427,Z5744,Z1427,Z1427⟩,⟨(R u38 Z2368 38),(R (R Z6893 u6 6) u70 70),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3266 63),(R Z7640 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5051 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1606,Z6026,Z1606,Z1606⟩,⟨Z2594,(R (R Z6988 u6 6) u70 70),Z2594,Z2594⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1094 22),Z5300,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u38 Z2032 38),(R Z6386 u88 88),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2946 113),Z7186,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,(R Z4416 u90 90),Z459,Z459⟩,⟨Z1307,(R Z5539 u90 90),Z1307,Z1307⟩,⟨Z2229,Z6672,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z7490 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z713,(R Z4954 u76 76),Z713,Z713⟩,⟨Z1471,Z5836,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6914 u6 6) u70 70) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3351,(R Z7731 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z925,(R Z5108 u90 90),Z925,Z925⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6062 u6 6) u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R (R (R (R Z7019 u6 6) u70 70) u104 104) u116 116),Z2700,Z2700⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4112 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),(R Z5429 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2112,Z6442,Z2112,Z2112⟩,⟨Z2989,Z7217,Z2989,Z2989⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4510,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1370,(R Z5577 u90 90),Z1370,Z1370⟩,⟨(R u44 Z2261 44),(R (R Z6729 u6 6) u70 70),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3203,(R (R Z7519 u88 88) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),(R Z4980 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1505 22),Z5866,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2514 49),(R (R (R Z6943 u6 6) u70 70) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨Z971,Z5179,Z971,Z971⟩,⟨(R u100 Z1796 100),(R (R Z6100 u6 6) u70 70),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u38 (R u22 Z2763 22) 38),Z7052,(R u38 (R u22 Z2763 22) 38),(R u38 (R u22 Z2763 22) 38)⟩,Z3686⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4198 u90 90),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u8 Z1201 8),Z5463,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2143,Z6498,Z2143,Z2143⟩,⟨(R u63 Z3025 63),(R Z7277 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z584 44),Z4698,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1400,Z5651,Z1400,Z1400⟩,⟨Z2347,(R (R Z6803 u88 88) u116 116),Z2347,Z2347⟩,⟨(R u63 Z3233 63),(R (R Z7550 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z5029 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1529,(R Z5976 u88 88),Z1529,Z1529⟩,⟨(R u49 Z2542 49),(R (R Z6960 u6 6) u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3498⟩,⟨⟨Z987,(R Z5222 u90 90),Z987,Z987⟩,⟨(R u38 Z1879 38),Z6186,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2815 63),Z7096,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),Z5264,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 Z1941 38),(R Z6352 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7157 u104 104),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z406,Z4356,Z406,Z406⟩,⟨Z1295,Z5507,Z1295,Z1295⟩,⟨Z2179,Z6606,Z2179,Z2179⟩,⟨Z3093,(R Z7400 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z690,(R Z4925 u76 76),Z690,Z690⟩,⟨(R (R Z1443 u76 76) u90 90),Z5750,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2380,(R (R Z6900 u6 6) u70 70),Z2380,Z2380⟩,⟨(R u63 Z3270 63),Z7650,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z864,(R Z5056 u76 76),Z864,Z864⟩,⟨Z1629,(R (R Z6034 u6 6) u70 70),Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R (R Z6993 u6 6) u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4061 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,Z5304,Z1130,Z1130⟩,⟨(R u8 Z2039 8),(R Z6400 u88 88),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2955 113),(R Z7202 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z475,Z4454,Z475,Z475⟩,⟨Z1311,(R Z5560 u90 90),Z1311,Z1311⟩,⟨(R Z2238 u108 108),(R Z6706 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7500 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4960 u76 76),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1481,Z5847,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6918 u6 6) u70 70) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3359,Z7758,Z3359,Z3359⟩⟩,⟨⟨Z941,(R Z5114 u90 90),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6070 u6 6) u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7032 u6 6) u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,⟨(R u22 (R u8 Z1185 8) 22),Z5441,(R u22 (R u8 Z1185 8) 22),(R u22 (R u8 Z1185 8) 22)⟩,⟨Z2122,Z6450,Z2122,Z2122⟩,⟨Z2997,Z7227,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z524 15),Z4538,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1387,(R Z5582 u90 90),Z1387,Z1387⟩,⟨Z2303,(R Z6741 u104 104),Z2303,Z2303⟩,⟨Z3211,(R Z7523 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z747 79),(R Z4991 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u22 Z1509 22),Z5870,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2526 113),(R (R (R Z6947 u6 6) u70 70) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨Z975,Z5187,Z975,Z975⟩,⟨(R u100 Z1800 100),Z6120,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z7075 u104 104),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,Z3703⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4222,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1238,Z5488,Z1238,Z1238⟩,⟨(R u44 Z2147 44),Z6518,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3045 127),Z7296,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4714,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1404,Z5702,Z1404,Z1404⟩,⟨Z2351,Z6818,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7562 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z5034 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5986,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z6972 u6 6) u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3528⟩,⟨⟨Z991,(R Z5232 u90 90),Z991,Z991⟩,⟨Z1912,Z6196,Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z7106,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1078 22),Z5288,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1978,(R Z6360 u88 88),Z1978,Z1978⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R Z7170 u116 116),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4378 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,(R Z5518 u90 90),Z1299,Z1299⟩,⟨(R Z2183 u108 108),Z6624,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7416 u104 104),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4931 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1447,Z5820,Z1447,Z1447⟩,⟨Z2387,(R (R Z6904 u6 6) u70 70),Z2387,Z2387⟩,⟨(R u63 Z3274 63),(R Z7672 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z888,Z5091,Z888,Z888⟩,⟨(R Z1653 u88 88),(R (R Z6042 u6 6) u70 70),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),(R (R Z6999 u6 6) u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4070 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,Z5309,Z1153,Z1153⟩,⟨(R u38 (R u8 Z2046 8) 38),Z6408,(R u38 (R u8 Z2046 8) 38),(R u38 (R u8 Z2046 8) 38)⟩,⟨Z2965,(R Z7206 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z483,Z4470,Z483,Z483⟩,⟨Z1356,(R Z5564 u90 90),Z1356,Z1356⟩,⟨(R u44 Z2245 44),(R (R Z6714 u6 6) u70 70),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3166 127),(R Z7508 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4965 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1495,Z5851,Z1495,Z1495⟩,⟨Z2454,(R (R (R Z6929 u6 6) u70 70) u116 116),Z2454,Z2454⟩,⟨Z3397,(R Z7829 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z951,Z5141,Z951,Z951⟩,⟨(R u100 Z1752 100),(R (R Z6088 u6 6) u70 70),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2738 113),Z7038,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4142,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u8 Z1192 8),Z5452,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨Z2134,Z6478,Z2134,Z2134⟩,⟨Z3008,Z7237,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z555 79),Z4630,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,Z5601,Z1392,Z1392⟩,⟨Z2319,Z6752,Z2319,Z2319⟩,⟨Z3222,(R Z7529 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),(R Z5004 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1513,(R (R Z5956 u6 6) u70 70),Z1513,Z1513⟩,⟨(R u113 Z2530 113),(R (R (R Z6951 u6 6) u70 70) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨Z979,(R Z5208 u90 90),Z979,Z979⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6148,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2800 u102 102),(R Z7084 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3735⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4239,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z5492,Z1280,Z1280⟩,⟨(R u44 Z2151 44),Z6534,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3056 127),(R Z7310 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4726,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1408,Z5732,Z1408,Z1408⟩,⟨(R u38 Z2357 38),Z6837,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3256 127),Z7567,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z5039 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5994,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R (R (R Z6979 u6 6) u70 70) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3538⟩,⟨⟨Z1010,Z5241,Z1010,Z1010⟩,⟨(R Z1920 u102 102),Z6210,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2849 127),Z7117,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25403 ok25403)
