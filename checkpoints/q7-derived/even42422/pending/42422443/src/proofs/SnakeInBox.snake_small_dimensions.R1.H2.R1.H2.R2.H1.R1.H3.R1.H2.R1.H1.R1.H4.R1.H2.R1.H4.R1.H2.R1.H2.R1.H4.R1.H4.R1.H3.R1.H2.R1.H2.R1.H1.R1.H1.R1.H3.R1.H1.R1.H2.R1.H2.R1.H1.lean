import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s33037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 909828289731313684) (lf 57349)) (node (lf 1368103) (lf 117653515894808) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 954876376337989684) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 1099000916034355242) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885804043) (lf 3449251) (lf 8707908129171172032550) (lf 2885804043)) (node (lf 35737416622097) (lf 927837185984806940) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 119860592590926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623476) (lf 1062957271447494724) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570207763) (lf 12885450816) (lf 111056849027120) (lf 5570207763)) (node (lf 138001394393243) (lf 100059182432300) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 860278797419986952) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 666607517815701512) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 981863889644191760) (lf 1062952873400959036) (lf 14698111123)) (node (lf 1459221259480481796) (lf 11677368366) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 860278798225293332) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 7231889365801174908940) (lf 3490077) (lf 3490077)))) (node (node (node (lf 873778601320824964) (lf 3490135) (lf 972885281584218132) (lf 873778601320824964)) (node (lf 15637733513) (lf 1135002771930857496) (lf 15637733513) (lf 15637733513)) (node (lf 8929206032956583854226) (lf 8855301946572114755638) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 134155384815664) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740152582149) (lf 3539327) (lf 1098979475557613610) (lf 24740152582149)) (node (lf 92487031319405306755432466) (lf 864793387331960860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961242) (lf 131956025983066) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121530463204868280) (lf 122610043666506) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29138736029715) (lf 864770297587499024) (lf 1099005860212703280) (lf 29138736029715)) (node (lf 68723570860077) (lf 1008906378532012076) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709733) (lf 1004413776705437704) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 891787497708060680) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127537679366701088780) (lf 8855301925681393827856) (lf 8707908145663846449220) (lf 85837127537679366701088780)) (node (lf 1035941177349128326) (lf 105564793733166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314407980) (lf 945837291984273428) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309867) (lf 9002812825677532119052) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1613957) (lf 3539297) (lf 1098959680724238356) (lf 1613957)) (node (lf 128655344099466) (lf 15033171992) (lf 128655344099466) (lf 128655344099466)) (node (lf 134704738771155) (lf 116560715481146) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028069) (lf 122609640865874) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301723143) (lf 13086588952) (lf 1062947375842476080) (lf 5301723143)) (node (lf 1387172460461703188) (lf 14630469660) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 68725987057693) (lf 8855419053356566134862) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 14496292956) (lf 16846250171) (lf 16846250171))) (node (node (lf 116558232961156) (lf 981863889643995152) (lf 1044938479991849020) (lf 116558232961156)) (node (lf 16912982202) (lf 1116998268757737516) (lf 16912982202) (lf 16912982202)) (node (lf 15638257863) (lf 1004393985764278284) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 7453331357280361742344) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 8855391997673941401616) (lf 1319055) (lf 1319055)) (node (lf 1663173) (lf 8265105211006091182126) (lf 1663173) (lf 1663173)) (node (lf 7449960527) (lf 860285396503117862) (lf 7449960527) (lf 7449960527)) (node (lf 3391797) (lf 1044953870201847820) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 1098969576328527910) (lf 13355901063)) (node (lf 26941189316623) (lf 100059182366748) (lf 26941189316623) (lf 26941189316623)) (node (lf 47834326425623) (lf 138551351017536) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 1062972120223285308) (lf 7986798647) (lf 7986798647))) (node (node (lf 26939175837705) (lf 1135014320159031342) (lf 1044938474622779440) (lf 26939175837705)) (node (lf 16711622839) (lf 1135026961187029020) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348640) (lf 9150666042126304673878) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245805) (lf 1099005867393450088) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13745439023113) (lf 1116971880478507024) (lf 134154915610740) (lf 13745439023113)) (node (lf 106115557171361) (lf 1080980466318344236) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905372803303) (lf 909832137485139980) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 6124985642184786214924) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 105557411463192) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 954865381221548084) (lf 16040714443) (lf 16040714443)) (node (lf 70926084186217) (lf 1062940778773078054) (lf 70926084186217) (lf 70926084186217)) (node (lf 3473729) (lf 8560054943508725055508) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 1044936278552674324) (lf 155659)) (node (lf 10847144912192639614982) (lf 136347495268376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102157552558725185994768402) (lf 1135020364117164084) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332435) (lf 107764957872176) (lf 8255332435) (lf 8255332435))) (node (node (lf 9597722763) (lf 3187075) (lf 846770192460939306) (lf 9597722763)) (node (lf 62126769446957) (lf 1080959575597105180) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 138552290541646) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775554793) (lf 909835989198389318) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82814444134824463330082835) (lf 16107044931) (lf 115454895603760) (lf 82814444134824463330082835)) (node (lf 9224227824150620029082) (lf 113254932578348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 105012487651336) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 747672308155727880) (lf 2056431) (lf 2056431))) (node (node (lf 981886983751221386) (lf 100065222246416) (lf 9003074060844199149628) (lf 981886983751221386)) (node (lf 1026937276495052932) (lf 1008901980485484590) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 81370236190740) (lf 16040943819) (lf 16040943819)) (node (lf 3473695) (lf 101164465389580) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 891794096254402580) (lf 4630585349)) (node (lf 15637880969) (lf 12214255640) (lf 15637880969) (lf 15637880969)) (node (lf 64327672045651) (lf 131953610063926) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159669) (lf 1004410480989077554) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9887652990688889487364) (lf 79169333854224) (lf 8707709972986590625834) (lf 9887652990688889487364)) (node (lf 102266796662930) (lf 1116994970222805020) (lf 102266796662930) (lf 102266796662930)) (node (lf 999919527894007962) (lf 136354475212896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8389615707) (lf 1044946171204460618) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 1080943082922508304) (lf 1098979476094484530) (lf 46731190542357)) (node (lf 68723839311925) (lf 12482723884) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 122604674056200) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 74772965097480) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 116557896908816) (lf 9003074068540780544074) (lf 85837127663781805736230924)) (node (lf 58829979639883) (lf 9150449847353957941294) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 81370236551188) (lf 16175177963) (lf 16175177963)) (node (lf 3408175) (lf 118759604977676) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 765703199339659302) (lf 2617319431)) (node (lf 59926672416811) (lf 1008919572671741976) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704470319253) (lf 8043735281518988918842) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 127556168122472) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 11745239183) (lf 3490021411) (lf 108863999754288) (lf 11745239183)) (node (lf 11437512784544503578646) (lf 16912449564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 8265123246295321624660) (lf 1826911) (lf 1826911)) (node (lf 68727732084845) (lf 129757339123820) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910023) (lf 1134986279256293392) (lf 1044942878038360132) (lf 1677910023)) (node (lf 516151) (lf 14362001452) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 76972189679628) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 9002857859474782650376) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 1941701) (lf 9150593962542034059310) (lf 1941701) (lf 1941701)) (node (lf 16175194347) (lf 860290894061338662) (lf 16175194347) (lf 16175194347)) (node (lf 3424567) (lf 9003074034455920082956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 7231970444888118886438) (lf 13745036271623)) (node (lf 91277957943849737030778894) (lf 113254932512796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748167) (lf 8855392024062220468288) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 909834889686761540) (lf 16712130775) (lf 16712130775))) (node (node (lf 79724190736521) (lf 116553870114851) (lf 909834881834975280) (lf 79724190736521)) (node (lf 33539064487979) (lf 1117024657037197340) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272225) (lf 9150666047623862812768) (lf 15101272225) (lf 15101272225)) (node (lf 139105000128748) (lf 6272523563778688778248) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1261025489527685140) (lf 95667175669776) (lf 1099005864776204392) (lf 1261025489527685140)) (node (lf 106115624272032) (lf 1117010363385823276) (lf 106115624272032) (lf 106115624272032)) (node (lf 16175145189) (lf 118756651819020) (lf 16175145189) (lf 16175145189)) (node (lf 3277077) (lf 7231790286609372577804) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 123151744991256) (lf 4362346513) (lf 4362346513)) (node (lf 16040714383) (lf 12885426228) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242088) (lf 1099000915765919782) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 882786895388868628) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 7305757411287486660628) (lf 1138821)) (node (lf 12282290311) (lf 864786790262095896) (lf 12282290311) (lf 12282290311)) (node (lf 133605092925651) (lf 1135023662652096564) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 14966030384) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 3416479) (lf 93464662769706) (lf 11476787339)) (node (lf 11216124826914795126800) (lf 426012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136354006221012) (lf 131955623329876) (lf 136354006221012) (lf 136354006221012)) (node (lf 136905775325369) (lf 122608834805830) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 1008926176385433690) (lf 14496268336) (lf 14161191059)) (node (lf 35738222026805) (lf 131948911951916) (lf 35738222026805) (lf 35738222026805)) (node (lf 1089999768121016514) (lf 122607895642120) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2023647) (lf 765686706665242632) (lf 2023647) (lf 2023647))) (node (node (lf 18143888187405) (lf 102264245534736) (lf 945863680062013508) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 7822239238048180518958) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 846758100181942292) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 909804095509233676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 945837291782946836) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 12885426200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 8855401025763917086774) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 1098983324385181746) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731940491) (lf 107212047810576) (lf 8707908131370195288106) (lf 9731940491)) (node (lf 1089973376620322962) (lf 954868679756480540) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555817045) (lf 138555109113976) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 1098989367538212938) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 783705503086903312) (lf 1044953872751984690) (lf 46732801187861)) (node (lf 33538661785629) (lf 1080966172666970156) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876165) (lf 1062924286098661384) (lf 1876165) (lf 1876165)) (node (lf 3162371) (lf 8560090965708674318344) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 131951059927056) (lf 134154915053660) (lf 778273)) (node (lf 12175328519691862294538) (lf 131953073193006) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 1062930883168428052) (lf 16980517101) (lf 16980517101)) (node (lf 3178801) (lf 1098979473544347660) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 101166210220070) (lf 4765048839)) (node (lf 33538393350157) (lf 1008926169741606936) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704470204565) (lf 9150666026733141884986) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 129757338861676) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11745222791) (lf 360483) (lf 12348784688) (lf 11745222791)) (node (lf 135802102669491) (lf 981901273039798300) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 8855446078252865290324) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 129749620613212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659603) (lf 837748699420786704) (lf 118760813297738) (lf 5838659603)) (node (lf 1564855) (lf 16643981356) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 122607895674892) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 8560199052099731406856) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 8855446040869469945872) (lf 1826967) (lf 1826967)) (node (lf 129755929673868) (lf 9298276001523035996206) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 1004413778718703654) (lf 16040943823) (lf 16040943823)) (node (lf 3391803) (lf 747678908178284564) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907719) (lf 3539313) (lf 8707709970787567370278) (lf 9731907719)) (node (lf 855780147877691534) (lf 131948911886364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 8855419045659984740416) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 118760409915460) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 131948911951907) (lf 1044942872669356080) (lf 9731940489)) (node (lf 94902964506261946789871642) (lf 837765192095219756) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942181) (lf 122606687084582) (lf 942181) (lf 942181)) (node (lf 139104597409980) (lf 7231754255613330292744) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1946378259) (lf 9150368766067990708240) (lf 882808887232200764) (lf 1946378259)) (node (lf 680003) (lf 1080987063388209196) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1044940126306500620) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 9002677717688710758412) (lf 3424537) (lf 3424537))) (node (node (lf 15100813457) (lf 95660598984728) (lf 15100813457) (lf 15100813457)) (node (lf 1974479) (lf 13825065012) (lf 1974479) (lf 1974479)) (node (lf 13577380161132323209264) (lf 882798991828877354) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3293509) (lf 81370034864148) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 846758099980615700) (lf 1204359)) (node (lf 1515687) (lf 981880382318559256) (lf 1515687) (lf 1515687)) (node (lf 133605092909203) (lf 1080987063388209204) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 129749620351024) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 3383707) (lf 6936777505910978658346) (lf 1155085)) (node (lf 63225610018867) (lf 138546787024924) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133398278219) (lf 131955757547606) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933528) (lf 1098987168514957382) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161240211) (lf 79167790186512) (lf 127550328897584) (lf 14161240211)) (node (lf 33539064504365) (lf 927841584031383596) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258181) (lf 891817738707189768) (lf 7047258181) (lf 7047258181)) (node (lf 1827007) (lf 801715503818473480) (lf 1827007) (lf 1827007))) (node (node (lf 51129237020685) (lf 9150422809263519252496) (lf 1098997069488488516) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 9297978763947629002798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722712109) (lf 891794096455729172) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326247) (lf 1044912086343614476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 1062968269248233492) (lf 10000375941)) (node (lf 129205167055019) (lf 13825064984) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 7822284280641524072506) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 122608701341764) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973579) (lf 13087408144) (lf 882803388063301680) (lf 1140973579)) (node (lf 64325524299797) (lf 1116998268757737500) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294557) (lf 9298113889528636407886) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 1044957723190165586) (lf 16980598971) (lf 16980598971))) (node (node (lf 10000416900) (lf 864770297587531792) (lf 882808893406216252) (lf 10000416900)) (node (lf 139101174472891) (lf 954868679756480556) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274535) (lf 666609717040283660) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 118759604944904) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 8043708236831480463376) (lf 188431) (lf 188431)) (node (lf 15772377291) (lf 9150512897748741242926) (lf 15772377291) (lf 15772377291)) (node (lf 7584211051) (lf 860280998456541222) (lf 7584211051) (lf 7584211051)) (node (lf 3162419) (lf 8560136003903971360780) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 118758396264486) (lf 13355786375)) (node (lf 11068532865974057410602) (lf 1117024657037197336) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1098995421161226388) (lf 119859653066816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147479) (lf 909830485197799484) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 107214061076526) (lf 882808885621522480) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 1135023662652096540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 9298239993616737894484) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 1062977068226936936) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 954842291477250064) (lf 115461069701202) (lf 12282159239)) (node (lf 11806492703664705601584) (lf 1117005965339246636) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1621357445551800420) (lf 1004410478438940684) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326221) (lf 1098953083654471688) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 9298239956233342550032) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339946054) (lf 1008906378532012084) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040714415) (lf 122606687322150) (lf 16040714415) (lf 16040714415)) (node (lf 3350935) (lf 6936741465019331723284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 8707755006783841157158) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 819750793317302300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 9150666030031676768320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1044942878508122180) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 878304194132918326) (lf 108857825738800) (lf 1204243)) (node (lf 103916399648923) (lf 1008901980485435436) (lf 103916399648923) (lf 103916399648923)) (node (lf 876579) (lf 860264503768612872) (lf 876579) (lf 876579)) (node (lf 1056863) (lf 666607514862911496) (lf 1056863) (lf 1056863))) (node (node (lf 6107127827) (lf 864770297587728400) (lf 8707755018878469062716) (lf 6107127827)) (node (lf 1728707) (lf 1135039055815114796) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 1062926485121916940) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 8707610877302113878028) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 105557411594264) (lf 352291) (lf 352291)) (node (lf 1843345) (lf 15033172020) (lf 1843345) (lf 1843345)) (node (lf 16175194345) (lf 122610043404330) (lf 16175194345) (lf 16175194345)) (node (lf 3227975) (lf 828760197903564820) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 945857086750343188) (lf 90117)) (node (lf 56628540203047) (lf 119852807585816) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618231379) (lf 981897974504865844) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 122607492284464) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 3473785) (lf 9003074048749571244070) (lf 2885902347)) (node (lf 62126769446959) (lf 954858784151683100) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709622509781) (lf 123159127523406) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988264583272) (lf 1062972120760156228) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3422773267) (lf 13087801408) (lf 1044946171204288560) (lf 3422773267)) (node (lf 102816351084699) (lf 102258474123308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 1004393985495842824) (lf 1925349) (lf 1925349)) (node (lf 909407) (lf 8559955857719852957704) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 1008885487811067920) (lf 1098981670956793916) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 927837185984856110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 1004393986301149204) (lf 16846266603) (lf 16846266603)) (node (lf 3522845) (lf 8560054939110678544396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3539287) (lf 882786896999645204) (lf 1089541)) (node (lf 1515657) (lf 105557411659800) (lf 1515657) (lf 1515657)) (node (lf 8929206034056095482002) (lf 116560447045686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 105015709941810) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957921293) (lf 107212047581200) (lf 7231970447087142141994) (lf 24740957921293)) (node (lf 102816619585683) (lf 12482723868) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 136354072559706) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 111057050501194) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074131) (lf 9663873040) (lf 1099008059235991600) (lf 46730922074131)) (node (lf 68723570860061) (lf 1080963973643681836) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 1004418174752014344) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 909801896485978120) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663781805736280084) (lf 9150449830861283524624) (lf 9003056050843736145988) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 7600923345159537033262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 1004418175557320724) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440941) (lf 846777894411141132) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3162467) (lf 8707908119275567382548) (lf 1105927)) (node (lf 1053944579064422538) (lf 16107044888) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119311307530389) (lf 123157785346106) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104933028053) (lf 14497079480) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301985295) (lf 107214061027352) (lf 1098976173398310960) (lf 5301985295)) (node (lf 1387172460931489812) (lf 15033171996) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 68725718556701) (lf 9298167932724164952142) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 14967046236) (lf 16846119099) (lf 16846119099))) (node (node (lf 14228299908) (lf 1008885487810871312) (lf 1062952878501363772) (lf 14228299908)) (node (lf 16913006781) (lf 1135012667535654956) (lf 16913006781) (lf 16913006781)) (node (lf 15638257831) (lf 860280996711710732) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 846751502910849032) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 9150539902853831098384) (lf 1564833) (lf 1564833)) (node (lf 1941707) (lf 9150548926545760272430) (lf 1941707) (lf 1941707)) (node (lf 7449927727) (lf 1004400584578973734) (lf 7449927727) (lf 7449927727)) (node (lf 3424565) (lf 1098997065730392076) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3211631) (lf 846777896155971622) (lf 13356032135)) (node (lf 61026049777679) (lf 102258474057756) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672326) (lf 8043708263219759530048) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 1099000917242314812) (lf 7986667575) (lf 7986667575))) (node (node (lf 26940249612297) (lf 107214597963828) (lf 1062952873400696880) (lf 26940249612297)) (node (lf 16711688377) (lf 1080987063388209180) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450695200) (lf 9298167939321234718810) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245757) (lf 1099008059235991647) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 18143619751945) (lf 1134986279256424464) (lf 127555697705052) (lf 18143619751945)) (node (lf 869299194305118368) (lf 1117009263874179116) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145191) (lf 909804096918732812) (lf 16175145191) (lf 16175145191)) (node (lf 3490065) (lf 666609713886167052) (lf 3490065) (lf 3490065))) (node (node (lf 2214797329) (lf 229400) (lf 2214797329) (lf 2214797329)) (node (lf 13893197967) (lf 1008908577555300404) (lf 13893197967) (lf 13893197967)) (node (lf 62129722695729) (lf 1062972118746890278) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506497) (lf 801722100888240148) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3359055) (lf 1062950677062189076) (lf 286739)) (node (lf 12282355879) (lf 138546786959384) (lf 12282355879) (lf 12282355879)) (node (lf 102158438002440724053245970) (lf 981901273039798324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332403) (lf 122608700391472) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403029131) (lf 3219847) (lf 882798990016774186) (lf 10403029131)) (node (lf 62125695672337) (lf 1116988373152940060) (lf 62125695672337) (lf 62125695672337)) (node (lf 1117015867454570708) (lf 117661971955796) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775554777) (lf 1004418178912763974) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 16107724912) (lf 1044950569250865200) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 116553870114860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 74773166424072) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 6936723444023752441864) (lf 2056415) (lf 2056415))) (node (node (lf 15944730714125) (lf 7822239221555506102288) (lf 7453376426261984362564) (lf 15944730714125)) (node (lf 1630279) (lf 1080959575597154350) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 122605479002132) (lf 16040943787) (lf 16040943787)) (node (lf 3490079) (lf 846753699786522636) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 9002902902068126203924) (lf 1409392645)) (node (lf 127555698213000) (lf 954863182198259736) (lf 127555698213000) (lf 127555698213000)) (node (lf 51132995624981) (lf 136351656640566) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867109) (lf 122607492628530) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887652997286160605194) (lf 107212047745040) (lf 7453367404769078444074) (lf 9887652997286160605194)) (node (lf 133053390700723) (lf 1135009369000722460) (lf 133053390700723) (lf 133053390700723)) (node (lf 1126021967331868826) (lf 138553498501216) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389615675) (lf 1044957722653294666) (lf 8389615675) (lf 8389615675))) (node (node (lf 29138736029701) (lf 1116971880478343184) (lf 846774592655032370) (lf 29138736029701)) (node (lf 35738221912093) (lf 954865381221548076) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941733) (lf 1044940126038065160) (lf 1941733) (lf 1941733)) (node (lf 8657969249) (lf 1044909887320358920) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 117657408552976) (lf 118761349414994) (lf 270363)) (node (lf 12175328519692063694914) (lf 113261375242286) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 122605479362580) (lf 16980484331) (lf 16980484331)) (node (lf 3440943) (lf 101164465750028) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 6936741474914936373286) (lf 4764803079)) (node (lf 33538124898317) (lf 981901273039798296) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704738771141) (lf 8855392020763685584954) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982863588) (lf 127558315606120) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 4496719916) (lf 111063023042608) (lf 13892722831)) (node (lf 11437512784544503480342) (lf 954876376337989660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794719) (lf 8855419056655101018196) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 134155385634932) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691192343) (lf 783705503087034384) (lf 1062957276547874884) (lf 3691192343)) (node (lf 516143) (lf 14630469676) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 122604942131212) (lf 16577781927) (lf 16577781927)) (node (lf 3260681) (lf 8560172030501967134728) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 8855419019271705673744) (lf 1564827) (lf 1564827)) (node (lf 1613965) (lf 9298167915131978907694) (lf 1613965) (lf 1613965)) (node (lf 16175194343) (lf 882796792805621798) (lf 16175194343) (lf 16175194343)) (node (lf 3506487) (lf 747678905225494548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 7453331373773036159014) (lf 13745036271621)) (node (lf 96218744414351) (lf 116553870049308) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415315) (lf 9298113881832055013440) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 909834883244310596) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 116553870237748) (lf 945863679390810160) (lf 9731956877)) (node (lf 67624059232307) (lf 1135039055815114780) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709958062240) (lf 9298240000213807661152) (lf 123709958062240) (lf 123709958062240)) (node (lf 1139548161054703804) (lf 630578717843881992) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1261025489527685128) (lf 8043564121643404345360) (lf 1099008063799459948) (lf 1261025489527685128)) (node (lf 565315) (lf 1008926169741606956) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 122610043158540) (lf 16712016101) (lf 16712016101)) (node (lf 3326229) (lf 7305577262904345001996) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 131948911755288) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717255) (lf 954868679756480564) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991999184944) (lf 105014769352746) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3195205) (lf 909808493555744788) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 7453331363877431509012) (lf 1204357)) (node (lf 15503646887) (lf 11677319192) (lf 15503646887) (lf 15503646887)) (node (lf 118211795902611) (lf 1008926169741606964) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 127550328660016) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 3506557) (lf 1044928579018031146) (lf 11476885643)) (node (lf 11216124835161333678096) (lf 116553870114844) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354476007638) (lf 136353669906516) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238745) (lf 1044943978019749958) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013723795) (lf 1135026965952036954) (lf 127557845188656) (lf 12013723795)) (node (lf 35738222026797) (lf 138546787024940) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876069) (lf 882810539452432392) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 6936741458422261956616) (lf 2023615) (lf 2023615))) (node (node (lf 51129505521685) (lf 7822257235954015617040) (lf 9002956971651933814852) (lf 51129505521685)) (node (lf 12027664488512300269574) (lf 8264961095818015064110) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224444023324234301610) (lf 1004406080929234964) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227943) (lf 945832893065068556) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 9002956945263654748180) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 954868679756480536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 8855446061760190873654) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 1099000916571226162) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731940485) (lf 878301992559493136) (lf 9003056036550084984874) (lf 9731940485)) (node (lf 33538661834773) (lf 981890277923356700) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057755) (lf 8043735292514105196622) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 122610043732050) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980732527781374738436) (lf 79168327090192) (lf 8707908135768241799218) (lf 83418980732527781374738436)) (node (lf 68723570810925) (lf 1116994970222805036) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1062972116733624328) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 8707664918298619166728) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 136349106503696) (lf 1099005866923688040) (lf 221207)) (node (lf 99740291233317385788735498) (lf 136351119769646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 1062972117538930708) (lf 16980484325) (lf 16980484325)) (node (lf 3211569) (lf 7231970430594467725324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 846767993437683750) (lf 9597689991)) (node (lf 59927477755949) (lf 1135026961187029016) (lf 59927477755949) (lf 59927477755949)) (node (lf 1098997070630109380) (lf 113262583201856) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135043461982748884) (lf 134155385372788) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892968591) (lf 548908) (lf 127555697705008) (lf 13892968591)) (node (lf 135802102669479) (lf 1008922871206674460) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 9150593983432754987092) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 129757338239068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 864770297587662864) (lf 1044946176573243466) (lf 5838921751)) (node (lf 1564847) (lf 16912449580) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 846753702135431180) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195149) (lf 1098997065461956616) (lf 3195149) (lf 3195149))) (node (node (lf 1564815) (lf 9150593946049359642640) (lf 1564815) (lf 1564815)) (node (lf 1695823) (lf 12214255668) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 1004418176765280294) (lf 16040943791) (lf 16040943791)) (node (lf 3440955) (lf 8707610881700160389140) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9731907717) (lf 3539315) (lf 9002857875967457067046) (lf 9731907717)) (node (lf 1071961176664260774) (lf 136347495268380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 9298140903429819285568) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781943) (lf 122610043617348) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 131948912074804) (lf 1062957271447273520) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 864786790262095916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 14967046207) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 7305541231908302716936) (lf 1056891) (lf 1056891))) (node (node (lf 3959660571) (lf 9297942718657935556624) (lf 8560172059089269456956) (lf 3959660571)) (node (lf 1614019) (lf 1117015860944044076) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1044912086343999500) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 6272640659568023879692) (lf 3490073) (lf 3490073))) (node (node (lf 15101075617) (lf 3490021400) (lf 15101075617) (lf 15101075617)) (node (lf 1695889) (lf 14227767348) (lf 1695889) (lf 1695889)) (node (lf 13577380161132188991536) (lf 1004410480452206634) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3342661) (lf 1044916484390125588) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 8560136008302017871892) (lf 1204363)) (node (lf 1368201) (lf 1008901980485435416) (lf 1368201) (lf 1368201)) (node (lf 8929206034056162730178) (lf 1135039055815114804) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 129757338239024) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 3408255) (lf 846777896424407082) (lf 15944059559947)) (node (lf 63225878454323) (lf 12214255644) (lf 63225878454323) (lf 63225878454323)) (node (lf 67626206978123) (lf 136353804124246) (lf 67626206978123) (lf 67626206978123)) (node (lf 1121531563521933496) (lf 1099000917913403462) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14161436819) (lf 783705503086870544) (lf 129749620588592) (lf 14161436819)) (node (lf 33539064504349) (lf 954863182198259756) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 1004411577682149384) (lf 7852630117) (lf 7852630117)) (node (lf 1126035162746568894) (lf 101164196954120) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 51131384569877) (lf 105562780467216) (lf 1044942872669552708) (lf 51131384569877)) (node (lf 127008023109831) (lf 8264979110216524578862) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 1004411578487455764) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162411) (lf 1062926485121531916) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155205) (lf 3473761) (lf 1098997066267262996) (lf 1155205)) (node (lf 102266259726474) (lf 14227767320) (lf 102266259726474) (lf 102266259726474)) (node (lf 12544308438262509879316) (lf 8043645209526441345082) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028083) (lf 108864470450246) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 909824986230177840) (lf 3154255887)) (node (lf 1387141674136125460) (lf 1135012667535654940) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 68725718605853) (lf 8265105228598277226574) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 1062964968028889170) (lf 16846315739) (lf 16846315739))) (node (node (lf 116558232961156) (lf 9663905808) (lf 891816092660973628) (lf 116558232961156)) (node (lf 12886450362) (lf 981890277923356716) (lf 12886450362) (lf 12886450362)) (node (lf 6912794663) (lf 1004384090159480844) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 101164197314568) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614215221262) (lf 8265069165716397735952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698504331) (lf 8043735274921919152174) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 1004396186532397094) (lf 7584211047) (lf 7584211047)) (node (lf 3277107) (lf 8707709956493916209164) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 91265639514150) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 1135039055815114776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1098997070629994644) (lf 123158187999296) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8121147447) (lf 122610043551804) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854093) (lf 981891932828155950) (lf 891816085010481200) (lf 26939175854093)) (node (lf 9076653868811560468630) (lf 1080981565829988380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 8265123247394833252438) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 1062977062656868447) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642887) (lf 981863889644126224) (lf 14497022044) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 1135020364117164076) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621361843598311524) (lf 891817738975625228) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375377) (lf 8707908112678497615880) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 9298275985030361579536) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339945998) (lf 1080963973643681844) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855513644349823500462) (lf 1044940128051331110) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375425) (lf 7231889370199221420052) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1812045835) (lf 3375481) (lf 1098997067475222566) (lf 1812045835)) (node (lf 35737416622125) (lf 837765192095219740) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191327264458147414166) (lf 9298239982621621616704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 1044942872669577284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675923) (lf 981891933365026870) (lf 1044943972181000240) (lf 1543675923)) (node (lf 138001394393267) (lf 1080959575597105196) (lf 138001394393267) (lf 138001394393267)) (node (lf 942147) (lf 630578720997998600) (lf 942147) (lf 942147)) (node (lf 1007735) (lf 828743704423596040) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 9664102416) (lf 118759873019964) (lf 6107389979)) (node (lf 1613893) (lf 1135043453861691436) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 1062972117002059788) (lf 7449960523) (lf 7449960523)) (node (lf 3391773) (lf 765688905688498188) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 360472) (lf 417827) (lf 417827)) (node (lf 1974417) (lf 16107044916) (lf 1974417) (lf 1974417)) (node (lf 16175177961) (lf 122606955757610) (lf 16175177961) (lf 16175177961)) (node (lf 3293511) (lf 846777894948012052) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 118759605043220) (lf 286725)) (node (lf 10847144912193109418018) (lf 123151745122328) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 63228026183699) (lf 1008919572671742004) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679219) (lf 12819300400) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033385995) (lf 3506553) (lf 801734195516145706) (lf 5033385995)) (node (lf 62125695688721) (lf 981880382318559260) (lf 62125695688721) (lf 62125695688721)) (node (lf 136903762043093) (lf 131955220676686) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693423836756623464) (lf 1098986069003329604) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5570256915) (lf 15033983072) (lf 1098989367538040880) (lf 5570256915)) (node (lf 138001260109995) (lf 105557411659820) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 860280996443275272) (lf 1990885) (lf 1990885)) (node (lf 115457138689183988937637950) (lf 8707529810309797806088) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 1080943082922737680) (lf 8707908141265799938108) (lf 14698111115)) (node (lf 11953940565910645915652) (lf 954858784151732270) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 1004396185324437524) (lf 15906726091) (lf 15906726091)) (node (lf 3359007) (lf 8707628891700623392780) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3391835) (lf 8707745989688981749780) (lf 872488965)) (node (lf 1908921) (lf 426008) (lf 1908921) (lf 1908921)) (node (lf 1744981) (lf 117659958689846) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 122607895986226) (lf 2007157) (lf 2007157))) (node (node (lf 80999653353768227677749252) (lf 107212047613968) (lf 7305757423382114566186) (lf 80999653353768227677749252)) (node (lf 133603213631667) (lf 954865381221548060) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 138553095848026) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 122609103241290) (lf 8389615731) (lf 8389615731))) (node (node (lf 29139004465171) (lf 954842291477086224) (lf 846777896961278002) (lf 29139004465171)) (node (lf 35738221977645) (lf 1116992771199516716) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241477) (lf 122610043125768) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 945830694041813000) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280076) (lf 9298023783451228373008) (lf 9003074065242245660740) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 7822284274044454305838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 118757188689940) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457325) (lf 882806691430170636) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 9003056024455457079316) (lf 1006706695)) (node (lf 33538393350187) (lf 16643981336) (lf 33538393350187) (lf 33538393350187)) (node (lf 134704470319301) (lf 131953878499386) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 14967046328) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731956875) (lf 1597464) (lf 103366441533488) (lf 9731956875)) (node (lf 1499191) (lf 16107044892) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 9150666037728258162766) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9298289549712696230074) (lf 127558315868264) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 1080943082922541072) (lf 1098981675520393276) (lf 1237015)) (node (lf 532543) (lf 13825065004) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 765688908842614796) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 8560136001704948105224) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 9298113855443775946768) (lf 1826977) (lf 1826977)) (node (lf 1663117) (lf 9298140893534214635566) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 105015709843494) (lf 7449731119) (lf 7449731119)) (node (lf 3359031) (lf 8707908114877520871436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 118759605190694) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 105557411594268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248672278) (lf 8043735284817523802176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 891820484734795844) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035244966473436872716) (lf 548916) (lf 1098981670956531760) (lf 10035244966473436872716)) (node (lf 136352328261814) (lf 1117015860944044060) (lf 136352328261814) (lf 136352328261814)) (node (lf 12987084341976450695200) (lf 9150666044325327929434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180221) (lf 1099008066416705644) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330320810210796666888) (lf 783705503489703952) (lf 129754720993372) (lf 10330320810210796666888)) (node (lf 106115624304824) (lf 1135023662652096556) (lf 106115624304824) (lf 106115624304824)) (node (lf 16712016103) (lf 1004413776973873164) (lf 16712016103) (lf 16712016103)) (node (lf 3522833) (lf 828743704692031500) (lf 3522833) (lf 3522833))) (node (node (lf 4362346521) (lf 116553869918232) (lf 4362346521) (lf 4362346521)) (node (lf 16040714439) (lf 1080966172666970164) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186161) (lf 1098983323579875366) (lf 70926084186161) (lf 70926084186161)) (node (lf 3522881) (lf 101165002260500) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 1098979474081218580) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 95661001654296) (lf 11745419399) (lf 11745419399)) (node (lf 102158438020455122562727954) (lf 1008922871206674484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 111063492804656) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 3375485) (lf 891806189405732906) (lf 11476770955)) (node (lf 62126769446929) (lf 102258474123292) (lf 62126769446929) (lf 62126769446929)) (node (lf 123159866687700) (lf 119860995244116) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905775554745) (lf 122610043633734) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 16912449571) (lf 1062964968028782640) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 119852807651372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1004400582565707784) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 8560036922513145774088) (lf 2056383) (lf 2056383))) (node (node (lf 51129237069845) (lf 8264961079325340647440) (lf 8707773037675025088580) (lf 51129237069845)) (node (lf 56630687948871) (lf 1135002771930906670) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 1004400583371014164) (lf 16846250187) (lf 16846250187)) (node (lf 3522847) (lf 882782497342357516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3195229) (lf 9002920916466635718676) (lf 4630618117)) (node (lf 1400875) (lf 12482723864) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 138550679928886) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 1044957721042681906) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887652997285959254020) (lf 79168327147536) (lf 8707746001783609655338) (lf 9887652997285959254020)) (node (lf 133053122240658) (lf 12885426204) (lf 133053122240658) (lf 133053122240658)) (node (lf 1126021967331803290) (lf 136355548954736) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255332411) (lf 1062960569982378058) (lf 8255332411) (lf 8255332411))) (node (node (lf 46730922074117) (lf 1134986279256260624) (lf 8707746006181656166450) (lf 46730922074117)) (node (lf 68723839311917) (lf 981886979388424236) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 1044957718224109576) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 1062924286098276360) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 119856431841296) (lf 1098997070428012626) (lf 270359)) (node (lf 12175256455500754599946) (lf 116559910174766) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091621) (lf 1044916484390510612) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 1044936278015803404) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 8707628905994274553894) (lf 2617368583)) (node (lf 59927477723179) (lf 1008922871206674456) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311307415701) (lf 8265105217603160948794) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135043461982863572) (lf 129755191378028) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222795) (lf 13086654508) (lf 115461069619248) (lf 11745222795)) (node (lf 101717107957927) (lf 963883575726948380) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 9150566961834990714964) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 127550328922204) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 79168327221264) (lf 118760544862278) (lf 5838675991)) (node (lf 1581247) (lf 15033172012) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 801717705861644300) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 8707745983091911983112) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 9150566924451595370512) (lf 1826971) (lf 1826971)) (node (lf 1941645) (lf 9150666020136072118318) (lf 1941645) (lf 1941645)) (node (lf 16175194319) (lf 1004410480183771174) (lf 16175194319) (lf 16175194319)) (node (lf 3522871) (lf 828753600833699860) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188959098322862084) (lf 3482023) (lf 846767995585265702) (lf 1188959098322862084)) (node (lf 131403384971431) (lf 119852807585820) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 8855401031261475225664) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 945863680263340100) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 123151745187875) (lf 118760409694256) (lf 9731956873)) (node (lf 67623924949019) (lf 95661001654316) (lf 67623924949019) (lf 67623924949019)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 139105000128700) (lf 828739306377019400) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1261025489527668744) (lf 8264925050528321617936) (lf 7453367414664683094076) (lf 1261025489527668744)) (node (lf 581699) (lf 1117012562409111596) (lf 581699) (lf 581699)) (node (lf 16712081641) (lf 76972190040076) (lf 16712081641) (lf 16712081641)) (node (lf 3375385) (lf 666609716838957068) (lf 3375385) (lf 3375385))) (node (node (lf 6510092321) (lf 136347495137304) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 1080969471201902644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 93464864096298) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3227973) (lf 945837291111579668) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 7748479269057321205780) (lf 1597573)) (node (lf 127005875364007) (lf 927837185984806936) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361361107) (lf 1080983764853276724) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 127556167467056) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 3539325) (lf 1062942977795948586) (lf 13624369291)) (node (lf 1466419) (lf 123151745187868) (lf 1466419) (lf 1466419)) (node (lf 136354476007636) (lf 138552693194836) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905641107641) (lf 1062958370959122502) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161207443) (lf 1135043453861691459) (lf 129756868476976) (lf 14161207443)) (node (lf 35738222026781) (lf 864791188308672556) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 882780300131205128) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 8560054936911655288840) (lf 1958111) (lf 1958111))) (node (node (lf 51129505521677) (lf 8264979093723850162192) (lf 118760409890884) (lf 51129505521677)) (node (lf 12027736546106338197510) (lf 8855256906177794457646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 882786897200971796) (lf 1941613) (lf 1941613)) (node (lf 3260711) (lf 118756651433996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122437) (lf 3375457) (lf 118757188665364) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 1008911876090232856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995510293) (lf 9150666024534118629430) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 107764958822468) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 79174300680324) (lf 878304191582781456) (lf 101167015542832) (lf 79174300680324)) (node (lf 64325524299827) (lf 1008911876090232860) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555816989) (lf 8265096221399022469198) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 115455097012306) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840614172431630340) (lf 819734300642738192) (lf 9003056040948131495986) (lf 83418980840614172431630340)) (node (lf 68723570810909) (lf 12885426220) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449944167) (lf 1098953083654496264) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 9002812823478508863496) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 138548129792016) (lf 1099005860212703324) (lf 221199)) (node (lf 14698537163) (lf 138550143057966) (lf 14698537163) (lf 14698537163)) (node (lf 1135039063399416036) (lf 1098983322371915796) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244337) (lf 7305757406889440149516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 882796790993518630) (lf 10134560903)) (node (lf 59926672416781) (lf 1080987063388209176) (lf 59926672416781) (lf 59926672416781)) (node (lf 972894631594852500) (lf 116561118134336) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 882810542942093372) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 1597484) (lf 129754720993328) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 1080980466318344220) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 9298167936022699835476) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 134148203995228) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 9664036880) (lf 1062960575082758218) (lf 12282159251)) (node (lf 1581121) (lf 954876376337989676) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 882810539720867852) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 1044909887320719368) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 9298167898639304491024) (lf 1826959) (lf 1826959)) (node (lf 61028197556295) (lf 954863182198259764) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 122610043371558) (lf 16040911055) (lf 16040911055)) (node (lf 3506491) (lf 765693303735009300) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79174032212100) (lf 3277173) (lf 7305793449980110340134) (lf 79174032212100)) (node (lf 1071961176664260750) (lf 138546786959388) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 8855446067257749012544) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 107758515617860) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 131954482479156) (lf 1098986069003108400) (lf 10805715081)) (node (lf 94905178124558541550600218) (lf 11677319212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 14966030399) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 8559919828922833928200) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 819734300642934800) (lf 8707746011679214305340) (lf 6107144219)) (node (lf 1630403) (lf 1135030259721961516) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 1044957718492545036) (lf 8255283307) (lf 8255283307)) (node (lf 3522841) (lf 747674507178983436) (lf 3522841) (lf 3522841))) (node (node (lf 123158188531856) (lf 100059182366744) (lf 123158188531856) (lf 123158188531856)) (node (lf 16174932113) (lf 14362001460) (lf 16174932113) (lf 16174932113)) (node (lf 132507192107241) (lf 891817740988891178) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162439) (lf 1062930883168043028) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 8707709960891962720276) (lf 1597579)) (node (lf 1908903) (lf 1080959575597105176) (lf 1908903) (lf 1908903)) (node (lf 8043744303020015894674) (lf 7822257256844736544822) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 134148203733040) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740152582155) (lf 3441023) (lf 118759605223466) (lf 24740152582155)) (node (lf 63225878470707) (lf 954863182198259740) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626072694811) (lf 138552827412566) (lf 67626072694811) (lf 67626072694811)) (node (lf 1121531563521802424) (lf 945866978798223434) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 79168327057424) (lf 134148203970608) (lf 1220629)) (node (lf 68723570860085) (lf 963870381587218476) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 909832137216704520) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 846751500763267080) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 7822284257551779889168) (lf 1062957271447470148) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 8855274920576303972398) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314408036) (lf 909808494965243924) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195179) (lf 1098955282677366796) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1220741) (lf 3490145) (lf 1044916484390486036) (lf 1220741)) (node (lf 128655344124075) (lf 14362001432) (lf 128655344124075) (lf 128655344124075)) (node (lf 12544308438262509764628) (lf 8265006138411358617658) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641320661) (lf 122608835559494) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301739535) (lf 1116999919636250640) (lf 97862709297200) (lf 5301739535)) (node (lf 1387172460931489842) (lf 13825064988) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 68725987057749) (lf 9298122896727891165262) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 1062972121699680338) (lf 16846315707) (lf 16846315707))) (node (node (lf 14228299922) (lf 927820693310242832) (lf 118759873773628) (lf 14228299922)) (node (lf 138551351550138) (lf 1008911876090232876) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040927463) (lf 860278797688422412) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 1062950676256882696) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 8043735258429244735504) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 9150539919346505515054) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 105014500917286) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 972885281047347212) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 1044926379994775590) (lf 13355835527)) (node (lf 1433647) (lf 95660598984732) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 131954281152576) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 103360469106748) (lf 7986896983) (lf 7986896983))) (node (node (lf 26939175854089) (lf 1008913530592428078) (lf 118759872757808) (lf 26939175854089)) (node (lf 12953526455) (lf 1008926169741606940) (lf 12953526455) (lf 12953526455)) (node (lf 70925010313249) (lf 8855446079352376918102) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792889672121417788) (lf 1062977070374420584) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 1008885487811002384) (lf 127557845844072) (lf 14429905047)) (node (lf 96718788228421268288176160) (lf 981901273039798316) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1621361844068098150) (lf 891789698409218060) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408145) (lf 9003056017858387312648) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 2953019416) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339913230) (lf 1135007169977434164) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 1044957720237375526) (lf 1974385) (lf 1974385)) (node (lf 3408193) (lf 972870987932844052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885787659) (lf 3408249) (lf 1062940778773053478) (lf 2885787659)) (node (lf 26941189365777) (lf 864786790262095900) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061571222) (lf 116562057658446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122665) (lf 1044957722250641476) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1812111379) (lf 1008913531129298998) (lf 1098987168514752560) (lf 1812111379)) (node (lf 103916399583387) (lf 1116988373152940076) (lf 103916399583387) (lf 103916399583387)) (node (lf 942115) (lf 1004379691844468744) (lf 942115) (lf 942115)) (node (lf 1007727) (lf 6936642379230459625480) (lf 1007727) (lf 1007727))) (node (node (lf 85232590957988797898440714) (lf 927820693310439440) (lf 1098997068951617596) (lf 85232590957988797898440714)) (node (lf 1459221260487139394) (lf 819750793317351470) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255266891) (lf 1098955282677751820) (lf 8255266891) (lf 8255266891)) (node (lf 3440925) (lf 828755799320117260) (lf 3440925) (lf 3440925))) (node (node (lf 1876101) (lf 113254932512792) (lf 1876101) (lf 1876101)) (node (lf 16175079569) (lf 16643981364) (lf 16175079569) (lf 16175079569)) (node (lf 132507124990184) (lf 1044957720505810986) (lf 132507124990184) (lf 132507124990184)) (node (lf 3342663) (lf 882806691967041556) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3293515) (lf 101165002620948) (lf 90119)) (node (lf 10847144907794593103878) (lf 131948911886360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438020456222141603906) (lf 1080977167783411764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896979) (lf 14966784048) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 3539321) (lf 101166478655530) (lf 5033517067)) (node (lf 35737416605713) (lf 1008901980485435420) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930391) (lf 136353267253326) (lf 136904298930391) (lf 136904298930391)) (node (lf 1693423836756607080) (lf 1099000917779185732) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5570453523) (lf 16107044899) (lf 118761349333040) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 426028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 1004396184519131144) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 9002677715489687502856) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1134986279256490000) (lf 9003056046445689634876) (lf 14698373275)) (node (lf 15369674949) (lf 963865983540690990) (lf 15369674949) (lf 15369674949)) (node (lf 15906726059) (lf 81368088707092) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 801717702841729036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 9002893894868871446548) (lf 1409359877)) (node (lf 1908873) (lf 131948911951896) (lf 1908873) (lf 1908873)) (node (lf 51132995625029) (lf 123157516910646) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 882810542271004722) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887580933094851559428) (lf 79167790276624) (lf 8560136020396645777450) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 1080966172666970140) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126021967331868874) (lf 131956428636256) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615723) (lf 1044946177043005514) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139004497941) (lf 1008885487810838544) (lf 118759605289010) (lf 29139004497941)) (node (lf 35738221977629) (lf 1135007169977434156) (lf 35738221977629) (lf 35738221977629)) (node (lf 1908965) (lf 74773166784520) (lf 1908965) (lf 1908965)) (node (lf 8658034785) (lf 118756382998536) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663780156267462668) (lf 113259361976336) (lf 9003074066341757288518) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 8855301942174068244526) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 122610043224084) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 891813890684928012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 9003074038853966594068) (lf 1543577607)) (node (lf 26941055131661) (lf 16912449560) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 138550948364346) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 14966784092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731956871) (lf 107214061027356) (lf 107764488110128) (lf 9731956871)) (node (lf 11437512784544503578662) (lf 16643981340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12839366271999406669852) (lf 8043744303011894837332) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 129756868477023) (lf 2072701) (lf 2072701))) (node (node (lf 1677910035) (lf 1116971880478375952) (lf 118760410644548) (lf 1677910035)) (node (lf 516155) (lf 14227767340) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 105012756086796) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 8707709954294892953608) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 8265105194513416765456) (lf 1269911) (lf 1269911)) (node (lf 13624713357) (lf 8855446057362144362542) (lf 13624713357) (lf 13624713357)) (node (lf 110620845065368920025317422) (lf 122607895887910) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408183) (lf 9003056020057410568204) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3375473) (lf 1062950678270148646) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 360476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248573974) (lf 8265096213702441074752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 1004411581708681284) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035244966473436872712) (lf 113262784528436) (lf 891820483057057840) (lf 10035244966473436872712)) (node (lf 1531963) (lf 1135030259721961500) (lf 1531963) (lf 1531963)) (node (lf 1585337444088922144) (lf 9298239996915272777818) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139104664527037) (lf 5460866824533992112136) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330320810210796666888) (lf 7084333429808762830864) (lf 1062977067757174888) (lf 10330320810210796666888)) (node (lf 106115624304800) (lf 1008923970718318636) (lf 106115624304800) (lf 106115624304800)) (node (lf 136905372803301) (lf 945832893937762316) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391763) (lf 6936642381429482881036) (lf 3391763) (lf 3391763))) (node (node (lf 6509830169) (lf 119852807454744) (lf 6509830169) (lf 6509830169)) (node (lf 13893165199) (lf 1135009369000722484) (lf 13893165199) (lf 13893165199)) (node (lf 70926084153393) (lf 1098969576328912934) (lf 70926084153393) (lf 70926084153393)) (node (lf 3547567) (lf 846758097833033748) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 7231970434992514236436) (lf 1106053)) (node (lf 15503581351) (lf 837765192095219736) (lf 15503581351) (lf 15503581351)) (node (lf 120410953392339) (lf 1080980466318344244) (lf 120410953392339) (lf 120410953392339)) (node (lf 111830139851395719213236274) (lf 122609640030256) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13624254603) (lf 3391869) (lf 118758664699946) (lf 13624254603)) (node (lf 11215908654132681342992) (lf 105557411659804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454570708) (lf 123159530176596) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775456473) (lf 108858027245638) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 16912449603) (lf 1098993765584617520) (lf 12013707411)) (node (lf 1548349) (lf 123151745187884) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 105015709597704) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 8707610875103090622472) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069837) (lf 8855256889685120040976) (lf 972892981386952772) (lf 51129237069837)) (node (lf 47834057990151) (lf 100067235512366) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 122607895740436) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 891789696731316236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 972892978165727252) (lf 4630683653)) (node (lf 32438747504683) (lf 954865381221548056) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 8855392018564662329398) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 1062972119552196658) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887652997286160605188) (lf 79169333919760) (lf 1098997067743658026) (lf 9887652997286160605188)) (node (lf 133053390676114) (lf 927847081589604380) (lf 133053390676114) (lf 133053390676114)) (node (lf 9224371956382669815962) (lf 138554572243056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266875) (lf 1062972121162809418) (lf 8255266875) (lf 8255266875))) (node (node (lf 46732801155093) (lf 79167790219280) (lf 9002893911361545863218) (lf 46732801155093)) (node (lf 68723839311901) (lf 1008908577555300396) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 1062954524547579912) (lf 2007269) (lf 2007269)) (node (lf 8657838145) (lf 1098953083654111240) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 123154966773776) (lf 1098993765584699474) (lf 270351)) (node (lf 12175328513094792527882) (lf 123156980039726) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 1044957719029415956) (lf 16175177957) (lf 16175177957)) (node (lf 3522863) (lf 1062950676525318156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 801731996492890150) (lf 4764917767)) (node (lf 59926403964941) (lf 1080980466318344216) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704738771093) (lf 8855446063959214129210) (lf 134704738771093) (lf 134704738771093)) (node (lf 1117027414004498644) (lf 129754720993375) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892706443) (lf 107214597963820) (lf 14497022000) (lf 13892706443)) (node (lf 101717107957911) (lf 1008919572671741980) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 9298140914424935563348) (lf 778327) (lf 778327)) (node (lf 70926889492573) (lf 127558314950748) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3691175955) (lf 819734300642869264) (lf 1062958376059502662) (lf 3691175955)) (node (lf 1564859) (lf 16107044908) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 105015709630476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 8707754990291166740488) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 9298140877041540218896) (lf 1237135) (lf 1237135)) (node (lf 15906414733) (lf 9298239972726016966702) (lf 15906414733) (lf 15906414733)) (node (lf 16175194287) (lf 1004411579695415334) (lf 16175194287) (lf 16175194287)) (node (lf 3359035) (lf 6936723450620822208532) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188963496369373188) (lf 3506545) (lf 8560136018197622521894) (lf 1188963496369373188)) (node (lf 131403384971407) (lf 123151745122332) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 8265123235300205346880) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417976457) (lf 123151745310772) (lf 107758314094640) (lf 88520417976457)) (node (lf 67623924883483) (lf 819750793317302316) (lf 67623924883483) (lf 67623924883483)) (node (lf 876645) (lf 122605479125012) (lf 876645) (lf 876645)) (node (lf 139105000063164) (lf 6936606350433440595976) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1269787) (lf 8855220860888101011472) (lf 972885284268572732) (lf 1269787)) (node (lf 614467) (lf 1135026961187029036) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 122604942491660) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408153) (lf 8559955859918876213260) (lf 3408153) (lf 3408153))) (node (node (lf 12953329809) (lf 138546786828312) (lf 12953329809) (lf 12953329809)) (node (lf 1843407) (lf 1135012667535654964) (lf 1843407) (lf 1843407)) (node (lf 13577380161132323242032) (lf 882810541734133802) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3260741) (lf 118757188304916) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 972880883537641492) (lf 1138823)) (node (lf 1035927981531652230) (lf 954858784151683096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605361377491) (lf 1135026961187029044) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 127558314950704) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 3359103) (lf 1098971775351783466) (lf 13624500363)) (node (lf 32439284441139) (lf 131948911951900) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 119861129461846) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 1062972120894373958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013756563) (lf 79166716444688) (lf 134154915053616) (lf 12013756563)) (node (lf 68723839311931) (lf 12214255660) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 1004410478170505224) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 8707628889501600137224) (lf 1958079) (lf 1958079))) (node (node (lf 33537050976269) (lf 8855274904083629555728) (lf 1044953873959944260) (lf 33537050976269)) (node (lf 12027736550504384708614) (lf 9150404811357684154414) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 1004410478975811604) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 76971988353036) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 1044953870738718740) (lf 13221568645)) (node (lf 102816082649227) (lf 1080969471201902616) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 105565599039546) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434528969722038816768052) (lf 107764488331332) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 878307490117713936) (lf 846774590507466800) (lf 1171471)) (node (lf 64324987412501) (lf 1080969471201902620) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605909) (lf 8855392031758801862734) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 122609640112210) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371454885892) (lf 837748699420655632) (lf 9003074055346641010738) (lf 83418980840616371454885892)) (node (lf 68723570745373) (lf 927847081589604396) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274567) (lf 1099000913752653832) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 846777894142705672) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 7822347307946563190800) (lf 9003074085033454960744) (lf 778267)) (node (lf 15772278987) (lf 8265069182209072152622) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 1099000914557960212) (lf 1957999) (lf 1957999)) (node (lf 3309873) (lf 846753701934104588) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 891803990382477350) (lf 11208302727)) (node (lf 59927477723149) (lf 1135030259721961496) (lf 59927477723149) (lf 59927477723149)) (node (lf 9002984002601856041108) (lf 117660629778496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147507) (lf 882808887433527356) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187857) (lf 136352529055788) (lf 134152767569968) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1117009263874179100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 9150666041026793046100) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 134155384815708) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 927820693310373904) (lf 118761350168658) (lf 14429642899)) (node (lf 11806208975238779502624) (lf 1008919572671741996) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 13282196226605860044900) (lf 882782499154460684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293453) (lf 1062924286098636808) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 9150666003643397701648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 43435743043599) (lf 981884780365135924) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 91265841201190) (lf 16040911023) (lf 16040911023)) (node (lf 3522875) (lf 828755799856988180) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3309941) (lf 8707745999584586399782) (lf 1138699)) (node (lf 1071961176664227982) (lf 95661001654300) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 9298167925027583557696) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 122608700588100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 138551552344116) (lf 909835981346619440) (lf 720655664502898824)) (node (lf 103916399648939) (lf 954858784151683116) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 127558314950719) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 8707493781512778776584) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 837748699420852240) (lf 9002893916859104002108) (lf 3959644179)) (node (lf 1663171) (lf 1117024657037197356) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1062954524816015372) (lf 7315742795) (lf 7315742795)) (node (lf 3244315) (lf 6936723446222775697420) (lf 3244315) (lf 3244315))) (node (node (lf 319523) (lf 102258474057752) (lf 319523) (lf 319523)) (node (lf 1974497) (lf 14630469684) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 1004411579963850794) (lf 16175194349) (lf 16175194349)) (node (lf 3211591) (lf 1098959680723877908) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 7748515297854340235284) (lf 1597587)) (node (lf 12416508041) (lf 1116988373152940056) (lf 12416508041) (lf 12416508041)) (node (lf 8929188018558074372242) (lf 105565330604086) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 134148203995184) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944059559941) (lf 3506559) (lf 1062950678538584106) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 1080963973643681820) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626072629275) (lf 123159932829786) (lf 67626072629275) (lf 67626072629275)) (node (lf 1121531562716496056) (lf 118760812568650) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15944596496403) (lf 837748699420622864) (lf 1062977062656868400) (lf 15944596496403)) (node (lf 33539064438813) (lf 981884780365135916) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564549) (lf 909801897895477256) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 882780298319101960) (lf 8658067569) (lf 8658067569))) (node (node (lf 85835946946058649289785356) (lf 8265006115321614434320) (lf 1098986069003305028) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 9150422825756193669166) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144620) (lf 1004413777510744084) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244331) (lf 8560090967907697573900) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1062930883168403476) (lf 13221666949)) (node (lf 128654538793098) (lf 14630469656) (lf 128654538793098) (lf 128654538793098)) (node (lf 119311307530437) (lf 9150449853951027707962) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 122609103994954) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301723147) (lf 1135014318145765392) (lf 1044932977064558640) (lf 5301723147)) (node (lf 11363716799950764785684) (lf 14227767324) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53332555767837) (lf 8265123242996786741326) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 1099000918718709842) (lf 16846250203) (lf 16846250203))) (node (node (lf 116558232961156) (lf 954842291477118992) (lf 103366441795644) (lf 116558232961156)) (node (lf 138551351550138) (lf 1080969471201902636) (lf 138551351550138) (lf 138551351550138)) (node (lf 16577798375) (lf 747674510333100044) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 7231970428395444469768) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 8265096187314162008080) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 9298113871936450363438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 122606686961702) (lf 7584210991) (lf 7584210991)) (node (lf 3375413) (lf 8707745985290935238668) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 1062940778772693030) (lf 11208417415)) (node (lf 26941189349415) (lf 3490021404) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426781003847) (lf 136352327729216) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896951) (lf 122608163717180) (lf 7986896951) (lf 7986896951))) (node (node (lf 18143082815497) (lf 1116999921649516590) (lf 103360267518000) (lf 18143082815497)) (node (lf 136902151184567) (lf 1080983764853276700) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585337444088922204) (lf 9298167937122211463254) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792886373586534460) (lf 1099005860212703327) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870385950048390) (lf 1080943082922672144) (lf 129756869099628) (lf 963870385950048390)) (node (lf 11806492703664705503264) (lf 1008922871206674476) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1621361844068098148) (lf 1004411577950584844) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3440913) (lf 9003074032256896827400) (lf 3440913) (lf 3440913))) (node (node (lf 4362346525) (lf 95660598853656) (lf 4362346525) (lf 4362346525)) (node (lf 13893198023) (lf 12482723892) (lf 13893198023) (lf 13893198023)) (node (lf 62129856946281) (lf 1062954526560845862) (lf 62129856946281) (lf 62129856946281)) (node (lf 3440961) (lf 765693306687799316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033271307) (lf 3424633) (lf 1098969576328888358) (lf 5033271307)) (node (lf 62125695688749) (lf 11677319196) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061472918) (lf 117661569302606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259515496) (lf 1062957277017636932) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422724115) (lf 12885426211) (lf 118760812396592) (lf 3422724115)) (node (lf 138001394393259) (lf 1135002771930857516) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 1004384089891045384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007711) (lf 7305577260705321746440) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 954842291477315600) (lf 1044938474623041596) (lf 12550627475)) (node (lf 1459212463387459588) (lf 837765192095268910) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7181262891) (lf 1099000914021089292) (lf 7181262891) (lf 7181262891)) (node (lf 3473693) (lf 6936741460621285212172) (lf 3473693) (lf 3473693))) (node (node (lf 1867908) (lf 116553870049304) (lf 1867908) (lf 1867908)) (node (lf 131956429406352) (lf 16912449588) (lf 131956429406352) (lf 131956429406352)) (node (lf 1990771) (lf 1062942977796333610) (lf 1990771) (lf 1990771)) (node (lf 3162443) (lf 891813891221798932) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p33037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192a936c03b03fd49ae29486e70c9549a61b58199241e1d24933c7f30ed71f643b546c58a12142c36252658262068a931c1f306cd49862df834b050a02ec132525f8e460d6a92ec4cb0e56139292dc1ef06cd49661b5851d0701495e920871aa4ab0dd426c84d70749494e04382308f7322243dc52518236108a164c3490591493e39b87eaa44f0d14913524d80520e02925c7db0f4f22643d35249899613940d09247906e4916448877aa4831ad43598510a47f16242ed5235869a0b7c1b45233869a0da2918c1b501c948b635d8415095548a63f1883d907e20f2913c1ed06bd4896358817b05e5488e1a786c12437172438d44eb89a613aa90cc6430dd94846310811b0559449e06481ef01ed216e30885110cce193a3fac4ff246a168a3a4c2b7087203fc09b473b8a7601441cb473791161d22074c0e90a4e4572399c57722a103a60748f390a62451c39b873322a20dbc289852b22be0e043f6873b10b615dc2979161219e178c2ce86d122b51e6e35c871a8e6f00a491847338e660dac9184733a4621e6c0748f390a0e140c89387e90e661fd439b922d077d1cde297916124220dec39b845b0a56456c8b0915f0da232548abc6b70dd11cde24b852f22c2484489387e90e66204c90980f90e6e04442069156a42700f409c51278a260e023cdc52f22c2144c29891472426488c3f6873b0eaa1fa439988430f3603a479c8531228e0dac0478fa9004a025c84e922503f201dc00d852f22c215e490c9229224d453636885a281d303a491847ff800a1fa2074c0e9229a3ea4046909d0a5e458428992130fd21ccc3cd852b0a5e45843ff8605224e13f427b80e900ee006c8af92332433141490c514d8a5e45843ff8605224e13f427d84f709ea03a403b801b0a261414295921322be1fa4399879b229a4274127921984660b9c157514d805a48fc913825722791ffe91180e90a5e45842898531228e484c3f487330ffe454404b808f213a3ea4016824f24311ffe2bb80e90a62451c1b580770036005c29791610a261ffc42183af07a6490c8a6853709fe486c0fc9241213a44f4369808d0b46095c7d452438a0e14041d0524183f207ec84e9227224d486e1b580770036144c283850510ae216c399873b0ffe1fb41d8837d092e1094216921aa46b215c44488428f1f178c2cf47378c0618148ab811b224d03be2bb859e81d31e3c2838035004214ac8af8531228e14bc8b085130a0603a47d4802d01de214406b92350fd61cdc3d9821b20ca433c12a829104ba097c11f909ca46b0dac9078385200a10b40889156a42f15e4127859e90a300d403a40ef8a56485c8af40e99c8a390c01a878f0a0e008407490050a62451c1b5852b22be14bc8b08513241e433c3f585e30e6e214410d85590a724192074c0ef23e203a405a478f8a0e003c00c878f0a62451c01692351f5148be17e81d68f1f48bc84e805720ca14c48a38059229a14dc1b680430a260e043f487330f1e07dc281823f04ba081a91fc51307021fa439988430a56457c27f923d0c0a1b4c8939227227948f61c0923b8b4648e63f6923790f2216a917c05720ca14c48a3852b22be15e402c914d03ee0db42899233246e3ea403e83810fd21ccc3cd922f046148de00c800f0a0e48d632980b481df03bc05a52338492433a918c531228d48be12f90cea43f487c3cd522d87a60f7c8a6853700960e5239ec73d10ea18e2914c1fb0a26181427f853924524192915c67502ba0b5a914c21b1e72433c07082550151489e28282f7055d489612792238a56457a910c7ff243f22243f452198a56457c2bc8531228e0dac293915d07021fb439d885b2431487679c80e1219d486e2109156a433167c90bc5e3219d485600b801100e9484e1b5837d242310cc8ad520f8a3e00bc21c8384a41b19d40ae847ca41707840dd84e30f0a226441a476990ca1da2904c6890e35481e3b9883f11094816227813ca40707040df82770e1e0b62900c5cf04ed47fe1a4814b0cb60b2c34287c5113221ea0a1c6b7095504f60a18013027947f604680b4a3f715bc2d2c68f0e3516862d284ef0b4147e68f88138a3ef15dc2d151f5a286086483851f38d820c1a8f8c10d0216075a8f7c55b23cb47943c7427586a609d28f6c4d90bb20fb28f5c84f0ab51e66293852f23451d163a287988ff720cc3fd51d3a3a61e6a8f4c8890ffd001639987f4800300140008539040d479e3fa91e59112213a8f1c8890f3547863fb8800a3bf02d400d8138a15715e42bb90aa902f1cf440b51dd8a6e0e528edc73710a147662ad84f50c691eee39e87ba8fef1cdc3fb51d78a6207fa8eac7ff23a7222442b479191161e42403c5270a6214ac8d0427186a609c23a0c741100d474622691cca39f22243c751cd86e60e223cfc8790f3d472e390872b0b39472629c855a828304442218140a38f20ec3b0c86d0ec147160ab815b004142a60ac815500410d9e1a68366987b02ec14080e6911b1f3c44c888c86bb0d141ae4c3b821e0ab2329c07100e60082326c6530a0a193259dc255048e42a2596cb3b064a0c445968b2f09622caa59dd1c518760c6459d84b1167930ee61e84b11875471659c8c39863230e279dcfab01c23cea8e1c6170559470628582a5042d46fe02d805f03ad46f6141828d12e146ee12b8253049a3dea8dcc1ed06b5) (ReplayFast.packedGroup 6 0x4a163f88784a503435484390c7243e3e22934c8431069497e3a1883480a7014c02a81d6a4a71cfc3c2524d8376211a3b2c0e50bde1d9443852498a3e21da91ec84b09fd486e05e80e6a4171c8426084e2a40710b47f451dd9dd63cb41278f10a3b33e6488f824f212546e62e78272a29b1f5c4204f85823618841574c3d9e5a147478f48a18db6146c36e489f86ee4a0244ec4cb2415226e1b5923c9133145c8ec489786a64a32448c1e12491223e9619198911709447c248898a364532440c029250921e635a921a90eb0d2c94a4873868a497a1c2c36b070921b61b5924c90d700bc93448658afe494a41fc1c3240520ce1b691dc8e9300bc3a4435f868a0d7a132c34b04c908ce0fc8232846b07e411a423183f208c21d9c36f0765203e0f48c3c87230db41c8439786da0e5a165c349059508260fb8208840b07dc102420783ee081a133c34b04cd0ebe1b783ae858f0d241634269869609a2150c1fb05411f9e1a291b886b70d141ad4359868a0d621abc34506ad0e061b5838086fb0dac1be440b86e2102a1c9c36d07250e561b6839487330db41cc440786e2101a204c37108110f6e26883da8eef1f9c3bb47e58fce1f923ebc7e70fad1f363f387cc8f5f1f9c3d747758fce1dd23b2c7e70ec906ee41f81ba8f0320fc3c047d9907e203a3b1c83f0ec51dce41f8772801b1f6400647598fb21d623a7c7d90e9d1ef63ec87bc8e7f20cc39f475790661d5a431c86d10d52036436880c8f4b21b43d24819910220623e1c8810f852076440881c82132244084484d9122223a412c89110491f4644887d08f8322443e048439132210a3a1c8990e85206e44c881a9017226440547cf91321f3a3e2c8990f89212e432887490632194418417d90f205f2417c879105d200e43c88028f6b21e43da475590f21d522e3c88b0b8d1ece44587b28f1322243c4473191121cc2409c88910251c1645087049093226c3824847913e1c12422c89d0e09210e44b87048c1f21cc30745c790c6171a27fc84909fd1e3642384fe8f17211427f4789908613fa3c3c84d09fd1e1642584fe83771e2c0dd477b8f1206ea3bbc78d03751d9e3c381ba8e871e140dd417d8eee05f2084c767021100363a1800c8e7f1cfc00647398e72003239ac73500191cc6398800c89cb078426584e5106e22443bd81730346223c35586db106a22643e782b705e54b1e1ef83be85e30d1c17842f3868e0bca17ac34705e9128626684a088c7133c2314465899e1192233c4cf08cd0f6626883d887bb13441ee43ad86de0eb21d8c36f07610eae1b783aa881b0dc420644e38996138a26fc4cb09bd138626584e0a56f07b49634389869e4ada1b9c3730711050e26a814286d307cc1b452a1869e4a82939c1eb24b9489e3979226a4a315fc93952438c424942907c36b241d48b602c9242a44b0d1c912473b86da1cea900c4d5245947461a992008a4b14948e851f3869e47ca3ccc5310f3109ce1a9827284f30d4c13c43ed89b20fb2253c4d5094d0efe1bb83be85b30d4416c42db86a20b6a20dc37908350c361a7830c860f0d3c183442386f2108a20ec37908390e8e1ba83a28903135c240447f89ae11fa23ec4d708f90b5e1a882d6874b0dd41d243a186ea0e821cec37507390e7e1ba839e88430de4210447989ae11e223dc4d708f50d961a6836486c70d341b144af89aa12ba255c4d5095512a626a84a8895b135425652cb86ea4b2a953c379254d483626b920ca4570d4491552dd8a46192a96dc16925b320e43b8c8810ee14b5e0178382a5ab04dc9338382a5a7142c3254821907e20823e4c8810f914b462e785fc90ef18dc1c187f110ed4b3e07f8134a59b169c2d68510a597018c2a683a4a5930344066802087070dac1c152c789961cbc27152c59fe2437c0cb8f96a5874b0c218842d20414b0e8178439231d107e1bc841ea5830cac25f92aca57f0d4c0649200a57b077c18a8173034546462189190a5771c9c25f91af03c24ae642081a30f071f9c3c152ad83da4ab295bc6b9060d139e26584e6871300dc1c452b58b96172428852b3907221fe440887ea35f132c0f084bf09c530fe820919f085e46ba55cc7070dd104d61b5802f026a499c1c1441f8c42107a554cc3f15722aa41898a72a56343d47fb842f221d107e08d841ea55f486c2a58510a55b132c39784e324520d72955c3770b22144261fcc3f16820c545994309869e0c22954c4d709a6123a953c4d509ae106a2a5c54b0a8e1c6a14fc1fb053d4a961428ba8987f0c7c1958c3ea5470de4088841ea5431ae4184529f8af207e412687f4a53b0de420f529b80de4a6642a874d90661d3294bc3750a820e8294ac0bb04cd0c2e1a7830aa5270d3c35c830aa523164404b8240a4ff1c7431786da84ef0d4c13b4fbb8a5e07fa7bfd27f25113dee7bd8f851efe09247dd4f85a37609147c24f7b9ef63e2c1268f9a9677094459d528f8a32156a946c2732517175c2e9851086ff0dac1bf528983f201f4119521f849e487a943c9ed1256028c50452858a320e0a941c21905ae085a940c3e1077d49fe8f18750a4fb1c1c34f527b8e3e1b6a93cc34f0c26185c1865277805a0e1293ac34f0c26185c183527383f2021c11952718c9a185422a43858a3a0e1290fc51d0af20dac0fc807d005a08cc90f83848fe320cc3f8526f8a5e)) (q (ReplayFast.packedGroup 6 0x178c4af543b869e0d3419e4de58a2a1e3a6e0c34f06a23702546cd81069e0d44a198dc9151a370615c82b31bca3704a1cc61705552a36a1b8d3d1b0250cc6e48197069a2a345475433869e0d3419d4a8d869e3724a198a8d0626297aa1bc52b24d950ce1a7831506562c0a5f3c31517cd36e69a68351069e4edc6e0803d0e1a0d4c1a681ff0a0614ac11e8ddf1b7250cca1ac6e9067950ce2ca8de50e1a0d3c6e486eb056a1b4c1748be6a86308942fe542f80fa02b2a16c6c70ca1506e01f941aa8571a5417254298a46193aa13ca8f151a0c5c54c5425811a08ea14ec29d0f11508e33c82e4872f14dc0258396a84314dc947541f88d24a8aa0ec60d020e102a1b9c52d08960dcaa0dc52d26ed506601f91cca82f14b41b953c78b7e4f1aa0ac3470d56210aa09d41317d20c5c5ef5413863a0ca461b54118f8a1f6aa07c72d03d20a3499144198a160e8420c84808c3f15b42fe461b8c3e186a163c65b052e0b1a36ec6ab0db9503631f864725154d4e0619352a8171c3c2fe53c383d602f49e184e6a8130124014806f249e0dfaa03c1870d8612aaa02c0c5018e0082984d30906bd500e0b986ab05e5500633982daa7ff198c0a982caa7fb07bc9fdc2e324654fe619b822f26754fde26081a4a7eb053432c8464a7e71f243e953f18fa2212244ac32311291f3627393ef0f9a210233fc65b0cfd4bfe0f08175096a4bfc27153ef8296196c16553ed8966130453646df8b361b7a9f5c15d090127be25989eea7d31aa497053e78cb21a029f2c14b029a2c729f1c14b27c1045608c811503ad4f86393932f83ce4cba9efc1e510e70ca4439539f82a64e7a9c0d38107014f762c3823ea60b07b498253db83d2498439687a70fb60d7a9ecc175097249929ebc6b1275548c60ee87630f0248c29eac0bd03ba4f4e90591c701c91dee3bd80e4a4bf103c23e41658996053492f84e681b705cc1a381dd27a6067c06d80e10ece1dc40b253d38efa1de43b8874301ba05929e2d3c503020aa29e8c5290c954f3e0248208a75b17649d653c5a4224f1415553cd8b1e09029e5c1a3036605929e4c6a90db94f1e14285eea78b187c25553c387b64f06406883aa77f0a5c91253bd852e0bca9ddc7c305851b6e25e81e70db54ee63e0876ea76f043c15453b582ba11fa36dc4e325be1b6a9d9c0bd01762ee29d8c42308b14b8639092e0a75f083413b52c9a59209da9d6c0d304ed4eae11792610f520bd29cfc6630591296656389b314b24e7c65653a98776061425653a7803204e29d2c633026241029cfcca907de4e849cf8c870b7a2d4438f81dd0b364e8e0518764a7430a2c5a8539f817a321a408c77710214e7616e9232a7371e0c0d247a98fa21ea244ac1730d5622540d253998ee21d9a9cbc0490a72494a9cac28515f94e4e3c186daa72300e405a44e5898213929c7c3470f9e1d0c1798145052a0b5a52ccac70e42136c5fe81e10982482c2728837109a29644eb899912c2166c36e86a9139a4c441ff5301a3b61e2a52cc1e1241620dc9228bfd09824c045bb80a30352049c52c5301a6022d429c6c20b04ee073c16c538b8a9a018c1d152e981a64ba29c4c381270f02a49c2c7590fe54e0e11980490e7e1e82939c12524e54e062ad9351a3b61faa8bec06704021544115516f869e4d4280bd17d202e10e48b7537f86564da29bec7710fbe0d7a9bdc54907454c4e35b931282db0784094816d235d4de692281a4a6ef11448e65375847e08ec2c8931ca6e7140c11f53718a4e49b29b7c03526db14ac0ff536b903a20e2412c825106d4da61ae81a526cf1e043f15365817a1d929b1c63f25694d8640d883509cd4ce60b9832326711dee3b0877aa5b3139c0b6d2d902d94d2e2df80bb106a20ec3d3876110c649849a580e4a6bf1c1c377535d8b464d6e3ac8860a6b31ae437753578b621bba9aac66d0e354d4e2e283daa6a31af4184861b8c361c6a9a7c5c504c94d3601e8fbaa697093c2f75349807a07fa9a3c7e3268b20f4273534380b201d29a0c6110c9d4cfe197872306b9170e19185c2a67b1c24185533b82e64ce635582f4a66f161c11e53358a5a4732999c6dd109a1f72998d2f30bdd4cbe27392d902d54cb68ed8858a653028c994532b84e209dc2e98240a6530a2c05d822f01ca49843d3875aa64f030c1ee530189821982939c171034519860f0828b014649cc980883b036a1d8407245c38d5605cc1a384c10e4207842658835106e1f3c922884d05ea0bcc0d181a50dba1b6c450807d0af2181407f859f10ae478c3dc878904620a7c33085c310854bf62de92fca64b004c156532386ba4c240725321a4220c3298fd2f70bdd4c760c384ac912b1b743c1c78311294c6e0d292e5a5ca039298cc14503ad4c5e11f830ca5c34b842715231a462069298ac14d02d54c4e1da84aca60307849805311876a4c3e0c386c309591bde09481a28be71c3c23f45ed8be61bdc2f6530d83be4c2e396835ca6131d8c3f15307819209d2982c72f06b94c0e2d986470dd14c0693992ffa48e069297ec0bd07b54bee43185f0a5f31adc25652f78fca21c297ac7310fd14bce97684e6a5e31dcc3f152ef89c64bb641e886ea5d7173c13a52e98bb209d2973c5c504cd4b963b0877ea5c7205c3f752e18dba4b7e4268836a52b471c0734369869a0da2946c0132539) (ReplayFast.packedGroup 6 0x36baa60c6d1199d52fe20e92a7002614148e654bd90fe1d9a8e4c4d709b24722a5dc73d0fdd52e626a8199093210ac56854b7888e5222a5ac04103fd33e61278cf8a967143421154b189a6135456c8ccf096a3352a57c017250552b626a84d908c3025c2c883be88bf185c15743d588c2117c1eb83d5249952ae00b80b4a9533b14a53c4d309ae1232060d4891d7102fe05f80c10e6152964258634a9270a34a494e178a5e49b252bc587048227be00881fe93cf1b44a3f8edc93cb3b3c26984d513de392c767870b03aa071452b8daf13ca1ba4a1b82231aea385c07b8d2d0332038448b49e594ae36bc76784d309ae1354297926d1aea06644f489e709622794321949e93cb134c26a89e4a947135c26a9480a9430b6c1724a578e1651fc529d34d0dd12946007839e93df27bc52b8a510982294a52bc4b50976295a4f2ca4b149a12d44f2549f89263b12a4ec69b09254d3e061934ea93716c41ff549981ee0ffaa4bd2ed09c552562d885fca9271cb42de81e929234bec1af52eda5da17c29f8c6b127e24efa97dd2fb0fc1520e1e68edca8bb1fcc3a7948328b9523e08884229abf357c6b5548989ae1354a444d5f9abe35d2a46c10f2425522e30a92a6a913044420e4e898c0a03fc1c187e90fe61fbc3dc876b1d1152061bc92429ae315646b8806c9abf520428c83810fd6476c6af948789a6135ca42c6790925520e3f591db0fe61d3c3f480050a6e5104025855900da16f414581e326c952060178d3b28ff14ac9a451c980b20e7a6afc51909ae1364a108d5f259647246a0547d89662b42a3dc60b0d560a824f7c9e713de27a2a3cc37d28ef4d442ac547580a2081aa39c7d105e551c627b840ca8d31adc253546580fe02a2a31c371020a515603d8730a89f1254334848ca88f14e40248206a87b01fca1e54418a6e012c1ca543d8aee0eba944c579049e4a22a1cc6b90dd54da629c93ce8e8b1d143c351e18a6e156a76cc7910e693a9e33a93ea9d271ed43c94e8990960a843a483230c713936394835b1a8e1a0271dd33f0e861f6a711c5230c2a3836349864e9beb077c9b44deb820e18342064d778a5219426b8c285040d35862bc85a29ab71a543274d4f8d2a19326a3c7e5110d350e94788551a5f1fc41be47bd85421ef43c34d2b8e520d7a026c1f7010201340064d1d8e8a1fca68ccd1910be168a68cc7f1241d344e1a78351287133e62bc8888848701fc2bf8242951b01fc121c4990761015ea388a8d00ae34bc1218d71043600946954243951a086c02b8d2f04862a34a208cf9004a356c10c85371a8e37d4429923723c215e42bb8d4299f32a3402b8d2f1a2633e410c94411a320dec121859528e21c5c0e981c301ee17f468485e31d12214c91b91e10aee3472697c0571a9e00a46b08a8c8487015c546821b048634bc1e48d139a2600a40128d549a27344c0168cf89a5f35dc0128d2e84870f2c54682430052358610c946884870f3473f40578486015c6a7ca8d0796518a5d3c27d050e2e9a121c05728e22a34a208d4f0436090c73c8e931a56385476c8d710096038412a83c11d4e01fc0548d0f8ea61cdc03642438e2e51c454685fd03a6070c10d80f70432393468785790aee350c6b08deb048638326b0c5e31a39350e6a182431ac13476546821b1c46038468983c11a39388e10c94551c76388a687ca8d0432343c70291e18a2a2a342f1859f04920954a1e8d429d1314dc6fac515289d343e54682190436510442f88590eae476c8f08d0f1c0a14542f182551c922a34a208d191bea038412180a900fe3a228f0c5151a8e356c2f18e498a6e1562687c85f0eae2a3410c807d049e02a47028219043603846874d4f80ae0f24a318a8c9a0b47841d747a18f421d5ca174057951a086c1bd9471151a39246a78d2b1a12015c1c087e90fe61fac8f1875923b615642f18d2f1a020f0c1e68d051a3a33e42bf8087048e02a414282309a9f2a341bd94711c9221b43f9874f0fd6476ca238a8d288208646a75447951a0deca388e49079a511ca20821928c951c610e8a8ca8df185494e546d8a46112c8e6546b8d2615baa2dc0290706493c0364e3b869e0d444c28997052e263a6a7ce3b1c0a353c025945aa8d3086c687546795da0a0458254659c9a38ec29b944ea87b0d3c1a88353047a50f411d4e498432392428c9463843238d240fc7c90ecd2036406881ea8c305349f3945fa40e05a2967c439259d5176025806ea8b7038403654598a1a192aa2bc00f003204faa2ac34f06a20d4c15582a90a16514e00c8216a8a301f4054544fa89a381202bd44106a20d4c2998537042e015c68c476585161d92121c34f06a6164404b8242a89b178c2ac5301a602156aa25c5790f1151262bf83aea68b4d143e5544784323922a22c4d1018606eaa21c7f70e6951061a88353287f15340318216a87b1424a1dc017042d4d9e9b381a2872314dc1c84ddf88d201641d14ddb810e15fc1d84dc980fe02b26e2c7cb0ee605a2292c03f0a4937063d787049b7b0f342fe4db9869e0d4ca124d81808234f629891cc9a030d3c1a99336951b1c5c6dc8d81151a377c6808dc91b8236f41298d3d1bb617f42f18b109a7b08946e24d019b722a34a1d8d010e1a49b429786e89a0336f45468ddf0e2e074c0e18d3d04aa371411182251a0203dc6ed85fd01c2))) (q (q (ReplayFast.packedGroup 6 0x13546d183792486363408181950cb24a3a0cac465104620743bb8845032a1374263404f99a610cc28b802d07061fbc42587e9000a0dbc67784d70992135424c849b1b460de49218d8d03f61814572867b0cfa1e242bd83a9108e2084566846308ca013c1ca4acd89a6135c26c8cbb096a2b32669c4d709b214e429b8d832596366a572c60509a6071431a86c70daa12cc25d8d9315ca4fec1a14ccd99a6333299dcdb7009a4cec6d34cd399a612d456b533b8a2e3ae46d186030852520c6cd85372675520e26b84d9073a14cc99dc00b079215dc6d94eb989ae135421f94be96d713c475c8b6b2906523c99d94b70e221a6426a8eb30932328aa47ceb909e22daca4194b7009a523ca4f8ecb0a2e3acc3018425009a52a47468539294952a629b94a5801615dc1e48ec8a93f3b2c38584d51d6610a424c83c90dd25304764548f8cf2113495454839d424cee22694a6902320441ed4775805a065406f80a68e831dd4382400b89320dbc54688050e82205c3c2800b0819472e26b84d90a7214dc733cdcd2596399a746c4d709b237549658e8c9dc300b428c84d309aa13d429c85371d363b8421984530706333466987ef09665292770c02d09ae1364a44842507061fbc42586350da23b84965947f1d2d3b86a3f8de29d37135c26c8de925963a6a762c4d709aa523a75cceb91d8a2daa767c4d309ae124a762c44d1d853ae6a538ec29d57135c26c85390a6e1f5e6ec92cb1d2113c6278934d0fad39f62138dfda94e39ca6bac5870b692dae04c947f07a127962698c8e8faf529c6d344f1809a10949a68dab1b3e01fc2788db30fae2dac2228d970a3200b41c187e90fe61d64056819d13ca364a5b5cdab1b46126426984d514da2dac0ce93ed1b261b9c5b747d7a69a36ac6cf84f11b6601346ba87e91b5613c46d9804d1bfa1b9c294842506821f5c6d18e7d1b1a0bdc6c282471b1539f624c8deb102a200c54684ef03fe008c02083831b2d35d66ba8dfd9b2609446c54d759b3e27946d54d2d893237aa4f2c6e7102647a421283410fae368c24c8a8d1bd615fc6c682f71b091f5e3738529084a1c2c26b81cd09aa0de492184450c2a0c346cb926b0b0e146401683830cf214442da87eb0a66177427ed1db0aad13c626b84d509e23aac6d144f18aee0dbc2128a8d23d21fa493b8d970a5a52d21e7c78f1b150f1e30b818d821e0aba026c04d078e34b41e78e7d09fa35d401694a9084a01347678ec508823ae408084f107061fa43f991e910261d6420689e509ee37f4546818c89e352a40268d2d09fa3b142208eb902020f3c73e8d75005a109427887d7081934b66968ece9dbb14bc67b4d2d9a5a013426b84d509323ae4755c615084636be0098fba9a5b0f3c73e84fd1aea00b4a548425009a135c26a84d91d5652b46fe807d1a5a3ae422486151b5e108c767819900360dfc1df87f30b0a1d6476e824f015934b67558ecf09fa35d4a568dfd00fa0f3c73e802d295210941bf87e90fe61d644f28daf28fe3b7428e824f0af202b425d889a93cb13f46ba807d03f20f3c73e802d06d601344f28199020250bc0538731049e01a476e8d2d1c5b14a467bc03503fd209e127942f270a0e1227ed4a9009a3b1476784411d720f147558499078a3aac1e78e7d009a52a4762844f1b5e00bc212837f0fd2204c8f489e5104e05342208eb902020dac67b84d30992135420684f709fa181c71680bf0762021477084671046327c0f387769dc352a4212804d1d8a110475c83cf1cfa113c6d7802f1d9e0dfc3f488130202103427e836b0fe6209c716838f001a182427884f713ca33dc26480852906392e3f692370fde20c472584c7098a076c36783d49c97079c8e583d49c5b52a4212804d1d8a110475c83cf1cfa113c6d7802f06fe1fa44098101081a13dc8f483ab1c59209e4138e2d878a3aaa65fc87f1089209e1e78e7d009a52a4762844f1b5e00bc76784411d720404212849908121f5e40b87ef06fd0f3ea54804d08963b121e3d34d1b5d0636a568eaa8183014429d8394809b3b8438584d5009a39f40608ec51d9e52a421f8eb9078e0f3c7558edd0dd212643688ca48183013473e80c107823aaa060cd75009a39f426a8ecf1d8a529c21f844d1d7236bc24c819915810136770804d084a0302026c04d1c9600a41118d2c809b3b8428f837b13ca0e0c3f7884b031a013420086030fae047441386350c6e049c2698ecf08b212cc56949e7a5661a12414c24f285d1f5e3eb88278cf2134c26b949e8faf36bc770804d0c06147c1c187ef109618d44f38ece809b0634770851f07061fbc42587e90f721fcc4f28cf709ae132426a8eb906f2490c716804d1b5e0444211850526910136302876b0a3e0dac15b874901fe18e431b81db02ea51ec150829f09761284191814b104e20a43e487d70eee4fbc026933a831b3b8428f83830fde212c3f9876b0fd21ee41b589e519ee135c26a94c51d720de49218e2d03f618147678ec5298e36bc15b874901fe18dc0ed818d053e32fc2608638997f134c26b84c909aa136466d8cbf02a64fd405f881d0ecd531e2219488a98b3b3c770851f07061fbc42584010c06531476e851f07061fa44098603081a0404a3f8daea98b147c1bd870b09a6135c26a85950da21ba46678635290a114aa61d2210709030621c842d0182) (ReplayFast.packedGroup 6 0x37446f185770015340ea538dd490ef123c6ea85511d72373428c8d3b1d72373426b84d506f2490c6e184d310ee11046f482b70c0a340a43bceb91b9a135c26a83792486370c269848b29164a9c33c8de90bfe0adc43b4d3d89ae135408080ff1ba652046e14d3b805e063268dc6430d31123e48a85511a36123c69d8439043237a269dc2191b99123e2128d3b091e39ca69dc4250872123c7654d1b9a361094a458dd30432390268dc915084a10bc6fe4cff8a5e356a64bc42b1d65123e26984d70e221a6c2474915884a36023c7c78f0ffb01048eb478f89ae325c1b58915084a1ff43c788810fd6476c2698e8d19fe124a681d48510ed24562a8818d1a06360448a8c969a07360464b8e8d06d61ff43c788810fd6476c3a084d309ae33bc2474cff8e8233be33c928e99a71a547674c9789ae13647334915887210bc74d948b122904d601783830fd21ee407f829f27de04d23bac64306851d063a085370a7214cc10c87751b9d2dae08e818c94a71fb491b859c8e8314e429b8740922b135c26c8dd325963a2a3fed1c90436373a3c7c4d709b2346c9658d028eeb135c26c839c8e83135c26c8e3d2596371a38cd1cf0e8d18d6046823e89fb1d3c3fe44fb9abe35621cac0050e750dc60fc851528950636385818d06e2294c1b8818d009e0e5427e87190e8200f40e28fbb0c6a0d9c27d47418e2a1c2c0ea81cd24da086413b83430682140c28282dd242630ec00d93168e3335bc6bd86d1269a35fa31acee51dae1b5c73144fda69a13f40e28ee51dae1b5c7319233068513f60e2923309f713ec36886d50686398227dced30da60d0c72f439586e206340278394879f05a4978835a872b1c542fe804d072a381c1e785e31ca10f3e72384d309aa15ec6734395807a3eec38a81d504324d2413b85130a0a14c41118ec5072a3b4c7088ed71bb239dc6948eb70bc601242168b79179e09f4a2d439583aa1c5413b84d309aa0e547728e210bc615ec1e7439583aa1c5413b84d309aa0e5427e83cf0af6178c6bd83c509f515ee3a08aea89fb386c7058dbf1c1e0dac219837d03ee14e430187e90fd61e248ed85990ab113ee75784991d790f3e5b78ce704fe2f121b8cdab031a36cc1b88db70da21c2c37483cf09f612d46d9804d0e2a362c2fe85e315d513ee6d9804d0e2a13546c585fd0bc6339a1e7cdb3009a1c542698d8b0bfa178c675439589a613542bd8a7486e3013c70b8d3a831b013ca3f94371a75013e02783c3031a013ca568d85072a36ac1b88db716d613ea1b8c04d072a063402794ad1b0a369c1b88dab079e13ee1e08d96879f14bc2bc824f19a6145427d43719b5615e41278cd30a2a109427e8db70882112c6d18d9706e249dc3f69237079d13f62bc824f03f22dac3688d97087e368c1b88c9689f700b469e889b0bfe50b20c6c395031a013a24dd351251d063624d804d295a1e3c0c68df3005a145426b84d907021fac8ed9381284214e46fb92cb1b7513d63688634831b1e3c24d804d0a2a07e40c684fb09ea17fc76284fd1cde1dd48f544fd89ea14540169380831b06343c7849b009a1454385871109fa1ba434c8719122a3b8475549159a7a3b0a38cc579049e07e428a91cb1cee3a1c36889150fe913f62bc81f90a2a1c6476284fd19de14e429b8e8c8e3315e40fc8515295a1c6438a81d503a21c4426a84d90a16143430a8617077e005c92a84fd19de14e429b8d8299df0dac2bc81f90a2a1e2c8ed928e89fb39bc8e583712601063612781f90936013428a94ad298e33bc6c6818d1cde0dc43ba885709fa382a0c6c04d0936531c6778d8d0a2a33fc69e85ff269a3afc213860d243e38cc173818c9b1b013429c8537269a3a6a6c1cdcf04ea4a0a69ec02d06d615e412781f90f1a1e243fa87550fd250bc261927699ff4d3476b4cef8af207e428a8cef06d62dac7558eb7085a180c942927699df15e412781f90a2a39bc8e58cef1ced1e3e24d94870f1d33be1b886d1192f180c3fa478fa95a1e3c6fc8e731d862dae1b5843319f248e493b478f809a52b49a685151d0e38040168381049e15e43f692370f1e388224dd41b09361134765849b089a52b46fc849b089a52dc0268eb30c060dc42bc824f03f214547228ec304321b446ea85390fe92b963188cd8872b01346d9803d072a144c28c85171d064ddc7724395809e0e5401683c11d050e560268db3072a0e047418acd8a624d22411c7c105850e563f591db072a156ca438ec8872b135c26c85390a6e0e523bac57923c61e24944860d0c060b9c71483c71d0d1d0625a8cea8af72dd425a8b6e89fb3a0c6f985790f1d13e61c184f1a70a02b226ec51901c24e2224dc03f1a79118e27e87ea872b3a5c9658de2832b2b5c05189c282a3161c120414f83da1cbc1af9229256d013e02684d7099213642788b6b1b56367c6778db706de01fc28b933b1b2e00b421983830fd21fcc3f591cf23d21d3c3ac91db19a6013c1d884f90af615f40a88d9b259647246c18cff00921dd4398928f00de08240a7867b0cfa1d040b441519b6e36ac6cb84330a2e00b41c187e923d201fc02783b10afa15ec27c83ad06de135c26a83d7032a325c2198517005a0e0c3f4838f02a21cc20cacdb71b56365c21984d508021164646415182a2334c2198517005a0e0c3f591db0fde20c467784d70992)) (q (ReplayFast.packedGroup 6 0x178c588862f228947d629791f500861c24375836522862bac144933f97d248b61998c60a3eb010c29787090dd60d948a19179960e45de59a832916a545b613685daa0fb18cc3188b7aa0f30cbc52f5073837a072407b4f5796262c0c1918a5e9e9f00a47a4c049288e3c3e38c806c90ab01641d040018a7215644278855239e1fc400083809a5f1ee415041378c0a03fc1504043826e010c12a82530492144c298852f0432088c6978fb31eee35c47774d2f8bc6140c28983c51a5e3c3c79f917722e245b485186d10aee02342ce823f10ae09747a0d1cf288d3c3e2f185030a2635c47a48f411e864d8478984330aee02342ce823f10ae217c12e91cf0fe200041c24d2fa0d23c2c839906b1d1a15dc5294043826e144c38485310a5e086411186eb22f2094457580431f7e3de49168ef695d72bac1998337152d2bae60d833115d5010e2898531044645e412282510e1214bc37581fd04320a242f3828b04fe3c3c021919d234a1b549bf898717de03cc1b340438a06144c9168f5f1e2e3d5c219808d047e17640218d2f0f2d010e6e9804300a237dc7a74f0f8a06144c8418f0f20ee413483e84331d1a00a4046945d28b608fc83c80430bb237da8bcd17523ea35c47a34137a2f204dc2f18f58a67700b48cfd47707013d66384852f0dd64d4209bcf59026e45e28c4c3f30bb504de38485310a5e086411186eb026d41fe1f28df69ae314e46b841378a0614041e883e10bb609748c481371f7e46748d2819d0daa29d209bc539026e3cce7468d1d288d04de2828513026e3bdc9bb8f5f1eae2c4c21982b51d963ccc3f48c3b239e0b141024f59a2f21c241e586ef267e178c5bc86d30dae14bc10c8223233e41fc99d8f58a67f1c2437791790a5e0864111803b26a20f2c8c49381245a4ddc7af8b1305720ad4782933f1e654e068ce91a50daa2c4c9bfc2b9056a4094896933f821e04e2916c04900523a343f487f3239e1d3ca23828500d94626841907d0daa2d4a8bcd1792303178c5a751798a62144c8ba91810a5e088c8fa91891e8e14e42198e8d00921fa43f5945b239e476c99f94471ba63d1c028917907ca48b29bbcf5f0daa3d5a26ec07f09b904de77b8f5f1e9a3c140168439241e065c15c87f30ed61d6409b800901590a7e07f829ea0e741b43689072a6c33d243688f42a6a32de4588833514e14d2e43d8680a6773a3429c933a9ae300a474680490fd21fcc3f591cf0e9e476c6b8533f850a156299dd35124854c8e00b823ea62f09b411e44dd805a137296cc51927014b5e24484eaa54f079c96c416583ce0592947c0d1275d49de145934aa4ab07a4991489f8b12227a44dc51d1135378e0f48de289eb146c27a524b805a0e02921c5152899482e25993e88dbf1c7c36f51eb83c24fda36dc7210db5475e26193a489cb0c7427251cb8a3a0df26fcc53d1bf136fe0f08dbe9aa312d46a84ee18a324b5a3cdc34f0f353b2e01683829d9314748fb4ec5869651126f4c28d27b508c6127823082b305646f44dc38cea370a75ec32328053abe221941e9d57077c99f4e9b83c2482a6eec36b24ed22061b5888090cb07e443247e78e5e1f9a005c00b1bb93a5e00a92b49d1b14644364e8b8a6249b2118c07d0af208c2733c51f0705398e995823a827f00cc09f4e618cea4ed272fc53d0a7e1c6a725c65b059138ce293822a9c37023404482749c0f138c9e083dc9c0301841cf44198032055c20c4dfd8b120efa6fcc5810a4214426fbc545074137ce02e81d69bd3084416c4de385020d5c92588749bab0a2c1468b349ba714e41034dd18c360aba6e7c4d90196075a6e6c1e502d1371e1ba854d2481370e9f5815d088211fa6dfc4b509c536ee0ef81e903ca245a519c82f102927b64f6812f15ad288e6dd8a2317d6049c5194a23826204a45114dbb93c22a3c0978ab09b67078c0f389d28807100c25c90309b370a5c15f45d18ba214426c9c1e10e5e4dfa6c6c59b0e3e17ba6c5c0bd0b7a0f726c2c1f309d5360e04682409abf1c243744d5182ea34f26a0c1e1034534f60f081a49a771c9c9f34cf190821f94913429f8c0a0a7a43bc4d309aa327c56084c1194920a639381e726c24fd2367c08d2721161630a8422891f21fc340404f809e002c10c8e44809f0f54027800b043238e21eac44b294d013e1ea800b009e08646a8404f8e8214642a8804f0056123c1c187eb23b6521c2ad43d587aa002c10c94371ca10f5666983d489ef1c9c97f43d58a321d042a8818d091e00bc1c187eb23b615642f18e0680171544005818c832714bc327400b9bb2002c0c98de8801721dc6e9800b1b9a1464301848f0aa234ec1c187e9102634f420683d51ba212646ec43d5891e1e3c0058dcd0aa234ec28c83830fd20db43a084d509b252b46dd81f906e21e246f185710a56357a0c9c48f0f1e002c6e685511a7614641c187ed246e1fcc3ac876b0fd2204c8f488771ba634f467884c90b0a20a46e884990812103427b860907620eac04283cd1bc6392c099819307aa1784367859c9053123c43b8dd3001615446e68d3b0a320e0c3f491e910261fcc3ac83c50b0b34f426a84d91a82066441485291a0637442c28d5f93de0efa681c49928e22a32414cd411bc60f44a5688291b75002e43b8dd3091e37543a08d03089637a46ec85170c060f2c6a083c10792) (q (ReplayFast.packedGroup 6 0xbb206ec0dd13f5038e318862f13fe4c0c50540dd85c60b746b8835503fa1794293852f0a0a144c06e879901c61ed4453d3af12a91ed6293852f0a6209747e091b3232e03843188ddd051e1ed43f640e3861e2324442887b10fa20f43b987c50f82229c161863101c6139c0b4814d02962c7459084831635229e0b08127114e038449748a7823a3f1c7ad862f056e0aac7258339164d1e6607188a70a0618d42f285270a5e2324442887b0ee61f143cc8285129e052c8ff8e4b02d2097c15b90b28f331e644a548a781c616dc12e85d9114d038e07181db125d232e8d99037056e44c2453c3550bca232444287730fb21e6445488a7129e0a3c4ab814b23fe1ec40b48049239e009c0908207017e14ec1ee4799919222143b9887b00d201ac58b87c50a26052c8ff81691c9607dc0978121056e1e641b583830fd21cc403b80b491931a1432d8b1681bb17942db88cb119225345808b6f01ba038c2ec8b0905db13440a5865b06921a148ff888510f61dcc3ec81bb0f8a210c0b48d8b01fa392c2ba860b0a760bb43de5181811a09c2899c12721034b6c273506393f20a3448c4f9f86720aba7adcfc71ede0adc7cf488382d206cc0cf4807a302010e29380010086459c5a7888301ae149c1118f5b0432420402488070a262baa4acc7170e2a47e2441c52704463d6c10c9081009207f429791b7100e0c3c28285130e12220c7e280e1129a256417189610c5e1ba44b14959a36e254c4ac85e70c62516a4acc72d05c2253c48c814b03ca0d6c3ef87711b9a10e4a2d4883a36e16dc4ac82e305ba477c8218d710e4a4c9489982b7263a418c4415325a7120ab298ec0ab160135c69d28bfd0bb235c24acd1b70e1225642f39325129a0a345824959a6a217648db870f0d32477c8218439230e25641468b3898f731ec97fc1cf01ed010e0218b4ea56f4adc91487e69f931cbc9a387e687d34a6403640438002010c29783e9267e13760f7923287d31c3c29883e91f920da491981bf09ba019c10d82d925fe2c5c5a693e313f54bfe8a590671f5e00b48d4c53925b11376298852f0a4e0fa47198fc9246606f41b4870f0d36141428185011abe0d048d492ff0bb62dbc1f084dd0c5e3cf47d780e112c54bfe384820b04da0c341e882ad2422006ca03889ea35329cc5bd8b73098245927e4c52f0a4e1c3c34d87090dd2179c98e8b35051a2534317916a89bb46947e48f5f09ba46a22f3cb41051a25821f4c5e70a5e00ec04c830f0e124cfc1b480b527522d2c53392ff1699010e00085030a02088c9a2836126ee010c89380f707d2176a934c6b124d14ebe1428af4a74b4e544b04d71861e25845048b2516b24ebc0a584d1067229cc33f8b3280870b741718223043214bc298830f0a26357c9d7804316de35c43178aff050a258a5b7caed050a2532021c30f0a5e357c9d785310e1216dc12e85d900864e94317896316b62c9c50584d1017a0d240a581e314ea049c0b4876d10161d0c1ed816f02ea0e9c2568b6ea75f29645bd53a5a74a2c4a9bbc001268a0b8c9d782e303fa088c10c852f0a0614046af937723120d8429785310a0e141428187170e121c5483c80c91b06023417e81d723f247141fc83c5092612b422d841b25864ed65858b650c5e2d8a9d7c22304320c3c2978d5f26ee2d4c9d2ca590c5e2c1a9c4c01b01694c963179324a7032bd41418b34a6ff0124a2d53778a5e14c42898d71a34a420c6b88f5ea6a34d44142828312a54d46579828d12954d16000852f267f357c1a153258dd24c765a1828d12c546d608a8422a30f12241ff467f824e036a021d1a521063f247af80e11e9d000600080430cfe46d41299186a36b0004021867f2369279e4f384e6a49f057410582d8a36b1c2429786eb06ca461c9a8852f0a4e461c3699168a30f149c8a0467f8a5e19fa7acc12f14d531ee28185010e2e41cc07b8dcf0192176a63bc7550f2502be34a84948157196c3424003815e000c0554aeb805231da4d2c187095d19fe38486eb0a0a140c28985310a4e0864111867f04aa094c1248fb9230e45cc8378f45214e00a4024808d1b064c944d28aeb18f60a1c63b4aeb84a62baa63bc06d18e7493c43649a584a609547dc85030492429c6c1870905120a2c2cd89a507f20f148bf8abb18ee12d498e8c728cff1c24375933f1eb2179433f86d316260ad49a882e324c60d9c16e8b7b14162dd40ec8b2702964d14725467f8bca4cfc8da935105c6498c1b382dd16f62dd40ec8b270cfe4d8695984e6a6a32c4c9b08b42a36b149c99f86d723694cfe2938b53230e2bae368917e8087000429780430a4e459a021c00115d6010a992c70906ce0b740de81ef016a4c941844cbf997e1a1283cc0c904e13d5e070894c95d71c24375852703fa46dc7ab8251048a2bac7e290b105124cfc1b381ef23f93d5e29382231eb607f410c85051eae4d4483c8b1326c30c9c53a5079865241e27abc36703de3d5c8fe8fc501c2258c497833512993d5e0e081bd21021c2413890b10616097c7ab8af1063a2bfa9a8cb43160a0ae415a862f208644cc5a082e1187547d641d906390c617a2021c527230900068fa804326a214c4124825304aa178c281851322723e8c84d808d047e0974136800120c54d46297935095f70a0457d53518bc61544384870f0dd61a6c5bc8b771eb2) (ReplayFast.packedGroup 6 0x532632c84668f9b079c3e654c58e56139aa60c14b02d148f691e8638a97f2cf44fc81e7297d00062958000a97f27e459e8b1516821cac3e654b792ce4d444af8afb95f62cfaa5ad1ff27022d3aa57c9f913e20a0c50354aba952290a51bca3704fe0a245084a37946e09ec50e54a9851228c2a52c2ed03ad527e025948f87d23922a43d1f102bd47d639591f509cd2cde2738839106a1f2440583dd166e2d629ccd39902d1521624a840f09250e6629d8398a9072cd4a3acb4d27fa0b744fd8b51160e3d7c58b5471909e473ca25545d82ba0b6259bd3ef1631255e59b828d12ad254614b89508257234c5a28955160e2c5c0958b52a89b0d041b2544595ca5112a25c53b28e951164038b4ea7372c54146894e92b3045c4ac47198e32511a0d5c17527364f220d4cce10959069e0d381ab035150b620794069bfb37f41e853f782624aea9e5c1dd09823a6c2728839106e03843b8924527954b7e0d981a28dbf130474d92df0dbd4d163e48e4a89cb130474d92470351081639084e480870e8406882708003010c1028001268a13741b48503285a4fdc90a83ff0bb208faa16c4dd275d507e29d80510ff6081aa0dcc5f051232b2992c0f1275d4c5e0bf865298f7473c6e94001840a010c000932518f648cc0df8e33262e4fdaa08cbcd04fa275a98bc5030a021c5c387826d283e4c5a63dce330a06140438b870f283631ec0df833b28224fdca0fc2f7295e08faa0dc967282309b49fbd3f71f5e091c84f54039f6209548b553f784aa09247be5325840a010c00093450a4e38cc26e9233037a0da404c830f0a0a1c24387852f00761a6c8fe80b5011e12b46af8341061a4c941058a4f051609fc4b6893112d613dc4b849a19262246c093896492cf2684144828b04fe259a102c22304094fae1fc8492a7d301446e950b3979e09f44ec4ae595ca42ca9edc08b01694ebe90a803101694e960c18340a6ef01542405347a49a2fea99fcbaf1766284c5c0931d9ebe2e3a8ffd1ff23cb0a2413f8ba0a32f061c18651898f821f1a8c0c0cd23013bd629c944719cb47942ac47b58e5207943da4c3180922baa572c28b0512266a52cc14d029630c236dc62f15c9100e12a8f70840b081420186db07f20fbc29782e30b6e357c16e873885db072417682708ee729646764739936232b46148a43120e24245fd8c85195e04ae1a4814b0cb618bc38e80bd09a2078c340888510f61dcc3ec81bb282a210c0b4816b07b603f404286a9024e04ac034817d82fa1ce2670c1870681296e494827d143926164c2827d1715293e4d8827d1761256617c82ae8db7100c102804307f242ca201c205000214bc29880430a06140410c81fd232e4d141b082dd05c6462463d80eb12b20c3c28385050a061c5c384871520f2360c04683c506720bf425681d71dea471422d841b080630645718cd123ae33aa201c45b0db6100c4f58a5b23ae293a201d24d15d23384672840319ad49367af8c288db7306c5fe8a27181e305431686a90db547fe62e827b1761477e5f6827b171544c64c78f5f83ce3d7a5d3c27d179a2e545c58a1d22622f1a4d0cba7134209ec4b75197a1660b7417189b1195a329c6148a4317f644c60f58f5f8cb6052c3938f5ea16726c41438c5c9ebf139c41c8ca38ee21f2443f8ca29eb725d448e898317fa3d260a5865b27c61cac0f384e710721dc43e4887f02d24fbc34280271e91328e7258169056e1a0264dc74700d90816000804303fa0864293852f0a6208149a283611ebe0fe42818501231231ec0758959013209fc145830f0a0e141428187170e121c5483c8d8305fa08dc6af83c503ae12b477a91c508b6106c8598c9b1eb632ac56484f71949326e5228ac71946326c6498403824e100a859cbfd1f932fe454884f717ed3d7e13f828b1ebd3f1e14b8e4a9ebf149c297853112f61c244d98f5b0dd226d27adc59b0c5e3d6c7af90831e9e4692102c52f05c608127e0c12f0c6241142f190469ebb04bc31882c29eb7166c31791b69eab196c3b687730f8a2214164829716620ce45bc8f518e3a18bc3404f4b8cb6052c9264f318e4e079c2734f15801e52aa786cd1d1dc13c0e01c91de9deb124c05991c49d2748e41c247fb8f2e1fec39d4d71840e3a4c1474b5b824e299a465c1ed1f9123261f280630741201e6ea89548f6b4fbca08835a8f330fe424a45e58f2215d43c542ed85fa024c99540e385fa0902021c043169d03760f28fc88087201c02185270a5e14c438785e501ba1a6c9a2836909ba07f417687990f6a1c2407191688f6b16dc8b491490c6218bc3da8fad1bba1fb491b8ec922a60f846af896316ea4f0c5ad47b5a3be40246af812714e91e665b785d907fd0bb62f2896117fa2dcc5048a73024e40248ef8fad01c24a9a102d33f00010376021880700024d1406e836104460b8c0fe8219160e31ec293852f0a0614041f985db0a0e140c38b8715019241e44ac8d83011a0bdc17e88cb03ae0fe48e2849281bb0b7417181fd04460864293852f0a621c246b880dd1eba3c3410280e313e508160fb8f4b06d6141428185130a020bb4318862f0f323bd46ee87e90fde1fb48e78831246e3b242d18f5109e615e41f08f150bb6025c12e889f040a3d5424b93e309891e668ef93251e060adc79842ed8bca16dc4a68b0116de078c2ec8b09017a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f94395838d265e174c2eb85d904ba00042db83d901ae2cdc1478747068a232c8e785e70f9a511c05545e783ce233c58c8b1d0e7a14421ecc1e7298a20e443f87c9103a20d4395908109964e6c1ec83490f9a196c7af80ab1c9620a49f3953b08ce210c2aa93e901fe180c3ca884b0f7651ec31c457d88ba1b2c0f3872b071a176412e85b707b2035c58b8b5102961f349f1865b29fa42040248839004e21fc036868518f61d1a147c72b051e2c54a5f87b127c63d0405543d983ce1cac26585e712ae4e6c32d93e30692052ca6287cd210220e441a81f7283e0124013887f1016210c6c583d900da02ac34086010afa22a43a385550aa61e22365c1e70e560e342e985d70bb200042db870f04162cd446a8b451baa2d441a280dd0a2253f42ff883910fe1edc3658b488f6f057416d82a5160e0c44594473d8bfe1b2ea9d86ca893f0de43108510871f25844a78f5f12990e361c68b4d0e5627ec9fe895505c60d941878a67254e2c1a1c6cb4d0e7a17649ce835504ba16dc265872b0f6e2da45048b59164a05340f383490cc6139c41c8835103a1f24421846508ce10041c7838d093e35c49ff449f89961c242db80bd27861d0c1d3849f02de12bc5b647b78e561cf42ec939d06aa174c2eb825d000216dc7ad80d7051e1ec43db91cf0e9a2cdc4fe89f5249e2804a9586250d0e20e4a6281e113b92cde0f393e5265e4204013806d008a012c0248b369eb71cac39e85d9273a0974a9a94831eb554d626587090b6e27f44fa891914020d240a9865b03d602f427393c3107220d41d3881d10861d0c232849f02de1004a74c4af1405520e39e81e70e56139c41c887f273a174c2eb825d0002520c32d87cd1ebe1a04a0f88cd0c4a1a1c28854838e56079c9f2908109ce20e443f8b1d16024f9c15c94e8a73b0b749ce820b107d1cf62ec85d30bae0004387873d29064ff49fd81d9037e55045a6872b2a6955061d0953f801e07faa9ac4cb09020de42738b4513f62c5c4aa8a67106a14441a4814b017a105c3a181751695520e5a88679169a54d4387873d06aa176412e89fb29063d6e39281e709ce20d44058f5aaa7b1f348bed3e322fa02aa7add53d1ebe2c246c58f5aaa7b253c6c58b18aa6b2d3422e825d283e1c94387873d13f61f3458b5483a9061372927c8c10a211d2e46b85108e7b0b7492746878cc6054c384870f103a1f2434346cba9fa20e443f88350996053432c953527ce420434288430e96145c36582b90e794b6e0f3812925b646baa9dc14d10524f9c2189080aa73185434c553788221252a9ac1e729fa20e440e87710cb2053423393e102d20e3c013806caa673d644f989ff02622772343c465273e100414a86228d071a1c37a8682915722ac2885531aa6209eca945531974209f44cd552f92c20a0457e552d95ea0a044aa5507aa0e257226fc62f0e4e137aa95c7270cb61a04442887b107a1f643e284e7035e06b41ee944b0595123e41c8631091d54a64b482871741549e3e28e4a89bf137ca92c839106e21fc42686810df649fa69ecd3d09c1548e20084ae82af11fc0ab8478aa43024411f551f996232543188bfeaa3b049c5398bd19ebe29825cccbcb17a22e347af8b98aa37079ca8cc14b29f1123e32d848eaa2f18cc5fe51318c5e44c2a8ac7c90591544e353950f84061ef2448c43f0901000644883fb0001542e298852f23492246a858891000225542e7950eaa23246c13d8920aa1f266c13d8968aa1b04a40d3550b912200042e7950b166a0a0457a550b850e09f45d0550993e20a044fc5507967a0a0457c545fa8be1a02a82c33912c52246448897b1122248c44880010ad254144d9852f29b554161fb870f2a0a0b741b2923303b206fc16b89af052a0c3ca7e88390f860aec093893aaa0b26bca81cf5f1311540626693f0a9ff2e4c14b8b9aa9ef049ca7854eb8e4e53aa448c89104fa00042e78a1300020fdc448827d0b9e2ebc00085691122173c0f1827d0e122e0453f80a3024e53c45da930329ee2eb40b68bb2a9fb1c9c27352b996c62ccc25f817325721382448c89113f553ee00d801901a953e696d84e091232c1c53380010ad20fdc5a6870929f22d4c9818b4702da53dc5a8416d897e078c393889101c205b2a7cc127066a4f2aa7bc64129b52246093872711224202a7ac15d05b553ce09383351d36130441c88370ee249140b381b31a8153c619a84e48dbf0cc431786dea9df53c4a778a96a9e3049c0948c0ea9df04bc56a4f59a9de3d6452f54ef824e04a45854ba7a9ce27445d394ed9ebe2c8aa75c331254d53a67af894f14c24a9e0f384e7106e49140939081254e06cc070819ea7e30d249f854e7a8222dda4e8c9d116e1539616f869aa9c72c3c3e68b00a9c32b4c7af8a9ca48f2c6c7af8b5e9a7b491c69e44fd80960e5c27e806c9f8f537c13e8b951f8e2e72a6fc98f132e3f1e0a58fc6a2631b6437d8680974f26144e88ba7226127464e8827d178d53764a2827d15113d565888b77164629c40a58f5503b6049c0b454db8e1e0b8c34d54d984fe0a2c4b8412b91a204aa453c8a729af09fc1458968a9ab5354145828515f153564b6827f12b94e869d089b293db049c4f654d3837a12aa95bc4c1065e4ada0abc157084122460d98890a9a3071c16d54cf8296392aa66c06d0e6e1cd2a65c7270f99) (ReplayFast.packedGroup 6 0x139c840932f106a048c09692de93bb07ac273416782ce27ea4afd52d166924be285850d0bb523063408517125d229e27092b482cf059c46083f7114e04ac57d83f912bd24be32d814b06961c740ed87c50e86210c9f78e4b02e2544a3c1c1a30f0649fa460c16707ee230246bc14b0cb6517a460c8a702ce0da493182dd1ea9059e0b383fb1157229c5a747b7880220749fa474b830608fa1c7c709071d1ac6390812709822c622ead3450ecd123e384840f1d4e129c2a283b5247d10eea9b847e82cf059c4aa416d83ce53f4959848e82cf04ac0b3843b025605b4a848918887754bc5a0416da8ce04aca83843b02d913862d8913288771c9c95382c7864e2cd20b6ca65050229720b3c8a702560004387816715fa2ddc46b896114122dcc05d85c90b9a172c95a81eb058e48cc1b281bf061e29cc0b68b590696056416b8295093e0a94599817324ca2da40a681651d8a1bcc3ea82f2858f0b740b6ca09164a052c5fe8b73114e2ddc26581eb0b9204aca8e8a73034e2ccc0b6830f06724f2c5bd416d86ce06f40b641a78636036a0b6ca7317fa28245b9951d164a052c38483090616484411f8097095e2db425a94f882cf2d340b3816d034e27cc0b3816d034e25340b3816d034e229c1b2923303b22c440df81bd00020b1c21d92b329f90b1e2e585cd0b920c3c38782d7052a127c16387270e1216dc5848b03278653f41d38835095e1f3c9128b0c891f1c9ca9e443b8e4e2c048be94e2858f0a943db41a7834e24644538a070b9a27f409589f10176172c2e4923313ba0d9418781bf037a076439384cb00021c242db870f2786139c24783a7106a282c19c89f702e60b1c4fa82d7271e127c35894e8834f0d941879233037a1c9c4538001087617242e584e1125e22ac09381a716311386453923303b206f41b2830f0876172c2e685c9037e1c9c00087090b6e1c3c24784e1254e0ce45348a63278653f47af83a7106a29843e782d7052a127c91284af14d913869538a74891f0c3c39387090b6e1b1c9c08a692786137c1d381a927d910ee393895f254e29c20d3c4b50ba905b60b381a702da2c1a0d3c7270996229c09580010e12281c48c89f1118227742e681eb01764ad416e89fd2a6a10440d388351d3610ec50541a7869616dc387880b264e1d2c1c58743028a12020b6c16d05ba2f420b6c1e70e4e2c540b682dd034e0c3c9538954834f229c09581a7174d10ee31f838f8b621ba20d3c70926ad05b616e8f5f164d059e0b6923306ca0764187816712c228245b18b7314e612fc09484e1257220dc19c924517fa2dec0d380e129e5059e0b68167140a2d7c5378129027a0e3a0b3c16d06ca0c3c91981bd087627cc52f872706ca0c3c91981d9161612fc09491af257620e441b81b30ee249140b38f57034d10ee39388a70e1216dc2478a07123227fc4ee85cd026212fc31891af257627f441c81752786206450183a72a4610ea247c13d1eb20e3e24a900482db0b740b68b0f17fa27cc5858a5f16021c9c9cf416d85ba05b44b08a0916c62dcc5398b2503d6049c25f951882db0b74095870902da257457c8a0514de2c840f180bb0696049c6b8814b0df21c740b48b750eda1f143a18e4b02de05cc14a8b2f06720c220b6c72702da27745358a6103ce34ba0b6c72702da27fc4fa848f235d05b6923816d071d4e7e0a592daa7031c749c0539b940208aa453c8a713f50b1e14b8839106a1f243e782c704be0bc29c0c1e116294b7e1a5880b01864c9c9a9874300960214a66526587423a9a453c12b114e4e02927c173063649924adc16f1139229e4ad93fd114d44ce384863f0dd140e620093f49eb7076c093945e92b7256c1fc88a692b72d444ad8f5b169940de2c085b49eb73d6c5838b170e4a1cf27adca611ebe297a7a0c129163137569238b0a9ae32d7c5378b210cfe2c3a697c14b0cb61e5263dc58b0c692cde9598682963b1c243764b15866a2c5258cc1db09c620e441b8771248a4b7c0b44b15898218bca9284e292b7256c0959380940314f42b7495b919e229a4abcb0505062bb2467c2dd09b91756900895a8ba317542e848cd854a0b5a453c12b114d0e36387838c900f507c1ee428f910a21ec3ec87c507ba507c165412b8256173c5a7412b851e0fe4147812b10aa201a454d0390bc640da42ac1f327f504ae14783f9025519fe0a5865b03b61e52095c28f0bb216dc4038b45274225549ce926309a227ec58b830f02962c1c095833914ce19fc59443cf83ca0f3a3ddc87f0d0e18949f347b7919a14423cac12f0c62517a3a5c7090b6e06d40b7817507b6280c1d38417095d0e36242838c8e7b052c0f391328d97082c23e815d10aa0b6c24f8ea68cc7082c170945c851f0a3c5a643cf824e0c9c1e745e78cc6052c384870f0eda1dc43e2881b0fbe0b2423293df052a10045ba863b0c4515f620a862288fb0324105926d03fe03dc00881bf26560a9416d43d984160b84115428f851e27ea1c6c41105d711f423c815b07410a3e1c6828f0002079ca6288410fca174c2eb8b3511aa232c288830f160e1c249ef8b530c761bb2147c57d0d964f941c681e70e56132c2e985d70bb200042db94c5210220e441a87c9051e2d045b48b250e960d1414688cb0cc64e7c2ff8b372a3a210c07f82eb1a5e1d1a147c57d03ce531441c887f0d96)) (q (ReplayFast.packedGroup 6 0x2f3c9c089848bcf2efc3938b151709068639381a0866706b419991e502450cce0d6812304fe2ecc0d685e707f20ccc0d685e7119e048c13f8773120b2a1c53b8f5f14f11dce091827f1702233c091827f24b60c3c19c8773172653fc39c4773919e048c13f931c866706b4091827f06662eca365c58b04790cce19981ad07f2179a199c5dd035a048c8ff85e70e4a048c13f83331796233c5c98b890cb6052c3178f5b150d0cce091827f1702179c467812304fe2e640f3872502460ccca7e45e7a9ae048a0d0c1e7097e179c09491af25b6094441b81b3248a0682201c8210fc506b60d683f90d9506b620181ad0b9e329a201c1230512100c0d686cb07f2316a365c1230806173c57244038002100c4e084dc8807173c365840314851b2e36584038b9e06b4201890519d20da493185d9198a13440008ae90ee627069368223224d1dce18789d7273a30d45fe87730296049c19c81a718a1241648283f9035a100c654490582460a2c20189b28e73049c0a581db02d21dbc23ec7c10575100e20185cf08fa2fea201c90507f2241493185cf08fa17642db8403273a2b146c284831852196c52c81db024e05a43b687c505920a5c39c86d986723112201c9050b9e11f42ec8403273a2b14931833929de0c3c0ed8c29029605a436c876f0c621f046cd8c44920b06b42e7847d194d22d638e89d48db327046258cb709a2069a201c001206e048ca77813d0db61934823926d080511f623e81ad0db20fe45fc46d9916a11f436c81ad120927f6093812f153924160f7836706720c3c392800113fa0fe42ec87090b6e1c3c6218905184e320c945940d0cb613449f8821f193d27f639283f90cff309c561867f191d27560ed81290c5a235a45ac8b507f211f245cc415280d22d60d68bf90db21c940d68c27158632ac32d814b03b6049c317945e8db3233c23ec1ad00024e7423e812305161b644bd926306721c9414589d51b0a262432d814b13fa22e46af86250c7e1a0443d87c505920a5c45a928a9173196c2ec830f0e4a16dc37383c908b2269c45c899109a24a2c9f88415135927f6384870f276e4814221862311724a2a4eac30f0e4a0a2c48588c5829623144ea8937127e392c318812f0f8e1f046cd490b8516262236cc123051625ec0d680010b9e28049ce847d24c640dc187872502460a2c48588b92516262432d89b50b3618bc340887b10fa1f1442693ef0db2080435482ed240226b2485c28b027a19347e0893f024e242a4eac8c5052e24da485c9c5027a19342cd862f208d23160ed814b0cb6049c3ca816913261db414b952688fb1c94091828b131a260c4a181db024e052c32d816911ae1db4312862f0f8a27541648b1d06720a5c4ca41ad88fa173c52181ad08fa52a409141ad88fa06b4522421f882a4f1431141ad800211f448588c525164e74514872703de0d9c18784dd01921c5c38a8a5d00e201cc10f907905da075c0d6815f147a006c3dd932b10720ce44f18e9b148d06b6514865b144a23142ec8a390e4e132c12e87090b6e1c3c22e8419238a06b411b8681055228b4312863127e2188c51d840f147d242e2e7847d148611f4365c1230516248a23ec47d0b9e32b423e812305121b2c62f443b88761202365c47d273a1cac615814b0d96019c99746cb8d96000452e46cba74211f609186cb141211f42e78c2918ba0ff45fd447d8b9e27f40008a010e1e298c485822308f9242e00085cf0d96242c9454a63841608ac481c07303fd1b2e0918a09051227f406b825d0d963d2460f46cb8002048c4fe8a0912060a242e985d70bb21c3c23e86cb00ce4f840a68c5692070a24481928a941327f40f7836709ba03240008a0914bb49b48934a098e2e1c54033821f27c20bb498c49fd8b9e048c4fe8ae4940700ec8fe49fd8b9e27f49ce934693fb048c145939d2a0625ea46ac8d504a6091484f48d5a13609248a148ab96763dea41fc26d107d201e31282c28d0f2a7c7af8a968bcf4b6c0d98686866720dc426883910fe0ccc2f3468782524aea2f3c59b22610ff60f38727035e0c943ef87e6851f263c09388d7131e052c312862f13b22c7419c894529be049c6e241af8296196c65141ad910a20f427381af035a0a3a1c6c80b100d059e0b38ea706ea4a2a0b3c379251504ae0f38721097a138c41c87c3066604bc31982c2824722ac50483fd169a00040b388ab024615b42e585c90e1e04ac501869a825727ec09588ab0b9617340b38123000227f417088d5071a2cd431e8709162e2c1c5a486870fbe1f9c9ef830f24322d4a091c0010256059c455856d0e1e048c50485e70d3e23541fe848d0ada29722f3c9fb0ada27f417088d514ba2d1c1fe85e694c30c9c9ec45e7a7ca2cf45878b2116ce079409785e702d129762e585cd169a1c3c243953905d5048e000812b02ce22ac50489fb0b9217342e58a5d09b615b4387869f091a29844fe812294c31c3c0ac922b02ba37dc24f848094bb27ec4fe82e102472d1c59a872f01ae17342db81e7168a2bd446988d1162e052c09148d58b96172446a4a09800204ac0b388ab12be27f62b685cb0b9a1724a6d89fd140718f446a49fd85c60d94387869f27f606fc0de94db10aa123446a870f0c7618541a0848124f24c8c1d048d591aa14424f9c29713ed23263ec87e2825b151446441238996) (ReplayFast.packedGroup 6 0x229449b8297256a08bc18c90990c2e1bb2149c27d0e12068419881591166262c9b186ec851f0c2c130c9ef047d04ae2e585c9024609f400087170e121c54387812b061e0b7491981bd037e0b5c16c849f04c222949578617071d098639387170e121c5438781a1024e2c6425a84ab117626f427092ae843f0ce4095c2dd06c9007e00e812301b609f419981ad0002007c92d830f067204ac5718c19189e233c117817318660a5ca6793f305e104ae92d83390d8e0d2c38485b70e1e132c0f3872702562a5c47988f511e22f940d088cf045e05cc6078bdb0cb6052c1018c070ba218fc12d821f1829096e26592691b7d080e32d834b01863b143d68885108e09a405586810d5a1abc1018517247904ae39381e70996496c19c830f0b6e233c0958c290cb606bc3e98159154e08bc14b93f1299e0bc456f87cb02de20840a18401081e4fd456d415983ce1c9c0d7883909c61e8c0a5865b09960d2c093815902d218943b68d5f0f8a16549f7825f04c21d9c0c7825a828b18fc2be412b8e4e079c095865b02961e5456a8739189504ae54f81a1185d007e4e88727128a076c091870f130a049c1988b19096a0a3c4e582dd24660d940de81bf0672050c7c282d6803b007c06d801d0256496c00088cf068232ac5fc830f15861c240ed8127052605141bc8377134a24420a2d2b5028a22e464f42938d5212ec0ba878282b3049c340882310f9051638e867e8257048c13e89ae823f0b741c6944c803f007419981ad13a2233c6198c19066633ac317871d15c6076c09388d6803b007406d8333003e17242e685cb07f6048c13e80010b6e047ca2682dd129209f4499872703ce132c13e834b126e24d4355865b12e5047e39381e7099609f41a585b7129224cc452893d0a2204ac061838d127e24d432d814b035e21143b386a902de48044a0401f803e233c343401f824609f44a2401d8e4e048c06d834b066606b4000815903de13741b383410342047c2e485cd05260b7400e850f003e30446048bdd0186052c04688b9182d023625a81751139007e393834102460c3c0f384c109c620e441b87710f924914426801f011a05bc9d2817f23d6194c04c9072811b079c384808d08fa0c32046c7170e2a08fc04680c503ae03dc0a2806702d511f614a9211299e501c5eb401f89821c9c27b82552791007638485cd0b924ad41a5801d003e23dc47188e7047e0ab4260814b0186256c186429383de0d9c1a0830f0e4e079c3848127162a2c6425a88cf08fa4ad414988b919490a4e1498cce88fb0de4a038912823f07bc1b3834105ce0c3c39381e709960d2c2db847d11e623c460d84c1119e138c58c8bdb107220d408f865b02961f2443f88430d024fbc72586a50d4e18aca87447d83de0d9c1a0830f0e4e079c3848127162a2c642bd88cf19ce0a4e9d48187280e4dd49904159824609f419981ad02b2173439381e70996048c13e80010b6e06841498987116225f445688af09824ad406184e30bfe20e441a887f0f9e4fe44bb838d12ea196c46080aa871b1c3c16e82a5054f48cc0df82d685271c9c0f38331024e2c5458c89c5117e12d495a89cf240206f4670836682b31c9c0f389d9162a261206dc293066606b40918001071a2f1c46e8a87171217242e685cb0a220cc40938bb709a2036c5c9814b02b225b492d833929fe392c23e87c682b32a1c5c4812702460cc438480a3034e2e6c19c8367037a4a8418582a7047e023400881391ecd036e0d6838d06662f1c2e682931712048c00085cb0b921c3c06d88cf12d9036e5db84d1150e049c19882dd02b248cc1b281bf06720b5c5cd849f01b605349328bc0871b0a4c19981ad0002079c393838d1512231c53b85c90b9614442f38a790cb6052c3ca84e11505179e14981ad071a0ccc54485cd150200042e585c90e4e1c242db870f119e24c44ee93c305ba20d41d3923306ca1f3c0de81bf061e0ce416b8a7b052a127c91284af15090e363d885cb0b9206b419982930bce048c00081a1071a496c187877311b22e1427085108ee7068439387090ee51ce614b8738871b172c2e685c90e4e048c00085b7119a259446c8b8316fa277428880bd0f9a20e441a87bb071923360d087270e120cc43b9c127163212d43b988a71ebe2e423d8c1ad06660a4c2f3872703ce2e2c5ca81270296235c0b486250eda2c743e283391c960a5c5ce45e7919e179a3b9c37906ee129c46d45e78bce172c2e685c90e4e048c000870f05ba05649198365037a06fc187833905ae127c3b9896517062dfc05e834702e649940b28b868ee71c9c0938b19096a050ca75896a8bcf048c4b794eb17150a4e0d683330ee60a4c1fd8a8885271dcc0f78367061e0d5419981ad119a233c18780d7066606b4091800106820a4c3d887b9175e0b9c0ed87270342179c4708b8d11b22df426092b50296138c58c85ff1072047c150934491c31c9c0ed8127162a2c6447084b5256a22e45e248cd978e2f3c3588b8a8ee70ccc0d688cd0ee624124b9c1af10891dce466812300021dcc5d789c112e64e044b249c197321c9c2e681db0b6e4e042608b7d11b22e0c27192b5017a20e43dd87cd283e381a466c9c11512000438788c7256a0b749198365037e23341a049c19382000438782dd24660d940df834105ae0a944eace9703fd27060918773978e))) (q (q (ReplayFast.packedGroup 6 0x275c8de89a28f2b044422943c79f0a0f1c22a478383064c5a3bcc72906b5031e06380648ee714746184739a2be178c8ae46af83da1aba365cc750f6a30ca357c1e103ce2782343cbff17f212cc5fb467f896a12fc6464653897231ba315c01b055d179e2a2839c8afb06fc97f42f191960bc22bdc2b32251123e8a28ffb056e449221dc48f1559056e0ad815d02b10de6387848108760de42e8450f829a052c61244e586220c9c1948aaa89c728d40ed8ab489c305341e742f185e2329a257c7290e5a32b2247cac5050629fa23ecc9105062eb2199c10f06650f762908a00871b1c94267865927e10cce199940486ef147457543338a1e0ab20acc7170e121c540ac42f185062eba149c61724dd022e045808903ad0a3e38b871504da09bca52427b8e2e1c543659521245d09a67e18247215d080e007801101a9017602e83a0835b162c11f41a18126075a0acc54b042d05160f094f0823f14f42a3822a803f54fc10b401d824600740d6801f01b709fc509401f803a047c521401d803a047c091814504f60ccc0d680db0406007c63c91df156e31d40ed812706621c9c0ac8b19184212d4638848f18da0534a3081690c4a1db458e881b06764fd4200940681b7047c091814504f60ccc101801f18f22adc63481a118e9007e101801d023e0ccc06d81ef06ce233c00f830f06722ba461a8c510e722ff200ec11f024606b48ff80db03de0d9c187811f066600746768ae917fa0fe43588ce8843f115422d86150c95080e1fc80da803b036c1fc801c828b047c0d683331761047e1fd80db835a048c00080db023e051413e827f1256228c49492b5043e24741348917066216c4101891f02e64fdc2708924843f051406d812304fa09fc494892d122e087c134c3f7124d087e06d8123028a09f44959381123905160d680db0246287c48d828b143a05141fb8a1a828b0004461812312360a2c50e92b5023e051450689df066216c41018a0f02e64fdc2708a1684071c2419c86eb06ce185c0de92a0828b28844ef81eb0b9a285405e88c3256a1c242db833701463a6c2728835106e202c92283db1aa247ac1d38a1902de12bc20a8a0d0262285a08fd51104fa0a1c50840db835a0ccc10180db29ce0fdc0d6820301b6048c08f827d128e05140d6820301b6048c08f827d13b6274c390833329ce0cdc260821f1e82270a12dc88d0db9087e0918337000209f44e98db3117a4ad474d88350f9e4fe44cc88b917fa2734a7b82552415047e0d68333028a080c06d94e707ee06b400088df256a047c99f42038246080c13e827b1335080ea948122828b080c09181ad028a54a2101c123035a0514101896704fa09ec10f83f7133d087e000812304f609f44b388b7256a24e40d084e11339080e1018971050e2ea2101c27d04f6268a0a2c333035a048c2db870f028a539c2e682031b662ff412d8a8b12e22ee45e480a30662049c9d984d1043e48cc1b281bf06722e7c1a38173033e1de4405874307ba05340a5838b17862e5c9158f850901087e5fe8a8b024e000446f92b505ba2e5c0a5821f09c22ef212dc145024609f44d9421f897e53e2101c1ad066605141fb94e6828b0ccc0d68123003a498c1b4830f06720fdc4c294dd05ba076c0938fc70f961f1c3c087d1028a09f44cb898f045e05cc14b82f0828b2e744b781730146067a06dc01d07ee048c06d827d066626c206dc01d066606b41fb8bb0811b049c0ed871d0c5e235a00ec1230b6e036c1a5801d0d8e007c2e6808d24b60c3c19c8145043e2a5460288ef11da2f8c0ed84d10186233c117817317b2052c76287430faa1db417a81690de604a4101421f828a06b400e808d24b60ce4365830f003e036c0918001119e2b0c621822f024e0a4c39c88fd114d051600e808d24b60ce400f812301b6000410f88cf152216dc2e68bdf045e1c9c0f384cb0d8e0d2c384870f034205cc1478bd30cb6096c13488e718064ad49e2814484d3052c39381e70996030c76287ad04d207dc4728202851f2f5447488eb051e300210fc1ad003a023492d83390d960c3c00f80db02460004467821f1ebe2a6a10fc7270e1206840ac8127163212d410f822f0526138495a837906ee129c47d4293827a12547ee421f91f2229c60e408d803e17342e4801d0246036c13e81ad011a26ec26880c31306048c13e894303b60d2c0938331043e0ce43658995045e05cc14982dd131a052c14b81bb0faa0bc2149c00126923f5a10fc9430662049c1a5870906ca0d9c16e81bd131a087c3658995045e0a5c7ec93b72131087e4c6814b03b60c2c950823f012e0a5490884af299e27243e5812b82ea06ea046c01f0b9a0074363812301b609f40d685b70996079c393812b043e023419c893303420a4a046c12304fa24cc10f872703ce132c2e686c7024609f42db81a1011a0a4e45688af12fa25dc4ba822f02e60a3e0a58202811b0d9c0de85cd0b920d2c384830b254225f44ba823f012e4844061814b095e02344c0421f8b9a048c13e85b70e1e087c16e923306ca06fc18782d705b225f44998977052a0804061822f02e609a43d482f082571c9c00f801d0246036c13e800102560a3c1878339052624d445288a711890a4e13e81a102b222cc453898a851f06b406d801d003e04ac2e4812304fa00043848367037a0a3c3658293126a) (ReplayFast.packedGroup 6 0x15443a08515031a2dfc015800d1a52472474883731dae2e0c39a821b1bb11cd60fb88ea86e70dcc761400d879635bc2a8818d00562dfc1e48ed30a2a1d041e08ea50aee01fc1b784d709aa13643eb89671d221e3c0fb839d073e1cd4006850b00321e443c3842326d23adc162860d055a38aa4b3c3cb1ade15440c6802b07923b4c70880e112cd061626b84d903092e2e21c842d1d8636aca638eb6970f4e1c43647d789ae1364024804b0fad2dfe08080ff16fd2e0e302860316ff38aca518eb696fb1c541e485fc886304042188b6d8c0610320d9c2970d5618bc0d987bf057906ce3e287cf03652da605d877a96b306fc9194b3b8cd211e2599c6450c7a1442597c3530bae1c6a0c2c541073906060c281809657397472b84351b210d8e0f78362877b1aec28883bd09592c960e092329633061c36183088def130c9c986f6830306040104b15a6660d6a35dc6bb0d7e1442586c4cd0996327a01bc037268500fe01f844723992c262198ed0960700ec05a4b0188663b0257ec199100a2bee41884c695f300b454e8ae3a4420e0255dcd671576357467d850b15c50ece26884cd010e15fc1d94321899e132c6268b670642337a574d47f1b292b8e6ef8d6895132a7c5448aaa95bf13442678c7e95b71fbc1be4a9d89a2133454e4abb9ace34e46ae8eaf1ad12aae26684cb15552ace1c192e3080f13342678603080d28ce26684cf0c0610a45598a33080d2ace26684cb0da210a42624aa7899a133c2168603154e0e12555c6d109892a9e9718406953f1344266857707550e4626884cf07212a7603f83ac952f06642048a33098d2a560cc84c688131334267810108112a2e1d68a89a3d220aa543c005072d2a1626885d58996320a119c04b072505de8f18083046605dc39843b18aee0ec2233d4c526d6119a07ec0fd01f603fc2ea4a838c7619042e84a8186a219ac38d4a7b8caa1c3c165820104ed1536031854c94f319a434d4a77a37e085a2a6c54d074129ce5a98b0714e318bc5a84a6d8ce211fa534c2ff279929962e791d114b329641394a638c360aaa52ed51f0c5a2fcc3178c928c5b18b4a8b46198c3a186438d466d8cda1c6c30e848094b303341204a3fa52e150402e806323a128e630986110e3528860f488238e52208c1af4a1f83ba0cdc05181a4943b14bc3284a1b8d720c3250cc1dd2745285e06192e6942b391472181d6942314842b74a0f8cce19942884a0d8b7a17ba4f4c1e913d1282632c868493d34c2407349e7851a22e24efc14d2991277697888b893b31cac4ee49d78e0217c24e9c5a126b6000a4e8c63b0d3111de23b80610745273e334847e85d7140428282eb02ae108400c83a0939b152438d49cb9cbe15ba4e4d0d121aa1b4486b49c1a71609dc2ec85e6937707a447a458588b6161422a496b83d20d72117c22f12d52696268834b0b8a370413349a3a61203924cec50b0c9d2666291856f0a1650a24cbc50b0add0c4e4ca831316160c445954313864a0c4c5f04995967230e45f548e391c643b24c7d179131b26045f4832d17fd2606192922c92fb142c02e4905920a43bc88e84391fe125de21a90ea92e7140428485b492e343bc884842f1fe106ae0ee8337014606aa4b7c5830b6925b638485fc8acf159c2b0924092d74d3c9a987d90f59013e027804c86b31cb498f835892cf012c2f18515291d259691981c123a1256e29e946a925706640ce8fe686eb0dd44954947897e12c45594945897e12c456f493d8a3a492a47cc58b11f120860f188208cc719ac33149398a56542a49bc5c5264d10663368418926b19d4a2e481189a220423dec1fb0f7924c602c9376925b329c65084b5158924ae2a28510925314f42ed491f98ce2ac425a8c6492371c243878481038e12aa489c383098a244641787ec91c302542528188872b0e543f448b391c222cc9584905920a3fdc2198fe8920b10dc21a90f491fb077c45b48fb8e564bbc2f748b7916e22e247cc54722d923de59a814f169923d645b930a91e710cc1c148f19162316a45bd2f7116d23be043944891db03fc97a48eb80a2494a474c25f1e9d239e89184391fe92396302863891c7445c21c8fee91c34ac4218843921d5237e0f08d3c91bb1caca4b43eb87d648fa46dc02f08724922310c04b0092415a08dc621023523662bc824f00fa4d7405448cd91822ab459a831f186d231e844824f21c522be12591bb2129138e45784e2918b1cb497d930c91874f049a948c191820cac18a8b289183299c1898aa291231254448849289c71abc27148a58e5222941af48bf822a107245ed031085a408a45dc175096a350245cc72d06bd22de39685ee9167480c7f648b18e564cc2273c1ed0e5e139c91493048bd71cb42f5874ba5ee4c2a1c4c3890e964a82457c6af03ca077c4f448ad9d36453499c48a78e4e4d8469d41b39c9606cc17948a59a8e1a0a451cf851d4d2276028820891074eec3ef46f789861bda0d3c1270296069a3e3d189299d069e14b8173034e533c37f94730f8d096e12d933890fb06fc275484786360c7455d48239a8e4f9a410c1e503b624e240dd41f21051f360f684e68f971c9c32c89e68237046c210439980a20e623ddc03100e91ec6317863113891ea60ed812711051e8e9c08cae87bb17d41ee42818f461ea463c828117991ea68de92a48f47)) (q (ReplayFast.packedGroup 6 0x1ef26a0c1e11a81031e03880c698e716fc63944e586aa13925c5c02d06fd256e1978b8a89c3148c4ad428f8e52138213dc28f04f51f3639787cc9bf7173c5d44b9d8a3e2e72292c1ed0a49279e0f489e693a319944e84df786923d2a0d3c31b034d09ee2c5827a9beb076ca7b4a6183be29822cec51d0b3937be0bd93d69bbf0b8c1b24dd994360cea4f4c0bd13d137065e1849091fb16f447e4b9383d22e4a1abd2450fba0d5a6dfc6b70dd90bce17982c89b731a2c38d4a5389e6294a6d9c5f7147136ae6558ac30976327a6cdc435085e45626c8c70f0d313146333854e911f4b0c628888e9ae32fe40a78be88e6b14ec39a4ce38972130c25f8ce2830b06149624d6f83c2077c0ee899e9aab36ec1ab4d518e5a5242063c20d018d27760f289dd1b9933863978ce09a8f0fb41ff4d41897e493a69ec56d0d3534ee1a281751c7534be33582d8944318c45104c69805231a2353c6a70d4a1e2a694c7070dd9344e0f289e699eb0a3445b4ceba882479c8f04ce7851617ba45dc1271175338667887cc99bf079c8404ccf8a323b8429b9284998b00742fe4af183d62bc265bc1eb2529328e0648ba898f354543e94b938b7a2e4a63ac72313d131ce39682830be131be9b3896a908f0a1c0518df489cb211c27242e98cd60ba2543ca870fd131b628e886c98d331cc0374c658e0e1a7244ec53b1139314681d842f2359313e246944f0901170e2de88b08a0f3a6c10285c2802b141c00a81fe989746ac8ca842d236130e606991ec986b404c80c8499202930ce16f866b05ae06fc91a4c2f8a02142c2b082b08c3b187420d4be7980a0d9a423c32f108d139642384e517cd30ae35b8d1b0841309638d84a30d8930862948a2684b70c8c12d46c58c321082180cce106021b1260ec4c103c24b8260bc69b0d3e190c2464c158b02160c38d46b1866a1ac2608c5290c2a1942513d28b0a22161c13a49eba9de27ac0988a26981316042c39306980f140ca2c4c0594d21c6a601c61508412f96387869e97c718ec320851097bb08fc11d858f06112f6e1be853928ed2f6613b91d117af000481b4bcb8b0e2f2a5eac1cf04ed2f460178380979f419412f909c979b146429c919e9797054411e809104ed2f26017843525a92f1e0648276894305d425048af83d653f2406c5b125a1119632c814d0b7a02f41ed880d08c9222e1878f7b111622ba5e2c1230bf92f0e33a94f48937126c74647a18f424a223d9d1231f3a093c84b479d8d820c32148c79d0f660a425dec3df0a992ee628585050add0a7612f829c976f0014a204ba9841609da506d183087245c2095c0bd03be0d1426889e729261f8c09587e110c61f8c3ec8763051a1cb40f48a0d0b7a02f428a83db01ca15dc051809b0b4647541d8481f8296207ca6748a3849a168c8e99250834b05cc19181a4904b228c91544a183c212d492e882509412e9e938864a973f066c423d42709ca211c5504b9d88663b2a5cdc25f288d2e661128a14972f135c9aa4b95884a04f44824b93851a23d25c8c15d0cea082c16d4b8d8a5207fa4ebc7250fbe1f8443f886313ae1a123bbc34902961dda5c5c72302ea12ec6fa4b83817a503a179c6fb05e52dfe2a68e6096631464a2d431d8a02142c32841b3863a06ca0d0c23b01220682591c2850b7e2bce39592ed13b12bc6395927713b1259e0ee9328925707949be49278e0e0b5a3ebc5650ad6144231bd48703ad029e9c280a6862f147428c851f236d0afe194862f057d0ba62b682e10d3d0ac695a85fc853b3b6410340a981c202a2114ce35044a0c5c704822905060d3c1a982e9047a14341a8823b00360ac471387d71cfe36e46aa8255252239a41b7857100ae07dc38b8e790bfa14e46f2851516462cc414e8856845338243eb8e7f05d236e46aa825503a6070c1a9834d0c6e178c9a88e79045203da31bc34d1c121f5c73f82e91b72355412a871728622cfa18bc3531c121f5c73f82e91b72355412a835115de0d3c11e850d0476006c1588e27124e2bc2174c7d71cfe38246f7863704920ba472a835106a62bbc1a78af1062e389c493c29715d90c5e386834f069a344ca1a42e986a60d3c578834d15e61c34187831705d22bfc7138d130dd51f5e704834f06a60d343eb8d011bde18dc1228af315e20c4457648eb8036004409c47d7a866395231bc05704be37ba292c1e503d2249a0c2c92b1ec6066c7c5400d8c6e14940c6800d1cee10945c5842f030a3b5a31bc6371a52088c7234637801a39dc292804d0a32063401783810fd22dfc1b587d70c6e3a94a5683c51bf635bc3b5c1f900fa1cc231bc7d7001a39dc292804d0a32063401783810fd6476c3f491cf16fe1d041b58cf5099218dc02781f72812081c3988aeb0ab205840b180bb00fe0214142877a8c6f1fcc3b5800d1cee14940c68b6b09a6135c76b86370e9238aca518ec308b2123231bc525031a1f5c3f9874f001a39dc0178637024e01ba31bced717061fbc4258525009a003473b851909a6135c31b867909263b0a3c3c693091514961128e4686e7149c9a44185a9163ada006c3cb07820f246b78ea51da60dbc03f8577001a01340c2802506e5061602081851dae51b47614185830a3a4428d8b83043a376429d873516fe36ac2928ec286e7089c694400d87923b4c1e08ea50aee0f2c6b7807f06de) (q (ReplayFast.packedGroup 6 0x281a027cf0d1139013629481d4801b003c9d3400b801a07345b5804f09ae135407e800b08b636bc2c2400b809e10940e6818d009a002c07e8e391dc21fac8ed84d309ae124c33c800b01fa38e40e6804d0e82126c688942107ad03f60e6800b009e134c26b871101fa112ca4e43d7a39238f21eac2b7259d07360e683c9001639441eb81cd096e0f5400583c11c7d12de07e804f039a112c0058e510da2394a1ebc0fd009e0734005843f1c810f5607e804f039a112c38585950dd2135424c8ca4839b0dcc1eb800b009e0f5422c8d8f2946002c7298e250a3e07321ebc00b1c710f5607e86931d9d03f600580fc876300cc09c41eda9660efa0e6c04f084a0df43f7884b056e181431c86c70399002e10c800a83ab161c37385b4839b134c26a8dab10ee12d42598ac8838b0ec40048b6c8017013c21281d5038a0894111804d001607340f683d7009212dc07b83d51d0e38846bf851901c2516a1eac04d031a2dac027845929460f5426484fb033213647058e2901c20adc49944d98a2e013c212945b10d6038470144c99d0635ec4358e2e87ab1d0402784250e16165437483d51dc21fac8ed92431c42380c4358d4a896f0894111800b039a1c540f683d70092013c02684250e160f3437485fd096e035c264851528b6382c2f18caf0da23a1a264cee51d06145ca2d44b7844a1c541e685fd1eb10f5e5b5804f08b2528c0c68d371a2e3434017886b056e181467e8ed7079a34ca0f6c1d509a6071426c8b7d079652620e6c225031a2dac005804d0446075426981c509b2385c07b81cd03da2df41ff41ed838a075470b80f70a5e07dc3a0804f084a07b468b8cfd0a323b843f487eb0fe247a440991db096e11041eb44b79a2e1d046778ba687af345c1b5804f084a115469186950202340c3258d210bfe52b41e187851a0e15e469941ed8c4a07dc3a0804f084a1324024802707aa1464770849b2812516c3f487eb0cf207b40b18161239e476c5d383490cb6511c2ac8441050a02ec3928e0f1a961a04a3194bc87ab134c26a8e0b1ab206640708949128212cc4a141ed8e82013c2128049004e4f3c3cb874d0fe201b47708e0b01c235620e6c2250e2a073437385fd038a088c0ea8e1701ee3d620e6c22503da07141128b6b19a60d9c0e6818d009e1c2c26b84d51cb62e7c18494810ffa11520f6c52f009e1c5438584d70e22136431f86ef0b5607fc288800f073e153a0e8c52f0c2e0ab40b2c01303fd013ea53804f01fb07440ea81c5096d013e3c383d702ca17a402781f7009a1d041ea81ed0c4a13241118e7319e634941b588810a32012401494090fd21faca2d91cf23b6078c9b494470ab2052c32d80bb0e4a517c34080fd110a21ec39881bb0f4e020c93047878bd21c4434f82230bd219e4026874107aa39cc24d8d248bd305947ab81c5044a07540e884b7839a28521ebc1ed09a6135466643d587ae0f5402643d783a2529c0e281d5039a2e621ead4a70aa206341e083cb02ca522c7598ea1297235aa0f6c16509a6135c0f6842b07aa0f5c3c3852d2832369a1ebc1ed085606321eace7d03db0594a4581ed1cde10d409e8da283db0594a45852d03da50646d141ed82ca522c1ea8c9682cb1c2c0f686e9078605920f6c1ed199252c20f6c4d309aa338c0f684b1096e2b9a0f6c4d509a6338c57084bd15b905960b285e903da52241eb84371b2d0f5e6db843507ad17a6214842707af0f2474341ed9d7e10cc1e48e6e82cb165438584d3038a135426c8cc929621bb42d8830f1aca05945698acb15aa29ac2de81ed123e3d6c91993fb05ba28eca708ad682cb1c2c66494b10dda0c3c2d8859509a6135c26a84d913ca12d40f08b5d198e32cc665872b0b7a39e448f833918920d1c0b985e907ae059452545e98e564bcc26a84d9196616f439587150bd217bc673878f04fe26f41008bc71775332626984d5199251f45694cc989a6135426084bb19913596a1b8d6509a63f0c5698199027a367a7e1c4d51f8319fc55f4f5b89a613546068c0b096a2a4a75cc50303fd1d9605e85bd0b361d926cbcda71b6e10a42198da31d72365a7acc4d309b20ffa7abc693255123d614188f499bf053466f4f5583ce229a0f6c1ed1cf13d463218ab89e97108430a86b30dd93d262d485af0a213d062d585b3141d3b661a686189daf147c21986d129760e12769c0a327a53b0e3a8942e9d23473c8ed9369058a3a4275bc1dd01464c6a752c1eb01c93a5e32c8f509d23508c2ad4e7fa48a287a6f9c5210b6901860308df2835712ec0d54e79851223d273bc0a31cd30a1c92a4e57812e164411f4e5586564ab2148c247052208c2206c1010819392e51385fc904b20942a68934944f1c3c34d47fb890613ac0df925e8abf1fec44e455d8abe13b42ae49cd8a8a273200ac015144d308600a8c2097c700545f14c2f802a30ba723c01525911f5e00a87d69667005459943bd802a0ef235dc0150d750ac600a82b0830300540c04567802a159a507c015141d2a0e00a8a828f0700543c145d1802a17426fcc0151bf1391600a940c9c870054a024e3b802a4a2a71ac0152599225e00a88969c57005492b485b802a216a713c0152481384600a90a89c1300548e24021802a0082288c0150a210bce3ef87db0f921f3c1794e07a9b25042053c02d014e0e0a3dec0ff0c0a) (ReplayFast.packedGroup 6 0x864128c36523fd0916053852b03fe00449ee8035041a1ff468882191999029e10680a7048a08946694245814e083466980a7048a097410687fd0432088c2768d06814f14ac0ff801104a208743a38251043a029c2ff425387e20e82128c20d014e3334106852b03fe004401a80a70456083c12885cf0bba09141a987fd0b0e054428886bd1f462e5c9c5913b22823cdc89c80e11a6d09460538cf306ca14ac0ff80350456083c008947f048a08343fe944501ae4c1c8398c0902a233bc95083f3093e153466440a78a5607fc01a802328fe091412e820d0ffa089410c82510b9e46e48e88bcb039217741e18715014e3d242998c9704a63cfc5b68f4484a7038438c425184324eb41298b9e848b08341228cd30a5607fc0088251043a18e43a3d1b923a2161c0a881c915cd18e6128821d048a17fe1b2944504a703246048bd884a3094412283650b622632128c2450a5607fc01a822b041e51fc10687fd0bfd091610687fd044a08641118c1504320d4c29581ff002609142e791b923a22f2c0e481c106ce26343a3871a848b1ff4106825304a2089410c82231aca097406b8bc70192174c5ec8fbf1f8a3de47a78ef6841b49b4a1b8503041a18d412288d48493187c1b294b6848b49b4281820d0c6a149ca1b87fd0432088c12282490c7234345b58d22841b083493680011c362c0a6b2d3ad173d083693680011c3600ec5e382010432082c10680211aca0fec936850300024c1c6c1817f06c603241a985271c2e50dc6b580f303ae044c66383089ad7450c8a085e318ba30a465687b514853596936850300024c1c6c18bc704320d8c70b94372872263264bcfb91ece325c7d94d3d8a9a34f26accfb3048e428a6a5cfb9048e429a69ecfb5048e429238bc7170bf91e0e3c1830a9a6f00a428c949e9993332489d804b1e6d34ce7e08c8e9a5f283c34d4d2581462ab2690c6ed0e0e153c7134d17982a34846838d1704aa46145b591748493429c1249184848b0914129904d21623c5c5b590ac9a473d1c1248f128c73428c124917489db348427686391a2d34867a382551ddd13b638c84ed004a3eca68bcfb916d63eca688c24504a23dcc7c18ee916d63e023a3c7472541029e7858f7720de3f3c834906d20d6038428c8435033201fc0534719809213b4036871922e5305612982511dee3f147bc8fbf16d7305413f8b6a9a1b412c12490709a0f3ddc12a90709a07412c1238f7699fb02d400d808b08e2057a679c5d7196533c678982471ddd33be2958d74984317f4000801d13aa18ec513463984aa03847a345ff84a232cc2958ccd1f5a3bb47d28f6504d635d428c886d002a308436387ef0bfe3ec44258439057218e2669ccd304a609447d74ce7977616d2666cccd048a09447be4ce38402015c30d82d512821442669cfa304aa450a666cfa3048e426a664cf37228244e47fd85191b36516a663c7070d352b66663832d06562b62663cc6b066e2ac2659c70f000200742c0903717c61a6a64bc02f17312f665ec82770e1200742eb8be30dd9312638484e10dd930964da828b195d30861a9878f18412f9e290858717cd30565b5828b1e9d3046024806c965f16b44e586e1165d2f9e5f385b4980b32441448c5497cf0d4c13685430ade2eee507870a973f2e7c1ff4ba78a6e2e625cfd26328891d1e1688a8089db0124014806d0e8e1d3c8e787f3040e13b44364b998a32467a5b5c0490a7200a428c8b6a96fb140410b4b6d8a324cea5b5cef50ab209f41f44b5d889e1932573c5f515cd0ba62b6927d05d2152c10b47bb80b21eea597c54b0a211a8634f86a10a52283a573c5630a421c5428849338da21b5c872491795ce24cc48e8131122d24ce094812f12652b9e492897f024e24fa29fcf7f28a1055622f82ab02aa14fa4abc95716212b860c084aa95bb1aec253453f9a5e0b6429f856e8e1b1c342564ad78036391a540c61b0559228e2c683be8f1b15e445144ff8d7612b20e2c51b0aee0dbc24c86030f1a13fc4018817038929de26084b3158102a601280a89187230c74d4a638ada4b42530c343060d19966788f3083070b8c2b68d3d29b6199c3328f490c3d017e11b8183267a09d202dc05f00b6075a528c44b1b010a7e15b829e8e9310e43a492671ccd22f645e8a51206610cc80f4a51884e10a481348bd917a4102525c6b906721bb251cc09303ad285633594e493cb112460846118c92265c30886130bf2135a4cbc9970c91002e0058ed880c3002c03049cd801627324e5c00b1b6525260058db89287002c53149418016305248fc00b18491b1600586c4917f002c602489d80162f9a31bc00b0c6d169600585a48343002c0d0487b80162cba43cc00b117d19b6005866c90ef002c6e8479b8016272a045c00b0115186600586188f1f002c51c4787801629da3a6c00b15011d060058e5e8e37002c3cd461b8016186a08ac00b02291c56005916e80a7002c0294711801621e22a5c00b0a951c2e0058e2a8c97002c904460d8016488a2f4c00b23f513ee00591f889b3002c8f844d780161c6a0ebc00b03ad0d5e0ef832706ae298226ac00b0c3246d2269ca0f0d3913260058061074112de00586e10b56152c28843d79cae4c3a1ead1db1c910a8630682a0853b147c1ea408786de07dc043829c839b18d4281926c831b29440ff40fda9da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f41ec91b9041e4bac0e485cf06a634f450d92d10c3638d248ec583113b1af42884851995620364068cb090372e5c3388510901b2ffc5238f5f18591ed640d897a87b30f640fe85cf006a086c72392bf0e330064428461f8a1a0902245c46b08b10f660fe85cf014e0f642fe852b09160ce452b448b8b9e17f4a3f852b07ee4e741a983c907e2187c9198965037e0704100820f0a9a005400589cb0cda11640c1848b111e324c6118c8f299628ea30fc5cf0bfa14ac1e183f1079251fc1fb835304320b8c1b0898d23a22f2c0ff928f113a29a40e7930f002623541fe89cb24d50ff61fe861f08b6116423584928c3f513c3628a3b08f6324c52e8c8f1eaa322a1fec425289e1b1444743d983fa20340fe80a707b2173c1a9861f0a56161c50784d705fe0cf21ecc1fd25a207f40538587067a0fdc17b83d90456080410583fb050f029c18783fd050e1c621fec9af12461ed44cd89b307fa26223dac97917fa25d43da891c87b3086417283d90a564b4253cc1b31951206e49d89b50d62248a27bcabf1926323c27b8c8c8e33307c62d8c5f299628c231bc1e71241174e27484830c6d11ce24884e908e6075a1eac61908b107f60fe85d307a91b2e365825516d5174e01a821b04e600040ff43d583fa029c1ea8d0d0456083c38c93fb037a070413a8001144e38ec2e9927906811c6600e8d1087ab07f4053834307aa08ac10785d3260e2b922e9c01d0ba6175e5f18a2687ab029c1a1833b0d7207f438c821904e600742eb85d317c61ba2122c6c10a2107f640d81fd0456091406480d110a107f60fe881b0e32137450183d5269a22fa1eac1fd10361374501871907aa22fe38a8cf287ab07f440d821b09ba280c3fe8719014e4d2409e85130a061094909801b04820ce445f8a792716348c12a914f22963cf41ea9166917f261ca01481b8ffa07f438c8353014e0864171801d178e280c40d878f24de0ce464b481b83fa029c1a982e3003a086413b80cd117e29a45e38a03251e4eb411187fd273a1c6412e8d1704aa235438a8b6b007a4d2456b85010a0a0ce433b898708ba206a5b5cd65182a3c145b590249a2f07f4053835305c6007410c8277019a22fc5e38a03251e088c3fe939d0e32345c38a86cb8d96359268bc0a7003a09dc0668a69039e4eb41a99213269204f408885010a0a19dc46a847b09060ffa67fcf072056409c68b9044982b3dbc12a904297ab110467f4ad783fe140c0008ad704811b2e7738f6916d63dba1ecc3d919a600745ea82da83fb07f457242fd982a49b20fecd3d019209143fe871906a6029c19d823905fe352c01e803b03fa03dc0f88d6b04560804107820b04da14445dd8cf3014e0cec17e86cb144648046ac4d6b81921c6410c8277003a33346af4d659ec209547e94d4b9a7a1c640ff852f1a9535661f9846107a1352e053833b05fe1ba2122c035043609140ff4d3d8686029a69bcfa904aa457a691cfa51f5a3bb47d38d17862e0f52679cf6504aa402a38cc0a70e32341c6868cf31a232c9413a4d078a5627bc6834d0d84320b8c00e82729a0f33bc19c8150848f3f841238f6e9a073da41238fda99e33db41238fde99db3ec412390a099d310e421b9194980b3d941238fd68e331c646028cf3260e5112602c719043241e4a2247198a5607fc00887fd014e4dbca3f8cef03aa054438c8cf30456083c1058747280e1164a2283f912891c6638c944491ab27341d04719843233bc053852b03fe00440a882f703aa2354936936f0afa2f1c1fc83c30e1e00746c892f905b6251424280a7061e52ac4ed87191196317462b8aad0e56049c66f4945814e0c3ca5589db180a1c644a288cb025e546c60f4cd786760d0c5408a1a928b251c144894499a719cc33785108e2b1c546688127158a0a2c49d481b9036469a668c9230516290a4c3c9870e2a18bc61241818d76060425643d580962204a2d87eb05160f52666c68d10f62f8a665c58d09ad332631d8342992f4a441e846cb814e0c3c14488cb0d9530562818d8297b32f6460a4c1b8d1a135a52accd715aa334427b8cca8d9729543658ce8982b30a43da8c5c97b30a24a658c1e973f0bdc3114ae7979609ca4f5c5870a21276e62d8289194d242e4858c289387006c0af49ad861a0d023d8c0a7061e0a2c3928989134e26b43d88990930f26cc1458cac8c6f075c248863702be045422c47b18b7a540236dc9870db6270c1458cd68db71ec414586db181d1ec63d8897e930f18b44c389db051633b24c6c2370681261e318862d18360a2c4c348d585fa024c0a848ab85fa075a3a3c3530b5616cc30c85108e332fec1448be88e2b2fec145897a89db245c1458363a9de27ac51d42518dca135a124c69109ad09160008276841b26d44d7920b1359029e0538251044a13b410682451156029c128852703fe004411f8509035a08948ff856f06c609221fac46f09ad0946053820d048a22ac1288035044607fc281823f07ea18e6a9885ff87f647fa1fac3632429094605383f504320944276c36507f654c2128c3f50432029c12843f5848a08343fe8d16848b091411280a70bf60942122c0a70a5607fc00893dd006a08343fe82451ab233c46a58b6b1a06086427685dd06ca54c406b83f51a6e34f2276c245041a029c29581ff00224f743fe8d591a9600d46788b6b1a06) (ReplayFast.packedGroup 6 0x2ff45fc816d17a5105e0008237082d18360e1892304fa284a2ffd2110601169629084768ad71c9434241c38ad613740e145938a461b8c3cd4245861a1af4122456b844a000220ace3324d908de00081f18ad249b20e1c001044e070a0eac58703aa134a0e1c60d000208dc29083fb014e41cc0e185ff0192302407b85b503b207c437386e507861d04256879b141e339c2db8415000214843cd859528fe52ac00086970aa2029c18789db23ea232c6388ab717da12d40939006882b0004112869c8513148450889730dca1e6a11bc5930d860a2400080a707e60fe42ff856b044a08745e390790e1e1c2471d833b046e0bdc664869d0c46123421f84151bf9164e361828900020fe42498417844a34da19fc70f0d390a260008227014e00041fd85a50b2618340e1833f06761c2434b8693090a121c334856b043a24d414490791c760bdc311841712890a269a4828919e5169600082270b2600042b5860d0afa0fcc4e7953f252d0cfe2b5868f0aca1c2c2d2833f0d7a1b043eb46c3a6e20002306c593000215ac936459387f200741fd80a7061e506c4ed94ab23fe2f1c105820117b1122e306889c87fb1c1c1fe42d5915606820feca0f0d31000616a800103fa088c01a8fbb1c96331223bc9410b6907f623b81fd29ae122a276c58f09d9122e0fe8a4e87fb164c669433d86720b92180c6c3232d0b569b780008517124c245849484d314a44e5865083a720fc3a641598a52301c2da40db8b6616ac669401f8f1e4f42000c1fd01b6074c00f8001184217f4145801c8003036c00f81d303fa029c13485fd00020a2c4ea85c90e12289c30b81ff0456003c0088159047e30cc19e428b85c654c2134c0db003e3312106c017138504e6915938a803f036c145859503a617740fe80a7061e16bc2d883cd0bee0f241e183f704d248cc115947f03fe07640de801100460d049ee930f05aa083400f827d0a66284c5c08a7f024e04e2134c0db03fa0a2c1fb83f1078616c41e485f70b5e0d3405382dd05c651fc0ff86cb001e004400993dd150209a426b81a911aa0ff40e389ac84d307f405380db0b5e07fc00893dd03a60a2c1f88203001e0d3417185f70b621b2c10c947f06c20f241e687070db6153c180839f03ae11c422d82688db7029c06d85af0b6224741a044ed85fe08f2175c61925390a2e0fe81d32a61091e6308be90c5e317a11dcc43184e29e45fc421195ae2a020e9c3fb01b5070e0e181d301ed043611d823d00223ae206dc1fd08ee0844572834d021a09fc06d82dd045648cc10981bf048e0a2c67942cb9b5e117a145d349291a04f44939302848f029c2d985ab0dca32cc4ba40db83fa11dc13f8211048e036c1158cf3269200345be40db95ca07f423b82470ffa086406d81fd15ca0b8c175427f84fe1b7a123cae5021a029c372834d08ee07f437385b30b560a2c00e84d70caa381c19c823d0d8e084418784ed09b60f241f7947f03fe008c60a890b1a1a334438a81db0296340c1238cf102d214641c0876d0ede1fbc3e287c110620b2c7ae84c50a72125c3d8813889db04342d98ae5014e07f437385ab05d60a2e1718d2e8273340c5cc8246821b11dc0fe8ae50db60b7414580a70682084445f803d2692523409c85030036042c086823f107e0c3206dc4ed01b51b7e4c28a5b024e5372276c1f3069a0fbc27646db88ee07f457286db10aa381c60a8c25121634340468cd08db707f423b8c151a22309468686b119a10a2e57282dd04222f5c295947f19de16d44b7874d03fa381c6038c0504fe42cc4c2862f19d909fe145827f1341007e115852b003d1b2e3c7926e89db00f427d8139001a308a134ca5d04d111de23b88cf15c911de1fc8ae503fa4ff4175cd0d1a220bac656924d14850bae13f8a13171e3d7c5d940db842207f460a8d0d0d96049c06d8a4284232b9417580a703fa11dc70b8a15003a00ec9ed82dd04560844109834d23fa2c0c00d83cd24da141416a8341055e2ae45ac928285ab0d3491981bf107e135c16a830c88ef2b9446782ea88af0a8c72142eb9d162b941a681fd014e00ec70b82eb08ae0ce49369437160614040008017011e02248ab821704560b8c1b08e07011611dc1f6890b1a1a196c3d88a4e88ef029c7818099069a0c3c67e84771b0a116c44784ed1152295222bc1fd05d62b94936850108ae0b8c36f822a88af07f4053926d0a020bac78194371c2e00ec572834d1606005c10b822b06c2022c45a847719fa115c36d84ed207522d60fe8e07121630546688c25130e1c5445a8cfe8dbf50ec58142eb814e2b9436f926d27fa0ce4a1b81ef1c2e00ec04c834d061e0fe48ab80eb07e613ec55c86e91916116c175861d09ed1b7e1fc81fd15ca4ff404c8c151a1a21446888df5148a1b7c5214d11975e09fc6534d0d970209fc5fd44f7911e13da645c0b1092a124c22c8e09082652145cb4c238036035260aca7f04fe2b125cbca61011606225b5c00f002e4dcc0ff4ae583fa47fa56bc2d505a208aa199c03d066528dea2982ac851328dc511828929dd298607980eb03ad295e2d385ad0dca25d666984d6907f1c1c17d82d6867b0cf41528a6087b33d4468d42dfa46a0b7c41f874c83fb07f44ba83d923724bac0e08219246525d60fe92d112ea07f405385b10679263621a88bc92f322f421c8c3e92eb)) (q (ReplayFast.packedGroup 6 0x421c12590c482db08ac276816d061e1cd40b685f9082a000486790c71c0a414486a8f89092a124c1fa842508ba4eb451f8ddd072a43220b6c4150c7217743998493126a05b2399c6391e72457c8678fa9227a03844e9915a89db08ac3998493126a17e491981c123a20d941a6841502da0fd622e8001038613b41fa90c71e36414486a90c9072a31b2399d2330382474479c90cf00020fec2ee8d8f1f520384399894b1cae2f3a6c7c0e924d9363623486df1e9135fe91c83809af71ae419d4d6b856a0ae47fc4a538702294c5cc4d65a47216726acd29b0ab1352e31f86470a21186630c841a85b3153416c4639800218e2228c45107a134f63a0851085b324d41ce8e010a920b6269bc5d91a6d34ee33483a284a70fec78a82529a6f034c13c4d23935e028c5614d1b800243cc86c82571f19345e2c5858f0c953446521859b148d34362cd8caa8357166c38f81aa9a0f079445c4d0381b6094267fc539093522c62df88b099fb00048674cf381925482089c113055d31ae63584c1156133c6810902f084e40d258ac50d162933b66308c5b096631625b2c2cf05f2075a56ccad916ca2ce41978a6a99cf1b844ba43fd8e1e0ff2672c50125a526867f390e5056e42da4c6c02f25a9044e08989a0919f172c2a748bd919e22f421b898c915b2ffc5ef88ad1521334629489410dc216d2665c0db0dc2048c26b4cc997f233845f44cb39fd2109c7f64c8b9fe6448415b90be8db7470c30b8117822e044c36d82aa98e30f442c483be98df3f9486b82b7216930fe6e48fea9857209c8434c2594762fcc0938abe980b0d340918c04984724bc3c745898b12332a610ca231fdd16362c4858d04912b7656e802f005a3d8a29fcf8d21e6422c2bc853e982b049c7f84c0993a238ec44e4bef866e0cac5f74c0584a2496a336c58f0b16306a2f9c5f30cd92fb6557935314f925d61a8897497b34ba49488c3897af00045a749d38dae06744e94bc580b241fa5c7c7070d312e1e20885108c471c3c38486230ba12dfe3ff80c096fb109c8d64b59a1ae3f9421c90c6965f445c876843322212c5628285b495cb38ec13b4add9f1a00ac7f44649884a192256bd0dd222e0ae47f744638a32118c1c14ab78d1a250459944b78b6612da54cc32b1ced29160ef8a44942b1acc50a4a8f8002364a53cc00123b126064c091768e9300bc3a44a7780022f12413c02d104d29b6000935094bf00046c64a5b8002379212cc00125810336000825880bf033402f462b85ee1414281862b0481152e100854a94ab077463746f783b61bda527c029170d28660008a18948b133469d4a158e0e30aa40fc349103d05de0fc817693770a344dd48478656211a3d0c24f0f41048e0008122942746548cc84372041276e1dc858493874454876908f243e3e52272c4e51385273e70882d69387504c63049ad8fd20e0a4d2ca31024e2ab24c6c42b131a464a4c2d0af1ea646cc8cc907b11d2445a399c9850e66457a4d0c11703ad261ea32935b01dd26168a38fa922be454428e802d0b3e4d6ca32490b9522242c563496583be2592148c25f052125e6908845888330aa420c82aa92cb1c8c58a423b847632aa4a2ccab15862fe48eb8c8e924f186456e4923985e17f42e48be31b21242e5518ac903662a6a467cc3f12f2464445e40659c1211a403248c7822a1b1238bc56d0e2e231c45f47178e2e502c6178e4b0e222f8a463c20100ae16b42d38b2f1a5d05b64fd8b4d16a205b458b48bfa6de08aa43ccb3510f21cd240dc81b09ad1ece8bb87b2916b27ec5a88b17169a3d7c58347b38f662c3a455cb4d19c22cd244eca0f03fa1b8426b488b8686431243cca67064e2c1a41fc6b709ad1f0638486ee8f6b4f940b447b3960a2c4c95b8a5e8f6337641a1476f966a139c5a6454b80ae152a39acb3511962d32386cdab14ee2b2425a8ca48397072c386432d93022a3c1968a988c93107c44743078a5219220bfc30b02fe2a04183471581862692336c66d14da144236fc6710a9d1b6e1a781d68d9714e467293688d87112c32645ff8bfe501a360c95905b51af61b687348d0b2dfc5e146399f12435412b90c48c1b222c00088c71ef50e868458f8d049e43ca143c5190a2a43ca13fc00123b909f629985390a6e0e8482b423780021eca0e1c001210e43541278f88814f461c1ff84870ad100060538001043a08940e18271038248cc13e41c3814e08dca3f8001044a0a1c0e186c304fe3012053c0a7038608dc1438d07288915a61e184e925f221e213ec28704f9115623a8454882f052c6e293ee850f00042fd823680170d34005878f08b1038e04980e284ab1ed44d74237882e08dc0e1825505c6511212ac28706d2000412a821d275a070c11b83fe8ac710fc6c044178002089420b423984720bdc293ccd305b5105e00e82550002087413b81c124660a1e11b827d8386511212ac001044e0004112823704aa00042939349038609fc679425580020894000821d082908de1fb8001044a09f411b8001043a259211bc001044a105c13e80010ada007424982370cea4e3211bc0010ada105c249845d046e09f412e8563038608748e893ad00ba0a1ca0f914f04aa3e9a1eac78f07a909f6000821d044a15b42b493490c720da420b8493126a08dc67980010ada070c3068685024e29fc13e893a8d0b) (ReplayFast.packedGroup 6 0x2fcc6998b1a8c930c3c17283430dca0fcc06d88d505b611fc3248db2891b0fe41968d810afa41cc10c80d7091a07bc89380f71b9e03141e88e57130a2974454d15711461ba2246c30f1b0215f406b82e506860cec55c82db05ee261424688e31b6512360008b131dde33a4454432d9b0215f4839821907f61e6433c93fd05c21a44196852b128207fc2da800f00260fe41f983c3091a4be44a286ed1e961ae445e8a6b062600046db4945861e1b9412888d5024633fa196c79927fa19e46c082191dca0fe4378832d131e232c4a24ee58f323b669fe8eb299ff12049088ed91dca39dc6458fe919fe3be2777c3fb140e2dc406e8b3e87d30fa42ad49998d26266247eca67169e2cd447e8b449ddb31540a78c8e9dd300045a34ee7a56615aa772cab5026236ce6d98c8e96bf29748724b13800229ae5af8b3914d60c9c5854a758c5a41f458944bd9dca12fc25e8a749dcb2dd42618a6e9db32a445838be917f209645f94ed798ba139c6534ed39956139c6304ecf8dd235ee6bd86f0933b14044ce4ab59586139c556409381260c0c30f81128ca7194c55a4ebf8e26120218bc3171d7e468c28d91a09d7f145428b91a496633c74829804921b23c7459890e09a33146c68c42c799a20b1c5334eb98c861bc269bc8790002332466890d91e3a4dfc8294cd1864a0cc45564a8f896a2a3a5dbc3891ae923068ab84d48bcf2edc4404279a71609e469b85e68f47147ca5d4119995a2b143d18ca6812b046404a44a58e0e33420f6c8c10629025604a84a503d91afea03929104821afc2534eb3868628d619d86b90dd118de00090de8a4b149431b499f8a4a28d40f1899e8a9343cc89190c10e923fd2211c4d529f6108a1d2c549074928d62928637146924be0f1892e9d4342b403e8fbe9d2743ec39d905c9d0f082c9d64a3f947e2582741c51906f939f62d5881a9cf3048ca5b835309ad2da686e92a1062527d6310945a93e727cc4fa4a3f80024e545bb49819ec63e7415b8f86865b0d0c1968a2320363bf47e78539147d18de0f58636865b26041964a8196d22a0273bd0611f960adc8274b1b9fe242f415b911c93ff2c6c4ff4e738866109c88746738ce621ea5afcb3911962d7a6ddc36b06da462a4f0cdbb13c132ee26584cf09a232ea737cbe3141e21ea72fc54b042d396e85a90c505663f92701d0191c06460a728ce511e85394e884842d223939460708fb69c8f1cac66f44f189e2492a3b2c71f0ec9348e0008d229b2f1a4c6cb483f869a20fa2c5c339287109be2c5826e8ba712242e9447388e6513a0aac61702a901960078064972f03cc5cb4ccf83ba4c6a0e2c4290389184629186108f7b0adc3de4b9986da333a2ddc029173116e62dc85bb0f1137560008b63947637545b14e43a66e292c6ba4e41962638e671c8a0a96f34c3c35b93a902a12bfe0008aff12c60a145bc4e3f963a40da125c001049538f671a819d03363d925f7c27715ce07249504aa192e62c5400a48c18662230418c8aa08f673d0c8b8906d1e6645fa196c7b317de0cb271ccb7b164e3d7c5ba4b6f80022dbc5884bef97de1eca71acffb227e06647d14e3382462b9ca5b43898b0e0e2499b4a198e4a2862717c12304e652da58dcb5f1636532c5b1426f84de54825dbcbb70fd113c601684f09c5702ec40f4e29a2c244f415c9004924f431486b82b91fc90d3e3e494ce8397142c0e5892682ff160c1a791f302fe0d4416889409b833704172447d88fa3152712c5391a8714646a149ed824e53844f64b69869e0aa24e0cb6926f5225e628870a8087010ca1f479588a61e542114043a5d2010a068c9c101a2034c1cf4043912e1534280804297232e441724e2189064ec270dc1c109d538464778f109c1f247417c82a50619382e2908ce50add3826370879a8f2b1e5422d4e0799a60a94a6892a097a72fe45128bfd29962f4a701c2b7225517be39285ee9c0312240fe4dfd88b6114c6fac11124253796212813d202d376687590f5085243ba4bbc971085625da6e8c9711b93441c21390ec9b8b001c5274db9841e09b45dd4da39b4632525efcc230c9d0c565ef8be9062a2a424bed38b241a50fa474cfd9201e406c77e88e91f9d225e974854d112e25f41384db7a1c23c7486c8cff20a5347668e936882175234909810b05b536ce4658c5485f3071c17c82da9b57297488b4da798ba35fe657832f1589176e2ed84d69a0f16fc1ac45db8a96176a56ace270dd92b2e56a8ab1127e2e4c565461d8d6e18724ebc9d71a0d312e0de84ea8807100c4ef4b7d98962df42198d7e96fb2df48cc46198c3222e26d1c4b31919283650690189a8f0f0c6a34b698e0e1c3c40d48e182322382497c34b16d1186697b85ec8837106c49786189b3f0aac49789428e271c1c38787131035045e08b82ac9aff10a48c7459f9afe167a6acc0490a7235626cdc0011f11348e0f58ed2979f2f3c9568d229b2f113ca144d93805e00a477e495f8002257a2d0ce930b4128e60488a389acb004c9c442d5aa420b5269dd21d1f5105b61fb816c923f11ac48f416d82da08aa692c6671a752f3e692899a947f403c24d901a93a718d44a5ce5707a105b62b6816c8e67439487186d121bd0fd600083f48bf335941c244ed849e422a1facff51faa093c7b143959e121cec790416d845617ec0b6424b9f12))) (q (q (ReplayFast.packedGroup 6 0x133c6898de90fbe1f8c3ed8771103a06ec421816b27ea020c24e810505de01a4035817c8d0f329c0a78c5c8c3f110c09e41c58a720712155c2a90556006c30f465385061d2c63946118a46265a2c7d2f9261e0d022c6c52117762842289c40f0ff613ac38394d289fb135c168894282db0874113816c89db1b5c2d144c99366028c563401789da3404264843b04a213f42c393dd2a42005c4e083ec89fb034461c44ed8bb227bc0d644c987e235d218ac6930c2104de15b8136860b263c5338b5312ca2cd202fc52b060a07fc008805f02a10c1610c91d103820d9ca1b858714ca173c1fd8223044a14ac1a987fd03fe004c18a830517de2c644c7801f07ee19e46db80010e1a39444aa43158a5607fc00982190b0e29942e78223044a0d4c18a8305860a084426b43158ffa08648e881c106ce51fc53285cf0446089412e8bef1632263c1fb8315160e1c34701431580021ecc4d0868680bf14ac6ba86b928fe50dc1e482190446089412e81ff0026017c27686ed09923c7487090d91e66414a02fc6b900be50dc10c8223044a51fc2c3852b06a606348938315199a0b92276d3ad0b2a0ffc93186ed0992061447e8cd1152113261a98ccb0246470c5f7447f873611fa199cac512762af45c98aac85e3324462a8c7d172626a216ac1db0ec9016e274805b0ba5030e64180c3175d031647390f280cb0194a3f822507e60314032813d242604442c79073291a086416a86f107f223ac9fe83fb06660f044e88dfd0b1a0efc25594070e1213945e382f0866715f4839813d0de20fe432484a909fa1394386917a85ab3b6406240cb80da4a648f040c5844a0194a3f8065027a144c92d858f0a2607bc8938065018a15f416a85032691031628984250b1e07bc07b80cb018a41cc16e806501ae194c0008a7904fe086401e8333159a07fc143832d0a020d0426482e706020c3427688a313ea00943248fbc8ca7144c1fc888e8c9311341e8451380ca04f403282190b1e2b3401e81ff0a2610941f983f901ae23ac19683431a6d163e032803901d603cc27d454f8b1e08fa2a2c5771a3113de5378a0516e602345904065844a019225ec5010a0a28da21dc6e51cf90fae4a3865287af15141f542cd98ba2b14650895b195d045e166811681270b3c04981d686ff120c08d431387ae0c02145c001162e2d445a694cb13f501960c6943700c906ce97c897309fd0196032925b03661094032818d0076086406b828b0ffa07fc28183130c6a2f1c09189448627109406b9079128a263c1fd800112ae123406b88e9024e10ea145c0650de106ce032925b00ca08646c086f107f2263c0d98b95141a000425e41b381ae0c4c598406585160634745803b043203ac079837f08b6116408a834327f60192058cb0716a62c5c0d98b2880cb03ac058802100ca4faa1bfc18d01e60a2c10c834327f60b743cc8d8506fe44441a083c5261e1c321bfd26d0a063a2c06b8001024639045e38635130a18b46ea431387f61922145c18d24da14142818e8b04322ae46af8bc70c6a0a2c22d845901d603cc08a837f06260ce441f8b9708da13521bfc48511810a2e0c6926d0a0608646af8bc70c6a2ae42828e8b061e026407580f305161a641898d85107e231c27b431385ca0c4c0e386c08627298416787b0851706341fc80f3146a4fec24a418d91e20f24478852b06260fec0c6903712de0fe422d8249051611da0c6c8f106260dfc22d84591a520fec2958e3f04320fe41f985ab031a225c2a78b8709250636234818c91e31ff447846d58daa24cc8914a3da2361b4c88e48f186fe496c189837f11e21bc44e8c0d7084a08644a2c98f166123c61fc800128ea1e72447c2dd11691e761fc853f800221e227ec3090e0e2e3ca50448d80020feca574395832e3efa1bfc313084a41cc10c80d709fa14ac3fe81ff08b61164011853f07f20fcc3ce81ef27f64fac22e8469091a0dfc3f480051d2614644fa83948f3b165418783fb1dae1e742db85bd0b7e2f1c5d5479d89c60d661ac88f08a7f14ac0ff801300220fec3fe821902462f1c9ee83f90a7e07bc9fd828b180a11da29fc3431a06335a27ec7fd09f9143e012802b1df113f618984fd08b513b60008a7904fe13b414389f489fb3acc0f793fb062611641fc80f7018a41cc2be8dcf290a0a2c63844ed9f1a43cc276853e891b43c478f84fd21cd106e00088b4865b22a41e841538a1e28f40a98a28841314e410442f180020bc459a43138836496c6c0879d0a5607fc009801108360cb4839821906260b845c78d91178e4f7418582a9091a41cc34c89d10cd24a744478ee916d10c4e6c0879d0a5607fc008841b065a08641728313091b263c1fc848c86270c541fc8312862b4f742c38151178e381c71d4313a0e6035c9498985091a2aa418a863106251e7620d925b08360cb46c0821907f6035c378898f1bca2cc4324c00102462ce45b08bc705062bda246cde51b65106e1969073043212349fe82e11b222f1c20d852b06860cec0ff889d0026161c540879c88374ff41878d8106861a6433483f907f60fcc8ab841b111e36ca246c3f907f63604246852b03fe004c007832d0afa41cc10c864905ba449c72189450b6a11dc81b834104221e724a2c1ef078641cc2be8dcf224e0fec19c86e50b564be46cf88d50be6106c45a88bd0002) (ReplayFast.packedGroup 6 0x267c26d852485bf0dbc6dd40f787f603da13dc5051c1d09de09789ec84db1454529426b86a63022108c70f04210556291815482ff16040bf4249923e0baa11ec52919cd0856000822e841b190c37440cd92be0feca5a40a7947208fa048c8ad0475017e4e88b0680b71c9438f8cb0809b016c2d981ef01ee16542438483009a0f241f784e900be16dc0918e3f04f611b43cc89a9192231f455f8c93168e0774051872526c9017e0f780a70b6634042c3881b147a09dc35c820f0479013668085870b661c4c37084d703de120c24380a70c9e013430b805f071209b4115405b8b6607bc2c3805b0e1229bc71d80911cde18fc248409180b629bc2ec81230e1203dc11685950dda024418782490199016e2d981ef1a02161c02d823f266e1ae44ba84e90419016e2d981ef1a020b7c274837f04d6016c35c8e2702a20854106405b879216cc0f78d010b0e1bb426b89750122038c02d847286ff0b7c06880a70b66161c5e58d2106721ae44ba809105ca08aa16fc0a70b6634042c3804d0dc239bc673878f24c60b9453242778b6634042c3881b147a1b7c35c847109d2251a137c37f2901033619980cd04c3076c0ee81df12410926376833914d20542048c1ef09d234042c386ed01c60c3c1e480a70b6603dc2ca8d2f141e4b5c124813d012215a445e82610672390c16f820d02a109862db85b884732e5417840cd8d820ccc06687a50fc2265c6aa8c5c814f34040f785b307de08e45f3827701ee161c130870f0e1213841378c491bf214f41b480e30676029c5cf42619a020fbc11c8be70b0e1634130874084ef1a5c3cd8a0104c31ae457342399a02161c99b89290d721d042c641ef99de0f0c5bc83ef079216cc27581bf1b0a340407b858726da00f400780110026054435c88d50be6161420e944503ab444487f8dd1081a441a07bc3f926de161c53589030b0e33cc0f780f7037e0d0c2d9833b03aa2ea4136823883ab240c2c38cf304ee07bc1a185b31a02098403281d50e8e4e6c5e3474784ee161c679890303de0d0c2d982611a0201940ea833b05ee0804136820f0e8e50dc9b6803d0ffa37f424e8b7d000227fa0f7c1ef01ed240e680827704c20194a1b936d007a38a455440f7879a03da13bc3f919de240c5638a6f0192048c13b83cd0afa16cc1f98acc920733bc5638a6f04c2161c48180c9024609dc111820b0402089c34d828a920716cc4814ac7a6de0f346778a6f01920d4c13091270afa019429583c907e62b341158bc718924d2456382f709392b361a98587041e36e42a68015092a124c2088ebe958f0cec58e4aa994e22a42540d1c10a22084c1564a719c7a38d47d58197200d29be2c38a6b847e29a6008936c92071c4c507849284c30984294890284c333bc37082610b0e34043a08be30be90986534805f809a14a42c3805f04c129a62948d7507e629a447c822a94d334043c78a65896e08aa530c0c915c9027604e8730947b16cc713881a946f124c8674a198a1614046ad4a0d941a1c9c3948c5a941b32a43978c5e93a325ec0518a90831b28f40c690471fee28648228a371419235e02480290a3a3a3429c87e9179a2bac634849b239e17840f188d726d10636a1b900d13a23c1c7fb80011b6a3dc40708225031a255251ac519146928de8068225146e28f64e88f06946f3fdc51b83cb1ee128de8228a370792411a51bc5e30a2a038401280010782261c8164a359b8a2baa50cc225201928362dd902693a33fdc0918001044e27445a7936f0bf927467fb8227208a178c9b79046872f012ca218396938b0cec1a0834d04a126ee9158ce31269265e9858c5318be266c2de8733817a28622b6c56d0aca2b542d246d58e661b5451e498595e23032058c0b116a11f063f48e910fd51e3628e878c8b7700a42dd470ba6be1f0438541f183e236f2226c44d027925968f7936889f300b427c495b83362f222fac5290bea38222d2c52112e616942b74827a0be41247ba882720a91b5e7f7843522211a3e85c8fe9056e43d2048c0910dad169634785a492af2efc66a8cd915e227124a3c587147209021cac395204908361068a38928b1ff40b642d799c60b5a4a1c5411277148ca3549338dce056248ec52912de40dc60d8158806700cc0a049118bc62f323aad1290eaa430c1118f35286e3e8407080011c6223f44aa4755922244dc112913504463cd4014875492231ff489747558b76430a2cfc51d0b3d16ee2f18515000216ec279859e864701f43cf8755246e4a2405683231ac1156628a8559265a485a47ec22300c910667c28ea7083123c65388b5291d324744f58ce30619179e88c8f290bce43e2473c4d712924d022bdcd6b0af64032463cb371e6105b6112816c84f309e461c48c18de21bbc4ce852f1c4d228e3748717112f1ad435987d690472c2c4bf8b851816303c6f78be08ff70fbc23047b392220e0a3cccdd91ce6394a3b2d0d51f1230ac8634717998e1ba236bca6904de135a360cb45166a25545c98b4e8b73122462a89a913763242206c49919190f6ea17935b1ac10ea608080270a6e001440985b90f12510420683a9017e0f6a34cceed1b46323a2fac5230dc2169c2fa878f1a7912768688fe51f12431c85a886b21ad029e0538a1085df0b8c38b417d85de49820b5c1e51045041639286590b7e02ec0f1834b029a)) (q (ReplayFast.packedGroup 6 0xc3c0f983ef09d60fdc1fc83d111524a4400d82731c4209242dcc8bd0b722d1a133cf0304cd171e09389fa84071ff410142159b06325a101c05703e613ac90292630dc61b9c19c830f07de0fdc1fc8edd0a7a14bc7dd8e170432003c00883d111aa0e9c94882030b6e227c0a1891b02de0bb431a82150b8e299a101c057001e235400982dd240a18940f988e704e6120c101815f03ae05bc31a821514ce27ec0ed81270f6a4ee4161421580020fd453c827f050e188410a822f0146049c6348f8c8c6b0b745b78b0702a6274456f8a2512f624bc5c045f381462b122e3c3d112aa2bd45a28b2913f62d241d381dd069602ec0b9814d102108564d38991042a25a2117ca7f154608bc55e45b9935232446208c8d1bde2eb22c8ca5915c916360c2860d14cd12de02b84b6856b0acc15a818c89171c1c245456b8cb61634903856a8b1b076ca604565890a19a492f449980260a8c4e7431f80ae1d042a5822a83032c2c58784bf14cd038e55f80a3168d031e0638c95157e038c64784c11e51038e2c88f2d018e32541fb85651921031e02b86c7157e164479680c709b60fe41fb83ef1352324463e8f2903ba486c2c6875b1dd6202c1e592fd1e3e472c3f78831098a125c24c8f251aca300c6af86c4818f16447968abf0d8e323c2dc8eeb07960f1478f8c3d1e463ca41be85771a6612d43f487ed0d6e4be49d4930f23d248dc0e381c91882376c1d58ec90b3a0c7c78883d30bba3c7420680e31cc60ffc28485030a9a02cc06381808b733ca42c6c58d157d164655f83cd1e523bac2c6c199027a3be22b2c59b168d155e1438aea8a7b18545ea453580ae1484344856512822f8c23b43e9888a0632148c2910ffa403a148c5351dfa086c7f385351dfa3f3c29e901b07d2404401a8059052201d21f4c53909e640742f1800107d211c412e825f10a63f6491b80ef2026164431a8b6d1ecd14f629a82271df914d6279901d1fce14d42dd901a8a6b08947fd451388660632148cfe702460004279901d0ffa403c28e80d70a263bf411380f10436406c7b38bc71f9e178c0168291130e3f6472b90128a273f9c3fe900f09e640742dd901b09e6407406b8377009208747e744f3879213cc28990191fce00045a685b116a61304533451387ee13ce7f384f324c6144c0919445260e0332289cfe709e6498c07b944489e713cc80790191fce00041e683c307fe3d9c80983d300fe299c28983ad096a2d32289d01300fe3f9c000880923d21d643f480a9173a3bf4716818c89e7015c80790191fce000406b80f71fb20f341e18f67202600b4a2887510eb2478c8f487f310ca376c5ce825f092e30d40c68fcf0c2a12dc38643e9a8e211c2163c2c7160e2fa41958a90814f015c0534395868a0d2c5d2435380ae24721a8c53912c90d36877851d22350bd602b88fd04550a7e03f8577272d09864958dcc8453098441089e080af1ff417a8e0504460bd402b829f0a7208a41a8834d1a12508c24d429f86a60d34066829f1c290bd61a9834d01990a7e1128e04826b012401485190a720fa2092c7410d3d029634a86c2810f08948d08219044641dc7a680490a720494013829f010e09747878206810f0294856829f04463d340928027023a086483b804921e600040439175039a3efc1ca8134814b088c7a68125044a468410c907721e600040439175045a097c5cd87930f3e21948c6919d033602941e28fbe853f08948d0821920ee14e41118f4d009243cc00080d701c23efc14f81cd09e50a7e83b825d040e1e4c3cf829f140642b214fc25d21e6000417a4125a04a43cc00082231e9a021c8ba822926924d34282893911fa3c0c7df80e1129a0ad48968c3b05c2258431786f112c5021e11480871f7e04941118f4d21e60004070829f204a4d249a68503127223f4759894d05c623ac4b082410c5e541214fc0871f7e0a7c0cc919c824b04941118f4c824b049410c9076824b021c7df822521e646840248025215a03847878b9a810f0a7c11482252342385c01d8219044623f405a90f320ee3d347818a03011e460400080490a724094856918d004e097c043812515d913ce856825f17361e4c3cf82f590ca0f148c6429fa1e6098e0008a66814b00940708099000242b47508b9b18ee029209acd0f000502fe21c851f1d11011628d8605004e144c90788db0d9a1b243f480450fd502ae01784390a2502062798556808b1d2414e81db0f7204dc0b9829f0c0a03fc0fd8439005e0dac05582f50af21e24022853d0a6a37da022c04501021cc2055c65b0692052c07f81fb005e0dac3e987d50fa21f2443f81bb109204d405580bf0a6a177c2b982630b8d096e0b986dd112a096c449876b008a06ea2c2c5350ae61fd2036ce8d0fe61d3c3f491cf0a720124a2393691a865024715806c8a9f00ac2a7456987a20fc4230454f804e00bc778453d8eee221c0554525942633a421a91b08a271e8c73344e18a322f6a065c04b0195121e7f3824d1fa9099e1a088eb138a0cb2118c5bf04cd062e0938327058503ee78d90c72192434c5438e8c808f01f428e836b0af206440c580251136167c4368a4f0e3e1fa406c91e3046216fc2f8886f037603ec023876a88ff0d446654473928a1a82077c51d01dd11c628c8e4884f3034c13c440d8a9e4dd21c4c67108fd0dfe241851285d7) (q (ReplayFast.packedGroup 6 0x2aac418885d19f237c41c987fb22ae0ed465e840f19710e4e58683b5072313442658cbb081e32d209fce6d146639d2088c095015a00fc268943d100a20c455587fd1ce902560568425012a04445808d811ce904ee26884cf0731044648a8095084a02b401f851b1cea14ec0168aa71d6a044409f802d15f20e0475187e900c200141198e8e812b10940568433085210dc04a8d811cd902566c08d95022200f409d403f833602547408915007d072e03f84d1099a2a2c120403f8336025474083c11d5a14c403f819b012a3a0405684d1099a0eb440288171062101c75d803f1b620904768409583363b1c056851f0336072c74a83911d7601847568b090e8d018623483df073e32ec04a84e900c10e460cd80ad085a101c40b87ef173a3b420e5c19b03963b6c0568ed1173a1fa40028233044e34c20e5c02d015a066c584874083370f243ad80ad078610e426283cd1aae066c6ca8e75153a201440088170fee072c7368429080d072e0e58e6509a2133c1c883930e7639ec0258dcb044234520e5c11108863abc234850b0a0a0e7420e83e503951d6e21c80ad0a3e2be43ad413f827e349a3adc19b079a51fc69c44c58872066c1e483cd015a2ba428f8b010e8e35a221cc19b078651fc6ce419b87920f0c1e680ad099a132c0cd84c51cd610e43b544c5815a0f341e183c90336131428b875b0f26131428b819b0eb61e1a120c4cd09962a520cdc4d1099a132c6ab8d630872483c6b687e90fde1ee48f4883107660eb41d584c71a8a01dc2b8819b0482354c17382f7026e3532262c79b0f1e355c6b18d730a4217ec9078d6d0fd21fbc8f48831076613146a286c71ae91e3e3cd84cd09961e3c735876ba41e3a8c3b587ee8f3710e43c9c4371ce91e3e3c3851f0e8d1e1e26684cb153a2bf473a476b83322bea3adc4390e8f2a749108eca8e83399c399c7ff072113e60ce84f8898b133426584c48a7710cc21c8da8815b14ec77183c91d0a387c000853b1dc60f341e18ed51afa3ac403f802d153a20243ac80ad033251fc0c6453b9c3e14ec3998eb107be165426887411a6a2f141138edf0bc617f464247418a761ccc75883c11d0a1d046be80e10ee62ef46f347418e660f1475847338aee387c00087331d0a0f2c6be8a9f00fe20248f4875910ae02a452d8d35044e3b7a399ce1f00022a7c39991e90bc61fa476f8c6d044e34d2399ca9f23aa03ba29dce990e6634d411387331a6a1d04002884f0e8e379c29d8edf2486387a3a3c733043634d23a0c4cf0e760e446f382211dbd1cce26884cf00960e4c00287e918da1d043998d7c8e831344267804b072600143f487f910060094a1e8eb124b21d02119c4d1099e08ca3a0c3c11d091cce1e58e848c97279c4648d8a8b5b07a44d145a78b5a169c325471f80023952388c295178518461928a928baf175c308470b892a3fba233c0010b3623ea1d4c1e7029a196439294c508ce4cbc41c8835009621fc405814d0cb2079c23388290e4a4f9c3e58cdf265e180c2aa80270752326a2c8c12304ea52da2a3c20f0b210a9637480191af509164ba85db0a8e23e471d82a5048904964bf8c0f17d62e0c600405780ae04922d2c0570b491c2602b870a8beb015c2fa456d80ae15b236fc05711f910ee02b843a80cb015c032431580ae0c52049c05701251b7602b8b648d9b015c5ef46c980ae295a362c0571381176e02b85da8227015c08946c380ae345a23bc05708ed129602b84a48cdb015c336458980ae1622350c0571845094602b82508d2f015c55b426980ae09a2338c0571035192e02b889c8b27015c2c9401f80ae007a108c05704210a2602b82888c6b015c46a461b80ae306a308c05717750ba602b82e889ab015c26a406180ae01822f9c057139917be02b89ca8bd3015c4a445d380ae25020d0c057034116e602b879a8117015c045451380ae1e3a27ec0570f0d13ee02b874089b3015c30d411580ae0452029c05700a5135e02b864a8847015c2f4441980ae13ea1eac05709b10cb602b84d683af015c0eb42a982ea2a3a133c69308821842124c0570dd21c446a5401980320da2101c4350a2506264d48c9118822afc4b38bac82f750944a5410f88964cd200cc22524c60ce4187885503e60fbc27583f707f21b1c10187fd049216dc38481231abe16541e183cd0b660064087947f03fe0b74007801302f62ff4583897b17f62fc43998a9082f7015c48281510b2a136c1338981092e062407184830ba6054c05b82a9065a05ec433838d0bde13245a8438d8be62d3a196cb2901462a8a0bdc7cf099a0d1c9df817b0e862a6c0ed8a28855326ac4d8899113120e344d940e381c626a2087c2030492357c2d989ee80330ce400c82dd0551006602b8f850032043c46a845908321242124c0570ffa080c931833907de0fe412484fd10ee1b9400d8d650659092602b87fd0406498c19c885503e613ac1f783f907ee09241e183cd0b5616cc4e2843b19a6015c19c86c703e6136ca3f821903fe27bc5e58ae7001e124406a842508b20f542e9842302de125c31a826705fb000457a8955050a2d3a133c98116361314415883123d21fbc5c590e91bb6422a124c7fd0406498c19c830f03e60fbc27583f707f21ba48ab8ab90d660864133824905fa35941398e21084216e2124c0570dd21acc8ab92630672) (ReplayFast.packedGroup 6 0x4ec01f8da9084e368430a8da5021f10942918e0c812b04ec01c803f0062133426580951d46367474f8199086a044426388310fde3b846ee8ea91d5a1a4c2fd85f504cd025609d8039007e00b40188a9d100a20c40a8819b012a043c0ce86930bf617d4705419d807e00e43a3851902763b341208dac833700e454e91e90fd204ec01f8425033606746d6851915f1067601f837b033a00c20cdc425007e0dec018843503363b340cec3150d2617d41e8419b807e14645e84151827600fc01c8ec11b4a10d4120413f899a132c64f813f09a20fc42ea413f807e0dec018819d027e4c441da83f307a214a425281b32752129c0e481510c2a17441f68141033611d423b419b8dfe06dc26784cb189a0c844e38cdd04f24eac5e041418a5216ac2f98510827f0674000803909a2132c5678a4902820f0c1dd813f049e071c1c886bf1bd9050626884cb159e29240a0803f06f600c431286ff036e1be41e8819b094a1b9c2538cc30dee0e420e3c001027604a46c4419d833a134426581b187e6320a0cec03f06f600c426784cb07fe0ed41e8852914ce2d9c2528141094e066c30a840f0dce0c1c2da86690ba5066e09d803f06f600e472c84f31656072c72e4141827600e40cb819d1b5104fe09d80391b620664768413b827e00c40d8813b007e0dec4f283d0827f00c40d8861503364a8c0a0813f027600fc1bd84d109961adc1e885290b5619c42e88c82836304ec0a0819b007e0dec0189469094e0f443098d768337050409f813b0062112422784a709521c1c0e3925f19760fc4252845082832c3409fc3ef027a04fc1bf80ac827f04f426884cd0062113c6c28c6302761c0c0d8845107f20fdc2ca89b919ea330209dc13d006213342658449089e04ec09f814107be11e423d8707038e12ac64f414180621124227813b150a04fe26884cd027e0f7c1bf8c80827f21f423d413b827602b626884cf015904ee26684cf099632ec1da8cda821f043c6d84111899a132c7518d9d152e3a72087ced103963ab2056c3ef18fd00fe01f87fd1b2a00e40568e7481e72b0c647813117f103ae26884cd07de3202056c19909a2132c55e83ef158500fe9a68030807300c401c934d1a7100e601884d1099a00e4212803f1aae00bc0568d790786358c6b484411ace102440a881710061fbc1d584ef070502b601f8d57005e00e42128031070a1fa440984091ace11046b4403f8072109401884451ace102440a88030782358c54f83c91af100e60188d6d1ad200e46b983150d261b1c2fa8d79007e36046ab403f899a132c21a802f0a3a244a01ccd6d007e35740568d57086a00e2056c03109a2505c67d83c9078251046bc8d630ff2200c54f403f9ad235b40188393085610d46b38d570c2a11a4946810e80731ccc77040338b06135a018c03f006635b401f8033007234e40cd8d79006202b421b8a890782358a01cc033007e00e46b3819b1af202b45198d6c807300c42238d81006100ce1e58031807e02b401c80310066355c73a84371e063652019c031007200fc05684330a763c0c6b64031806600c40148399007203ac0cd83c501e63b4404a8ea281e702b428f83830fd247a40cd813f1d5a0ecc3678dfe81d700cc0188029073200e40cd80ad01d603cc11991e91026101c1e283ad1d5a0ecc5018dfe81e700cc0188029015a147c4d640eb833602b46d4813f1b6100ce01f819b015a355c74080eb1ce900c601f819b015a00c46ab8e811cea00cc075ca89078a39aa019c0311a2a39d40568437085239c46ca80331cd900c60568031086610b429d8b011a4e00cc75a403181d600e401880f31e0636a2079c19b1da200bc04a84c4806303ac0cd80ad01e600bc09f8d31033602b4017813f0072044476d82211bc200c40a08e95086204ea0a0c0392685044601880ad005e04fc0cd874126863a52079c0eb0072066c0798f031b6103ce056851f155620c456d40eb815a00fc0cd8d791ada33ec2198a3315560e64415802f000a086c69f813b157500e6056839f0072044407580f3086600fc0cd8d7919f635241138d730bc602b45198aab105a2aec8ed847081e7134426580f11a1600041fc83f316ad03ae01f8d6d01e2349a01cc39f007e05046ab8d9501e603ac01c8418828300fc056841d087214c4219842d0a7635b475a8039028114c601480ad0732025409f84c5878a3a8a09fc51f027d10e601480ad16020e6404a83c51d3d10760cd8db11d8e066c01f8d79007210740a08eba883b02b40cd8ed1086600a428f8ab2873f0e7c033841d00ca38da119c23308631ffc907441d804e02b408e853b0a3e019c0cd84cd07061fa40028813046610c41d680651c9d0eb6056851f07061fbc418809515563ad47518e8f00c23b021cfc11d033602b4088853b005e0e640788d31012a0f1468f4399815a147c01f819b1af235b409fc7b31555044601f8d5701e2345204ad4c3153d00fe056803f0a360254088802d154e0e0c3f7883115563ad404a8111015a04fc01f439389a2132c64783ef18f904fe016851b07061fbc4188aab0fd200143a38ea31d8201847478741046604ec7668d270442375a088c111027e0e4c1e085631d3d0e4e0888095007e02b41c98e9d080e20544178aab1d450e4e1e0813f815a00fc09f81111cd6025401f819b015a13442678e750da2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e321e3ca2d0d62311a102c4db040a21421ddc17327790ece53a93b4875b2ee496e429f80ca0b8c1fd893324b508f65918bb283db185c06a865083ab009428a829e82a33474440406180c20fbc1e483c30dce16cc1b381bd037e07049898d470246174454183790c7e1854249813d03a901861e18c3907de1b9ca5b8a6f00c218ec31f861524ea51a40a840618b6616ac2e88511096e08f40308c5105ca22fa0a8c49502a207b486e43ab8a2612da1cfc6e10659071629081c4873304f40548393825230921c8c13d144602a21bbc98f11150d3609e953301510c86326862d031903a61908f3901d233da190cd8f19fa0d348af8fa922b60c84533434d80ce34ec3fe9147069a457410e877320c90d361a68551219e1ce409180010bfa2d3a1a6c067219e00041e49147079a3ea469d8a3486430664a3f80a8863b195c35286270e3a06049a543158c020dc2146c91714460a341b143058a12140c0e242cb827a0a42134c4fb0389044e36e8112828312942898140838b25142b740ef8b9e4b4407792d1038a16a423941c5838a4b442d786970b5207f20e2d2d10a1211cc333887b0d46173c2ca82cb07ee0b8c4c7834301d618dc18240ef8b520b2c2d7826903f903860fb81c481533f940778f65200e0004070831d20160f04800807f0aee0c541138d811df602a43a8875923d22184546888907d2400a18ec3c901c303bc7b28ffd063a4dbc77d80e1069a402410e80ef1eca000418e936f1df63ff41e1900100fe02a43a9873701c200b46088fcc863b3ff4805851d01de3d94000831d1df603846e28376863b0c8480580ef1eca15442dd831d1df503be1e6900507963ff4803900b1fca00041e2900101de0e442bb8ffd0a3a47dc27686d11ff60c2c0c6439190be1fc41138c6d1df503be7f290090bc616ec0778efb10b203c48ed84710f763ffa077c0010bc603ba1bacd0528810d360008a348643089c80440ef81de0f14800431d862a3ff4016900b2012086c7f289111f990c56804900b0782400480385771b023f9452d885723d22a34801843f20090c2e3498307128a164c6724307928a24ea181c13d03190b3e00089fa8597169c49142a38d1a05a431d86411c7506b630282b711b504a60d6812913c5099e49a82131375091620f8935242107462d985ab0bad071e1a38173038d04a60948131144906b6094812f152106a62558143063a1aea0c1c1e91c99055e59d861502ad059670b894507ee0f141e5943714ee4b442fe8e4b1abe060c170821912da0fec2ee8cc9131e3c0c0d6890502ca06a44bc8698835b033436a8ed283431b5c87641938c8a0ac20b3cbaf04ce26ba0b2c68f1916138473b410f821e253a064c51f11e5029e320863b1c761d32049c52f0126185c35c80a68167049c19382908127024c06a86ee8127024c0de80d50c2e1b8407b830b014f36bc157409381aa185c04986e101ee029c1858165055d029e07b81c902261e0c1e690728127185c06a80930db6044c16786b903ae0c0c3c1926d20e5024e0e480d501264a4c1654093839e1ff430b80c901aa496c72b80a70cda0b9404980b307a1045e936860c81932984064811681270b3c0d08457012503560b386e303a21d3406a812305c2433a0b3c1d10a5e1ff40c986e312ea185c327816902ce035437383c705ee0a8c1fe934913b5064e30b852f1c76007432784250dce1ff470b80d503fe004400981ad08be0b9c4e141678c2e064c06a86170dc6398433a81690c8e174431a800f1f75035670b8a5101aa0fec0e886e70dc6185c1fc83f307a20914320866b0e9a1a4c34a8c1702ce16242ed8934848b03541fc81d10c2e4fac24a86751b86191c0b4858906e905b60cc834d2122236488d40d58c2e1b9c7dd80131f3e00440078e170ffa0f440e886e30a5e33dc183816d03ea035434985b881ab117c30b89590dc608440b48589048a38ec11580d50db907d627481f482db05b415843078ba20edc4ba4279a38e2762133c0bb0b59096e5838b8117f225ec5788bfa806300c465f406d806201b2022c03100890906018825a808f00c4023423380624e62110c031103d080e0188776839700c4a0a41c780621dea0ddc031108906de0188766836700c40dd419d80621d0a0cdc0310e090606018884282d31b8c1964151a22243745968180827f14e43e0413b92ee32cc4b84139942614941019034822314dc82b410f8e4e24640f3814b0cb6044408788390272258c533894d024e05a4a2f876d0c4a1f145258951299d04e674d8a66821f1c9c0f3810e8223254c39381e7021e20e43e6410f835e2532021cd6f00861c7c630899b1d36348c41b81b526f103ae4c783fb01d632ac4d78ac318b62d3405187231cd202f41f88c8281d7263c1fd80eb09822d4c4da8c6101461cbc73480bd07e23222075c98f14ce2ab400084e6815b32ac4d78ac318b62d343918095953206d4423404380022f3a01cc139008500c601c8e17006101862fa86e109ad00ce6fc8523142200cc288403f8882388a01cc13f007200fc030837f07250186056813e807f03ac09f4039807e025421a842f1d823ad40308e8f021e00e4766410f807e025421a8ec1085e3ad40188615021d025609d803f1b5236942138da100c2366401c81111b5901860308094807300fc28c8039005a1ccc1c041118062) (ReplayFast.packedGroup 6 0x436c82990b721c24394028853703ee082430285170e890afea3f845a85172c5406d8489002d09c613884830a5636141a185ab01b61f5c7004271878609c46c2879504f74c3c19d42718912036c1a182dd0865036e06d82230099036e2d987fd04d60a2c172833b01b60f0c987821904f609c2145cdbf0dda1acc3fe85b304e351fc0ff8013081109ae13585b3003216c4171802300c60d9c24981c107fe2b5458e839b1a8d09ae2d980190b621ff401182dd05c60ce40318493092a0ffc1fe85d1082211649db8622843f233435c898e83fb1b1c190418986b23b5a09cc6b50d661f5c6634105827a245c05440ad851e0412021c98f01d602b447b8043029e2ab200bc2190a56089400b82710446037633c8015019a037433c80150b560b1c0fe86e71b6d03764c783431b6d005e2c38d7513de09ac11f4015802a0b8c03185b1002a008c2fb801f079216bc6c28017165e51fc6fe82dd1fde28ec13b8bf2802f000400b82dd01ba047410f40638ffa361400a802302720ffc031814180c20f940a04063802a008c6c28139032a0ffc2d98b2f00c634a458e836715aa20fc0df81c10a160e24077879501a204f45d68ad7086d018e0118195165e292c1ff82dd04324eb4031818916c50656145842e827300541a98015004636141e483cd0a560ffc6ba92e9085e008c597947f08b6005c5d6911712ae3e5421b862f032903be2e88d46802b4dbc3fe801480c724cc9a4845a802f0ecc15f4015a466070426e852b1b0a005421885810b52174c6a3953f1a49005691981c109ba14ac6c280170a1214342c085a9060a174c00a8d470456018c1d1847512f9005e91981bf09ba0d942958d85078603bc14485b507fe08ac372831f03fe005c288800f25d2433c10b81230cde0b5a077d34901de116c09c8cfd168d10c621884d308af148c4a28457075a1a2423b4463819a431222bc9450a6a17d2138d079275a09c470d83fe88a318cc097888327bd112626180a32a190c76260831c880707942018d2a806f00dc44844478bc62f5a222c541038910fe2df88f4887726fc49f84b5137910e624980e8886f303c585898512fd10d62bd848e85ab14ac23b40e3957e26a45a38c9101c631f416a8c94886725cc58a852b0cee11da218ca0f0d3d106643a938304c90036a3f82e5004623ac112939100190516454836107c6106206ecb07028a3902006c493001a0b94011861f089a23ac1e8843107c60edc06e8361083300f420c443187fe25b42fe86351236227a0a2c14514cd037690288eb01ba183445a414589ee05149c086b1250d0376378823f01ba1b5442842538676094c1a1442f85ba03f2216c2b91fc50ad615a89a087b700941ed442b87be0f42129cab90e3507c60f8943704a5044e08982ac84a7173c63d81230b9625144b6803b07f60f149ed84ad1c2e10ac78185dd04a60fdc1e593af120a1c3488c8ff1223a446c88090ef212243e479480270aee07e429b8b990bf2189c231442b928a17f470b8d5e864b0c9c1928a668853190c375442787fe4eb44e9438380520e0a20ec409192908be20e822e87770c6c1dd442380522f3202bc66700ad006e00d8498883f07943bc441d82da1232207c5210ad91026710845a872f1dd4759427b8a1609ea1b6c36d072d101e28c947887b7093c1ed4323849a0c8a1fec5b308750a0e1418d0682ff161c0bf43e985160bf218ecd231d3606d473f883685f723840eb41e1866e0784260859b08ce1bf460e42e99b924442102c5e721dd043e485823b17a608141e340fd85d22dbc00080fd021e5352174c001147d043e000810f050a27c47af8aee855f199c2b088ce853b3d041964243829a2772120d0cb11de421a0d6c31d0f1106466cd81c30002092c84390d10a564d240c883c9218e33f40d690d7093a2e743f481ff26de47a40098241206e2c544b9896f0846256415782ad11d222fa120c6e5063e0f0c2d5849f2196090c86641ad8a56129449986e7206e17a20c8c0010322433a077c5fb0bde03ba0c8c1c30bee00042fd90d3049614ac2d88191171a3b742f7804124d60d0478d90c70cf217a424d8533091506460e185b126de070c2fb824b0a564d2400083c9093a13641a08f4905f60c7a077cb8d001e49ac45f80ef05d1011615b804481571814016836b056e21ac07f80ab241e1d240d6829d0fd2064438e81610f72090409b43038046137215fd5330605060e0008a6716a62c1c4fd86b107ee2d3206ec0dd00022dcc5fe83e905ca2d0474388cb07fa0ca45bd40dd851605b400083e905ca082c7438dfb039e0ff406e8b75161e25745028b3d0c5e0ca49ef87df0f86060c14a8b5b057d060e16d86550305037600083e901ba299c95b8b050d6227e206ec3e905ca3a1c1fe80011686282c4c780dc87fb0a2c4a2816d29364b421f4c2dd08350a2e000828b053f0b8c44740fd96e22ddc07e8b10851705b4a22422f8002418c503416d8246328c5e3820102da0fe49fe853e82f7190c451416d87f20a2a08bc7290e4a2cfa011c22305ba0b8c36f829f0a5e385c0ff9073224e004400983f92386008c5ee81171169008e11186df1c2e0fcc1fc852f03fe008c0079127269a0a7c17182dd04321ff411283fb01ae1a84366926f084a1b1c19c86e307a205ec31a83a7116a000453c83f504fe08bc14389f502da)) (q (ReplayFast.packedGroup 6 0x3dc18180211d9e18ec32080650cd6190c09e8a23014e05a471d80d506760fe406584bf0361032e55883eb01b6103418040a78dde087c1484021839600fc032818903ce01c40ae86c7060603dc92e8839106a20643d3880b00420c3c10f831906621bac214874d1562189454180a7144610f4557815514fa2fb43c6934e8043019401f81cf0cd6057433c830301ee1ff401080d71d9e190c00692050d2a288c81e9023207e0a4478081350a3a00a406a81691fa2032c9158a83259640a20e7c0712221072e1fd830318b900fe18183fb18ba079ca62883b10c620e43e18065058a0624038830307f2008406b83f318be240447f8c53007e15440e580dd0416334417a89a5100d072e0f385c3298a20d440587a710721f0c9a7824d142e24dc7ae83a90abd01961818065183e3d7c62f41b18606190c62a406580e205741818021036201943218695027a30820d8c1b106060e420d8c15d0c86065618180f71d9d06261818b3482bb0c0c3ce830302b902fe15980be81ef03dc005852b286e4d240c880a914ce171c583417f8e9617b20b6cd0d169905761fc84e307f6263c55a8ed31dae05743b781e114be16f40d8415d90de21c441e87e5298a4c3462d402b80563bfc0128f6a8057009c0158ef282af072c0c08c430d524c3c64f41559162170c5d14117a2c643442f19164822b19a40ab41078e5a045c5a040f5820e0a82078c001169e52dc57f836909665352076c00b117d025e3fe8dfc80e723348624021804201c60b683030199008618180f100420fe40388191115501c676e86de80431ff4038807301e203b407a83f301ee0f44010809708c2128c35f402187e60f4404b84610042045457041439f1243440cc876482830b8c0ca411b89ba35947cf40db8d6e4ea2047c08f16050036291869304d200344a28a0117720c1418392dd0d72151a006c9450d260eb408d800d128a1a4c06d828117fa0c1c34989451772365c22b859326b2150c11281551cb5003600680db02362514a5b400d801a0fbc06d811b0c4a15440a08229114a314a0a0c0db128a046c31285510452050401f815d10d105064528c5c81b700344a2869300320eb201fc5bd01b500362a8869302362514183803f0282050c0bf8ca7190626bc142800d175d05fe000895500022d3c3128b3713b1057643f86828287321c65689b31952003411e4141928a046c094403f928a046c01f812987a60ffa01fc03f01320c2c22b894502361ff43498307092a113c2a18305084e163201fc129007e25144a186930236148c500830507fe0fb40e78ebf092504a6183894512861a4c24a844f084a150c3fe8457078a3e6c7c68add1eea3e3c5bf83848237046c1fd89988237115c08d82270d26148c22584411c2e07fc83983d10022050c18283f3077d046e1fd86930759038e09380a881b71c942f840d18ace135a049ca8302d1018e09e8abf17e628ec09382e30151012e19f869d18ca0a7455c40178ee2207443f8403262a012c00b4051863a141a021c13d06c602a200fc17303be0c9c0a5829705e60d6c37986f518f20eea00bc723068a28244ef816b0cb2145c72485370c4e213c8ed80050f121a9c41985c10335003610793ac801700342d8801700860f2400685f705c6007c10c947f05c600342fb8945002a1254249800b1b1a116200bc00d0086060c00b404387ee003200bc00d07f6010a006c223044a005c02883ff01260f0c1e483cd02360b8c06880db00c60b8c16e83e907fe0f4c24a8493001a11a4908844304b626040718c8a81b7036c67740d185ba0b8c1e183c91872034400a8469092a0036006845882370144a228051002e036c1ff811b19de4ba208dc051002e036c2ca898f1dae037414185bf18b6266c0f5818881bb2e846708bae81b7005c02883ff01260f4c1e183c9079a09ac06d8c39296e29bc08d8f991f1a3bac06e87e91d19046e07190932242440c79590f111de009428f8ae281c703743f480e31d1a43a484590e700fe15fc1ba40e39e5e3ca45ce8f1e81bb00148f480dd2882384479140dda1ee23bc84640db802e01442d583ff012609ac2d983cd07ca0f9c06d85912a7e1b14a3f8251030a0b1c55a40db8432005c02883ff275a29ba049c05102820d4a028c6df044603dc1e683530b56024c22b85290792008c10c90790afa149c172942b01b9005e1fc80510b2a036c3738019079a0fbc00b864305ca11fca3f8185058e0cca00bc3ef079a036c3fe85ab003201442528529027a216c73c80e30a22193c50c801681c71b9c30a8595027606145a38ab10c222b2a06dc35300a31ff402880db05c609ac0718a5d28fe04a40c640e380a2036c51d826b07de038a06dc051027a036ca22890481b7014406d811b07de1654178411b861e087c37640db80a2165406d8343131e37941f782f081b7036c172869105a9036e02882e102fe036c4c7944516bd036e0bf83ef0236036c0ae80510b2a16cc56a8dbf0dda04f41099401043e09bc45e82f082ff0fbc06d867500a2165418783430dca39e411c411b81b601441f7920d0d0a3e1408d83c3261d036e112805105c21244162822303de0864a3f8e2f1e4e238c876905902a2444a028c3ef07860a2c13882bf044a120c24480db12e60e7416f852b12e60e742da84770ae205fc33b82d105a60b1416e8e3309ca) (q (ReplayFast.packedGroup 6 0x83444b83d8802f022465780b51b4e005a044c089016e0dfc64c80190d6e1ff490c82c701ad022605b837f19320c3c0448caf00321adc3fe80d7041a1224321800b0119035e521814d18ba007465684af02d6107c13086250fbe04743db845881130c3c00bc0e1003a02d462e872312d61f8c3b18345158a077405b83ef190a02f41bf8c99084a241c4848a43002e0534044867925ae06cc90d809b013e06f40b98171031e01a43989201188a1fa4427930f171615741e083b90fae466a05ac0b7016a290a00bccad0e3a290c0f189071212007462e896b0fbe1f9400b40b781e2317407080d707fe02dc52140f181e235fc078830f194e007435b9219195a199452140f19196329a070c021136102de5a78ca7158a076c00e838d016e0c747528caf0eba1d8435b924510762fec7988331024e32b40cf9219019305cc36c40b7816e06d40dc80bb176217640ed831d195e20fc5fd8331024e067c3be939d0f9229ec61440b5958a076c0f980b51922062c650837f19320fe40a689b1071a062400e80e50ebe20740c181c7188902d65628b4f066e076c00e83f907de26c464280bd071a4b94224408f958a076c25d8175003a1c8c1978eab00421f8c4d88763017a295490d81611489022e0f28723003a1b1c1aa8da706ba1f8c562883d1d360fbc6534089803a1c8c36383551b4e00844d89255011202f4642408983ca1c8c00e86c706aa369c1ae87e30f022b1416683ef194e13040d293111889021e06d83ef1a8d00ee0108e1700763c0c3fe926d0a0a011400e807704324dc4a1b81f1011e3acc9ed858f016a46040448d651e2a2414187836105c60b74045811302be021c19c80190192116c2368458819328ec210882304ee3fb46458b1b1cee06347fa80e11fd5021e20e82dd05c6214203bc01d0ffa00847818e17120a4dc400e94371c2e045c02280f105ba07bc363801d0432088c9368505286e4dc470b87fd062e0084781803b019202d46b2808f068201dc15682e701f204a40438fe920aa43a485590b90a720dbc3de412986d60df43f491e30f7247a409481a70c0a04dc7e58fd50a720dc20d3cf19217642148278c31084649440d58dda82533fd409b90c081f3063487a8f2f212e41843aa802f1dc20dac02481f911d9032602280f105ba007410c8223286e4dc470b87fd062e0084781811b01f207dc29c818d21ea3cbc24d8ee109c203243f440f9843249b428287fd286e3c0c08d81f70a7204a41b5837d09c2350c3f8862f0c4e1e142cb8ff5223615245e480f9055904a6094808681e300740228219044650dc9b88e170ffa0c5c0108f03120a045c08d80f1010e43d4094c6d121dd046e82f90610da2416a08bd11f22421b4488c40f183ee0df43f887e906d614e42708d430192189c3c28597027e3cb2064c36b224638742ef81ac808b49b428285010ffa4dc4a1b80211e0607c470b80a9008a00045a783c5022e069c09481e72296455401780c90fd2478c8f481ef213e2194078825d04be2ae453690671e2a046c10b41ef8042280a0f3c001088e45242a29152834f45ac223916882531b1c0109371286e01140f88001169e1ff401d83c5022e3c0c05486d12296455401780c90fd2478c8f480f123fa427a078c00110ca376c12e80f0808b008478180a90ffa50dc0f8803b1c2e43545ac90c7005e01141b491fd011e0e143f491e902520902022d43721aa00ec0108f031c2e1ff45ac937106760b9c99290c7061e02a486b8f1b008a42d40d390870af20c5c1c187eb23b61fbc42587e923d2478c20a8201005e0dac8698343016a023c3638077048209b444c82350bc219ec2a983150e29046e08d82a6839f073c22d41e188de0e920c0c14b0cbe060430582c883a7181c3048180839f11a422c41ad8b2e06b20e5c07d0a3a011c27841b181b609220d3c62b03fd050e00090c11f0e093c842405580020e8201bc1a703e20fec4a280db281600d41fb807500aa10e40748931092a00dca428443084a15a4054801d0285069e06d89451dba392a0c5c18b032b0fe44d8418b969e12ec0ba801d03ba287c1c6877f0ec203940c4c0bd07de32120c1c37f19324b5ca038a43207232b20aed3ad07fd055606d894525a1052600580e881b707c44a287fd0016036c00e85dd1f12431c01680cc826b14dc29c907481ef1b842a540db928a0fc4005854d117d033686490d3174e431a046c33f053901c60a381490e7d0076038808d003a5112046c01d019a25142e794950002263c1fb8734803b023400e80db10aa0bbc00089fb169a2c5c5338b53160e1c8439e40cb8196287206dd3fb037e0b8c1778ddf0246074c1a0401d811a251400e8cc500160d9406d86c90305036e0468945198a002c1b4841a811b036c16780f7000204d40ae818902aa498c19c8b51162e299c0468b52831304d40ae80db059e00045948263000225545a881a7162d057607b885502a9036e07b939d05ba0da406d415580022d3209ac001160d03de0008b0700020bf45a789fb14ce4e74395873d162d036ea6a8ca68197185462740a7934a2fa2032c1a117e50086032802100e23382032c3f907f6329c010807106060fe4032872d09c60d7c3ef87c30c4a29045fc818b158501960ca815c80430fe4010830318b500861818a31060600845f4403f872e3ae2010c03f02ba) (ReplayFast.packedGroup 6 0x18606d80c90016034c2d585b32716371c38983e5065900e62d980db00161b9c25b83ab0c2e03242ec8061176e00e2025c00b0096034c2d985ab03a203dc697404b8016036c29a8139053a048c06485d90096103c18785b70aa2165400b80af27f6292c0ec81bd262647d40488baf193e310c6f78b4c815f02bc27185ea815f2cd45d080af15e2316a0abc00b01a650fc00580d304ce4e2a069c035045500862ec80d3004104d63098cc6823f49b41e8811f247d00ae42f88590fe2476c2ad8537026a00ac1c04155a1da444c712905882a7288c4ca8290816b233405a40878c4201ba010c021010d053e010815c828300840a041378042351a077c02101dd04ce010825a820b00840824129804210ea092c021288903f601080fc82330084146406180420182089c02103e9043e010812481f3008411440f180423c0a075c02113a1038601086c081bb00846b240d780422c0a066c021122d032e0109214819300841ff40c380422492060c02112f502f60108982816f00844d440af8042266a053c021136902860108954812300844d74075804226da02cc021127d014e010898a809f00844c94037931e087c37740358042088c01b801d009e0ffc1e9803500ea0164113821b21a6414486480c1000a1fa43fe90c70a323a0c5e8842528ae02a2027c0210112007401a807500b2089c111871904360da4869905121921ff486380910a3213a4029816f076208a41cc80a9084a120c0538bd1009e1cb41af87e9058a1f8c00291cf02a60304762944a8123088c074408f96b21d92045c02f02661da43f78ee1070a447a044c01b002d01ee00e8f1c80bf0dac942893c80a314b4225864e8047007478d401b87ee006c00e8ce11586006c0118355141a0fec4d7815500a2028c5a64051803a059a021c1e31461006e1fb8043003601440118247003a017c3268495222d017e62d83fb133607ac1238c5f114e315c5f48c6100be263c26f8c5e80bf50b467640518086006c63083fb1336240447f85dd186e0fdc62d80511559006e1fb8023128a006c428808907f601ec212825501b617f42e692d10bba007404582230432023c1b388b500761ff40488287015e41547c68f1f00be132405080a31ab21b2c7af8ac2815f036c2ee801d09c2101c82f8f7504fa093c5b59048812300747cc905d21e23cac02f84c90146502431788c71585023e044801b0116008c4a2885101b625b400e81bd06c20c2414986d48117251406d896d25a248cc01b81bd0456397c0078b6b03fe12f4186401b8112251406d85fd0b9a502c2ee801d05ba0b6400d836524261ff401d8add019902264a280db0bfa1734011801d01120b744128a36811301ec011823b10a2043c4858e9b098220d43e78089045a024499c83c68113251406d85dd003a022488d9119212214e42ac83cb1f2d022621289450bba007488c84e121dd01ee011801d092a19346d540438046251406d801d12da502c2fe85cb07ee06c409e83930e15008e1fb80430046036c53183f10112022c05b80af05c2023c1fd82eb0696036c00e8d71029e05944d780c3190632ac6138a4118ea171439188730652052c03585ad0fbe1f8c3ed87dd1bc61f243ec81b30f4e2134100818126a624dc0b7807b04ca0e9c2bf838b07a20abc1c3815709fe1bec64f88a102f21af205bc3f701160224011801d011e35c40a78eed148232ac1948450816b04f41c98290815f036c4a28e4b128a036c31e8192811f022401180ea811b0074670408b81120fc40118c5318b62ab41fd85dd0046266c0f580430b8a02ec630890111fe00744618e9b27aa0c74260805100fe20d441b883b013e1e9c9228761269e486c2bf841917d2263c939408980460234044808b18aa31641f58aad02ea010c1fd8023133602ec556801d166a0b1c75b408b80460234044801d01162b0c55f8ac109620b1c956408b80460fec0468043011e02ec045408f935226bc12c8954811b036c3218eb9071e094a045c023003a022404582c7011a2d3433f92ac811b05d400e80a30552333c25c8c8e8117327c33f871f1695022606d8a6322ae1adc32086ef03da0c4c19d404381b6298c011801d07ee0372011c94501b60bbc9fd82e3037e07cca0585fd185e00dc513869f07e21724599822b0a9a032a00bc023002e010a011cac5003a008c6538089002e324425f868681132b145fd8023194e02241878017192204c41718cad2576032408c4023958a022401182e318ba002c00b8c91003a2fec1a1833b06ae32848ab8187261e03541518e570f61008e0448017192200746568bfb0c62022c657864d158a0d0c098802303fa26c4781838d1f39022e5628bfb0112002c00b8c91003a006462e833b06ae32848ab930f030e03543d88e57032a32b400e8c5d002e32445fd8a2117223262044cac517f6002c00b8c91003a04c40448327066a0c6c62e8caf188a162c93180af027a3fba044c01719222fec09882ca802f02340458017158a0224521892d003a2fec7818c14811b022c4d88017011224b400e838d1f2d022e1818089194e317439780211362005c6508ac502ea24b44238b4e81130fe44d88089158a022c62e84af07de321405e8a99169d022e00b8ca1158a062c00c8cae8113122400b8ca11b0a290c62e8089195e023c0458c8481131224321804b0016)))) (q (q (ReplayFast.packedGroup 6 0x18943fe8287006a43cc7fa8bd10fe61d3c3f491cf01220dac79680271c32025482f81f7009246a42119369288e01840378725058a196c12e80bb1f3605840b180750d0207343988885212a020c0d9409584324352048d0d504320242049c0bf015502463fe8287006a43cc7968c3120bd01d608080ff218248448864067844a4352030c53901b2037c012804903ee386414390f306d64b644368bcd18d21c943f491cf26d2081c0a593c710d221bc3e481b3299e040ca2a40598a72044202bc2f7055604349ce833a80a748ac6198492802b16fc05d834b03d6531400a8af111622c8c0308835108201a403587a724c221d42bc807d00ae05dc0298ec280af080c0ce936900e21e5a029c0bb02e605c420c404f95e653143808ee6809b007c38b8cc7144e0a72020c01f053a1ba201ecb0700560014187801f01822a445fc803d0dd21adc5fb403d8146015a015c02b003e002c37586b905c63ae405a402b803e04e437640219e5e0ae477c401f8c86190400f802b001a008401e86ef0e121adc2a0801d022a18746c082e8807b00f401580cb0c76190434481691c76024c49486c301aa00343d88c4b019100f60158689012608940658369019100ae32081ff003e190c0098041007a00ac334868b28de0132015c03d0082007c015863b0c82013c0b48e3b01261b9c02080cb006a1a5408f404f807a0104009863b0c82013c3458053073e17440164053808200f400f80130c8618ec37786b70842007409d404f803e190c01086ef142a01361c98cf0805700740d0401f8c8602cc00f861b0731007e32180910c86018c02680f90c8218ec2e8802d01661bbc06a830f1c76275423e8c91175a1c3c067872d06ba1f6c3d3802b00b201d40618a17269e080411681050d2a13ac0de81bf14360b6c027801f00a500ae321806301f204f4320863b0ba200b405986ef061e275471d80d100c611f45d68c910e5a0d743ed87a70b6e21d4100926101761f8c3b186790d8e1ff421f8653281e203c54c85150132019c6b083d107ae00aa026c6410c76174401680b3009a1bbc187864300c638ec4ea847d19222eb42db80cf0c4a1b1c2718c8f0e56025404f835d087e194c02c87e30fb6145405d940f0ec61e9c07383db04c9027e187930d0fc61f6404f812900ea4d4c1d3827a813f4c343ef87c30176503c0cc82c2812b190c048c06318a90136321806318aa0344026864300c618ec3208e3b13aa11f46488bad0ba2077c98687e30fb61e043d3809100ea4d3c116813d019a0a440d192bd01aa05bc50d804e8123034402686430c7619044ea8c9100c638ec23e930d0fc62eb41ca85d10b6e033c31280912462028c5aa4091a61a1f6c3d3926103f221d405d81df0fc61e0493987d90ec61f943968b931706486c97e8d8b118a02542bc809f01360dbc048836d08321974356829b03a6183a068c643157d013632180cf00c601341928ab0809b190c067832706620132065c63b0c82275406880ca819f190c5f940b38c862fcc35c864300c602cc06b89948167190c37182cb0c86018c06780b30f9e1f6c35c86e301e61f9c07740cf81661f3c3ed86b90dc6190c03183f7027a03e40778c9101ae1cb4148811906b902ce35b86b90dc61a8c321806301c202cc09e80ef01ae0a4406d80cf07ee03dc09e829102320b8486240f793fa28aa070c6b90dc6190c07080ef827a054a070c6430d72035c46540db945e049c55240b398ce2b4c09e80b31499035e18883271549033e1dd93bf15a101fe0b4807e8197036c15840c78bba041a05fc02f017d02f606d8288808707a402140af86f6155a048c1f703a901b628a8584805300a4036407f84a2228a039c01d018d018613c8ea480bb306405e8b891bde304a02bc175096a237a026c0631671012e01683ef000900e6005947f086900b6005800506d2001401a943728fe00b4005819114ce29c41878038805b036c016403981b60f34005859503220382019c11303ad00b60268cee804300b40108004805b0b1c016800b0dce44f2016c0db02b2115c294800b24fa2f9400280570a2627ac6bb8775005a263c231402d84ea070496b402180160da200accb713b1001601c80db000a37cc2c3802101924ba43fe85a5002a2c544b980330aa22cbc01680390ffa036c58a8973000a00cc2d282be805b036c2ca8c91191e2eb456c86af0b7e05fc63588dc804300e406d80051be6161c2d28015296a4ba40644005800a008406d803912e60f9c02e4021800a00e400580d301b604b42958aa102ad00163fe83cd01b6012c00080c900420f4c1e1806122323e5c88090f921de01fc28c802d07021fa400291e9288223bc1d78f29212215c4065823e80c300e406d80c9162a25cc386852b01b603bc0e483bc8097299c06d8b4f007216545a9801d01422d3406481eb0982008447d85bf15e900e606d80610192012c01c83dd088a04dc06780d7038a150c005814f0b565484144824b01ae299c1b9818480c300e402580db088a01840644039803a00e2030c12301b6002c0108137164a52d201cc0db01920184010800b01a616ac2d980390dca152c039813712ea07240e084fc80e7002c069806101b6032401085b30096002c039815b087101ce1bc84388073036c06480610042002c06980390b5616cc71f8365026e0724a90929300e5) (ReplayFast.packedGroup 6 0x6bc11087ab02fa06ea036c04f06d232aa034c01d011201742df80a713ce1f6c3d388750fbe1f246f4872d0696078c487890d1aa222dc28a85390af201a433c835103024c02034c089014e01746f481e3003a16fc45b857913ce1f6c3d388751aa214e428a80bb0fc61d8c072807d17fe08043ee87df0e5a01a4035804f1956243c4868cb100da06bc0568c2d26d232743cb879106fe2f0c39f80710f16329414a812102f21014084406d97fe029c0f180890e5a279c3ef8cb1035e30b400e805d0b7e1f6c3d388750402243c48680ad193a2f0c14a87c3192a297409782c080bb01b46308bb500f232c45ff80890e5a0174616814b079e2b2202ec04f1956022400e82e10cc603a464e848900ba325203cc08900da318400e89d71592029c044806d18c2279c3f187810fbe1dc43968bb500d6078c4868bff131e0f3c3d481af051e051c04d8c2d06da192c7438c8880db2ed4053806903c6013c655890f121a022400e81f3273a4fec61692331962016c1a4865b0296002c5648bff004e049c2b581af28be105c2a985550bbe06ec31485e51ba5013e5ff804f00da0b8c52384db27f606fc564839900fe049c652856500f10216974807480db0234630404f901a029c0448cb1115e21043f288350f4e07ac00e9227009e31842a882dd273a2ed405d806d046101fe04480a7096a2d4c330833117fd01e664e8cab1c8e0222039c55100db0804069405d825e090a00dc01b00b9019e00d8c9080a7006c099404780362d3a01fc01b021d00e600d923e80673cbc3688f28804343f436890f88007009c18780070a361b4c15c8f6304ae000c01a81850a1e00842d1885f07821d5c61f40218aee0f047f54003800e0ae41878927044a3fcc10c8fcb0a7207dc0138f6304ae361c369851b15ba3fa4019836b0702226c5e686290cfa19ec036929f0fd21fcc2ba819b0446473c3ac87af00420614a239261000500ce96c8fe8802f005c014c0191d9e008e1f7802c802f1ff40028ab90052005c22c845301e219240118033072e0b9410c810a806723ac00281448047001400b845308b203c43248ab91abe00a401180332466162447581bf258e120403f84928067005c22c8453000a03c432480232692140c475921302260efc1f183d4802f00e40148017007600ca00bc01b002e0504092401788b600a401d80168067006c01c845b005200fc209841108d21214064801700360014019858b1f3e014c5ec80fc807f00e422d800502f6124a01cc4431bf900a601186f1000a052401c826f0ffa51fc22c40238d6e1bb40149157001600140a483690886008c019c01b000208bc5338df501c500a635b940709560cec0de92330016455a011c7fd0052455a00bc01b008e00a401180350192005c378845915720f441f183b507be00fc033845d08da03ec019858b06c20bea019c33b00660b9410c82f880cf011c249403f9572357c378869b007e12141b084d4802f006c01380c907a20f8c1f0801b01920ed422c8401002e05b40038067090a11ac539832d0b361a8c65284a11591019ea4084d500ce31bc58d836119c233b2023c01b0052009c0038905008e120c2448459002e10041528a7307a20fbc2cd8d11074e322464e8cb108ca029a023c01b19222d1c2cd82a5192900be00c8eb28053008c00580050a5600b44938c6f06d2015c9b6833b25d233dc0078013013e03b2011c551044e00a41128927008a015c10e802f0046009c0028149008e122405e4047808a089c2a880470179008e2ca9281068e070c01140478036324403180b700e6315402183450152431c7c490870c32093c0e5402f884a09144594023804602a48638f89210e011c0474029844a31ba003c7fd21ea02448908519031a00bc1b58093124e019c872800b04320a54013906103ee001c11183c51e5e44140248c6d015e31a43f481e3024204bc39880850051001e0139121031a43d401785390a323e7449e8257032e2db48d487e90fda13c42ef91cf0646001c00480791ba6082413289050f560d3c04540938122024c04c8095004e002c002936d0a5600b49b78369001e004c07692e90676027e10885d31501025604c829501260c3c3fe90f50122448428c818d005e0254022822304323cbc8308905057a46a40a887c72811025684b85790b2a43d40178f9d046e025403e889b0b3e13c435581991d7a223493d40998eaa063486b82231e5e002c0138093212e1ff487a8091224214641b5821920c214e44828bd102a21fa414c8370812b43d40178f9d243e04c43d04093831a015c3aa80ff21ae08b43fe90f50122448428c818d005e0dac0058223004e3cbc10c906103ee01245e88bcd235230c463487e90bbe17840f1812f239e1cc40a89447017206bc3d582648123089486b40838af201ba03ac01b019101be28e923b0709019e4d082b5085a1d52030cfe91faa14741be92391ac1009e01380351e59009e01390d5222a113410c806720be009c0788f9b223e43cc14380611861009e86a8027044a447a013c0910ffa0a1c01a90f306d643547fa8f2d004e2f443f491cf00de0314049821920be07dc02491a926d2511c0309409058a097405d8f9b02c601d40e682210e62020c84a40938ffa0a1c01a90f31fea2f44796806f224603143f7884b1c32024c05f82b711ca3e6c03b90e280df)) (q (ReplayFast.packedGroup 6 0x1cac002873d11762c9c0078b1e8033000400182e3001600445ba801f002e0d32005c00300020a7c074800100060a7c0008003001600b445a800300020044004800b003200d41b28a67008a130479d800306ca1b1c1a0800306ca002403a80230056015c17f85e918dd00660008a0516b602a2005c08900020a1400540158042299a005c047169a2344469801513f5000e00e8031044a00c400080470022086459a80a1008622e43ef87c310fe000c45582e516a2003402788f1131e3a5c15e87111691000e0188011005e00044fd867905c2000c08e801880071ff410c800b004e43b40aa851d11c604bc70b8002805f0024018800b000200443fe802f11560034019853d1c2e14bc603834313de163435f8024806700044788006805f00c4000801105c200bc00c4031800222ac0068376805f21e424489fb025e2d1a001c0351df23fcc7b18fe9000624f2011c085004500b69ce8022805717640114029889602940068b6280332c5c00c814b13f500961e883ef077d004e4ec883d0025008609380208047000457a402181d200240544019808e2cd44ee89fa80130074078803500120dcc08e844d00424d3430f80110f32008c03a801907a60814012805b009d008e010934d089a002408e8023001a013c000802514e64472012c00b006a009c01986d121ea235c10c811a80430084006804f004a2d7402589c8804b008c010c44d01e200d40048373000a01d400c83d1050e0f4c1f080250cf201340278021089e287409a85e88043009c0198ceb0041009622680f106e600d400c849308ba03ea004c03506e63cac88c8e1300020474078844d1f3243c4012802900164d3430f8027062e045c890801122161e641c2806f0b42180c3f487ef0aea15cc409884b09ea1c9401885f10cb221a4a0e840b0f86002427c82ba80530dcc8694023891204f200cc0050031006e19c802a803310ac03a4013850a16fc3d6886f10ea01cc2f8401180022c1a007c01f22ad0036011800f001a00ac460400f801e0044372800d0026048c02083fd0921004e000800f00260f243738b94802700345a340118292003e00782190022007c0174011801e003400c80111b8203547674011801a04f400e83931fdd003e1cc800d803a00040238a670052007c363801907de031c007800d061e2d140508b5113f6234459a8b0713d2524c325806b02562e0c147814701360db2007c02907de00b4013800100321ff45338035084a1b1c00780d50f6206f42759205160e171c030400f804e000401b90d921124d346c98082801b0fbc01687fd0dde4d6435a82148007086409f8fca8003012c00080270006013c2cd80888007000c512804b0006003400780130912120c5fe800100320a945f4862502d62fd2007c7fd0006012c008800d001e04f40008b9502760e4c00080691ec60a4406e83c5003209ec601400f952600645f4832b07de00fa006c0030002003409e800f0ffa0192007c00d0006003a006c003002600f401c863f240a003402884411c2e000c21280110002012c0138f971ec62b747cc8f8d1f260e1428a81010fd2256c4c687b910263e2c06a8f8701ea34b46f582e71f22125c25a8f892522006c722821904e500e63fe8011002600e402580030de20c3c01e8bfd07a201d41da8fc88073000c01e80f10ffa01d424981cf078a30e40294013802200047ca8e17012d004600180ea801f00f424a4003801e005c1c98002801f000c00f8edd0ffa385c29781ff001e004400986e30dce0f4402f8225043200e4024803b1cad00e600086e7004e1b8c06a854f003e1b1c13f8055028629e41b5851d1d1a09b43f487f30b321d3c01c899d0be6109402c40398dce000402a8e8d0fe61d3c01386c704da16643f4851d06d603540a183d1003e047401c864f0a2210942c483b700b20e8c0f0845480b3473c0fd808700b2049c3c4882705324da201cc63f0a26185444f83e100720bb40d4405f863e0644024d2ab0a26185435f889e8027012c0018edd0ffa385c000802700be086468d836b0a3a153c00983810fd2019c85b807b1f16414c0fd80ff0ee6012404e406780020acc12b8f8680bf385c31c40138a5e07fc009935908bd00ee94886730679000e02d80a90d8e0004005805b004e01b400b8003000200ec0f78486800700040058027000e146c0018f6307ea0a4411182250ffa015c77c8c8b1fd23f8c74681fb0c0a1fbc3f587ed1096476c91b805f00ce1674318808080bf00047f480270a36166402f8553120a2262036c0010016009c02d86c70c4a08940348ff300da3d8c12782230ffa0b0c77c850f1fd208643df826d1f961e9c3b992611e6501b602d800b00d200ec14840698002009c12b8e171ec5016e9a6805a80bb03a4054920500b7005c09e404f948e013c01a8bff014e0074564812716a63be405180f11dd5013e0368ca500ba01a46308bff014e02ec044834b03c6013c16e82e3185a32c402d814b035e06dc0ba8ac8809f01b4652805d17fe013c65580a701760d2c0f180e915920e640938175090608cc0a68c9c80db01740348c6117fe01b4623807101d22b241cc81270152110ca03407197fe029c0f1808905ba0b8c6168cb100b606bc3d59261045a17fa036c05d00d231845ff80a7017602242df834b03c601b416e82e3185a32c402d865b052e) (q (ReplayFast.packedGroup 3 0x6000800b16a5000e00180051b0a000c009800f001a0004005800500960b740088009002e109400a862f000e00a4603844100ee14bc4f780b1280e009200bc0130016000400680091a9e0ecc0034015801a00045a84013800a0da4001400f800a498c001400d800a2154001400b801a001600080a10006000400582dd000a22d2005c08900060004002800b0022003c39589d9002620e401687c31c720d9419c834d00ba299c1878017024e18944f982bc801f000400a8a04800b0224001800100321cac1718a6700160044002801313b200b441b9245001e282c0bd801b00c635044fb400f80060d9418780890002) (ReplayFast.packedGroup 0 0x801d0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33037 : (runProg 6 (evenMask 217) (s33037,get4 s33037 0) p33037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h44 h76 h78 h82 h84 h86 h88 h90 h100 h102 h104 h110 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R Z7110 u28 28),(R u1 Z3 1)⟩,⟨Z917,(R (R Z4946 u76 76) u86 86),Z917,Z917⟩,⟨Z2083,(R Z5559 u90 90),Z2083,Z2083⟩,⟨(R u49 Z2917 49),Z6348,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,Z7395,(R u1 Z206 1)⟩,⟨Z1190,(R Z5094 u78 78),Z1190,Z1190⟩,⟨Z2241,(R (R Z5763 u36 36) u100 100),Z2241,Z2241⟩,⟨(R (R Z3094 u28 28) u44 44),Z6563,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4515 u36 36) u100 100),(R (R Z7542 u88 88) u110 110),(R u1 Z415 1)⟩,⟨Z1483,(R (R Z5327 u86 86) u90 90),Z1483,Z1483⟩,⟨(R u113 Z2525 113),Z5966,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),(R Z6744 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4821 u90 90),(R Z7728 u110 110),(R u79 Z657 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5421 u36 36) u90 90) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6106,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3456,Z6936,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3722,(R Z7132 u44 44),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 Z1006 84),(R Z4965 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2134,Z5605,Z2134,Z2134⟩,⟨(R u113 Z2958 113),(R Z6400 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z259,Z3886,(R Z7433 u28 28),Z259⟩,⟨Z1260,(R Z5127 u78 78),Z1260,Z1260⟩,⟨Z2318,(R (R Z5780 u36 36) u100 100),Z2318,Z2318⟩,⟨(R Z3123 u128 128),(R Z6612 u44 44),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z462,(R Z4740 u76 76),(R Z7565 u88 88),Z462⟩,⟨Z1509,(R Z5348 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2568 113),Z6000,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),(R Z6797 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z693,Z4856,Z7766,Z693⟩,⟨(R Z1814 u100 100),(R (R Z5454 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u38 38),Z6147,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3524,Z6970,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3764,(R Z7169 u110 110),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z5017 u36 36) u76 76) u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2165,(R (R Z5665 u36 36) u100 100),Z2165,Z2165⟩,⟨Z3002,(R Z6472 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4060 u76 76) u86 86),(R Z7499 u88 88),(R u15 Z318 15)⟩,⟨(R (R Z1312 u18 18) u28 28),(R (R (R Z5152 u36 36) u78 78) u100 100),(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨Z2364,Z5829,Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R (R Z6675 u44 44) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4763 u78 78),(R Z7640 u28 28),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5371 u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2623 113),Z6040,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,Z6831,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),Z4886,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5495,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2820 63),Z6242,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3564,(R Z7028 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7319 u88 88),(R u65 Z129 65)⟩,⟨Z1135,(R (R Z5075 u78 78) u86 86),Z1135,Z1135⟩,⟨Z2204,(R (R Z5716 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u63 Z3036 63),Z6528,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z365,Z4368,(R Z7519 u88 88),Z365⟩,⟨(R u84 Z1429 84),(R Z5186 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5860,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3208,Z6708,Z3208,Z3208⟩⟩,⟨⟨Z567,(R Z4797 u86 86),(R (R Z7681 u28 28) u44 44),Z567⟩,⟨Z1644,(R Z5400 u86 86),Z1644,Z1644⟩,⟨Z2678,Z6070,Z2678,Z2678⟩,⟨Z3395,Z6885,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4910 u76 76) u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2006 104),(R Z5525 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2870,Z6287,Z2870,Z2870⟩,⟨Z3617,Z7079,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z7115 u28 28),(R u1 Z12 1)⟩,⟨(R Z941 u20 20),(R (R Z4950 u76 76) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2105,(R Z5565 u90 90),Z2105,Z2105⟩,⟨(R u49 Z2929 49),(R Z6362 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R Z7400 u88 88),(R u65 Z221 65)⟩,⟨Z1197,(R Z5099 u78 78),Z1197,Z1197⟩,⟨Z2280,(R (R Z5767 u36 36) u100 100),Z2280,Z2280⟩,⟨Z3099,Z6570,Z3099,Z3099⟩⟩,⟨⟨Z429,(R (R Z4579 u36 36) u100 100),(R (R Z7553 u88 88) u110 110),Z429⟩,⟨Z1496,(R (R Z5332 u86 86) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2530 113),(R Z5974 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6765 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4828 u36 36) u100 100),Z7732,(R Z669 u78 78)⟩,⟨(R Z1762 u100 100),(R Z5427 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6115 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3464,(R (R Z6947 u28 28) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7141 u110 110),(R u1 Z39 1)⟩,⟨(R u84 Z1016 84),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2142,(R (R Z5614 u36 36) u100 100),Z2142,Z2142⟩,⟨Z2969,Z6412,Z2969,Z2969⟩⟩,⟨⟨(R Z270 u38 38),(R Z3987 u86 86),Z7442,(R Z270 u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5136 u78 78),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2343 u110 110),(R (R Z5784 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3127 63),Z6619,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,(R Z4748 u76 76),(R Z7577 u28 28),Z472⟩,⟨Z1513,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1513,Z1513⟩,⟨(R u113 Z2572 113),(R Z6016 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),(R (R Z6802 u88 88) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,(R (R Z4861 u36 36) u100 100),Z7817,Z697⟩,⟨Z1885,Z5462,Z1885,Z1885⟩,⟨(R u102 Z2782 102),(R Z6155 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3538,(R (R Z6977 u28 28) u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7293 u88 88),(R u1 Z91 1)⟩,⟨Z1080,(R Z5032 u76 76),Z1080,Z1080⟩,⟨Z2172,Z5688,Z2172,Z2172⟩,⟨Z3012,(R Z6482 u28 28),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4257 u86 86) u90 90),(R (R Z7503 u28 28) u88 88),(R u79 Z334 79)⟩,⟨(R Z1364 u28 28),(R (R (R Z5156 u36 36) u78 78) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,Z5843,Z2401,Z2401⟩,⟨Z3182,(R Z6684 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z517 15),(R Z4767 u78 78),(R Z7649 u28 28),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6047 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,Z6838,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5504,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2834 127),Z6250,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3575,Z7036,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3828,Z7343,Z146⟩,⟨Z1155,(R (R Z5080 u78 78) u86 86),Z1155,Z1155⟩,⟨Z2217,Z5735,Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z6538,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z380,(R Z4393 u90 90),(R Z7523 u88 88),Z380⟩,⟨Z1452,(R Z5190 u78 78),Z1452,Z1452⟩,⟨(R u104 Z2498 104),Z5869,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z3224 u110 110) u128 128),Z6716,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4803 u36 36) u100 100),(R Z7686 u28 28),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5406 u86 86),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u84 Z2686 84),(R Z6083 u44 44),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3417,Z6891,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4917 u76 76) u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2013 104),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2880 u40 40),Z6292,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3632,(R Z7085 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,Z7119,(R u65 Z20 65)⟩,⟨(R u84 Z951 84),(R Z4955 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2112,(R Z5571 u90 90),Z2112,Z2112⟩,⟨(R u113 Z2940 113),(R (R Z6388 u88 88) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R (R Z7407 u88 88) u110 110),(R u65 Z232 65)⟩,⟨(R Z1205 u20 20),(R (R (R (R Z5105 u36 36) u78 78) u90 90) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5771 u36 36) u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3107,(R Z6588 u110 110),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z441 65),Z4696,(R (R (R Z7557 u44 44) u88 88) u110 110),(R u65 Z441 65)⟩,⟨Z1501,(R (R Z5337 u86 86) u90 90),Z1501,Z1501⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5984 u28 28),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3258 127),(R Z6779 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z682,(R (R Z4839 u36 36) u100 100),(R Z7755 u110 110),Z682⟩,⟨(R Z1786 u36 36),Z5436,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),Z6127,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,(R Z6951 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R Z7159 u110 110),(R u65 Z62 65)⟩,⟨Z1046,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1046,Z1046⟩,⟨Z2146,Z5640,Z2146,Z2146⟩,⟨Z2981,Z6446,Z2981,Z2981⟩⟩,⟨⟨(R u102 Z277 102),(R Z3996 u90 90),Z7486,(R u102 Z277 102)⟩,⟨(R Z1287 u81 81),(R Z5141 u78 78),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2349,(R (R Z5788 u36 36) u100 100),Z2349,Z2349⟩,⟨(R u63 Z3140 63),Z6627,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,(R Z4753 u78 78),(R Z7624 u44 44),Z478⟩,⟨Z1517,(R Z5360 u86 86),Z1517,Z1517⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6023,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3317,Z6815,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4865 u36 36) u100 100),(R (R Z7845 u44 44) u110 110),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),(R (R Z5470 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2793 102),Z6163,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3545,(R Z6981 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R (R Z7308 u28 28) u88 88),(R u1 Z104 1)⟩,⟨Z1090,(R Z5047 u76 76),Z1090,Z1090⟩,⟨Z2182,Z5705,Z2182,Z2182⟩,⟨(R Z3016 u90 90),(R Z6488 u28 28),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4273 u36 36) u86 86) u100 100),(R (R (R Z7508 u28 28) u88 88) u110 110),(R u79 Z343 79)⟩,⟨Z1371,(R Z5173 u78 78),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5847,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,(R Z6695 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z525 15),(R Z4787 u86 86),(R (R Z7662 u28 28) u44 44),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R Z6056 u28 28),Z2647,Z2647⟩,⟨Z3372,Z6860,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z4898,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5508,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u127 Z2846 127),Z6264,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3591,(R Z7064 u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3832,Z7351,(R u84 Z173 84)⟩,⟨(R Z1176 u88 88),(R (R Z5085 u78 78) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2224,Z5744,Z2224,Z2224⟩,⟨(R u127 Z3061 127),(R Z6551 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4409 u90 90),(R Z7528 u88 88),(R u104 Z392 104)⟩,⟨Z1468,(R Z5315 u86 86),Z1468,Z1468⟩,⟨(R u49 Z2511 49),Z5890,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3229 u110 110) u128 128),Z6721,(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z619 15),Z4811,(R Z7693 u110 110),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5412 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6090,Z2700,Z2700⟩,⟨Z3434,Z6900,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4937 u76 76) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R (R Z5543 u36 36) u90 90) u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2884 u40 40),Z6311,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3639,(R (R Z7091 u88 88) u110 110),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7124 u110 110),(R u65 Z25 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4961 u76 76),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2125,(R Z5581 u90 90),Z2125,Z2125⟩,⟨(R u113 Z2952 113),(R Z6393 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z3881,Z7412,Z247⟩,⟨Z1239,(R (R Z5114 u78 78) u90 90),Z1239,Z1239⟩,⟨Z2300,(R (R Z5776 u36 36) u100 100),Z2300,Z2300⟩,⟨(R Z3118 u128 128),Z6599,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4735 u76 76) u86 86),(R (R Z7561 u88 88) u110 110),(R u65 Z450 65)⟩,⟨Z1505,(R Z5344 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2544 49),Z5994,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3262 127),(R Z6793 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z689,Z4847,(R Z7762 u44 44),Z689⟩,⟨Z1791,Z5442,Z1791,Z1791⟩,⟨Z2757,Z6135,Z2757,Z2757⟩,⟨Z3506,(R Z6956 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R Z7165 u44 44),(R u65 Z66 65)⟩,⟨Z1064,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1064,Z1064⟩,⟨Z2156,Z5656,Z2156,Z2156⟩,⟨Z2990,(R Z6456 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4012 u36 36) u100 100),(R Z7491 u88 88),(R u15 Z302 15)⟩,⟨Z1307,(R Z5146 u78 78),Z1307,Z1307⟩,⟨Z2355,Z5822,Z2355,Z2355⟩,⟨(R u127 Z3154 127),Z6664,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4757 u78 78),(R Z7633 u28 28),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1530,(R Z5366 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2598 49),Z6031,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R (R Z6824 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z4878,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1905 102),Z5486,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2808 63),Z6234,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3553,Z6989,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R (R Z7315 u44 44) u88 88),(R u65 Z118 65)⟩,⟨(R Z1098 u18 18),(R Z5054 u76 76),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2187 u110 110),(R (R Z5712 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3024 63),Z6503,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,(R Z4316 u90 90),(R Z7512 u88 88),Z354⟩,⟨Z1392,(R Z5177 u78 78),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5851,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,Z6702,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),(R Z4792 u86 86),(R (R Z7674 u28 28) u110 110),(R u79 Z555 79)⟩,⟨(R Z1628 u28 28),(R Z5395 u86 86),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6064,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3380,(R Z6880 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z758,Z4902,Z758,Z758⟩,⟨(R Z1998 u40 40),(R Z5517 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2852 127),(R Z6280 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3613,Z7071,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,Z7368,(R u1 Z195 1)⟩,⟨Z1181,(R Z5089 u78 78),Z1181,Z1181⟩,⟨Z2236,Z5750,Z2236,Z2236⟩,⟨Z3071,Z6558,Z3071,Z3071⟩⟩,⟨⟨Z406,Z4424,(R (R Z7535 u88 88) u110 110),Z406⟩,⟨Z1479,(R Z5323 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2520 49),Z5954,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3235 63),(R Z6734 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4815 u90 90),Z7703,(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5416 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6095,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,Z6930,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4941 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u104 Z2891 104),(R Z6332 u44 44),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3645,(R Z7095 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R Z7112 u28 28),(R u1 Z4 1)⟩,⟨Z935,(R (R Z4947 u76 76) u86 86),Z935,Z935⟩,⟨Z2084,(R Z5561 u90 90),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z6352 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3862,Z7397,(R u1 Z211 1)⟩,⟨Z1191,(R Z5095 u78 78),Z1191,Z1191⟩,⟨Z2269,(R (R Z5764 u36 36) u100 100),Z2269,Z2269⟩,⟨(R (R Z3095 u28 28) u44 44),Z6564,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4516 u36 36) u100 100),(R Z7543 u88 88),(R u1 Z423 1)⟩,⟨Z1490,(R (R Z5328 u86 86) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z5968,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3244 63),Z6745,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4822 u90 90),(R Z7729 u110 110),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),(R Z5423 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2731 113),Z6108,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3458,Z6943,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R Z7133 u110 110),Z35⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z4968 u76 76) u90 90),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2135,(R (R Z5610 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2961,(R Z6402 u28 28),Z2961,Z2961⟩⟩,⟨⟨Z261,(R Z3976 u76 76),Z7434,Z261⟩,⟨Z1273,(R (R (R Z5128 u36 36) u78 78) u100 100),Z1273,Z1273⟩,⟨Z2338,(R (R Z5781 u36 36) u100 100),Z2338,Z2338⟩,⟨Z3124,(R Z6615 u110 110),Z3124,Z3124⟩⟩,⟨⟨Z463,(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7566 u88 88),Z463⟩,⟨Z1510,(R Z5349 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2569 113),Z6008,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),(R Z6798 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z694,Z4857,Z7767,Z694⟩,⟨(R Z1815 u100 100),Z5456,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u38 38),Z6148,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3530,(R Z6971 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7170,Z88⟩,⟨(R Z1075 u81 81),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2166,(R (R Z5668 u36 36) u100 100),Z2166,Z2166⟩,⟨Z3003,(R (R Z6474 u28 28) u44 44),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z320 15),(R Z4064 u76 76),(R Z7500 u88 88),(R u15 Z320 15)⟩,⟨(R (R Z1314 u18 18) u28 28),(R (R (R Z5153 u36 36) u78 78) u100 100),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨Z2367,Z5834,Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R (R Z6676 u44 44) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4764 u78 78),(R Z7641 u28 28),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u90 90),(R Z5372 u86 86),(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2624 113),Z6042,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z6835 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),Z4887,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5497,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2824 63),Z6244,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3566,(R Z7030 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R Z7332 u28 28),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z5076 u78 78) u86 86),Z1148,Z1148⟩,⟨(R Z2210 u44 44),Z5727,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3037 63),Z6532,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z370,(R Z4372 u90 90),(R Z7520 u88 88),Z370⟩,⟨(R u84 Z1438 84),(R Z5187 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2477 u44 44),Z5865,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3210,Z6711,Z3210,Z3210⟩⟩,⟨⟨Z576,(R Z4798 u86 86),(R (R Z7682 u28 28) u110 110),Z576⟩,⟨(R Z1653 u88 88),(R Z5401 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u84 Z2680 84),Z6071,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3397,(R Z6887 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2007 104),(R Z5528 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2872,Z6288,Z2872,Z2872⟩,⟨Z3618,(R Z7082 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3680,(R Z7116 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R (R Z4951 u76 76) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2107,(R Z5567 u90 90),Z2107,Z2107⟩,⟨(R u49 Z2930 49),(R Z6364 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R Z7401 u88 88),(R u65 Z225 65)⟩,⟨Z1198,(R Z5100 u78 78),Z1198,Z1198⟩,⟨(R Z2289 u100 100),(R (R Z5768 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3100,Z6580,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4580 u36 36) u100 100),(R Z7554 u88 88),(R u65 Z434 65)⟩,⟨Z1497,(R (R Z5333 u86 86) u90 90),Z1497,Z1497⟩,⟨(R u113 Z2531 113),(R Z5975 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),Z6768,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z676,Z4831,Z7733,Z676⟩,⟨Z1765,(R Z5428 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z6116 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3465,(R Z6948 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,Z7144,(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4984 u76 76),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2143,(R (R Z5615 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2976,(R Z6436 u110 110),Z2976,Z2976⟩⟩,⟨⟨(R Z271 u38 38),(R Z3988 u86 86),Z7445,(R Z271 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5137 u78 78),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2344 u110 110),(R (R Z5785 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3128 63),Z6620,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z473,(R Z4749 u76 76),(R Z7584 u110 110),Z473⟩,⟨Z1514,(R Z5356 u86 86),Z1514,Z1514⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6018,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3272 63),(R Z6803 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4862 u36 36) u100 100),(R (R Z7833 u44 44) u110 110),(R u15 Z726 15)⟩,⟨(R Z1892 u38 38),(R (R Z5465 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2787 102),(R Z6156 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3539,(R (R Z6978 u28 28) u110 110),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7296,(R u1 Z92 1)⟩,⟨Z1084,(R Z5037 u76 76),Z1084,Z1084⟩,⟨Z2176,Z5690,Z2176,Z2176⟩,⟨(R Z3013 u90 90),(R Z6484 u28 28),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4259 u86 86) u90 90),(R (R Z7504 u28 28) u88 88),(R u79 Z335 79)⟩,⟨(R Z1366 u28 28),(R Z5165 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5844,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3184,(R Z6688 u44 44),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z518 15),(R Z4784 u86 86),(R Z7650 u28 28),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6048 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3355,Z6845,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),Z4895,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5505,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2837 127),Z6255,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3578,(R Z7054 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z152,Z3829,Z7345,Z152⟩,⟨Z1167,(R (R Z5081 u78 78) u86 86),Z1167,Z1167⟩,⟨Z2218,Z5737,Z2218,Z2218⟩,⟨(R u127 Z3051 127),Z6539,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4395 u90 90),(R Z7525 u88 88),(R u104 Z383 104)⟩,⟨Z1454,(R Z5191 u78 78),Z1454,Z1454⟩,⟨(R (R Z2503 u110 110) u128 128),Z5870,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z3225 u128 128),(R Z6717 u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4808,(R Z7687 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5408 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2688 84),(R Z6084 u44 44),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3420,Z6892,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4918 u76 76) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2015,(R Z5535 u90 90),Z2015,Z2015⟩,⟨Z2881,(R Z6294 u88 88),Z2881,Z2881⟩,⟨Z3633,(R Z7087 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,Z7120,(R u65 Z21 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2113,(R Z5577 u90 90),Z2113,Z2113⟩,⟨(R u113 Z2943 113),(R Z6389 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R Z7408 u88 88),(R u65 Z237 65)⟩,⟨(R Z1207 u20 20),(R (R Z5108 u78 78) u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5772 u36 36) u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3111,Z6590,Z3111,Z3111⟩⟩,⟨⟨(R u65 Z446 65),Z4708,(R (R Z7558 u44 44) u88 88),(R u65 Z446 65)⟩,⟨Z1502,(R (R Z5339 u86 86) u90 90),Z1502,Z1502⟩,⟨Z2541,Z5990,Z2541,Z2541⟩,⟨(R u127 Z3259 127),Z6782,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z684,Z4842,Z7758,Z684⟩,⟨(R Z1787 u36 36),Z5439,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2750,Z6128,Z2750,Z2750⟩,⟨Z3501,(R Z6953 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7162,(R u65 Z63 65)⟩,⟨Z1048,(R Z5005 u76 76),Z1048,Z1048⟩,⟨Z2153,Z5647,Z2153,Z2153⟩,⟨Z2984,Z6448,Z2984,Z2984⟩⟩,⟨⟨(R u102 Z286 102),Z4000,Z7487,(R u102 Z286 102)⟩,⟨Z1294,(R Z5143 u78 78),Z1294,Z1294⟩,⟨Z2351,Z5818,Z2351,Z2351⟩,⟨(R u127 Z3151 127),(R Z6656 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z481,(R (R Z4754 u78 78) u90 90),Z7630,Z481⟩,⟨Z1518,(R Z5361 u86 86),Z1518,Z1518⟩,⟨Z2594,Z6024,Z2594,Z2594⟩,⟨Z3318,Z6816,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4866 u36 36) u100 100),(R Z7847 u44 44),(R u15 Z731 15)⟩,⟨Z1897,(R (R Z5471 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u102 Z2796 102),Z6164,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3546,Z6982,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R Z7309 u88 88),(R u65 Z115 65)⟩,⟨Z1091,(R Z5050 u76 76),Z1091,Z1091⟩,⟨(R Z2183 u110 110),(R (R Z5709 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3017 u90 90),(R Z6492 u28 28),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4275 u36 36) u86 86) u100 100),(R (R Z7509 u28 28) u88 88),(R u79 Z346 79)⟩,⟨Z1376,(R Z5174 u78 78),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5848,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,(R Z6696 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),(R Z4788 u86 86),(R Z7664 u28 28),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,Z6059,Z2652,Z2652⟩,⟨Z3373,(R Z6877 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),Z4899,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1977,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6272,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3593,Z7066,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3841,Z7352,(R u84 Z179 84)⟩,⟨(R Z1177 u88 88),(R (R Z5086 u78 78) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2225,Z5746,Z2225,Z2225⟩,⟨(R u127 Z3062 127),(R Z6552 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4411 u90 90),(R Z7529 u88 88),(R u104 Z394 104)⟩,⟨Z1470,(R Z5316 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z5934 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),Z6722,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4812,Z7694,(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5413 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2701 49),Z6091,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3437,Z6917,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2885 u40 40),Z6312,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3641,(R Z7092 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,Z7125,(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z4962 u76 76),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2130,(R Z5585 u90 90),Z2130,Z2130⟩,⟨(R u113 Z2953 113),(R Z6396 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z249,Z3882,(R Z7423 u28 28),Z249⟩,⟨Z1242,(R (R (R Z5117 u36 36) u78 78) u100 100),Z1242,Z1242⟩,⟨Z2303,(R (R Z5777 u36 36) u100 100),Z2303,Z2303⟩,⟨(R Z3119 u128 128),Z6600,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4736 u76 76),(R (R Z7562 u88 88) u110 110),(R u65 Z452 65)⟩,⟨Z1506,(R Z5345 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2546 49),Z5996,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z6794 u28 28) u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z690,(R (R Z4849 u36 36) u100 100),(R Z7763 u110 110),Z690⟩,⟨Z1808,Z5450,Z1808,Z1808⟩,⟨Z2768,Z6136,Z2768,Z2768⟩,⟨Z3517,(R Z6957 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3761,(R Z7166 u44 44),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5014 u36 36) u76 76) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2159 u44 44),Z5658,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2992,(R Z6458 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R Z7493 u88 88),(R u15 Z308 15)⟩,⟨(R (R Z1309 u18 18) u28 28),(R Z5147 u78 78),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨Z2358,Z5824,Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6667,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4758 u36 36) u78 78) u100 100),(R Z7634 u28 28),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R Z5368 u86 86),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6032,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3322,(R (R Z6825 u28 28) u110 110),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z741 15),Z4879,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1906 102),Z5489,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),Z6236,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3559,Z6990,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7316 u88 88) u110 110),(R u65 Z126 65)⟩,⟨(R Z1101 u18 18),(R Z5055 u76 76),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2188 u110 110),(R (R Z5713 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3025 63),(R Z6516 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z356,Z4352,(R Z7513 u88 88),Z356⟩,⟨Z1393,(R Z5180 u78 78),Z1393,Z1393⟩,⟨Z2454,Z5853,Z2454,Z2454⟩,⟨Z3200,Z6703,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z556 79),(R Z4794 u86 86),(R (R (R Z7678 u28 28) u44 44) u110 110),(R u79 Z556 79)⟩,⟨(R Z1629 u28 28),(R Z5396 u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6066,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3392,Z6881,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),Z4903,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2001 u40 40),(R Z5518 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2855,Z6282,Z2855,Z2855⟩,⟨Z3614,Z7072,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3858,(R Z7391 u44 44),(R u1 Z199 1)⟩,⟨Z1184,(R Z5090 u78 78),Z1184,Z1184⟩,⟨Z2237,Z5751,Z2237,Z2237⟩,⟨Z3073,Z6559,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R Z7536 u88 88),(R u1 Z408 1)⟩,⟨Z1480,(R Z5324 u86 86),Z1480,Z1480⟩,⟨(R u49 Z2521 49),Z5955,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3237 63),(R Z6736 u28 28),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R Z7723 u44 44) u110 110),(R u15 Z634 15)⟩,⟨Z1712,(R Z5417 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2712 49),Z6096,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3452,(R Z6932 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 Z2897 104),(R Z6336 u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3649,(R Z7107 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R (R Z7113 u28 28) u44 44),(R u1 Z6 1)⟩,⟨(R Z939 u20 20),(R (R Z4948 u76 76) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2102,(R Z5562 u90 90),Z2102,Z2102⟩,⟨(R u49 Z2921 49),(R (R Z6354 u28 28) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3863,(R Z7398 u88 88),(R u1 Z212 1)⟩,⟨Z1192,(R Z5097 u78 78),Z1192,Z1192⟩,⟨Z2271,(R (R Z5765 u36 36) u100 100),Z2271,Z2271⟩,⟨(R (R Z3096 u28 28) u44 44),Z6567,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4576 u36 36) u100 100),(R Z7545 u88 88),(R u1 Z424 1)⟩,⟨Z1491,(R (R Z5329 u86 86) u90 90),Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z5970,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3247 63),Z6746,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4823 u90 90),Z7730,(R u79 Z659 79)⟩,⟨(R Z1737 u38 38),(R Z5424 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),Z6112,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3460,Z6944,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z7135,(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2136,(R (R Z5611 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2965,(R Z6404 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z268,(R Z3980 u78 78),Z7435,Z268⟩,⟨Z1274,(R Z5131 u78 78),Z1274,Z1274⟩,⟨Z2339,(R (R Z5782 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u63 Z3125 63),(R Z6616 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z465,(R Z4744 u76 76),(R Z7567 u28 28),Z465⟩,⟨Z1511,(R Z5350 u86 86),Z1511,Z1511⟩,⟨(R u113 Z2570 113),(R Z6012 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),(R Z6800 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z695,Z4858,Z7768,Z695⟩,⟨Z1817,Z5457,Z1817,Z1817⟩,⟨(R Z2779 u38 38),(R Z6151 u44 44),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3531,(R Z6972 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,Z7171,(R u1 Z89 1)⟩,⟨Z1078,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1078,Z1078⟩,⟨Z2170,(R (R Z5669 u36 36) u100 100),Z2170,Z2170⟩,⟨Z3005,(R (R Z6476 u28 28) u44 44),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7501 u28 28) u88 88),(R u79 Z328 79)⟩,⟨Z1341,(R (R (R Z5154 u36 36) u78 78) u100 100),Z1341,Z1341⟩,⟨(R Z2369 u38 38),Z5835,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3175,(R Z6680 u44 44),Z3175,Z3175⟩⟩,⟨⟨Z512,(R Z4765 u78 78),(R Z7642 u28 28),Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6043,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3328,Z6836,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),Z4888,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5502,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2826 63),(R Z6246 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3572,Z7034,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3823,(R (R Z7338 u28 28) u44 44),Z139⟩,⟨Z1153,(R (R Z5077 u78 78) u86 86),Z1153,Z1153⟩,⟨(R Z2212 u44 44),Z5733,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z6535,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R (R Z4383 u36 36) u90 90) u100 100),(R Z7521 u88 88),(R Z377 u40 40)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5188 u78 78),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),Z5866,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3212,Z6712,Z3212,Z3212⟩⟩,⟨⟨(R Z586 u28 28),(R Z4799 u90 90),(R (R Z7683 u28 28) u110 110),(R Z586 u28 28)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5402 u86 86),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u84 Z2682 84),Z6072,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3399,(R Z6889 u28 28),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4914 u76 76) u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2009 104),(R Z5529 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2874,Z6290,Z2874,Z2874⟩,⟨Z3619,(R (R Z7083 u28 28) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7117 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z949 84),(R (R Z4952 u76 76) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2108,(R Z5568 u90 90),Z2108,Z2108⟩,⟨(R u49 Z2932 49),(R Z6370 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R Z7402 u88 88),(R u65 Z226 65)⟩,⟨Z1202,(R (R Z5103 u78 78) u90 90),Z1202,Z1202⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5769 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3101,(R Z6584 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4585 u36 36) u100 100),(R Z7555 u88 88),(R u65 Z437 65)⟩,⟨Z1499,(R (R Z5335 u86 86) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z5980,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),Z6776,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z678,Z4834,Z7746,Z678⟩,⟨Z1782,(R Z5430 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2743 113),Z6120,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3467,(R Z6949 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3743,Z7151,(R u1 Z42 1)⟩,⟨Z1023,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1023,Z1023⟩,⟨Z2144,(R (R Z5616 u36 36) u100 100),Z2144,Z2144⟩,⟨Z2977,Z6440,Z2977,Z2977⟩⟩,⟨⟨(R Z272 u38 38),(R Z3993 u90 90),Z7451,(R Z272 u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5138 u36 36) u78 78) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2345 u110 110),(R (R Z5786 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3137 63),Z6623,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z474,(R Z4750 u76 76),Z7595,Z474⟩,⟨Z1515,(R Z5358 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2575 113),Z6020,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),(R Z6804 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4863 u36 36) u100 100),(R Z7836 u44 44),(R u15 Z727 15)⟩,⟨(R Z1893 u38 38),(R (R Z5466 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2790,Z6159,Z2790,Z2790⟩,⟨Z3542,(R Z6979 u28 28),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,Z7305,(R u1 Z100 1)⟩,⟨Z1085,(R Z5038 u76 76),Z1085,Z1085⟩,⟨Z2177,Z5694,Z2177,Z2177⟩,⟨(R Z3014 u90 90),(R Z6486 u28 28),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4260 u86 86) u90 90),(R (R Z7506 u28 28) u88 88),(R u79 Z340 79)⟩,⟨Z1369,(R Z5166 u78 78),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5845,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,(R Z6691 u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4785 u86 86) u90 90),(R (R Z7655 u28 28) u44 44),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6051,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3357,Z6846,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),Z4896,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5506,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2840 127),Z6256,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3579,(R Z7056 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3830,(R Z7349 u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨Z1168,(R (R Z5083 u78 78) u86 86),Z1168,Z1168⟩,⟨Z2219,Z5740,Z2219,Z2219⟩,⟨(R u127 Z3056 127),Z6547,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4405 u90 90),(R (R Z7526 u44 44) u88 88),(R u104 Z386 104)⟩,⟨Z1466,(R (R Z5313 u86 86) u90 90),Z1466,Z1466⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z6719 u28 28),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4809,Z7689,(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5410 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2691 84),(R Z6087 u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3432,(R Z6897 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4919 u76 76) u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,(R Z5539 u90 90),Z2029,Z2029⟩,⟨(R Z2882 u40 40),(R Z6295 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3635,(R Z7089 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,Z7122,(R u65 Z23 65)⟩,⟨Z961,(R Z4958 u76 76),Z961,Z961⟩,⟨Z2115,(R Z5578 u90 90),Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R Z6390 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R Z7409 u88 88),(R u65 Z238 65)⟩,⟨Z1235,(R (R Z5111 u78 78) u90 90),Z1235,Z1235⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5773 u36 36) u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3113,Z6595,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z447 65),Z4731,(R (R Z7559 u44 44) u88 88),(R u65 Z447 65)⟩,⟨Z1503,(R Z5341 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2542 49),Z5991,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),Z6790,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z686,Z4845,(R (R Z7759 u44 44) u110 110),Z686⟩,⟨(R Z1788 u36 36),Z5440,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,Z6131,Z2753,Z2753⟩,⟨Z3503,(R (R Z6954 u44 44) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3758,(R (R Z7163 u44 44) u110 110),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1049,(R Z5008 u76 76),Z1049,Z1049⟩,⟨Z2154,Z5650,Z2154,Z2154⟩,⟨Z2986,(R Z6454 u28 28),Z2986,Z2986⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4004,(R (R Z7489 u28 28) u88 88),(R (R Z294 u78 78) u86 86)⟩,⟨Z1295,(R Z5144 u78 78),Z1295,Z1295⟩,⟨Z2352,Z5819,Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R Z6659 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z483,(R Z4755 u78 78),Z7631,Z483⟩,⟨Z1519,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2595 49),Z6027,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3319,Z6817,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4867 u36 36) u100 100),(R Z7850 u110 110),(R u15 Z732 15)⟩,⟨(R u102 Z1899 102),(R (R Z5472 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2801 u86 86),Z6166,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3547,Z6983,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7310 u88 88),(R u65 Z116 65)⟩,⟨Z1092,(R Z5051 u76 76),Z1092,Z1092⟩,⟨(R Z2184 u110 110),(R (R Z5710 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3018,Z6494,Z3018,Z3018⟩⟩,⟨⟨Z349,(R (R (R Z4276 u36 36) u86 86) u100 100),(R (R Z7510 u28 28) u88 88),Z349⟩,⟨Z1382,(R Z5175 u78 78),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5849,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,(R Z6699 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z7665 u28 28),(R u79 Z550 79)⟩,⟨Z1606,(R Z5390 u86 86),Z1606,Z1606⟩,⟨Z2658,Z6062,Z2658,Z2658⟩,⟨Z3375,(R Z6878 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),Z4900,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1989,(R Z5514 u90 90),Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6276 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3595,(R Z7068 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3847,Z7353,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R (R Z5087 u78 78) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,Z5747,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6555 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4412 u90 90),(R Z7530 u88 88),(R u104 Z397 104)⟩,⟨Z1471,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R Z5938 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),Z6728,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4813 u90 90),Z7695,(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5414 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),Z6092,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3439,(R Z6918 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4939 u76 76) u86 86),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u104 Z2066 104),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2886,Z6314,Z2886,Z2886⟩,⟨Z3642,(R Z7093 u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,Z7126,(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z4963 u76 76),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2131,Z5591,Z2131,Z2131⟩,⟨(R u113 Z2955 113),(R Z6397 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z250,Z3883,(R (R Z7429 u28 28) u44 44),Z250⟩,⟨Z1248,(R Z5120 u78 78),Z1248,Z1248⟩,⟨Z2314,(R (R Z5778 u36 36) u100 100),Z2314,Z2314⟩,⟨(R Z3120 u128 128),Z6607,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z459,(R (R Z4737 u76 76) u90 90),(R (R Z7563 u88 88) u110 110),Z459⟩,⟨Z1507,(R Z5346 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2547 49),Z5998,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),(R Z6795 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,Z4852,(R Z7764 u110 110),Z691⟩,⟨(R Z1812 u100 100),Z5451,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2774 u38 38),Z6139,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3519,(R Z6958 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3762,(R Z7167 u110 110),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2162 u44 44),Z5659,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2994,(R Z6460 u28 28),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z309 15),Z4044,(R (R Z7497 u88 88) u110 110),(R u15 Z309 15)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R (R Z5149 u36 36) u78 78) u100 100),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨Z2360,Z5827,Z2360,Z2360⟩,⟨(R u127 Z3163 127),Z6668,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4760 u78 78),(R (R Z7638 u28 28) u44 44),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5369 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2621 113),Z6038,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R Z6827 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),Z4884,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z5492,Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6238 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,(R Z6996 u44 44),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R Z7317 u88 88),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5073 u78 78) u86 86),Z1129,Z1129⟩,⟨Z2189,(R (R Z5714 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3030 63),(R Z6519 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z359,Z4356,(R (R Z7517 u44 44) u88 88),Z359⟩,⟨(R u84 Z1425 84),(R Z5183 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2470,Z5857,Z2470,Z2470⟩,⟨Z3201,Z6704,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),(R Z4795 u86 86),(R (R Z7679 u28 28) u44 44),(R u79 Z557 79)⟩,⟨Z1630,(R Z5398 u86 86),Z1630,Z1630⟩,⟨(R (R Z2672 u20 20) u36 36),Z6067,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3393,Z6882,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4905 u76 76) u78 78) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2002 u40 40),(R Z5520 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2859,Z6284,Z2859,Z2859⟩,⟨Z3615,(R Z7077 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3859,(R Z7393 u110 110),(R u1 Z200 1)⟩,⟨Z1185,(R Z5091 u78 78),Z1185,Z1185⟩,⟨Z2238,(R (R Z5761 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3082,Z6560,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z411 1),Z4456,(R Z7538 u88 88),(R u1 Z411 1)⟩,⟨Z1481,(R Z5325 u86 86),Z1481,Z1481⟩,⟨(R u49 Z2522 49),Z5956,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3238 63),Z6737,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z643,(R Z4818 u90 90),(R Z7726 u44 44),Z643⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5418 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2717 49),Z6099,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3454,(R Z6934 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R (R Z4944 u76 76) u86 86),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u104 Z2076 104),(R (R (R Z5549 u36 36) u90 90) u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2907 u88 88) u128 128),Z6340,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3651,(R Z7108 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3668,(R (R Z7114 u28 28) u110 110),(R u1 Z8 1)⟩,⟨(R Z940 u20 20),(R (R Z4949 u76 76) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2104,(R Z5563 u90 90),Z2104,Z2104⟩,⟨(R u49 Z2926 49),(R (R Z6356 u28 28) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R (R Z7399 u28 28) u88 88),(R u1 Z213 1)⟩,⟨Z1196,(R Z5098 u78 78),Z1196,Z1196⟩,⟨Z2274,(R (R Z5766 u36 36) u100 100),Z2274,Z2274⟩,⟨(R (R Z3097 u28 28) u44 44),Z6568,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4577 u36 36) u100 100),(R (R Z7552 u44 44) u88 88),(R u1 Z426 1)⟩,⟨Z1495,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z5972,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z6747,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4825 u90 90),Z7731,(R u79 Z660 79)⟩,⟨(R u102 Z1755 102),(R Z5425 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2733 113),(R Z6113 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3463,(R Z6946 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z7136,(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z4976 u76 76) u90 90),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2141,(R (R Z5613 u36 36) u100 100),Z2141,Z2141⟩,⟨Z2966,Z6410,Z2966,Z2966⟩⟩,⟨⟨(R Z269 u38 38),(R Z3985 u86 86),Z7441,(R Z269 u38 38)⟩,⟨Z1280,(R Z5135 u78 78),Z1280,Z1280⟩,⟨(R Z2342 u110 110),(R (R Z5783 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3126 63),Z6618,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z471,(R Z4747 u76 76),(R (R Z7573 u28 28) u44 44),Z471⟩,⟨Z1512,(R Z5351 u86 86),Z1512,Z1512⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6015 u110 110),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3270 63),(R (R Z6801 u44 44) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z696,(R (R Z4860 u36 36) u100 100),Z7796,Z696⟩,⟨Z1871,Z5461,Z1871,Z1871⟩,⟨Z2781,(R Z6152 u44 44),Z2781,Z2781⟩,⟨Z3536,(R Z6973 u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,Z7172,(R u1 Z90 1)⟩,⟨Z1079,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1079,Z1079⟩,⟨Z2171,(R (R Z5671 u36 36) u100 100),Z2171,Z2171⟩,⟨Z3008,(R (R Z6480 u28 28) u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z331 79),(R Z4132 u78 78),(R (R Z7502 u28 28) u88 88),(R u79 Z331 79)⟩,⟨(R Z1363 u28 28),(R (R (R Z5155 u36 36) u78 78) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2370 u38 38),Z5838,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3177,(R Z6683 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z513 15),(R Z4766 u78 78),(R (R Z7647 u28 28) u44 44),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6046 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,Z6837,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),Z4890,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1957 102),Z5503,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2829,(R Z6248 u28 28),Z2829,Z2829⟩,⟨Z3574,Z7035,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R Z7341 u28 28),Z141⟩,⟨Z1154,(R (R (R (R Z5078 u36 36) u78 78) u86 86) u100 100),Z1154,Z1154⟩,⟨(R Z2214 u44 44),Z5734,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z6536,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4392 u90 90),(R Z7522 u88 88),(R Z378 u40 40)⟩,⟨Z1447,(R Z5189 u78 78),Z1447,Z1447⟩,⟨(R (R Z2479 u40 40) u44 44),Z5867,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3221,Z6713,Z3221,Z3221⟩⟩,⟨⟨(R Z587 u44 44),Z4802,(R Z7685 u28 28),(R Z587 u44 44)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5404 u86 86),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2684,Z6079,Z2684,Z2684⟩,⟨Z3403,Z6890,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4916 u76 76) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2010 104),(R Z5531 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2877,Z6291,Z2877,Z2877⟩,⟨Z3620,(R Z7084 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7118,(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R Z4954 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2110,(R Z5569 u90 90),Z2110,Z2110⟩,⟨Z2935,(R Z6380 u88 88),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R (R Z7406 u44 44) u88 88),(R u65 Z227 65)⟩,⟨(R Z1203 u20 20),(R (R Z5104 u78 78) u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2291 u76 76),(R (R Z5770 u36 36) u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3105,(R Z6587 u110 110),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4587 u36 36) u100 100),(R Z7556 u88 88),(R u65 Z440 65)⟩,⟨Z1500,(R (R Z5336 u86 86) u90 90),Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R Z5982 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),Z6777,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z680,Z4835,(R Z7754 u44 44),Z680⟩,⟨Z1783,(R (R Z5433 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R Z6124 u28 28),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,(R Z6950 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R Z7158 u44 44),(R u1 Z44 1)⟩,⟨Z1025,(R Z4995 u76 76),Z1025,Z1025⟩,⟨Z2145,Z5635,Z2145,Z2145⟩,⟨Z2978,Z6444,Z2978,Z2978⟩⟩,⟨⟨(R Z273 u38 38),(R Z3995 u90 90),(R Z7482 u44 44),(R Z273 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5140 u78 78),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2347,(R (R Z5787 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u63 Z3139 63),Z6624,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z475,(R (R Z4752 u78 78) u86 86),Z7596,Z475⟩,⟨Z1516,(R Z5359 u86 86),Z1516,Z1516⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6022,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3274 63),(R Z6805 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4864 u36 36) u100 100),(R Z7839 u110 110),(R u15 Z728 15)⟩,⟨(R Z1894 u38 38),(R (R Z5469 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2791 102),Z6160,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3543,(R Z6980 u28 28),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R Z7307 u88 88),(R u1 Z103 1)⟩,⟨Z1086,(R Z5039 u76 76),Z1086,Z1086⟩,⟨Z2178,Z5702,Z2178,Z2178⟩,⟨(R Z3015 u90 90),(R Z6487 u28 28),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4264 u86 86),(R (R (R Z7507 u28 28) u44 44) u88 88),(R u79 Z341 79)⟩,⟨Z1370,(R Z5168 u78 78),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5846,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3191,(R Z6692 u110 110),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z524 15),(R Z4786 u86 86),(R Z7658 u28 28),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R Z6054 u28 28),Z2645,Z2645⟩,⟨Z3359,Z6854,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),Z4897,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1969 102),Z5507,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2841 127),Z6260,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3589,Z7057,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3831,Z7350,(R (R Z165 u20 20) u36 36)⟩,⟨Z1171,(R (R Z5084 u78 78) u86 86),Z1171,Z1171⟩,⟨Z2223,Z5743,Z2223,Z2223⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z390,(R Z4407 u90 90),(R (R Z7527 u88 88) u110 110),Z390⟩,⟨Z1467,(R Z5314 u86 86),Z1467,Z1467⟩,⟨(R u49 Z2510 49),Z5882,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3227 u110 110) u128 128),Z6720,(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨Z618,Z4810,(R Z7692 u44 44),Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5411 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2694 u100 100),(R Z6088 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3433,Z6898,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4920 u76 76) u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5541 u90 90),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2883 u40 40),Z6310,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3637,(R (R Z7090 u44 44) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R Z7123 u44 44),(R u65 Z24 65)⟩,⟨(R Z969 u81 81),(R Z4959 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2121,(R Z5580 u90 90),Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R Z6392 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R Z7410 u88 88),(R u65 Z239 65)⟩,⟨Z1236,(R (R Z5112 u78 78) u90 90),Z1236,Z1236⟩,⟨Z2295,(R (R Z5774 u36 36) u100 100),Z2295,Z2295⟩,⟨Z3117,Z6596,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4733 u76 76) u78 78),(R (R Z7560 u44 44) u88 88),(R u65 Z449 65)⟩,⟨Z1504,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1504,Z1504⟩,⟨(R u49 Z2543 49),Z5992,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),Z6791,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z688,Z4846,(R Z7760 u44 44),Z688⟩,⟨(R Z1789 u36 36),Z5441,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,Z6132,Z2755,Z2755⟩,⟨Z3505,(R (R Z6955 u88 88) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7164 u44 44),(R u65 Z65 65)⟩,⟨Z1063,(R Z5009 u76 76),Z1063,Z1063⟩,⟨Z2155,(R (R Z5653 u36 36) u100 100),Z2155,Z2155⟩,⟨Z2989,(R Z6455 u28 28),Z2989,Z2989⟩⟩,⟨⟨Z300,Z4008,(R Z7490 u88 88),Z300⟩,⟨Z1298,(R Z5145 u78 78),Z1298,Z1298⟩,⟨Z2354,Z5820,Z2354,Z2354⟩,⟨(R u127 Z3153 127),(R Z6660 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z484,(R Z4756 u78 78),Z7632,Z484⟩,⟨Z1520,(R Z5365 u86 86),Z1520,Z1520⟩,⟨(R u49 Z2597 49),Z6028,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z6818 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),Z4876,Z7852,(R u15 Z734 15)⟩,⟨(R u102 Z1900 102),Z5484,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,Z6168,Z2806,Z2806⟩,⟨Z3550,(R Z6988 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R Z7311 u88 88),(R u65 Z117 65)⟩,⟨Z1096,(R Z5053 u76 76),Z1096,Z1096⟩,⟨Z2186,(R (R Z5711 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u63 Z3019 63),Z6495,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z353,(R Z4308 u86 86),(R (R Z7511 u28 28) u88 88),Z353⟩,⟨Z1390,(R Z5176 u78 78),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5850,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,(R Z6700 u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),(R Z4791 u86 86),(R (R Z7673 u28 28) u44 44),(R u79 Z551 79)⟩,⟨(R Z1627 u28 28),(R Z5393 u86 86),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R Z2668 u36 36),Z6063,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3378,(R Z6879 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),Z4901,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1990,(R Z5516 u90 90),Z1990,Z1990⟩,⟨(R u127 Z2850 127),(R Z6279 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3596,(R Z7070 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3848,Z7360,Z194⟩,⟨(R Z1180 u88 88),(R (R Z5088 u78 78) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,Z5749,Z2230,Z2230⟩,⟨Z3068,(R Z6556 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R Z400 u88 88),(R Z4420 u90 90),(R Z7531 u88 88),(R Z400 u88 88)⟩,⟨Z1478,(R Z5320 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z5942,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z6729,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4814 u90 90),Z7696,(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5415 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6094,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3445,Z6921,Z3445,Z3445⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4940 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 Z2888 104),Z6316,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3644,(R Z7094 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,Z7131,(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),(R Z4964 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2133,(R (R Z5598 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R Z6399 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z258,Z3885,(R Z7432 u28 28),Z258⟩,⟨Z1259,(R Z5124 u78 78),Z1259,Z1259⟩,⟨Z2315,(R (R Z5779 u36 36) u100 100),Z2315,Z2315⟩,⟨(R Z3122 u128 128),(R Z6611 u44 44),(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨Z460,(R Z4739 u76 76),(R Z7564 u88 88),Z460⟩,⟨Z1508,(R Z5347 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2549 49),Z5999,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),(R Z6796 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z692,Z4855,(R Z7765 u110 110),Z692⟩,⟨(R Z1813 u100 100),Z5452,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u38 38),Z6140,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3521,Z6968,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7168 u110 110),(R u65 Z70 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5016 u36 36) u76 76) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2164,Z5661,Z2164,Z2164⟩,⟨Z2997,(R Z6464 u28 28),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z315 15),Z4048,(R Z7498 u88 88),(R u15 Z315 15)⟩,⟨(R Z1311 u28 28),(R (R (R Z5150 u36 36) u78 78) u100 100),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2361,Z5828,Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z6672,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4761 u78 78),(R (R Z7639 u28 28) u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5370 u86 86),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 Z2622 113),Z6039,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,Z6829,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),Z4885,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z5493,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6240 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3563,Z6999,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R Z7318 u88 88),(R u65 Z128 65)⟩,⟨Z1130,(R (R (R Z5074 u78 78) u86 86) u90 90),Z1130,Z1130⟩,⟨Z2203,(R (R Z5715 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u63 Z3031 63),(R Z6520 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z364,Z4364,(R (R Z7518 u88 88) u110 110),Z364⟩,⟨Z1427,(R Z5184 u78 78),Z1427,Z1427⟩,⟨(R (R Z2475 u40 40) u44 44),Z5859,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3203,Z6707,Z3203,Z3203⟩⟩,⟨⟨(R Z562 u76 76),(R Z4796 u86 86),(R (R Z7680 u28 28) u44 44),(R Z562 u76 76)⟩,⟨(R Z1631 u28 28),(R Z5399 u86 86),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6068,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3394,Z6883,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4906 u76 76) u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2004 104),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2860,Z6286,Z2860,Z2860⟩,⟨Z3616,(R Z7078 u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3860,(R Z7394 u110 110),(R u1 Z201 1)⟩,⟨Z1186,(R (R (R Z5092 u36 36) u78 78) u100 100),Z1186,Z1186⟩,⟨Z2240,(R (R Z5762 u36 36) u100 100),Z2240,Z2240⟩,⟨(R Z3093 u28 28),Z6562,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4513 u36 36) u100 100),(R (R Z7541 u44 44) u88 88),(R u1 Z414 1)⟩,⟨Z1482,(R Z5326 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z5960,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3239 63),Z6739,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4819 u90 90),(R Z7727 u110 110),(R u79 Z656 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5419 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6100,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3455,Z6935,Z3455,Z3455⟩⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4945 u76 76) u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2912,Z6343,Z2912,Z2912⟩,⟨Z3661,(R Z7109 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33037 ok33037)
