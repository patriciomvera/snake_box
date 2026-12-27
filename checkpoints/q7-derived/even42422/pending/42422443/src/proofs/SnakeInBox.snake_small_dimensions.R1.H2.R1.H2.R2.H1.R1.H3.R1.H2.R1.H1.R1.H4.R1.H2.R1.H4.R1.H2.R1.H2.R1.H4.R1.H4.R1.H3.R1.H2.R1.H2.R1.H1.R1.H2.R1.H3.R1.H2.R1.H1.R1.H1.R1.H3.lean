import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080971122617221136) (lf 8560280157574954451026) (lf 57349)) (node (lf 15637880999) (lf 9150449847353957941294) (lf 15637880999) (lf 15637880999)) (node (lf 64327135158341) (lf 1004413780195098684) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 114361558532116) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403029131) (lf 819734300642869264) (lf 10403029131) (lf 10403029131)) (node (lf 102266796662930) (lf 8855365002464456196160) (lf 102266796662930) (lf 102266796662930)) (node (lf 8389369947) (lf 1062972122370768988) (lf 8389369947) (lf 8389369947)) (node (lf 139104664527037) (lf 909828291207708714) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10134659219) (lf 105557411594264) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311925) (lf 1062972116733624328) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911015) (lf 990893082218823688) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 134154378182704) (lf 3522847) (lf 3522847))) (node (node (lf 14832279693) (lf 138546787024940) (lf 14832279693) (lf 14832279693)) (node (lf 14832771275) (lf 105015709876266) (lf 14832771275) (lf 14832771275)) (node (lf 8855513644349823500462) (lf 114358604922892) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473751) (lf 1098999267706437724) (lf 3473751) (lf 3473751)))) (node (node (node (lf 873778601320824964) (lf 105557411594275) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128654538793098) (lf 864791188308672564) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510599237829) (lf 1004418178778546244) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775554745) (lf 9002857866071852417044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731940491) (lf 9150368766067990708240) (lf 9731940491) (lf 9731940491)) (node (lf 11437260579116744491030) (lf 9298113889528636407886) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 23623073824) (lf 972854494452875272) (lf 23623073824) (lf 23623073824)) (node (lf 2056415) (lf 8707746001783609655338) (lf 2056415) (lf 2056415))) (node (node (lf 10182981059645083369476) (lf 1080959575597105176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581121) (lf 1004411577950584844) (lf 1581121) (lf 1581121)) (node (lf 16712081641) (lf 7748515291257270468616) (lf 16712081641) (lf 16712081641)) (node (lf 3244337) (lf 1044936280565940274) (lf 3244337) (lf 3244337))) (node (node (lf 10551816850932691550222) (lf 927847081589604396) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 990906280788394124) (lf 14966784048) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7852679251) (lf 7231970430594467725324) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 1044949475376562236) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221666949) (lf 107214597963828) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 1135020364117164084) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 1062958376529264710) (lf 1761367) (lf 1761367)) (node (lf 114248065300118170422165562) (lf 1044953870738718740) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 11745222795) (lf 8855256889685120040976) (lf 11745222795) (lf 11745222795)) (node (lf 16711622839) (lf 860264503768612872) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 8560036922513145774088) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 115461069619248) (lf 8657969217) (lf 8657969217))) (node (node (lf 963870385950048390) (lf 963875879145439256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 1004411578487455764) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 8707809033486695284744) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 1098981675520393276) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 1117010363385823276) (lf 1318945) (lf 1318945)) (node (lf 8191291231262545068174) (lf 134153237332016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528306159669) (lf 8707754992490189996044) (lf 66528306159669) (lf 66528306159669)) (node (lf 3252619) (lf 118761216049220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 1135024762163740707) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 8855364996966898057270) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564376788) (lf 127557309030504) (lf 14564376788) (lf 14564376788)) (node (lf 70926889558109) (lf 936856485773213734) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 114908697059469) (lf 8043735258429244735504) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001394393243) (lf 882810539452432392) (lf 138001394393243) (lf 138001394393243)) (node (lf 1941733) (lf 114358336487432) (lf 1941733) (lf 1941733)) (node (lf 3293453) (lf 118760409694256) (lf 3293453) (lf 3293453))) (node (node (lf 12550627475) (lf 864786790262095916) (lf 12550627475) (lf 12550627475)) (node (lf 7047012421) (lf 860290894061338662) (lf 7047012421) (lf 7047012421)) (node (lf 16980517101) (lf 972858892767887372) (lf 16980517101) (lf 16980517101)) (node (lf 3457353) (lf 118760813297738) (lf 3457353) (lf 3457353))) (node (node (lf 56628540203047) (lf 7084369475098456277038) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605092925651) (lf 108864470450246) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 7231889370199221420052) (lf 136905641205973) (lf 136905641205973)) (node (lf 3359103) (lf 8707908145663846449220) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 107214061027352) (lf 1099005866923688040) (lf 155659)) (node (lf 1908873) (lf 7896161322331974303790) (lf 1908873) (lf 1908873)) (node (lf 51132995510293) (lf 1004423675799896124) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 1044936278552674324) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 954842291477250064) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322962) (lf 8855392024062220468288) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14832853205) (lf 1099005865245966440) (lf 14832853205) (lf 14832853205)) (node (lf 1139548161054703804) (lf 1062950678538584106) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013723795) (lf 119852807585816) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472891) (lf 860278797688422412) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266164902) (lf 7231970428395444469768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260711) (lf 120960775323696) (lf 3260711) (lf 3260711))) (node (node (lf 990879889287708812) (lf 954863182198259756) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 15906611403) (lf 882810541734133802) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323242088) (lf 828760197366693900) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3375457) (lf 7305793462074738245692) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 116561319460908) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 1135007169977434164) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1044957722250641476) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641238745) (lf 8117450179329202356244) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1187981) (lf 864770297587728400) (lf 1187981) (lf 1187981)) (node (lf 135802102669491) (lf 8855419056655101018196) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 6272559592575707807752) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 1044949474168602666) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 116553870114840) (lf 1237015) (lf 1237015)) (node (lf 106115557171361) (lf 122610043158540) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742795) (lf 8707745983091911983112) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 9002893911361545863218) (lf 3326259) (lf 3326259))) (node (node (lf 1564833) (lf 1080969471201902636) (lf 1564833) (lf 1564833)) (node (lf 1062970472298741900) (lf 122608700391472) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7718199347) (lf 972880883000770572) (lf 7718199347) (lf 7718199347)) (node (lf 3309933) (lf 1098997068951617596) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764803079) (lf 136352529055796) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 1135023662652096564) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415315) (lf 1004418179181199434) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 8707908119275567382548) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 8043618164838932889616) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 860278797419986952) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 6936741458422261956616) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 129754720993328) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685140) (lf 1080977167783411736) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 5839118407) (lf 122610043224084) (lf 5839118407) (lf 5839118407)) (node (lf 68726792478765) (lf 1098997065461956616) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473729) (lf 945863686236028996) (lf 3473729) (lf 3473729))) (node (node (lf 4362346513) (lf 1135026961187029036) (lf 4362346513) (lf 4362346513)) (node (lf 16174948559) (lf 1004406082942500914) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 1044953870201847820) (lf 66528305913909) (lf 66528305913909)) (node (lf 3449251) (lf 972892981386952772) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1677860873) (lf 79167790186512) (lf 1677860873) (lf 1677860873)) (node (lf 62125695672337) (lf 8855401025763917086774) (lf 62125695672337) (lf 62125695672337)) (node (lf 51133398278219) (lf 122610043732050) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 9002956955159259398182) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 114909770817677) (lf 8855401004873196158992) (lf 114909770817677) (lf 114909770817677)) (node (lf 7010609527555859234970) (lf 909832137216704520) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 1044909887320358920) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 1098986069003108400) (lf 3522833) (lf 3522833))) (node (node (lf 14698373275) (lf 981880382318559276) (lf 14698373275) (lf 14698373275)) (node (lf 180326886850568) (lf 122609506500646) (lf 180326886850568) (lf 180326886850568)) (node (lf 7584211023) (lf 828755799320117260) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 127557308973160) (lf 3293515) (lf 3293515))) (node (node (lf 10847144912192639614982) (lf 9150404811357684154414) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133604958691475) (lf 14966980792) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863572) (lf 882786895388868628) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3506559) (lf 1044949476047650886) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 131954482479128) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 8855401021365870575662) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308438262509764628) (lf 1062972120223285308) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2039929) (lf 7305757411287486660628) (lf 2039929) (lf 2039929))) (node (node (lf 7453250302387237781643) (lf 1134986279256424464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 9150548936441364922432) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980353237) (lf 5460866824533992112136) (lf 16980353237) (lf 16980353237)) (node (lf 1056887) (lf 936852087995072554) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 95661001654296) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 122604942131212) (lf 532543) (lf 532543)) (node (lf 8121032805) (lf 7748479262460251439112) (lf 8121032805) (lf 8121032805)) (node (lf 3195179) (lf 1044956066809086000) (lf 3195179) (lf 3195179))) (node (node (lf 990895282853150860) (lf 1116992771199516716) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15906513093) (lf 1004418177033715754) (lf 15906513093) (lf 15906513093)) (node (lf 132507192107217) (lf 882806691430170636) (lf 132507192107217) (lf 132507192107217)) (node (lf 3490145) (lf 972885284268572732) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 138551552344108) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 1116994970222805044) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206549) (lf 1099000917779185732) (lf 134705007206549) (lf 134705007206549)) (node (lf 1121531563521933528) (lf 8560181044298291658772) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5301739535) (lf 1080943082922737680) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 9298140915524447191126) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 7231790284410349322248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 101167015542832) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 138546787024920) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 1062972117002059788) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 8707754990291166740488) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 9003056040948131495986) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 1080977167783411756) (lf 1564827) (lf 1564827)) (node (lf 114912858300615) (lf 13960208432) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662515) (lf 7305793435686459179020) (lf 16443662515) (lf 16443662515)) (node (lf 3441009) (lf 9003056046445689634876) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11208302727) (lf 1135014320695902262) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 1135039055815114804) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116164807) (lf 1044957722653294666) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 882796790993518630) (lf 16846250171) (lf 16846250171))) (node (node (lf 26939175854089) (lf 7600923328666862616592) (lf 26939175854089) (lf 26939175854089)) (node (lf 94905178124558541550665754) (lf 105012487651336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693637) (lf 8560054936911655288840) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 990895278289027120) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1135023662652096536) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1062972117538930708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314407980) (lf 8707908112678497615880) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178821) (lf 1062957276547874884) (lf 3178821) (lf 3178821))) (node (node (lf 1581217) (lf 819750793317351470) (lf 1581217) (lf 1581217)) (node (lf 1728595) (lf 1004423675128807474) (lf 1728595) (lf 1728595)) (node (lf 112434528969722038816768052) (lf 9003056020057410568204) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3187075) (lf 9002956971651933814852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 837748699420622864) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124835161333678096) (lf 9298239977124063477814) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 138003407855819) (lf 1099000918718709842) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 909820588183650346) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 936836693155233932) (lf 9298140877041540218896) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1548349) (lf 1004418174752014344) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 8707664918298619166728) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 1044943972181000240) (lf 3375385) (lf 3375385))) (node (node (lf 12684845197) (lf 100059182432300) (lf 12684845197) (lf 12684845197)) (node (lf 12175328513094792527882) (lf 1044940128051331110) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 936842190377009164) (lf 16175194343) (lf 16175194343)) (node (lf 3457359) (lf 1062964973129269330) (lf 3457359) (lf 3457359))) (node (node (lf 12282290311) (lf 8855274920576303972398) (lf 12282290311) (lf 12282290311)) (node (lf 8043744303020015894674) (lf 122610311954524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 990873288056373268) (lf 2023543) (lf 2023543)) (node (lf 79169333854224) (lf 8560280153176907939914) (lf 79169333854224) (lf 79169333854224))))) (node (node (node (node (lf 1204359) (lf 13086654508) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 9298140893534214635566) (lf 102816082649227) (lf 102816082649227)) (node (lf 119311307530389) (lf 909834889686761540) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693423836756623464) (lf 972880883537641492) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 9887652990688889487364) (lf 7084333429808762830864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460461703188) (lf 9150666030031676768320) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827035) (lf 6936606350433440595976) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 9002857878166480322602) (lf 974959) (lf 974959))) (node (node (lf 46730922074131) (lf 927837185984806936) (lf 46730922074131) (lf 46730922074131)) (node (lf 1581247) (lf 1004406080392364044) (lf 1581247) (lf 1581247)) (node (lf 16175145191) (lf 8707709954294892953608) (lf 16175145191) (lf 16175145191)) (node (lf 3359023) (lf 1099005860212703280) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 981886979388424236) (lf 221207) (lf 221207)) (node (lf 15906513037) (lf 1098983323848310826) (lf 15906513037) (lf 15906513037)) (node (lf 132507124990160) (lf 118759604977676) (lf 132507124990160) (lf 132507124990160)) (node (lf 3228003) (lf 9002893916859104002108) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10000375941) (lf 954858784151855150) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723149) (lf 1080969471201902644) (lf 59927477723149) (lf 59927477723149)) (node (lf 9003002018649834406036) (lf 1004418178912763974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121530463204868280) (lf 8117513229723985657876) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 9731956875) (lf 7084369458605781860368) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 9298239996915272777818) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 8707529810309797806088) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 107764488110128) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642899) (lf 954865381221548056) (lf 14429642899) (lf 14429642899)) (node (lf 1614019) (lf 105015709696020) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 1044949471886901256) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 118759873773628) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 1080980466318344236) (lf 1826967) (lf 1826967)) (node (lf 114912858267791) (lf 120959097602096) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 8560172032700990390284) (lf 16846315699) (lf 16846315699)) (node (lf 3539313) (lf 8117459212916736180292) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11208417415) (lf 1116999922857476160) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622125) (lf 7896071254737473241142) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061472918) (lf 14497218751) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 7231970444888118886438) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035244966473436872716) (lf 8855301925681393827856) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 103916399648923) (lf 105015709597704) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241477) (lf 846751500763267080) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 891820483057057840) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 1135039055815114776) (lf 1269907) (lf 1269907)) (node (lf 963883583311200390) (lf 122606686961702) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177963) (lf 828743704692031500) (lf 16175177963) (lf 16175177963)) (node (lf 3293509) (lf 990900782021443654) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 1080959575597154350) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 105015978426428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 7748380189865518874644) (lf 136905641320661) (lf 136905641320661)) (node (lf 3391869) (lf 1098997069488488516) (lf 3391869) (lf 3391869)))) (node (node (node (lf 5033287691) (lf 1116971880478343184) (lf 5033287691) (lf 5033287691)) (node (lf 92487031301390908245950482) (lf 9298023806540972556346) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029609626) (lf 129757339123820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180253) (lf 9002812842170206535722) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1812111379) (lf 95660598984728) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 1004423672310235144) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577798375) (lf 891813890416492552) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 14497218608) (lf 3522841) (lf 3522841))) (node (node (lf 14832378005) (lf 116553870114860) (lf 14832378005) (lf 14832378005)) (node (lf 13893197963) (lf 1098983323579875366) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 101164465389580) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 129756869099628) (lf 3277139) (lf 3277139))) (node (node (lf 1515687) (lf 7822284274044454305838) (lf 1515687) (lf 1515687)) (node (lf 1744981) (lf 129757338861676) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 846777894948012052) (lf 8121147447) (lf 8121147447)) (node (lf 819734301515366416) (lf 1099005866386817128) (lf 819734301515366416) (lf 819734301515366416)))))) (node (node (node (node (node (lf 90117) (lf 1116999919636250640) (lf 9003002015344788996178) (lf 90117)) (node (lf 15637733513) (lf 9298023799943902789678) (lf 15637733513) (lf 15637733513)) (node (lf 46734814781461) (lf 122609506680892) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 945857086750343188) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476770955) (lf 837748699420786704) (lf 11476770955) (lf 11476770955)) (node (lf 133053390700723) (lf 9150512907644345892928) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725718605909) (lf 1099000919389798492) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 118759605223466) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403094675) (lf 113254932512792) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311917) (lf 1098983321566609416) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781959) (lf 1044936277747367944) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 990907372917112880) (lf 3162407) (lf 3162407))) (node (node (lf 14832607381) (lf 837769590141796396) (lf 14832607381) (lf 14832607381)) (node (lf 15906513099) (lf 122607895920682) (lf 15906513099) (lf 15906513099)) (node (lf 1974385) (lf 118756651433996) (lf 1974385) (lf 1974385)) (node (lf 3490135) (lf 1062977067757174888) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 105557613084716) (lf 1089541) (lf 1089541)) (node (lf 128655344099466) (lf 954863182198259764) (lf 128655344099466) (lf 128655344099466)) (node (lf 134705007239381) (lf 122610043617348) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905775456473) (lf 7305793440084505690132) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1155211) (lf 9297942718657935556624) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578646) (lf 9298140911126400680014) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193522637176864) (lf 8559919828922833928200) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056383) (lf 9002893906963499352106) (lf 2056383) (lf 2056383))) (node (node (lf 14295408787) (lf 1116988373152940056) (lf 14295408787) (lf 14295408787)) (node (lf 11806492703664705601568) (lf 909832137485139980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1117024664621465828) (lf 972885280778911752) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326257) (lf 1062950679075455026) (lf 3326257) (lf 3326257))) (node (node (lf 1319067) (lf 954868679756480556) (lf 1319067) (lf 1319067)) (node (lf 1062963874826322060) (lf 105015977410608) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7852679219) (lf 7305757406889440149516) (lf 7852679219) (lf 7852679219)) (node (lf 3178861) (lf 8560235109484052758588) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1613957) (lf 107214866432052) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 981901273039798324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1540295949585891350) (lf 1062972120894373958) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16980599027) (lf 1062968269248233492) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 9150404794865009737744) (lf 13892706443) (lf 13892706443)) (node (lf 16711688377) (lf 1004379691844468744) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 8707610875103090622472) (lf 1990851) (lf 1990851)) (node (lf 1056833) (lf 14497022000) (lf 1056833) (lf 1056833))) (node (node (lf 13745439023113) (lf 1080969471201902616) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953940565910645915652) (lf 1004413777510744084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9224444023324234301610) (lf 9002956938666584981512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 891820490707484740) (lf 3375425) (lf 3375425))) (node (node (lf 2214797329) (lf 1135024762163740716) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092566125297806) (lf 134155384815664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329415221) (lf 9002902897670079692812) (lf 68727329415221) (lf 68727329415221)) (node (lf 3375481) (lf 1044949475913433156) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13745036271623) (lf 1117012562409111587) (lf 13745036271623) (lf 13745036271623)) (node (lf 62125695688721) (lf 8855392018564662329398) (lf 62125695688721) (lf 62125695688721)) (node (lf 136354006221012) (lf 127558315802728) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727329366109) (lf 7748515307749944885286) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 114908697059465) (lf 8855391997673941401616) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816351084699) (lf 1004410478170505224) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 945830694041813000) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 990899676335603760) (lf 3326221) (lf 3326221))) (node (node (lf 14698111123) (lf 927837185984806956) (lf 14698111123) (lf 14698111123)) (node (lf 4765294601) (lf 1004410480183771174) (lf 4765294601) (lf 4765294601)) (node (lf 16980484325) (lf 8559955859918876213260) (lf 16980484325) (lf 16980484325)) (node (lf 3162443) (lf 1044946176573243466) (lf 3162443) (lf 3162443))) (node (node (lf 56628540137479) (lf 7822239238048180518958) (lf 56628540137479) (lf 56628540137479)) (node (lf 118211795902611) (lf 122608835559494) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 8560054943508725055508) (lf 139104664461525) (lf 139104664461525)) (node (lf 3383707) (lf 9003056050843736145988) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 107215269134360) (lf 1099008065946943596) (lf 286739)) (node (lf 15637880969) (lf 8855392014166615818286) (lf 15637880969) (lf 15637880969)) (node (lf 64327672045589) (lf 1044940129527726140) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 1062950677062189076) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476885643) (lf 963849490866208784) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 9150539929242110165056) (lf 33538661834773) (lf 33538661834773)) (node (lf 16980353243) (lf 1099005867393450088) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054572732) (lf 1098979475557613610) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 131948911886360) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 1004393985764278284) (lf 16980091067) (lf 16980091067)) (node (lf 1908841) (lf 7305757404690416893960) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 127557845188656) (lf 3309863) (lf 3309863))) (node (node (lf 990895282853200020) (lf 963870381587218476) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14832722061) (lf 1004410480452206634) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323242032) (lf 8560090967907697573900) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3408225) (lf 7453367414664683094076) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 117660831105068) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 864793387331960884) (lf 59926672416811) (lf 59926672416811)) (node (lf 134704738771093) (lf 1062957277017636932) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641238713) (lf 8560172037099036901396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1155205) (lf 927820693310439440) (lf 1155205) (lf 1155205)) (node (lf 101717107859607) (lf 9298140914424935563348) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 666607514862911496) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1098997067743658026) (lf 1958111) (lf 1958111))) (node (node (lf 1677910035) (lf 119852807651352) (lf 1677910035) (lf 1677910035)) (node (lf 869299194305118368) (lf 1004423672578670604) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315742763) (lf 9002893888271801679880) (lf 7315742763) (lf 7315742763)) (node (lf 3375413) (lf 1062963873214988338) (lf 3375413) (lf 3375413))) (node (node (lf 1826977) (lf 1116998268757737516) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 108864469516336) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 8560136003903971360780) (lf 16577896691) (lf 16577896691)) (node (lf 3342701) (lf 8560280145480326545468) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4765048839) (lf 878307492667850806) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 1117012562409111604) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 122610043666506) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 9003056024455457079316) (lf 16846315739) (lf 16846315739))) (node (node (lf 7600842263877932630150) (lf 8855274904083629555728) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67624059232307) (lf 1004393985495842824) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852597349) (lf 7231889363602151653384) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 134152767569968) (lf 3219847) (lf 3219847))) (node (node (lf 1261021641035644936) (lf 981901273039798296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 6912860231) (lf 1004423673115541524) (lf 6912860231) (lf 6912860231)) (node (lf 68727060930605) (lf 8560280116893024223240) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 118760410644548) (lf 3506497) (lf 3506497))) (node (node (lf 270353) (lf 1117024657037197356) (lf 270353) (lf 270353)) (node (lf 14027448465) (lf 882810542271004722) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 1062968268711362572) (lf 68727329169461) (lf 68727329169461)) (node (lf 3473785) (lf 8117513256112264724548) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9739988966106397196292) (lf 783705503086870544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62126769446929) (lf 8855419040162426601526) (lf 62126769446929) (lf 62126769446929)) (node (lf 50033349713947) (lf 1004423677276291154) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419772) (lf 101166478655530) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 114909770817673) (lf 9150548910053085855760) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227824150620029082) (lf 1004413776705437704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449944167) (lf 1062924286098276360) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 114362497417264) (lf 3277077) (lf 3277077))) (node (node (lf 10403094669) (lf 1080959575597105196) (lf 10403094669) (lf 10403094669)) (node (lf 180326886834184) (lf 1004418176765280294) (lf 180326886834184) (lf 180326886834184)) (node (lf 7584210991) (lf 6936741460621285212172) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 129756332228716) (lf 3342667) (lf 3342667))) (node (node (lf 12282355879) (lf 9297978763947629002798) (lf 12282355879) (lf 12282355879)) (node (lf 133605361377491) (lf 122609640865874) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498644) (lf 891794094777827348) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3539327) (lf 1044953874094161990) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 107214061027372) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 9150548926545760272430) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237843) (lf 1099000917242314812) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872528070710259515496) (lf 7453331363877431509012) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1155085) (lf 783705503489703952) (lf 1155085) (lf 1155085)) (node (lf 1387141674136125460) (lf 8855419045659984740416) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1810645) (lf 6272523563778688778248) (lf 1810645) (lf 1810645)) (node (lf 1056879) (lf 972880885014036522) (lf 1056879) (lf 1056879))) (node (node (lf 7748434236364146507923) (lf 819750793317302296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516155) (lf 105015709630476) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 972880882732335112) (lf 8121098345) (lf 8121098345)) (node (lf 3309867) (lf 1062970465587003440) (lf 3309867) (lf 3309867))) (node (node (lf 270363) (lf 1135007169977434156) (lf 270363) (lf 270363)) (node (lf 14027366541) (lf 122610043404330) (lf 14027366541) (lf 14027366541)) (node (lf 132507192074449) (lf 891813890684928012) (lf 132507192074449) (lf 132507192074449)) (node (lf 3514795) (lf 8117450201319434911804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 878301994572759086) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350157) (lf 1135009369000722484) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704470204565) (lf 909835989198389318) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521933496) (lf 9002920916466635718676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301723147) (lf 1116971880478572560) (lf 5301723147) (lf 5301723147)) (node (lf 7010591510958326464662) (lf 9150666042126304673878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 7305577260705321746440) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 882803388063301680) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838659603) (lf 864791188308672536) (lf 5838659603) (lf 5838659603)) (node (lf 581699) (lf 1099000914021089292) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 8560199052099731406856) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 882808893406216252) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 1135020364117164076) (lf 1826971) (lf 1826971)) (node (lf 131405666967755) (lf 14966980656) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880275) (lf 936856484028383244) (lf 16577880275) (lf 16577880275)) (node (lf 3457393) (lf 936857587298123844) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355786375) (lf 981891933633462330) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 1135043453861691444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211661586583) (lf 1062972121162809418) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 1044926379994775590) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175837705) (lf 7822284257551779889168) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124558541550600218) (lf 122604673695752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 8707628889501600137224) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 1044938474622779440) (lf 3318163) (lf 3318163))) (node (node (lf 3959644171) (lf 1080981565829988376) (lf 3959644171) (lf 3959644171)) (node (lf 127008023109831) (lf 1099000914557960212) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590572) (lf 9003056017858387312648) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195205) (lf 1098986073566904388) (lf 3195205) (lf 3195205))) (node (node (lf 12953329809) (lf 837765192095268910) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 1044940128856637490) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676543674628493180980) (lf 828753600833699860) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3219847) (lf 990910678431400004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 864770297587499024) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 7822284280641524072506) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 122610312216668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 118758664699946) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 936836693155233928) (lf 9150666003643397701648) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222026805) (lf 118760074706952) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986798631) (lf 9002812823478508863496) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 1098987168514752560) (lf 3424537) (lf 3424537))) (node (node (lf 14832607387) (lf 102258474123308) (lf 14832607387) (lf 14832607387)) (node (lf 12175328519691862294538) (lf 1044957720237375526) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 972870987395973132) (lf 16175194319) (lf 16175194319)) (node (lf 3490127) (lf 1098993770148298834) (lf 3490127) (lf 3490127))) (node (node (lf 15503646887) (lf 9150422825756193669166) (lf 15503646887) (lf 15503646887)) (node (lf 8929188018558074372242) (lf 127556168122472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147507) (lf 1044916484390125588) (lf 8121147507) (lf 8121147507)) (node (lf 107212047745040) (lf 127557846040680) (lf 107212047745040) (lf 107212047745040))))) (node (node (node (node (lf 1204363) (lf 100059182366755) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 9150666020136072118318) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330785941) (lf 1004413780731969604) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756607080) (lf 8117414150532183326740) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1206988890464952330) (lf 7822203192758487072784) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1387172460931489812) (lf 9298239982621621616704) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 1827031) (lf 7231754255613330292744) (lf 1827031) (lf 1827031)) (node (lf 14093889000144529899582) (lf 7305793452179133595690) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 29138736029701) (lf 954858784151683096) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564859) (lf 882810539720867852) (lf 1564859) (lf 1564859)) (node (lf 16712016103) (lf 9002857859474782650376) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 1099008059235991600) (lf 3506479) (lf 3506479))) (node (node (lf 221199) (lf 1080966172666970156) (lf 221199) (lf 221199)) (node (lf 15906611397) (lf 1099000916034355242) (lf 15906611397) (lf 15906611397)) (node (lf 132507124957392) (lf 1044936278015803404) (lf 132507124957392) (lf 132507124957392)) (node (lf 3260771) (lf 8560181066288524214332) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1155205) (lf 1080971124630487086) (lf 1155205) (lf 1155205)) (node (lf 11068532865973856059404) (lf 1116998268757737524) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9002984002601856041108) (lf 122610043633734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389615707) (lf 8560235087493820203028) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956871) (lf 7600878292670588829712) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 9298276037806919712880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 9002677715489687502856) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 108863999754288) (lf 1056889) (lf 1056889))) (node (node (lf 12282159239) (lf 1080966172666970136) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 122607895740436) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1062963870396416008) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 990895284463304764) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 1117009263874179116) (lf 1564815) (lf 1564815)) (node (lf 131405666967695) (lf 127556167467056) (lf 131405666967695) (lf 131405666967695)) (node (lf 16309182643) (lf 8707745985290935238668) (lf 16309182643) (lf 16309182643)) (node (lf 3178869) (lf 8707755023276515573828) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13355901063) (lf 1080980466318344227) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365777) (lf 8855301946572114755638) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798001593970114710) (lf 14967046352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084829) (lf 8117414160427787976742) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10035244966473436872712) (lf 9150449830861283524624) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 138001394393267) (lf 122607895642120) (lf 138001394393267) (lf 138001394393267)) (node (lf 1908965) (lf 882780298319101960) (lf 1908965) (lf 1908965)) (node (lf 3178765) (lf 909834881834975280) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 95661001654316) (lf 1269899) (lf 1269899)) (node (lf 1035941177349128326) (lf 860285396503117862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484331) (lf 6936642381429482881036) (lf 16980484331) (lf 16980484331)) (node (lf 3342661) (lf 1044943977549987910) (lf 3342661) (lf 3342661))) (node (node (lf 1876101) (lf 1116988373152989230) (lf 1876101) (lf 1876101)) (node (lf 102158438002440724053245970) (lf 122608164470844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 9002758786880050085908) (lf 139104664576213) (lf 139104664576213)) (node (lf 3416479) (lf 8560280149878373056580) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033385995) (lf 1134986279256260624) (lf 5033385995) (lf 5033385995)) (node (lf 92487031319405306755432466) (lf 8855392020763685584954) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 134155385634932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180221) (lf 846777896424407082) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3422724115) (lf 3490021400) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860085) (lf 1044940126038065160) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257863) (lf 909828288926007304) (lf 15638257863) (lf 15638257863)) (node (lf 3244315) (lf 120960238452784) (lf 3244315) (lf 3244315))) (node (node (lf 12684894349) (lf 117653515960364) (lf 12684894349) (lf 12684894349)) (node (lf 14698504331) (lf 1099000915765919782) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 846753699786522636) (lf 16040911055) (lf 16040911055)) (node (lf 3424597) (lf 134154915610740) (lf 3424597) (lf 3424597))) (node (node (lf 1368201) (lf 7896071250339426730030) (lf 1368201) (lf 1368201)) (node (lf 51132995625029) (lf 134155385372788) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 882806691967041556) (lf 7986667575) (lf 7986667575)) (node (lf 878301992559493136) (lf 990910679370924114) (lf 878301992559493136) (lf 878301992559493136)))))) (node (node (node (node (node (lf 286725) (lf 1135014318145765392) (lf 9003056058540317540434) (lf 286725)) (node (lf 1515657) (lf 7822347324439237607470) (lf 1515657) (lf 1515657)) (node (lf 64327135158293) (lf 1004418178241675324) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 118759605043220) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624254603) (lf 864770297587662864) (lf 13624254603) (lf 13624254603)) (node (lf 133053122240658) (lf 7896161332227578953792) (lf 133053122240658) (lf 133053122240658)) (node (lf 8389369941) (lf 1062977068226936936) (lf 8389369941) (lf 8389369941)) (node (lf 139104127525053) (lf 990893084500525098) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12013707411) (lf 116553870049304) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810925) (lf 1099000913752653832) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781927) (lf 1062950676256882696) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 1044950569250865200) (lf 3211559) (lf 3211559))) (node (node (lf 14832607373) (lf 864791188308672556) (lf 14832607373) (lf 14832607373)) (node (lf 14027415693) (lf 860290894329774122) (lf 14027415693) (lf 14027415693)) (node (lf 62129722695729) (lf 1044912086343614476) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359067) (lf 1099005864776204392) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 107215269134380) (lf 872488965) (lf 872488965)) (node (lf 1053944579064422538) (lf 1080963973643681844) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510599237781) (lf 1004423676336767044) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905775456441) (lf 7748515297854340235284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731940485) (lf 819734300642934800) (lf 9731940485) (lf 9731940485)) (node (lf 11437512784544503480342) (lf 9298239990318203011150) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 193522637176864) (lf 8707493781512778776584) (lf 193522637176864) (lf 193522637176864)) (node (lf 2023663) (lf 8560181056392919564330) (lf 2023663) (lf 2023663))) (node (node (lf 14295408773) (lf 1135002771930857496) (lf 14295408773) (lf 14295408773)) (node (lf 96718788228421268288176160) (lf 1004413776973873164) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925227) (lf 8117450172732132589576) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 1098979476094484530) (lf 3162419) (lf 3162419))) (node (node (lf 1319063) (lf 963875879145439276) (lf 1319063) (lf 1319063)) (node (lf 1062970472298791052) (lf 122608163455024) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7986896947) (lf 7453331359479384997900) (lf 7986896947) (lf 7986896947)) (node (lf 3195245) (lf 9002956967253887303740) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1105927) (lf 113254932578339) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 1080980466318344244) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1540295949585793046) (lf 1099000917913403462) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16980599019) (lf 1098997066267262996) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 9297978747454954586128) (lf 11745222791) (lf 11745222791)) (node (lf 136352328261814) (lf 860268901815189512) (lf 136352328261814) (lf 136352328261814)) (node (lf 1089999768121016514) (lf 765686706665242632) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3162371) (lf 120958627840048) (lf 3162371) (lf 3162371))) (node (node (lf 18143619751945) (lf 1116998268757737496) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276495052932) (lf 122609506353172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 1044953869933412360) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 909834889216999492) (lf 3408193) (lf 3408193))) (node (node (lf 4362346521) (lf 1080983764853276716) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092566125265038) (lf 105015709941810) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 1044949472155336716) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408249) (lf 1062963874422947908) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1140924423) (lf 1135026961187029027) (lf 1140924423) (lf 1140924423)) (node (lf 35737416605713) (lf 9150539923744552026166) (lf 35737416605713) (lf 35737416605713)) (node (lf 16644776150) (lf 129757339058284) (lf 16644776150) (lf 16644776150)) (node (lf 68727329366077) (lf 8707745999584586399782) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88520417976457) (lf 9150539902853831098384) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001260109995) (lf 891817738707189768) (lf 138001260109995) (lf 138001260109995)) (node (lf 2007269) (lf 118756382998536) (lf 2007269) (lf 2007269)) (node (lf 3457297) (lf 1044942872669356080) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 954858784151683116) (lf 12550627467) (lf 12550627467)) (node (lf 7047012361) (lf 1004411579695415334) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399416036) (lf 9002677717688710758412) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3244363) (lf 1062960575082758218) (lf 3244363) (lf 3244363))) (node (node (lf 10847144912193109418018) (lf 8043600166933097791534) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 133605361361107) (lf 122609103994954) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 101165002260500) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3408255) (lf 9003074065242245660740) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911812632) (lf 9003056064037875679324) (lf 77978150488493595035746308)) (node (lf 127555698213000) (lf 9150539919346505515054) (lf 127555698213000) (lf 127555698213000)) (node (lf 64327135043605) (lf 1044957721713770556) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1098979474081218580) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 1080943082922672144) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 9298113881832055013440) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810651) (lf 1099008064269221996) (lf 1810651) (lf 1810651)) (node (lf 1139548160517701820) (lf 7231970447087142141994) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013756563) (lf 136347495268376) (lf 12013756563) (lf 12013756563)) (node (lf 16980123837) (lf 860280996711710732) (lf 16980123837) (lf 16980123837)) (node (lf 7584161895) (lf 7453331357280361742344) (lf 7584161895) (lf 7584161895)) (node (lf 3326247) (lf 129756868476976) (lf 3326247) (lf 3326247))) (node (node (lf 990895282853200012) (lf 981884780365135916) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15906463885) (lf 891817740988891178) (lf 15906463885) (lf 15906463885)) (node (lf 13577380161132323209264) (lf 8707664920497642422284) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3440993) (lf 936856487249608764) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 131954482479148) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898317) (lf 954865381221548084) (lf 33538124898317) (lf 33538124898317)) (node (lf 134705007206597) (lf 1062972120760156228) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641107641) (lf 8707745989688981749780) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1140973579) (lf 954842291477315600) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669479) (lf 9150666041026793046100) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 828743704423596040) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 8707908131370195288106) (lf 1958079) (lf 1958079))) (node (node (lf 1677910023) (lf 131948911951896) (lf 1677910023) (lf 1677910023)) (node (lf 106115624304800) (lf 1044940126306500620) (lf 106115624304800) (lf 106115624304800)) (node (lf 8255266891) (lf 936857583271591944) (lf 8255266891) (lf 8255266891)) (node (lf 3391797) (lf 1044953872751984690) (lf 3391797) (lf 3391797))) (node (node (lf 1269911) (lf 1135012667535654956) (lf 1269911) (lf 1269911)) (node (lf 1504262753983479822) (lf 111063492804656) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846332147) (lf 8707709956493916209164) (lf 16846332147) (lf 16846332147)) (node (lf 3285391) (lf 9003002003250161090620) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 981891933365026870) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 1135026961187029044) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 1004423676739420234) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315707) (lf 9003074038853966594068) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 9150422809263519252496) (lf 1187857) (lf 1187857)) (node (lf 67623924949019) (lf 860280996443275272) (lf 67623924949019) (lf 67623924949019)) (node (lf 7047258181) (lf 7305676339897124077576) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 882808885621522480) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527685128) (lf 1080980466318344216) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 5302181895) (lf 1044940126843371540) (lf 5302181895) (lf 5302181895)) (node (lf 13429788193594314408036) (lf 8707854069482969071624) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 990899682509815876) (lf 3522881) (lf 3522881))) (node (node (lf 532513) (lf 1135039055815114796) (lf 532513) (lf 532513)) (node (lf 16174948497) (lf 1004410480989077554) (lf 16174948497) (lf 16174948497)) (node (lf 112434676557187077582389332) (lf 1098997065730392076) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3506553) (lf 8560235113882099269700) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9731907719) (lf 79168327057424) (lf 9731907719) (lf 9731907719)) (node (lf 11215908654132681342992) (lf 9150566945342316298294) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 67626072629275) (lf 1044957723190165586) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 846770192460939306) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720655664502898824) (lf 8855419019271705673744) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227824150619963546) (lf 114362028195848) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986815079) (lf 1098953083654111240) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 118760543928368) (lf 3293461) (lf 3293461))) (node (node (lf 12684845205) (lf 1116988373152940076) (lf 12684845205) (lf 12684845205)) (node (lf 1663051) (lf 122610043371558) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7231889365801174908940) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 134154378739828) (lf 3359055) (lf 3359055))) (node (node (lf 11745419399) (lf 7084387489496965791790) (lf 11745419399) (lf 11745419399)) (node (lf 133605092909203) (lf 14497079480) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980628) (lf 945837291111579668) (lf 1135041812513980628) (lf 1135041812513980628)) (node (lf 107212047581200) (lf 8560280150977884684358) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 1597573) (lf 3490021411) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 8855419035764380090414) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 891820491177246788) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693423836756623476) (lf 936852086518677524) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 9887652990688889487364) (lf 6715398548333900709904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460931489842) (lf 9150566950839874437184) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 16980353237) (lf 630578717843881992) (lf 16980353237) (lf 16980353237)) (node (lf 1007735) (lf 8117414162626811232298) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 837765192095219736) (lf 1220629) (lf 1220629)) (node (lf 516151) (lf 122607895674892) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 8117414143935113560072) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 1098999263142838320) (lf 3326251) (lf 3326251))) (node (node (lf 270359) (lf 864793387331960876) (lf 270359) (lf 270359)) (node (lf 15906611409) (lf 1044940128319766570) (lf 15906611409) (lf 15906611409)) (node (lf 132507057856721) (lf 909828289194442764) (lf 132507057856721) (lf 132507057856721)) (node (lf 3539297) (lf 8560172059089269456956) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122437) (lf 878307492130979886) (lf 1122437) (lf 1122437)) (node (lf 59927477755949) (lf 927847081589604404) (lf 59927477755949) (lf 59927477755949)) (node (lf 9003002018649834406084) (lf 114362498408518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 1098992668220751892) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5301723143) (lf 1134986279256490000) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 9298239994716249522262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 7748299118475156291592) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 1044932977064558640) (lf 1056893) (lf 1056893))) (node (node (lf 5838921751) (lf 954863182198259736) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 860278798225293332) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 8707773004689676255240) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 891816092660973628) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 963886874261880876) (lf 1237135) (lf 1237135)) (node (lf 114912858300559) (lf 122609640030256) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577880243) (lf 7748515293456293724172) (lf 16577880243) (lf 16577880243)) (node (lf 3482023) (lf 7748524331441874059332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 963877535526600768) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 8855274924974350483510) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571270) (lf 1099000918181838922) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 882806693175001126) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26940249612297) (lf 7896071233846752313360) (lf 26940249612297) (lf 26940249612297)) (node (lf 94905178124557991190806554) (lf 860285394489851912) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906709733) (lf 801715503818473480) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 1062952873400696880) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 1117012562409111576) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 860280998456541222) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314358828) (lf 9003074032256896827400) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227973) (lf 114362498351174) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 864786790262145070) (lf 319523) (lf 319523)) (node (lf 63228026200147) (lf 1044957721042681906) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187076642734132) (lf 6936723450620822208532) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3244411) (lf 1044953873959944260) (lf 3244411) (lf 3244411)))) (node (node (node (lf 2885787659) (lf 954842291477086224) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 8043645209526441345082) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 127557845901416) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 1044928579018031146) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 936836693155217544) (lf 9298239956233342550032) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35738222026797) (lf 122610043125768) (lf 35738222026797) (lf 35738222026797)) (node (lf 6912794663) (lf 846777894142705672) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 1044946171204288560) (lf 3473689) (lf 3473689))) (node (node (lf 10805747853) (lf 105557411659820) (lf 10805747853) (lf 10805747853)) (node (lf 14698537163) (lf 1062954526560845862) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 8560054939110678544396) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 120960776077404) (lf 3162451) (lf 3162451))) (node (node (lf 100617059360903) (lf 9297996778346138517550) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206032956583854226) (lf 127558315606120) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147495) (lf 1098959680723877908) (lf 8121147495) (lf 8121147495)) (node (lf 878297594512916496) (lf 129756869296236) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1597579) (lf 100060054863916) (lf 1597579) (lf 1597579)) (node (lf 102266259726474) (lf 9298239972726016966702) (lf 102266259726474) (lf 102266259726474)) (node (lf 134704470319301) (lf 122609506746436) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554793) (lf 8560136008302017871892) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1206988890263601156) (lf 8043564121643404345360) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1499191) (lf 9298276011418640646208) (lf 1499191) (lf 1499191)) (node (lf 1827023) (lf 7305541231908302716936) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 936856486041649194) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 963865983540641816) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564855) (lf 1004410478438940684) (lf 1564855) (lf 1564855)) (node (lf 16175145189) (lf 7305793433487435923464) (lf 16175145189) (lf 16175145189)) (node (lf 3178801) (lf 114361558777906) (lf 3178801) (lf 3178801))) (node (node (lf 188431) (lf 1116994970222805036) (lf 188431) (lf 188431)) (node (lf 15906414733) (lf 105015306240048) (lf 15906414733) (lf 15906414733)) (node (lf 132506990739664) (lf 1062950676525318156) (lf 132506990739664) (lf 132506990739664)) (node (lf 3309923) (lf 8707755018878469062716) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221601413) (lf 1116999921649516590) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1135012667535654964) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1004423676470984774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 9002956945263654748180) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 7822239221555506102288) (lf 11745239183) (lf 11745239183)) (node (lf 12953526455) (lf 14967046207) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 747672308155727880) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 111063023042608) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429642887) (lf 927847081589604376) (lf 14429642887) (lf 14429642887)) (node (lf 1663171) (lf 882810540257738772) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 1098992667415445512) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 1044938479991849020) (lf 3440955) (lf 3440955))) (node (node (lf 1826959) (lf 1135023662652096556) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 127558314950704) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 9002893890470824935436) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277173) (lf 9002902928456405270596) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13356032135) (lf 1135023662652096547) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688749) (lf 9150449851752004452406) (lf 62125695688749) (lf 62125695688749)) (node (lf 136903762043093) (lf 120960239263836) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727732019293) (lf 8560136018197622521894) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10035244966473436856328) (lf 9298023783451228373008) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 103916399583387) (lf 860290892048072712) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443613413) (lf 891787497708060680) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 114362363183152) (lf 3195149) (lf 3195149))) (node (node (lf 1532059) (lf 819750793317302316) (lf 1532059) (lf 1532059)) (node (lf 1035945575395639430) (lf 105015709843494) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091621) (lf 7231790286609372577804) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 1062958376059502662) (lf 3162439) (lf 3162439))) (node (node (lf 1867908) (lf 1135002771930906670) (lf 1867908) (lf 1867908)) (node (lf 102158438020455122562727954) (lf 107764958822468) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 828755799856988180) (lf 139104933028069) (lf 139104933028069)) (node (lf 3473789) (lf 8707854102468317904964) (lf 3473789) (lf 3473789)))) (node (node (node (lf 5033517067) (lf 783705503087034384) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 9150666026733141884986) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 1044956072647655516) (lf 1810525) (lf 1810525)) (node (lf 139105067049149) (lf 882806693443436586) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570207763) (lf 100059182366744) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860077) (lf 1044957718224109576) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257831) (lf 114361558433800) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 127557308317744) (lf 3359007) (lf 3359007))) (node (node (lf 14832607393) (lf 131948911951916) (lf 14832607393) (lf 14832607393)) (node (lf 8634058124478159274122) (lf 105014769352746) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 882782497342357516) (lf 16040911023) (lf 16040911023)) (node (lf 3359063) (lf 1044956072177893468) (lf 3359063) (lf 3359063))) (node (node (lf 1908903) (lf 8043645202929371578414) (lf 1908903) (lf 1908903)) (node (lf 64327672045651) (lf 882810542942093372) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 891813891221798932) (lf 16712130803) (lf 16712130803)) (node (lf 878304191582781456) (lf 1062968273408983122) (lf 878304191582781456) (lf 878304191582781456)))))) (node (node (node (node (node (lf 548869) (lf 13086588952) (lf 1098999269853921372) (lf 548869)) (node (lf 1908921) (lf 9150512897748741242926) (lf 1908921) (lf 1908921)) (node (lf 64327672045637) (lf 122610043551804) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 990893083024130068) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 927820693310373904) (lf 11476787339) (lf 11476787339)) (node (lf 133053390676114) (lf 8043735284817523802176) (lf 133053390676114) (lf 133053390676114)) (node (lf 14832853205) (lf 1062977070374420584) (lf 14832853205) (lf 14832853205)) (node (lf 1139548161054703836) (lf 1044936280029069354) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161191059) (lf 117653515894808) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 1004384090159480844) (lf 12953559227) (lf 12953559227)) (node (lf 15503777959) (lf 1098979473275912200) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 1098993765584617520) (lf 3227943) (lf 3227943))) (node (node (lf 846764701211852940) (lf 927841584031383596) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15906463941) (lf 1004406082405629994) (lf 15906463941) (lf 15906463941)) (node (lf 70926084186161) (lf 1062926485121531916) (lf 70926084186161) (lf 70926084186161)) (node (lf 3318163) (lf 1099008063799459948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 113262784528428) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 1116992771199516724) (lf 33538393350187) (lf 33538393350187)) (node (lf 134704738771141) (lf 1044942878508122180) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775325369) (lf 972885281584218132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731940485) (lf 837748699420852240) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957911) (lf 8855401042256591503444) (lf 101717107957911) (lf 101717107957911)) (node (lf 23623368736) (lf 9002641686692668473352) (lf 23623368736) (lf 23623368736)) (node (lf 2023647) (lf 118761215836202) (lf 2023647) (lf 2023647))) (node (node (lf 116558232961156) (lf 105557411659800) (lf 116558232961156) (lf 116558232961156)) (node (lf 11806492703664705503264) (lf 1004418175020449804) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 8255283307) (lf 8560172030501967134728) (lf 8255283307) (lf 8255283307)) (node (lf 3195187) (lf 8707746006181656166450) (lf 3195187) (lf 3195187))) (node (node (lf 1319055) (lf 981890277923356716) (lf 1319055) (lf 1319055)) (node (lf 1062970471896088716) (lf 107764957872176) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8255332403) (lf 936852085981806604) (lf 8255332403) (lf 8255332403)) (node (lf 3244397) (lf 1044953873423073340) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617319431) (lf 131954482479156) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943849737030778894) (lf 1117009263874179124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748167) (lf 122609506795594) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 9003001981259928535060) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 7822257235954015617040) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 1004384089891045384) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 828755799051681800) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 127555697705008) (lf 3187075) (lf 3187075))) (node (node (lf 10330320810210796666888) (lf 1135012667535654936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1630279) (lf 1004418175557320724) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 1062968268442927112) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 114362364133444) (lf 3440961) (lf 3440961))) (node (node (lf 270361) (lf 1117012562409111596) (lf 270361) (lf 270361)) (node (lf 8781650092016033906830) (lf 122607895986226) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 9002956940865608237068) (lf 68727597867061) (lf 68727597867061)) (node (lf 3424633) (lf 1098992671441977412) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1677795335) (lf 1117024662070427760) (lf 1677795335) (lf 1677795335)) (node (lf 62126769446957) (lf 9298113876334496874550) (lf 62126769446957) (lf 62126769446957)) (node (lf 16644776148) (lf 134155385569396) (lf 16644776148) (lf 16644776148)) (node (lf 68727329235005) (lf 9002893904764476096550) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 114908697043081) (lf 9298113855443775946768) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001260109979) (lf 1004411577682149384) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876165) (lf 990866690986606600) (lf 1876165) (lf 1876165)) (node (lf 3490065) (lf 1062957271447273520) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 963865983540641836) (lf 14698111115) (lf 14698111115)) (node (lf 7046995977) (lf 1004413778718703654) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 765688905688498188) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 14497218744) (lf 3260747) (lf 3260747))) (node (node (lf 10847144907794593103878) (lf 8855256906177794457646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410819158163) (lf 13960208568) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863588) (lf 846758097833033748) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3441023) (lf 118761216065606) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1106053) (lf 131948912074776) (lf 9003074085033454960744) (lf 1106053)) (node (lf 1400875) (lf 9298113871936450363438) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 1062954528037240892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9150697582724241866934) (lf 7231970434992514236436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624500363) (lf 1116971880478507024) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 8855401031261475225664) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353243) (lf 1099008066416705644) (lf 16980353243) (lf 16980353243)) (node (lf 1139544861982818492) (lf 7305757423382114566186) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 14161240211) (lf 138546786959384) (lf 14161240211) (lf 14161240211)) (node (lf 138551351550138) (lf 1004396184787566604) (lf 138551351550138) (lf 138551351550138)) (node (lf 8121032807) (lf 936852085713371144) (lf 8121032807) (lf 8121032807)) (node (lf 3162411) (lf 134154915053616) (lf 3162411) (lf 3162411))) (node (node (lf 990895282450497676) (lf 1080963973643681836) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14832771269) (lf 1004411579963850794) (lf 14832771269) (lf 14832771269)) (node (lf 132507192107241) (lf 846777894411141132) (lf 132507192107241) (lf 132507192107241)) (node (lf 3473761) (lf 7748515319844572790844) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 136352529055788) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 1080966172666970164) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330671253) (lf 1098986074036666436) (lf 121510330671253) (lf 121510330671253)) (node (lf 136904835801273) (lf 9002893894868871446548) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3154255887) (lf 981863889644191760) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 9298239993616737894484) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 6936642379230459625480) (lf 942187) (lf 942187)) (node (lf 1126035162746568894) (lf 9003056036550084984874) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 3691192343) (lf 136347495333912) (lf 3691192343) (lf 3691192343)) (node (lf 106115624272032) (lf 1044957718492545036) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181262891) (lf 972886380290555912) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 8707908135768241799218) (lf 3424565) (lf 3424565))) (node (node (lf 1269903) (lf 954876376337989676) (lf 1269903) (lf 1269903)) (node (lf 1504262753983447054) (lf 122609103093808) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16443662547) (lf 9002857861673805905932) (lf 16443662547) (lf 16443662547)) (node (lf 3375473) (lf 8707908141265799938108) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10134560903) (lf 1080971125167358006) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 1117024657037197364) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 1044946177043005514) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 101166210220070) (lf 16846250203) (lf 16846250203))) (node (node (lf 9346855575561) (lf 9297996761853464100880) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665770) (lf 1004396184519131144) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7852630117) (lf 936842190108573704) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 114361826246704) (lf 3285391) (lf 3285391))) (node (node (lf 1261025489527668744) (lf 1117009263874179096) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 5839052807) (lf 1044957719029415956) (lf 5839052807) (lf 5839052807)) (node (lf 13429734148749317144620) (lf 9003001974662858768392) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3547567) (lf 1044942878038360132) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 1135043453861691436) (lf 1319057) (lf 1319057)) (node (lf 131955422773392) (lf 122610043469874) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676557187077582258228) (lf 8707908114877520871436) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3539321) (lf 8707809066472044118084) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9731907717) (lf 819734300642705424) (lf 9731907717) (lf 9731907717)) (node (lf 11216124826914795126800) (lf 9150666024534118629430) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12765696388745191309338) (lf 1062972121699680338) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672121417788) (lf 882798990016774186) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 936828446616682632) (lf 9150566924451595370512) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9224227823600260169882) (lf 122609506254856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 8560090965708674318344) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 990900775847247920) (lf 3326229) (lf 3326229))) (node (node (lf 14832328853) (lf 1135002771930857516) (lf 14832328853) (lf 14832328853)) (node (lf 12175256455500754599946) (lf 1004423674323501094) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 7305676342096147333132) (lf 16175194347) (lf 16175194347)) (node (lf 3440975) (lf 118761350168658) (lf 3440975) (lf 3440975))) (node (node (lf 15503581351) (lf 7822257252446690033710) (lf 15503581351) (lf 15503581351)) (node (lf 8929206034056162730178) (lf 14967046328) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982748884) (lf 118757188304916) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 79167790276624) (lf 8707908146763358076998) (lf 79167790276624) (lf 79167790276624))))) (node (node (node (node (lf 1138823) (lf 4496719916) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 9150566940944269787182) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704738771155) (lf 1004411581708681284) (lf 134704738771155) (lf 134704738771155)) (node (lf 1693419988264583272) (lf 7748479269057321205780) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1206973497100812292) (lf 6862972500923845558288) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11363716799950764785684) (lf 9298140903429819285568) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2072797) (lf 828739306377019400) (lf 2072797) (lf 2072797)) (node (lf 1007727) (lf 8560136020396645777450) (lf 1007727) (lf 1007727))) (node (node (lf 29138736029715) (lf 864786790262095896) (lf 29138736029715) (lf 29138736029715)) (node (lf 516143) (lf 860290892316508172) (lf 516143) (lf 516143)) (node (lf 136905372803303) (lf 8560136001704948105224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391789) (lf 1062977062656868400) (lf 3391789) (lf 3391789))) (node (node (lf 270351) (lf 954865381221548076) (lf 270351) (lf 270351)) (node (lf 14832771213) (lf 1044957720505810986) (lf 14832771213) (lf 14832771213)) (node (lf 132507124990184) (lf 114361558466572) (lf 132507124990184) (lf 132507124990184)) (node (lf 3162467) (lf 8707746011679214305340) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221568645) (lf 954858784151683107) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 954868679756480564) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117540287063797563540) (lf 122609506762822) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1121531562716496056) (lf 972892978165727252) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5301985295) (lf 6863008529720864587792) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 9150666044325327929434) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 8559955857719852957704) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 103366441533488) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159251) (lf 1080963973643681816) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 122605479002132) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 118761215557640) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 114361827262524) (lf 3522871) (lf 3522871))) (node (node (lf 1564823) (lf 981901273039798316) (lf 1564823) (lf 1564823)) (node (lf 131405666967751) (lf 14967046192) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315731) (lf 972885281047347212) (lf 16846315731) (lf 16846315731)) (node (lf 3506545) (lf 972886384317087812) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13355835527) (lf 1080971125838446656) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 7822284278442500816950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 122609641062482) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 118759605190694) (lf 2072701) (lf 2072701))) (node (node (lf 10035172900632860393480) (lf 8043645186436697161744) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916399648939) (lf 1004400582565707784) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443580645) (lf 101164196954120) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 1098981670956531760) (lf 3350935) (lf 3350935))) (node (node (lf 10404369013426299748362) (lf 1117024657037197336) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1035945575865442498) (lf 105014500917286) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091627) (lf 666609713886167052) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260741) (lf 118760544862278) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 954858784151732270) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 1099000916571226162) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028083) (lf 7231871355800711905300) (lf 139104933028083) (lf 139104933028083)) (node (lf 3375485) (lf 1062968272469459012) (lf 3375485) (lf 3375485)))) (node (node (node (lf 5033271307) (lf 1080943082922508304) (lf 5033271307) (lf 5033271307)) (node (lf 63225878470707) (lf 8855301948771138011194) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675162) (lf 127558315868264) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 1062942977795948586) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1204243) (lf 9298275985030361579536) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 990896930509520904) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040927463) (lf 882806691161735176) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 115462680231984) (lf 3490073) (lf 3490073))) (node (node (lf 12684894357) (lf 113254932578348) (lf 12684894357) (lf 12684894357)) (node (lf 15772278987) (lf 1062972118746890278) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 8707628891700623392780) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 127557845844072) (lf 3227987) (lf 3227987))) (node (node (lf 1035927981531652230) (lf 7600923345159537033262) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8929206034056095482002) (lf 129755191378028) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 8560090972305744085012) (lf 8121147479) (lf 8121147479)) (node (lf 107212047810576) (lf 1062977069367787624) (lf 107212047810576) (lf 107212047810576))))) (node (node (node (node (lf 1597587) (lf 107214597963820) (lf 1597587) (lf 1597587)) (node (lf 128655344124075) (lf 9298276001523035996206) (lf 128655344124075) (lf 128655344124075)) (node (lf 117112149942421) (lf 945863686705791044) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554777) (lf 8707709960891962720276) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1206988890464952324) (lf 8855220860888101011472) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 65424633258023) (lf 8043735292514105196622) (lf 65424633258023) (lf 65424633258023)) (node (lf 23623368796) (lf 936825697433911304) (lf 23623368796) (lf 23623368796)) (node (lf 2056431) (lf 8560172049193664806954) (lf 2056431) (lf 2056431))) (node (node (lf 10182981044251920580612) (lf 981880382318559256) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564847) (lf 891817738975625228) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 936856483759947784) (lf 16712016101) (lf 16712016101)) (node (lf 3211569) (lf 990893085037396018) (lf 3211569) (lf 3211569))) (node (node (lf 516111) (lf 1135009369000722476) (lf 516111) (lf 516111)) (node (lf 1062970472298791108) (lf 12819300400) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1990771) (lf 1098979473544347660) (lf 1990771) (lf 1990771)) (node (lf 3342691) (lf 8560199080687033729084) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1220741) (lf 1135014320159031342) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 1117005965339246644) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002018649834291348) (lf 1044943978019749958) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8255135803) (lf 990910675210174484) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 8043600150440423374864) (lf 13892722831) (lf 13892722831)) (node (lf 136902151184567) (lf 127558314950719) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892547) (lf 6936723444023752441864) (lf 1892547) (lf 1892547)) (node (lf 1056881) (lf 13960151088) (lf 1056881) (lf 1056881))) (node (node (lf 14429905047) (lf 954868679756480536) (lf 14429905047) (lf 14429905047)) (node (lf 1728707) (lf 1004410478975811604) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 8117513223126915891208) (lf 16846250155) (lf 16846250155)) (node (lf 3506491) (lf 1062952878501363772) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627507527822) (lf 1080981565829988396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 129757338239024) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 8560181039900245147660) (lf 2007157) (lf 2007157)) (node (lf 3309941) (lf 8707773037675025088580) (lf 3309941) (lf 3309941)))) (node (node (node (lf 7305658333200028598407) (lf 1080981565829988387) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622097) (lf 9298023804341949300790) (lf 35737416622097) (lf 35737416622097)) (node (lf 136354006221012) (lf 122610312151132) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926889558125) (lf 9002857875967457067046) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 79724190736521) (lf 9150512881256066826256) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393259) (lf 1004406080123928584) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906676933) (lf 909801896485978120) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 945863679390810160) (lf 3244301) (lf 3244301))) (node (node (lf 1794203) (lf 837765192095219756) (lf 1794203) (lf 1794203)) (node (lf 8486466157489704943750) (lf 122607895887910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 7748299120674179547148) (lf 16175177957) (lf 16175177957)) (node (lf 3424585) (lf 1098987173078532166) (lf 3424585) (lf 3424585))) (node (node (lf 1368103) (lf 6863008546213539004462) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 122608701341764) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 6936741465019331723284) (lf 139104933028053) (lf 139104933028053)) (node (lf 3506557) (lf 9003002007648207601732) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9597722763) (lf 79168327221264) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 9298239979323086733370) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241869909) (lf 1044957723861254236) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527069) (lf 891813892698193962) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5570453523) (lf 102258474057752) (lf 5570453523) (lf 5570453523)) (node (lf 35738221977645) (lf 1062954524547579912) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911047) (lf 118759604944904) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 129756331606064) (lf 3490079) (lf 3490079))) (node (node (lf 12684796045) (lf 136347495333932) (lf 12684796045) (lf 12684796045)) (node (lf 14027415749) (lf 122606955397162) (lf 14027415749) (lf 14027415749)) (node (lf 16040714415) (lf 891789696731316236) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 1062970470687408220) (lf 3424599) (lf 3424599))) (node (node (lf 12416508041) (lf 8855301942174068244526) (lf 12416508041) (lf 12416508041)) (node (lf 51132995624981) (lf 1004410481660166204) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 909828289731313684) (lf 16712130791) (lf 16712130791)) (node (lf 878307490117713936) (lf 1098997070428012626) (lf 878307490117713936) (lf 878307490117713936)))))))
set_option maxRecDepth 524288 in
private def p30055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126423d4477893211da23ac49908e911e624c8478a1db0cec87650d9867e4362855c1d12155415624d90548d8f0c7436350f9815242b287bc14921eb1e34379c7c90de543ce25e85e68f071e4c3c147338f921cca6edc5750b2d1efe3ac87be9baf375c6ed50f183a20cb2376c6ed0f7d141628284fd0c6543be2ab855d0989093e357824f037d43b602e850706bd398e06280c1004138de36184a29bb3376420284011c4d376671b840d1f91375e6eb8dd9081a398a6ebc4050802375a875c31f017a41127e5c4051f9543a620684051f990d160e690de806f00dc1a250e78ae215bc26250e58f1a1f1e3e487c6a1c72a2454783d31525400e7238fdf0806400a734c69d0d0d376e6ed8e690806399a7d2cb5318e2100c6184e219c423e942018f98a1c33ba46fa84031e0d437e36184a32116406a86ec33d0a821312175c31b05d51c563a08714a1b7126c23150d98932126c1f745018a0a1404357427983b209e21f9c33f020e0fca86bc64905d51b5e29581d7045e41822d2c33f07e513ce19d84fb06b509160578244853f13cc2d2829f096207a436b879ea1ab073c185849721a10bb618d82eca1a70c6c32482eca1a305740c64dad8a82023c1114d878d62171c3364257863e095a195c31903a20caa6bdc4e503b935ae86290ca9acf359c6bb8d6b045636b26bbd013044e35da6b3cd671af608bc6c3421383ae01d410950cf84a643362be85790989432e0eb8075042d3ede8658fd506ca3eda387c2310e1d432e1b383631fd543260fc82b703ed431e1be83b30751431681986daa1871acc33650c1805a42fe26883428e1f1344295833103ae01d401682170e1e0d0a3acc7870eb142f627285e68ddb1e1c37650bb8076077285cc4dd0d02179a85bc683216b108c2f450b38662416483d8d3f8eb61bbe3a086ee9a4b34fc6a784011a4942c625d84bd0ca942be2b5831704c602bc12150ad817a03c2855c30d06590c9635a8311039a0c0c19250a98ad6152c2c550a78d6e0c8a852c6bf0949428e0e9832ca063133c81850a1a12e1aba84fc6250d5d1c9603e821481eb1f4439240ef81ea069c077509d82220fda151c315054542261889088a1370cec02b80c906bd426624d9025004205640df47198fc61c6284bc6450c86131284ac1d3017a03ca849c5390b010cbe18c82bf065d424618c832e8787127406483c2a11f192c1f28476a11b1294845c74b0f231e4c3c85089839a0c9a843c03902060082842c63f02aa0b42328c31b0ca2420e2b786aea103177c345507f8b760444142507d817a074c07641918b5613142ff85ea831f063c0d18190a0c312c48308552a0f70a3c20680fb024112fe04584bf097608940b080208db31f4c36c50698aea1662229c45320d141e62948f6088a7114c67f84e720e941de3be87e30de141d61b38f4a8d97198c2a944538d96139c2295073897212cc1ad506d896241863d187d10f2d3dbe2c2854e8ec714a42a746cb8ec612e401a802109c23de42738f4b09ca3dec26384b520da3664016906120de03347b787530d961c7c0fd8e571d8608dc137823d047e08847414f6f866241641a18e050802041c7b750718a5608c42a7506f806a01c2830c4e120c23de2836c763006a416c7b3506b82d605d40df506785ba06fa831c7030f4541763aa87a78f821e9a3b1c0531eae0d842738f4a8e1f419c387445388a63d2a367c6cf0f7a174a363c60d027e0ada229c45320c63d82229d06920ba114c3a886c70ec60cc42598073003a005c1b08f5706b60eac1b8852909c23de282ec02d0052366467f905d1ecd114e22984e51ef5114e19884c706860fe482c8407080238147ba8f6f08a641ac7ab4453803a12dc00d83f502ce0fcc259801717da2fbc1ad8453018605e40df506b86c241a626d8f76a0cf1f443a8506599fe034c76150638966007400b8f6709b63ddc1b08f5707620d6a830c5851d85417e00b801100e1417600b801120b7039c038505989a600bc2068342a0af101407e8120a0ab183409f84568dd71eb437550538ec61f4436d50518c3a1aba827c1310bee0534826c61920971bdc3c987cca0930f242b98598a08f069c0d282570d4a0ae2822c57504ad410e18a812f0bf20a9430c87310fc61f0a820c64708ed155629185518c461aba254c5550952154281fc5290aa540f626285810b5a1aba081c103020206fa1e1c57f0785095618f8254a07712742bf83c6a07340940df5037893a0f0a386c4db09ca3f8a36bc6d70e1940d63e887628ebb1b1c3ae4001800a000427881e6a0671f4438750318cca154a3bcc6cf0ef11e8636587a08e4f139c0ee47058e0a1f4c393502f8ec61f443d1502d8fa61c123b4c4db09ce13847f04251863e0942369c6d30ed140ae21490288e071f44381502986720d12813c78f0dcb1ed43725025827204f40104137827604dc010432d86320cb2811c64702be11da810c0af04be036a80fc30703a20cb20cfc19f033618f4169866f203b1ce43f187d6a0370c441924a75820a0a122f7c06d00de00822f4c5ef096e17a24ccca7505fe0bcc4cc847f132d29d680d8a7505f211fc4d34a7588fe29d280dc9a314e70be45394f1d9e6e3c741468f6ca033069c0d7818c9a5f0d841b38d2ea02f041401084c3050d405602a8059037d404e11c8235045e359a808c1cd0645) (ReplayFast.packedGroup 6 0xc963618324a1bf11f424b90df0606294a8b3c6050d5d458e2b683aca28b16d435742438ada090a525d121227d291e5238a4f0d7e22cc8909144948f22cc8908a4f0fa6024c4bf916314a642ac24b8a3b031e459c8b68a3102ba19248b883830ac611e4525847f148e04940ee51718d1e45be01f8d7aa2db25fc35f82f5227d45ae272804103b945a6118858aa2cf437c11c8f130ac6459601f81dca2c725fc52786bf116644848b08a3b064b44f419251618fa643c28afc02d01394576057856b20f545063c6875f06d13c060978efb8d7e453a77bc69f05d9289e29b821e8fa7450451d87d3144e073c42480a9215a03bc07889db00da01bc0d780b9004225fc12c915d03123bec0918107148e3bdc1fe83fb1e023b742719028a2bb289c0e787d3015242b44ed9141147624bc0e2897f04b20bc423e90dea283289c0e790910fa602a410280ee8fa71f4c1e68a268ec31d843c74a2791664504513915b947609944bf5141944e28ec36181cb2281289e18681d12122294c15e892f0d6a289a8acc79b22af1dfc222515580d2036a8a9c6e30dfd1f4e52786bf0fa60c3451d81cd05e225fc1339154a247191c88dc15f22451f4e5298a4f22a61f4c51d81cd0d7e44f451d82f122361f7e133897e8fa71afc4bf854b0fbe0c1c518863d063202a40e782f10fa609744ed80bd20fa018449781c7094e1e343c586f30f7a19bc2408a4b0932057c0df8189025204540a347d392fe152c1838a310d7e0bc43d789db0fa60f2c51f892f0ad2071c888d1110b151f7e1838a310c7a0bc423e866f0fbe1e4424f5153949e1afc17888b30396454c51d826b22ab44f488d51538d7e0744848892f057a289e5139151825e453e0e58069229b129c87a814ca29702ac0928188a19f1afc86790fa8f4b1e843d2514986da0eb28a3c25104ae15e41115145925e037603480dd2287409c253514185e244fe88b913d8e9644ee3c884a6a27302dc1d7447b8ca611ea89bc3490bf604d4222513584d6437a899c4b70509406e12f80af0dcf406c37380d8a26302c406b512f817e03ca896c1550c7e0b4a895c129037d44a613e82b2a24f04c40a6512582be11e2891c37508f1441e1bc80908fb30dd41e147af8c7a1f642b582110f5e1c6439c91070485067e31e866f033e1f5c38c8242a243070c497511f86ea44760b4865308f1446e360901a8dcf1b9c3a55119817a095288bc6c3203544562b185e30d0d1d3e361874ea22715a41a483aea2234414253510f81b606740a6510d829e1bcc885c78d094d44261a48368a20f066c16951058f221eda881c57504a944062bf8254a1ff1db41d750fd8ef21d5a87cc4a3219f19bc863c7bd0f1542fe81380daa16702a40c450a98eb21bf238ac7150dfd429e0e89090a107013402781be8da31b4437e507b81b2162c37487b8a08f10046f45021992a33ac1188cc4a023361478b82311ce935de3d9858a8fd715d412947e9822216ec143424f863e093a3f3c33d218d0a7e0ea829e8fcb0c7c86747e39bb23f623f0c2331aed1f6e35d84a28fb31acc85447d58056027a365c4cf0d951f4e0e890f88fa319148414245862e09123e4c311214d1f0619890be8f6b00bc85947258a5e1c923c9c1a9208d1e1e017907a864f0c441934243862e090a10bc1d7042d08560eb82148ee7072481042a5862a0a920f4c1d503d107960ea81e483cf07540f34371866a0dc2150c31505410b3e18982ce848f0c5c123427b83b209ea3a7c31120210c8e188832286870cc41a143db866e0f6a1a8c33306a10f6619b83d88df71d3c37d474d8e9e1d3239bc74f0e6d1be63a786f88dd31d3c37441a18f2606823a0c7930ee51b9e3c986e68def1e4c37b400d8e820032391c7410e451b8e3a086e28e531d0439446d18f0e1b42370c7870dc11ece3da87b28ee31ed43b847618f6a1d823bdc7c90ef51cbe3e4872e8eff1f243bf475f8f921d7a3dec7db0fb11cee3ed873a8e5b1f6c39647178fb61c5a3ccc7e30f311b563f186d48f0b1f8c3c2477d8fc61df23b6c7e30ed91ce63f187388e631f8c39847ad8f5a1ef2320c7c10c81055e3e081568ecb1f043b247218f821c8236fc7c10dbd1c7e3e9871e8e031f4438046c58fa21b123bac7d10ee91a6e3f5869a8f3f1f9434d479d8fd21a6a3cdc7e70d351e663f0869a8c831f5432044b18f3612c23cbc79909611c063cb84b08dff1e7c25846fd8f3a12c20d0c6ff03411bee38081a08dab1bf40d041578df6055a006c6d500191b46368800c8d9b1b3400646c98d920032362c6c500190b5618982d485a30c4c16842d386260b4a1b7c33506dd0dce19a837287bb0cdc1ee4e37839a38da01bc339006d410624c9040a1af0c6c86b50d58152435287dc1cb214942263619088a13b16ec84e505986624162839c05320e542161899084a11f12648475045863e4112815c4d92055408e24790228e1b139c3864253863e094a1e3c49d078d11ce24c847286fb0cf41be43c1893a0f021e2c49d07890ad618e82b485730c7415c42bb863a0aea1f7c33f07dd0bbe18d82ee85d30c6c17443f7867e0fda1f8c33f07e10d7619d835c88b7126c22d44598936116222bc49b08ad0ace18e82b2856f0c7415b501f8636407a1afc33b06bd0d6e19d835a86af0cec1ab435986760d621fac33f07e9115624d845488f7)) (q (ReplayFast.packedGroup 6 0x1d404e51b38036049a8d8c62d058946be26b85eaa35b020c10e427784ee1c021f9c44707e546ae22391a989f60d728d3c107024d24ae4958481126146962718427006d468e2718036a343136401b4313862618f43cc519f8e621d0a373c6c1039209ac37343ed897a0d6c1f6845aa2c714842cb51458b724512337c63d0cdd3b3e05b91628f031a942cb4089811201fc1d1477d839602c476784a68ee302a40e7818c8d2702c43c0877d0ee21e241d78693232546760b4865308ed0f9e35a83e6a337071c034910ca33302e405d8020a32f182c15d44a58d6a120425251958d86464e0e584a6a323074c8c7c2c32121463680f91468f3f04c42fb84428e771cec3cf518b9de20d8c7724737894e462439b8794a10f020c84346138bf2184a8c4c12f0bf20a928c3c13f08b5434631d90d0a30b071c0a651838bee18527f5c3491fd5460609781311315043e097914c8217043c08581bea29b1aec861c1c72299120e31d8483218545fe0e2917d86021f228bdc31b02ba06fa8b4c15d05d9456e0349168a2af124c8a587af0041450e35f854b0c761204337510782b6030c8835123826a45ea88bc17702051d1610882f50c7e055488b82d30e761d1287dc08321f314dc11050d78442021c04180f0a15f0c2c85750c78916448a847c4970d1942160ae90d69f5b16c42f540db8396450c06d4f2b89ba179a0f4c04703d12a562bf91828d3701a40a6458b8a7e088a06cc0d911b62a642c58a8b0d3626aa34bc03300e1162e46d84930b1626ac0ae869712892a0e84180708d2f070c359869709022a5488f865308f22a0c1b684a7016215a4767c3ad14db1dc43c7458b8b16236a3d7c159024606222c5c4930cae26ac18782690a961a5c7678ed509020e648ad8a9481b3195c13e80d90bd2162c47988e50d66172c3d78307090a3eb424688ef0c7619b443c47af919a1ebc43c4a6584ea42123d7c63d0b961acc336c485038e0f9a2c5d01f0b150aae09a82aa8b170364848827d0b161acc33687af057a1acc34b848522a22992503c10505011f7609f84588b171ad42c5466d937626742e584850c7a19b486390fa8f5f253c34dc4850d2d162e53e8aad039618f424285cb07cf128c1c6d0c70cd90aae18985fb04ea0a8c0cfc7370d35064e05880af140d036606c88f3203e424418c88cd071a223c2a58193090223bc0cf87af1141067e249815f2296200c53682ab2309064e447854b119a1ad40c988a10ad608440cf41938d6a233431e888f0a9619bc3ee87b30fae1ce4868858b032615a416988df041e294a1c6c8cd0c7a42444018493063209f4447854b04ba228415e88791186071c13a90d1090223bc847815f0926452c8c2812307ce455c0c48475071a3caa868c6b521f13bfe0f6825681b345f48c080d921212556731825681b3124c240917f04d2152c06c830721a23b3c1cc8ed481b345fc4aa815f092609a42a58a6d22963bfc13481cb0d660c6415e9185230e03644f9518784d21acc3d7892322a227a277fc33f067a11d2536c15f0926048c1f3915703123bfc23a49558d66255415e915114d945fe359917e8557398c155515782be124c09183e703120e1423a42ab893206fc09b82ab22ae1a7c12b51858932398c0df91850d3e15e48ab802104460164128518584aa095c6d681ed08ea0f7c0a051838192095a77fc38d1dfd46063598697212245fe4869151057a26428bec9570d6a42448a882bd14dd45ee2fd82a2a2f30f0c6d68a52a2af0dec0b38478a19f172c722476fa2ae1dba6bbc2bd21211a5e2a582690d6a43ec867878f0d2e35da8b0c04709e21b428a4c26312d944862b49148a1a707ac12982510d4a434a880c1eb04ae434e0da82b8a11f0a0c140810d211d2ec6283805d06b9054e04e815300ea0b4a529c0c92201293e371875a947715fc1e74a318f421d4a4edc06112ff077c285820c909300cc84180208fa7431c2514649835e03ca2dac50306b909f613e85b5039e19248b08a3b12fe096413389db149e02f482281fb01e519262da81cf04fa1f4c4248bb317623b3c4bf916114760c0c17a8a531462057432482eb21a6448405080a522ee088405e80f3037e420c0848020a24319240ae82eb039e03bc8688187092a00cc86fc105024d41a625a82209b03136c85d4a3f806a22ce27081dc8b6b22cc13e87d31092458451d897f04ca2ecc5d88ecf06060bd45298a3102ba192486990d71b02020c8bb8221147e15d4834859b0d5e16d427c90ee947f458451d88b3149e1f4c4bf827d04ca3b3c17a8a3102ba0c0c52990d31b02020c8bb822101261b0c89090df015645e42a2838d078628fc2b480b120f545e66bd868ea2ef12d485d4d8184fa25fc3e982651d9e0c0c52991211b0208e477f90df0ac645940c751758ae6166a3efc77d064b1e24253427d864a0f343ef41f583ea09f4010517382b2056c2f7516d814a4262497c15902b600823efc7df038e24ba3efca4f22da45cc3ef8a3aa2db293c19280a9039e1f4c8b98a3b12fe437c868916d146145ce19287d3214545a6097814ca2b7057c0c650af82ba434a06cc4a70ad602bc3c4878f0e321b943d990af22d20362525c69d0d19291e37187aa864b0c9445987d321e2456a192c8b3148e25fc3e990f114761b0c8908a4b064a0bd45298a310c921f4c86f85610d19) (ReplayFast.packedGroup 6 0x184463b842521b549c608f926f8262071c35a926da1ee128a911cc8b09a60d0c3ab87ad07a216849118c8709a60d0c3a887750b420f7407e9221169d488e23e84d306821a8424d84990a8a198c3438aab0b9a488c21a47778a521ddc3bc87650eae0dcc00187c0a4c310342009261169d43663318aaa87e30fc486c8013096e40a2935c49b093a487a934c4bd0509107e20f9226a4cf105401b4aed84622bb2932c499093a48ee047854106f924ae2d88286823f24ac63b811f2475498e24d8460a4c3489c636411f87f21094210841308462d3c6148c6d191600bc82c80fd023d02d61c78c28816702cc05a86c4a4bf1aec251925d8f1a1f1c30c525b872a318a495d243125549660d581b324a74884929525789ca42ea920c01103b924ae63f8c8b12562d3c92092558cc64884643524b85ae0c3a920d24b12562d3c9108c87248205fc5978bbd046e243a925cc7f2482322c0d581b3181a063433391bb190e243c11a8bbc925706ac63f9241036604540c48c8b081624ac1478bd5237642ec9288c8709ce198c21e89509257126449552418d4206ac0d9924b24821a1c929d1bb0311490692581ab03661394920525189361264912524f8936126424e835706b212ec00b837ca49b0aec162524b8d4249269109247a2de1a1a376c6ed0ba549162328c76a48713948b781ab0366490685d8188a47f18cc2324243816e090a91ec561079d48ee24d846118ed48e607683ce9a7f15842cb411f9a7e047a91bd0f9047e2e5a882d1050b1948d636f86cca46718fc39d8a64a4634874597522f847e079a916c49b0932167c2d08b272457041c1fb52278936126491352298b5e4362913c10707e1489619f909ca4471844232522189c2459290fc05306b1487624d849d06c22c841b3835900a62b0a338c6b50ce1486e329816905d948662948c1589a2305290bc4850b8a1f6c90ad0e50c29484e07583cea42346741be520f80ee0262906c6af2417119c3008460a41313c402381e6a40f01dc2948370a40b14ac11890ca83d313c40f45203a05a1b22900c60d230d47fe0f3826f0e431c8438351fb9882185285bc62d216d47ae26b85af0c5217aa8eec0ff0b520f728ecc00904f54756295855299130bdc4ba4c618c5a17aa620c74d0f9d1ca613d87290dfd1bae09086eb0eae0d0a61fc46907b92e365c687a90aa52b0618d831d050612dc56090bb16352b0685d8ac1162530d656e836718152b06102820715820d9c5964c338a56153a60ac343175b41742a74bab88020d0a5c6c75920b12c7e18d831d23852bee18d831d140d2bb629586ca95c301dc2978ae095cb01dc570c46906e51d1612c8744959347ec5648ae115da2b9459681fb004a2bea572cac903f62b845768ac923962b940128b1e95cb2b240fc91cb24062b92570cae115db30fc5768ac903f207ec8e58c150726480c61a4b2384b609944ff4aeda3f6309c1c98c6095c330fc8fd8ac923ba07ec5708c2715f62eec6428b2d0086139c069823718c20e3c1bf8c7d189e14a403b80990dc61eac3658c892052109c63a4ae18d5a47ec5648597037606a40fd80ed17562e34295852915da2b845be91d517592b862c28ae095db2c348ea8b2295c32b240fd8c3301a62b84576837f15d130ce0fc91d923d62f125d5cac9239631041b28afe971b2e342648ac903f207ec8e58b1f24062eac2c282370a9d2e3656481f903f6472c3d486e1163e47fc900823724062b248e58ae5171a034c8ea809900ee30ca901c36515b147fe3d486e1159207ec8e58075046202648ff920197560d9456851ff83f207ec0698ad8a3bb30fc8fd91dd184e0e4463051dd959207ec8e591dd07222bb41b28c34963f2b041b28b1ea3bb30545644c3f959207ec8fd8ac9239630fc8ee51fd84c609ac48b4c3fa3f62b248e5836706c630fa8fdc1fd159147e62d785a4a3ef135c2139028a3eb198c81f51f38c52148a8f8c42308cd47ae18d831d1162232c13a88c0982b472c60a81fb23d547be43f91ed92b6097c4ba51c586360c7418f821f238a08728f5c36515c147a607f86c4a3cf039c34b51e58262460c8f1d04b02914786135826313f1477e26085e6a3bb2bec1b08ae4a3b7003c00c8126a3b30c6c18e831f05060a0425e801903ed475e03a8098a0f709a483d51d586360c7c8e9c541011e08928e8c52b0e01473e2978370a27744ec39a51cd816e06828e5c31d063e4726283805d03ed471625d801703ed46b603e852f06e540ae03b809c96f3111c2304b75822216ec1444b71808240aa5b0c59b16bb0e642cb4b5b86360c7c8d64b5780862d562739028966b0c6c18f8a2695931ab45aa8b3516f22dd45648b6116b62d5c11a8b5d16e2165c2c2897c96bb081c5ae4ac996aa2de48e28ac90d4642ec2728b09830a1a1a564cb5716f22dd435681bb03522c2411b8b5d040a081c56480ed16e2165c06985851119471e51c825f13b1471618d8319061d46fe2648f6e96f30c6c18c91bf061e46ec8e04b5b86360c74148828b16f22d6c8e1c5b1050546fe8dd91bf238306a40d88186a37f46ec0d481b10d0b1a140c451bb89c242ea5aad16f063a0c6c5038b5b007e1a8c18f831903ba12d4270821f16ea2d548dd81830d0e0c3a8deca47013946ee2a28b790d460c6c5b08689051a19948dcc2c9146546de1038596a36b))) (q (q (ReplayFast.packedGroup 6 0x495c5834007800a48848dd8b06800b0014003838324422d12003c079000e00141ea8b3f06fe2d12003c07907ae001402080070836008c2758abd18d113ae2d0916f157a31ea011c02307023072011d26509d62e4c01184250c22436a275c331083613240eb852b157a31a48b78c7b080243043a8850f0e01008e264802322de2e6a011c41b17220cc420090c10eae1eb42e6866503062e1a003c04124ca001c5c5926500f20d849278b8e800f010403c80070046167c62884eb18f6308c2cf8c5118d216a45e78afd18e60fec163870e8047001c02080791846008c287c4f109de31fa011c4c90cb5001e11881d7008201e4264926524e613ac330850f18420cdc01187a3000e2ea2287c079008249cc27586610992143c32d859f22de31c41fd85a90e1e2f5c1638abe8cc301e427884ef22de31da32dc02d066214ac11881d70f2e1b7c8da450fa2de320a275c52b03ae13242758331083e2fd463584010b4242a486044eb8a5608c40eb84c9184213ac61283370cc61684830441f8662101c576905d218101068b58041085231ec020842924ca2e4c020842f0852107c03c8c690b420cdc295823103ae13245f78c7303f2198c5b684f120c110c62e48aae87af01e40028b51249e310c1b08c790cb630b21eac76706c22d02099c75b0dc6475a011c52b20661c0490285a90b420b1c5e68afd1861001e6168b8b0a563dba002c1330a1e198491080790d56165c01680230836217c0028c21071e315a002cb55099200b40038003000a126c60d8ba909d614a42c282371ede1e8c81a870106e616841eb83d5186210c45534b55885e008c5aa48e989361264474485f985a10bc5aa46618266143c330885f18f22af6212926290bf4884287485b884a18c2330c50f026601e435585450b2e198442d83f9085e10c462a8bc31862161411b921890b7216c01f885f1af62f0a42fc52900ee132411b91bd1edd216e20d8093037a126c0d5849918922ebc2c28be5040a03b457580d311d1198635585450b2e01e4099850f083619845d6885b18922ebc2c28c47071e306c20089b890b7106c5db885b008301045aa485b8a5201dc19a85bf0d5615142cb80790992126c55e8c2109d62ea42d085851ede1e8c81a870106e6216c1e9885e976f01dc4764bad8a1e04cc11b823903062e92330c1330a1e10945d68661046e2eda5d6c52918951986099850f085e0fe403c84c9083619846248baf18360cdc2c28bad2181198635385bf0266143c2128631085e01e420d8c2300ee16fc264866111db1d6c371809c91d3238c47683d311d130362fc8798975714dc1114b2f86ce0d8461b926b15dd106e20d9226957b126c353866108c218c2330c34307f2436c3304863839a1b0c193908b1c6d19866118c7b175631a2287c1330cc2143c59f836100f1198633081328f0b160c1e7466180f22d049358ac70a1e0d9c59f450f871e2d12099c079165e04cc5a58b430a1e2cfc3308b410ecf49ac1b38ac68cc30d8459f450f96a601e45a484cb07e22d1c2d083fd168a19845a084ef0a1d198624d849d06ae13a4287c00b072214a45a843f18936126420a83f082672cbc60687850cc2143c32d841f00f21a9c3188499157a31ec634846910c6322c099450f981a2cbc3c28661083e01e43b38c8718f6132c63485a107f201e4287800b191714a463c839118b5321e63d86a1093231a41fe846918b60e4434390d918f11d9e308842921b51986625865b8852498a276c0b101b5002e234833515ca1d9c36987790dfa002c1ee44eb8936127427884ef07b32d8c8768c1682670ff423485a109960cd457287670da61eb43bc86fd0b9a0f641ee84eb09da13bc32d86610266456263fc49b093a2db48768c3a98ef126c24e8b7b21da3112628c49b093248aa606cc0d18a21e12636c36715f1318e24d846498a310a46394c29a4d630f2606d26318e5137e26f902897eb126c24e84f109de2e5e5b790ed18792cbe597916f172d2f569318c22977b14dc2b24b97a4c62d22597c093035606cc5978188969f004c6bd4b2f88661e16910878495fb16c455fc105050d1e1604983a688df1394235c03503b9047e11891b5149e1f0203cc07918ee126c232862d17e902d624b818a80f301e461480b50726318a05ac079185206ac0d98c63016a31dc9318429031102d603c80b4819f1b343b2920680f3322c03c83f924c101e603c8bf50052081457e40799916134c1a1875b0eae1c8c3d6922317aa16845a780fd18da17342e8829117ea033c03c86ab037a1adc359865f190e46ec2708b2f03ba08140fc801115fa2dcc5de825701a648dc13840cf890231fa03ccc0d0c76047c1a187510eea0f6c098875b0dc62afc23e80cf030a01e459740cf88d60554628926507120e2c5cb8c870e1e2cba03cc1c709461e343c486f30f0a1b540a6846f00f2033c04b5245838e497a84ec23123692d3e5a78c6d8c22126c9224b4f969e322c5ea85a109a60d0c3ab87ad0b9a495463f8c6d190e19940c18c0c98db496c63f4bd59916134c1a1875b09361264636833f213a2f549388b4f020e0fdc25b9164a4e31bbc3c352239916134c1a1875b0dde126c24c922318da0cfc84e8bd518ee49c4939c419244d49c63c38b4ea447322c26983430eae1eb43a887750b420f641ee80fd169e488c63f92710b9a) (ReplayFast.packedGroup 6 0x1c1c34f839707261a346618585139a199433484e5040a3f7c1b38d4e99871a7c1cb868d0e0e12dc272820518f60e4c1cb8da506ce34f46aa898105220a3465c8cc319e136967ee8fe50cce2604148828d1c5a3c9c661ca75057a26b413580a91121322e732836719851c1e3838e950b0a1a7c27384e503f20814344897d139a322c1c08cbf09e2369464c8d1b1a1234342e58daf805a48626d2c4b50966011c6d280d3111a47fc1e5823d0b0136966d08daf1b4a00a42e59218997f39641b38cbe9917161425a84b3074e322c63483b309e2011c2c0823d23fe034c74cc3671b413a562738e989cb73a547cb47078d3e0e5c1c983850d1a3a642c289cd096a13940fc820518d2322c27880471dfe396c0418221047a079c38387a706ce46fc2948f8a9dff13c411f852b03ce418c8df4e999f2e081474ac3671a31397e1db90729cb73a543318e989a7b35543338d4c9a5b0d9c6dd4121994a35546948cb9005a103482c82910eb61bbc37181210012027268ec0bd191f073c0764c8b9cb6198c72f4c699a36198c68a4c5798d2315c11a8c7698f7273463c897d0602407c4d44c5798d2315c63b8585139a199463d4c878f3231fe3e1861498f7139c27282051f8e0d9c69e4c79939a266c17b90f1135131de273820518db3f141b38d3a98d3139c1028f8d06ce343a630c0170441315e34f84e50d1131460e3910c9897031477f4c4984c6457206ec1c301b91f9e29c87e696d70f345b54c478d62485a621c48121a119b635a866c987f070c8ad41c98392406a5aac4f716a928661ff8a18986f00b41a14c0989a240fa5fac31723992fc6249914a97ab124488a4b91839644d2594c231172104ee09d8b28961718345854aa787962a9a1f9c41907e52f0e246911a977f0cc4860472583ae1c9220dc11508352dce24c90228017002c5b94bb7834606bc0784bad861e2e960ae82ee973700548734b9389ce42ea5c8c0750a5608525c7c033024d1f7630687dc970f13dc27c86ae96db12245b64b7f8bf20a8a5bdc4db04192dde041807f04a92db61ef8b6896d716741ce80ee96d3057c23b4b638c962d8a5b3c05b06b12d960d681a503112d8e0af83eb091a11da1f6c01902720fb25acc53906f92d5629884d509892d06249848d07e92cde27f835a96671ab4352849b027a1164598c057037d2ca60f882b8964f27dc50186b50ef92c860e780bb037d2c665938b1916420d947e14b199632347a593cb2716323472593cb211f652c9627881e696430d9c1b18fe8963334e41b08d2c9623127405f81be961f07140a44b0ba30e04fc20b8458960f46ec2ce4afd8aee1312565c0b10ad20eba3c2d2070a520eac3c2854e957b020c1114ab98d3e1a1a553c1cf225d1f7e0e584a48e1f1aec8c142798b4609e201bc6bb038e1f7c3cf4005835606cc28580370e1e2a9c5948005022a06241c78c5a954f00dc387839318b5286607e8c3e94231dd41ed48e98b62179a432c03120b500de01b870f8e1e002c1ec81fb06ca2b8a01bc42724c5002e285800707b221944748b6b006e2db42778a11084e10845bd8b6f099616845b4839316160dfc1c88b6716ee14a40054a11a4c62db2474cb6d07b20fc4432c36116c51c3e1b083d8806f00dc28588650e1e23a420681f916f523a60fc8b628e1f0fe4474870f184523a61fc840d0e1e31ea432c865006e0fe41ec922906c23082432c03707f2100c5ea486189ca318201bc4e707f200dc1ec83f906ca217e9318af48e4f102c63d470f89361a9c319846287b30f64330c0430e4d0f66330870f06ce0f623b3c62d18c50f6624d849d07b1198642f86608daf006414244ef89e213bc3b384e90dae07e45b2485fa4d607fc5b2476789e213bc330470f8936127457390ed15951b5e24d849d06ad198624d849d17c643b45af465b81060882217d2311639010624c849d010a0df2003c41b0082001c1cb8b448837001c0c0804087af12cc8b243d386c2308a020c007000a01e458383d722de01e432d8b2109de010459884c903062cc4599842f245a106c59383370d42126c24c8b190d121b5c5879265164a14a4330906110ca21841e9885c8cc308d4588465b962a0104598841b164e01e435581bd093606ac24c849d21da0f5c0c18205065a2c442cb825701da161487188e904be284450583d3142910be332818316310f5e217921d16390106918839b1639008e0eb84c923a1001e35080070046491c0118007000a01048b783d71666323c641866902fe304a1ebc3d70cc6199c598817f18210f5e5958c810cca05fc60443d5820a44cc8b240418046001c00286ab0b2e01e40208ba107aa16145fc43d597e206ac84886ab037a12644e68ab9153611fc5f78259155e49cc2148a1d07aa499412a4041807e35ec0fc9165098e12d425b84e7040a31440208c6d184901060de86ab04ae0f5c0208bc28a1f2ea4275c36715a50f5e0de86ab04ae01045888bbf17522d645da817f01460cc427885a1174a088436b8b7e8083126424e804107aa49941be808516622c3c2c2822b13990f560d583a707aa05fc0548585065a273447a826515350f56629846918dd01064e48ab904ba2862011cb4b000e2d440118b530cc61a843438005160e02a45a880790d5606f40d58b370b2e16144e688f504ca096c54d8a1d212207e412b4023800a)) (q (ReplayFast.packedGroup 6 0x125c3434a9d8002076c0fc8a9d1cca3e6468acfb304c234527d9c51312d93c8618780a11e413e6625c84b50d563bfc05e8abd01063c860bd917b026e0b12732c20509ca0bc4790817b1612399443f85c7111d39961358e6501b12c2627284e703c12a7600084e5096a12cc34f82c1153a16047b78b091f1712dc25a86ad0d3e0c3c0ae817b162202841108cb999720bba7b7cf6f04c609844424f6f92c209ac43e4a9d89ca2a740548f218d3e35543438e5d872e31da6aac9ad1a6b09ac4484a9d89ce139410281e10afe136c3528631096602a4391c72308ba0f3c1ab8b188e470fcc135887f0b9622221f9c9750b96268a0f0cfe506ce3552000c00107e6078454e82350e452a7600083f303c22a7263dd25d094d2a7634f86a509ca136c344863318f627344e58a9d09ca34d263dc4e509b60cac25c869f0e4631ec4d6826104d626046458f8512de2244148828d1c123c848b48105049608642f78b7a98f7139426d8723153b19947c2472389b63cf20f0c4e503c1184e25a84b30d5a32fc0768b11017a160204fc62d08cd026e2fc86188007027c001809a833f17e40cf454780a613ca0f0c69f0d12136c0f08237046a36ac7d890f10a8e184c54d8265015223d2309c235046e36ac3318fab072e3e822a3c235046e36ac13382690a963e2a0f0c69f0d1208140f08c7b0b0e151c3328981051a1c8c161832d057a273c48781c1132604bc89d8b7e8a8f161c0f082050a8e1c8c161832d057a273c0e089930c261ec687284a68e4726b4130826b1d2a3c9c448465f839e02a407645478e1a081426d8d5300523fe40f08669201a43c46a9854704c209ac7b78e948a8f12d425983971ba2034c04f88850dba0f2c38f8581047a09b20f0c20509b6139c68b81e1065a074c7ca80291f623e842a3889101a61ec46d545479f423ec433187231f56034c1cb8daa83c3136c7d881e1139a26a44be865f0cc6242c8bf81c52119078627384db1f2a081468b802903f239747d884c70b0e3e840f0826104d6151c448896f017a1ec407681c110b744f419147b1872e3eac1c284071f3e1f0482e8c088a8f3e847ca8d1700523ec43318fab0a8e0e5c39184b509660f2c2c0824d191d1c8e7d886631f561a9443f85cb0b8e1ec4444885b111d151e74b8381072e3e7c6d58725218a483a0f0cfa10052075419889ad12ea151c33185c30b96171c3e08fab13561d443ad839705821c043918dab130a0784069826c8f633ec47ca8e1d1f42198c01790591f561d6c1cb83810dc636ac9078f9e87e7000427283f309b63e0a1f9c00107e62a722c4c5f90b1218643e387b09f270e5c0764eff817a0942732c5c712e90fce34f868909b6403c732823307e6373c133826921e23bfc7c5c0a911b93bfe18280a91151399626d820503f212dc356869f0d5631ec8788c8b1cca09841358e951dfe09347b7898111220a441468e491e5e05740e78a75054e06fa7b7c30110fe3c9e0548d1c9dff0bb40d782509d2b256c180896e9ccb26b44ba8291051a171c7248f2f13560b0453a4e5b860225f26a6c78f0f671ecc2c44a9d89b63eba000c4e5153a00046a6869f0d12142c3528633045608d411b8585065612d47a08d8f1cf6020c110824b16f639941328e5b11ea039c79b4e6595362a642e38a389cb7198c79d83971e6d35362728d4c9cb30c044e64d4f84be25aa6a6c5850a161a7c35286890c6627344e58c7b0b0a34d64be85c71e812a762728d350002142c35286330d3e1a241958f3f07e6099c68683050a262a726a3c9d5060a280a6a0ca9904b2286a69ec26704ba280269ac0010a161a9427286330d3e1a241958f3f18f6343468a83011a37144c4e74d158a2626aa686c51304f9322e6458cc399860c04179899e9987265417d89ac997f068c0d780ec997304241424c8b930225cc17b90f112e931a60e7818698af0d846d142e38262430a090c05306b5000662b812105c608dc11a822b09ce13940fc820518d20e5c0004c699b420d9c64c40018b0a12d42638385197e00046848f991f263e2c74686630a52020c2a682210f4608f4385c703241100062c284b5098e0d9c68d8d0d1a2a31a466484070a52020c2a682210f461ea411e87030eb200043e042e398ae048434f84e709ca08143448e5b04660fcc383839705c51c1e6dd85cd86ce32921f9c3f3060a0c0c8788a3887e7294417f90f115350b8e27382051cb6089c34f84e50d12076c0fc84b504ce09a412e8c8b07e63f747f28ea10cce020c55e82e3116a28f4074832c85c712e425b86ad0d560a341488f271c5a0b8c53a8105057a0a9c0108b2111b90fce25b84b5098e0d9c69e8d5519a635342038083044215fc383870b0e121d643d6905919720d842898d311a8e17341f985a11a811c1e592804500962cdc69841218e0e04842c28c7b8d3e13943448c7a8243330c090870691db0f2c2c04121896a12cc34f84e709ca07e410286891a9e0e040908e651b7634a47df80d3004a01dc04c86db0e06482411e83650b020edc7dd412187020d9c0908ca51aaa34d4016807711da12dc2638c37080235040838b409b4b0edc59b4d4f896a12cc1d383b30b0208f46458d4f1b7634a47ee8fe501a6199c68e88909a9f13c41b384b7098e04846528d3d1aaa35344c08407051a30dc678875114ea1c0c14e81e49987) (ReplayFast.packedGroup 6 0x197480641458652184c26d84e5096a12cc13e80d19fba160425c84b50d5a1aac05e8eff02fe2af404182d705ba149c0df902508c902ce15e82c3065208140fc84db09ca139c34f8cf10166354c660814501a223ea0a2cd271a7212dc25a84c70966050c2e485c7028a328c5df87510eaa1c0c3d38c090aa634cc25683b30b0208f408781e4828b05fc8318cb7051e33ba0a1c10f12e102ce19482c3057a33c42c380b310d223f406a85f918f503462e485c7120a2f5448740b386520b0c15e8cf10b0e136c27284b7098e034405982f1059a1f343e187c50f221cc439681430536171c25380d5061a22420a1c143028a034c44085a716fd051608a8dd10ed2171c147828316fe0c244c940b389b612dc0bf9063028a02cc25a865b0b0e136c27282cd0f9a1f0c37b87310e52098c440812f20862dfc0a4823f051e3aba394c06910f902ce26d81450ace08f42bf80b2828b03540a288811bee169e13a83071105149e8048e41051e3cb2059c3210b0e0b343e686f70e8201a43f887ef110209b4443812f20861c740a480470e06009c08b81e7016613d41d742cd8c3217e4034888081a3161c2b38817102a21fc4b88a9d01a203542bf8977025e17e418a861920861f343e186f70e820684398879902922b2c07c8b7f0a4e169c27a82cd0e5128ee3a4820509b631dc7f48a3b1a7142a62e485c707762f546aa4a3b94763dba846c1cd18f531de63b8000a0c3020c128501b892610fa7fbc185087d31de1788fe918ed34761788e5e8f971f2c68e4fe9840a3cbe05490609e4343dc2534ea38692111263bcc771b172404135886898ef01a458488848f6704740a447699ba2358c1478d8a8e93078400082f10b0a1d2448584e50b0a136c3528633139625f43b487b30b0a1a7c35286bd038a0c8c3a3872f0f8e31dc683829503f609cc15a898f1ccf17e430a476980c22dec0ef858512161da43d9d0a713511da634f86bd038a0c8c3a3874b0e5e1ccc3e387912312263c3b485c7139a1a1c23e84a28ed30a5413991830d8e26fa3a4c1e10b0a1394273800103f208143d9832905860af44e5890b131e399c0668613021e16144be869f0ed2161425a83670e91399e2c2890b131e043c2c2888d00d2242a72fc1cd10b51ece0f08585000226a417885851612242a3a4ce6709e2011c8ff823d047e196c75141e189b600040f08f8305e21d244be87b313960b0c724c90b13522c260e2885a8f67136c272900f0d3e1da62e485c713722f544e6474989b608146a881f90ed212d425987b30e920ca4309905b096a12cc35686ab01c20d8c7f783b706b6160400b805b1dfe419c8a347498f66081483087b309b608146a881f903b613948078769096a12cc3a487cb0b020f2c7fb47cb897212d434f86ab0d4a02f47f4901b1e411d2616082f1096e12cc2b38ff70e9205fc724828f1e5e0d8c1428fef00320edc1ad474992ea23ec36087488f67136c1028d5109ca403c17884b70d3e1f2c6e780d310fe1ecc161888f0b92171c4448f9911211ece44286c10ace21a43a4c1c506461ecc3a447cba01e159c584832905860af40bf8e4919e21ae48318f2f051e397c3d987caa0c70c1c1414e5f813625c26c6c87f04d625d2584cf6f0afe0f3c7fb43bb911209ac4d141e189ce078472f8d8c83c30eec10281e1161241860e786138c26408e0da80ec961300041dd81e1040a07e44be902305860af44e5890b131e04bc584505ba12a03cc636c0bf0b012c2627384b5096631b45848581076e45347ddc36506ce3eea584c4b51dfe2af41848b08a04700041dd8fbe9fd302f477f80f3157a0b5c0d2924c9f7f26a4485899f838a267a71bce3721161d3a4cfc2f110b71b0c42d41e1933e272c102897d09ca139c34f81e118ef171c2e489cd1f3226e2584cb090b8e27324cfc99f058626a24cfc88d04be25ac2bf83cf18ed0eee27380010776267c72fcf511ed60d8472f8f5c933f1a9426d84e50c66267c7e38fe91f7d0a4e13982929fd31a9426d84e50c66267c7e384b716f6144c7f4424f8d3e07ac127901b872e1a1a7f4c69f135609844b681eb049e1a1c1cb8f6a9f8f074c848499fa14e267a6c6c4e71a373d441b38d04997334140698d9c933f3dbc2bf83cf1ed51c8e4d5870784d6223a127c24b0d3e1aac352830f02ba05ec65c824e8777000425a84b3040a1c8c1948d1b0e0e41f407780ed07761602383c2bd05860ca41028707133d34368a4888e8e0f139427381e11a1a33c42e485c70e0e224424888888e0f3634383849112091c1e24887071312034c0874d8d892626f2320c6410f2d33c619082f1061a3f1a4cfc2bd05860ca4102899e953b256c131887e933f0bc419084e515723f1c27384b703c22a742e38891060e264c141899f04ea33c40698d8c9f8f03644e74a9d953a260268dc0010e460b0c19483211f8e346a7efc39721293f1e194820503f212d42598fc70b023f7605f83cb01e53f1e25a8eff1f670c1c55e4e5d92f226f42e389ba9a370bc472e84e51572346c54ec51301b11c8e10284e509ce2a743918fb31f7f347468a4fb38d3e07847d9826b10fe223c2e385c91aaa3e644444fb38d3e25d44d585c70b9235544d18f9989221a1a391c205096a12cc3918d1d0b0202fc647472389ca136c352863109ce12cc34f8f6f0afe07843918d551ccb)))) (q (q (q (ReplayFast.packedGroup 6 0x35447f083631fdd3f7634f830b0d193ab62e388a899a73ab466983671d413cbe0e584a7204e035a68dc11d12f931b60f582c495072614135888085b3043416c414f8bc218c20a5c14f032a052a3ebc3611b81037e3eb866a816743b484d8250814f0d6c06282508003000405980a71a36037c7e384b515063fa4830905f079e15fc1104a839f8e2a0a06fcd1b014e02cc00080df09ca136c01a81fb1e5e31b407180eb0d4a18cc03082f1096a3fa47ee821f05ae0ad485687691cbe418a856c26704ba34f44f0810f122d3f767f486a50c661ab435580d1037e114c25c869f08ce11945ea8fdc98db073c25a84b3215a31b2854c46708ca104c22d4f2f83f600d437a90611e5e01c2830cd97046e3daa06fcd1b014e037c00043c184ce09a446940e584ce09a446d40df806212d425984e509b607ec541806d01ce037c07290610b0205c41e04d3382c217ba1e0c4b909661ab435581bf1a6604fc09b835d010a0f02830c0df01ca00c4352863309721ab435580d11dfe06fc041902508ca114a68dc0a70166346c83050679436096c4794fe99fd236741148e88a0c72a644a1876114b5367e6cf82371f0d418626d84e720b71c8411b904d992e366c1b38d909fd308dc1158d689a37029c05984db1a351bd637a826704d2097444c4d1b89ce2dec25a8fe90cb6346a7f4c24b1a353f7e7b585851ed1346e390822b1d0e331c1b38e7c8e43346c7c140a7840a029a138cb250e4209c2636cc6d01e13f768128219061d3e2e50e825b11e93cbe35686ab0afe03449099082950705c435686ab006205ec5414f2d809e116a757c48b0d0d37460b482ee9a9317e48268c3e9a8b030483045878d7a07142c34d3b8646310430c4a69826204bc5344d2f9a9240241b38fd89a47171c90a84a699e3071c1d644318b8e10c21d6c5f9188d055e1328a811532072c05886bb075e29b425340d99a8a34bc69140d1835e0344128407b81b22aea031c5c70d6202c40e186150f9a1f0c37b874103420c4c3cc8149029a0eb407c807b0c76046c03181570d9931de43b825b12412c8e458825b13b123b602d844f06b90b6616c828690eb28e4309c2651161029e00080b309ce136c05381f91e5e184a3e5c1cf01e51da651c825913b1184e30983cf0afe1bd415e82c30ed222c4479887711821d860e387608ed3096c3b446f59646236412c889e8c270bc425a84b30dea0ca458c86130b020ef41cf818507451da650d89e712421aec8a847618bf204bc35d87ca8c271d843b486128deb1bd43f8856704ca096c54c89ff0d762c642bf9193068e2a043c480b121fd1bd616086f50fe3236458488768deb099412d894314b627fc0e58069187e15fc69d86f5150208dc37291308fdf2f5443a47cb894e1e34293c6f30e661f1c29346138afe1ab4355835f2136005c3f7452796fe0524147861483cb16147e240a7800202cc0fc84db09ca139c67887cb06520af463b84b70fe2184c07081e5096a12cc47687f10c2603840bf84b9096a12cc35686ab1dfe2af416e8219037e029c3b08dd10a4e3edc2c28d2f1a51374613e85131ba131de26d84e7096631da6fbc27516fd37467db8d4498ef09741348dd1114221ac63b88949ba315fc1e78b1906ae1da43b0c57f0ec11da62bf86ad0d56113c59b8017018a1da26a9c8a510da09f463bc5f9038e1afc2898c7a8f9733c400080b304ba09a413384db09ca0bc434f8d530f9634f44ea851318ee280c343847d122e1ae434f849f0f1a1cbc6778bd513f11f2e0ed81f909ca1f2a6a9c8a91132236c2bf851318ee237446d85130d3e0f3c7f98bd508cd33c6059825d04d2099c26d84e509ce12cc16182c11e5e33c2699c18515723e2a678c6a50c6222a444c88b910e615fc0978cf09a4f172c14d4cf1879e1afc0e384a716321e341ab86f308ba052408e88d299df04742e4829a99830f3c58c4c778a96171c8074b338d62171c30a4a3b8d76205e0e384a6902b04bc86140a788ca029c81247f1896a12cc82d47ef80b61da68a3906704a11d8659b8357002e0314599914705ba09423a4c1e70e4209b2394c3b700ba0d6a32ec86904c623e232cc95d04c622022d3c90104c223e22c4c3b31355161e8c4919f06450ece130896c849f1d8425341e18d721622068c2dd0116451a059c7490166034485382c313960af44c7890b028b17e40e381438d7631ea068c0b31f7e0002059c0b3214e02cc0f0874909b61394273800101a203340a2824f11f6050c7c28f4f1b3617241d94143896a12cc7a78f6901ce050c6818581076e0d8c7ad424f819a093c7c28f4f0b9202a46cd83b3977e0b363ad86e30005093e1788b0912e9051626d84e50d4a18cc48686a50c66267c4d54143896e039c1278b7a81a3136c27286a50c661a7c3918d8d21523e12059c1e10e92136c2728001096e081451d832905860af4059861301a2354c69c80e102fe32dc0a281e519de0a3c0a188fa83cb1ab4355828505060b6408481be828b09f4147906319dd034619482050586076c0fc84db09ca051447d80d10c2505161948205057a0b0c0ed81f90b0e136c27284e7028a079430984db09ca034625a84b301a107964b885f9062a184c25a90430c321f0c0f2857f017e256c32d80f3047e0edc74f83631d49079625a84b30ace160477f8abd0f320c244c08fdf0cb2) (ReplayFast.packedGroup 6 0x1e243b6870d075d053e0e3869f0ace0c1435a84a70f121db41d7834911aa277c46d814f13ee234a0a7c6a508ba053a4fbc1c70d6a129c3c6877b023a12142e58c5106c610424efc347038e1ad4253878d0f8e18443b085c7117218543ee869508ce0f9c5b6848111ad1fe644288690d3e157c58482f10602423c448447982a600042ba84790ff2099412d89d48ff300042ba815323da11e60a980010aea1fe44ef826504b628042ba826504b6245c34f855f08f23994501447980d215d4132825b0ae627dc05881c30d3e159c32b83050d6a2c9c8c9836d0f1e1b9406b8237188627f40af848d08f1277e3fc80010aea054c096869f0abe277c08d8bd518fe097c4d58e658bba399263fc96112ca1b0c08e919a93bf000428e85730aea159c32b86b513be097c05789a1135601a48c9878d0f121bcc3b683af068e0d244d286a50296288408e82c10fba48044d184170c65277e4b08e95161122ee24791248ff3054c00085730aea1a7c2b387f917aa22ec132825b13f2245c08e86bb233522ee3088467025a072c40e84530f120b143b688bb1342097c4b148bb81620ebc1a387dd1176097c45b89669177269445bc06920ed1fe62b985750d3e159c3fc826504b6245c6a38a0313ee01a40e186bb016231447979077023a08dc4fd89f918862db44fe47f9822e046e4b7825f1359045e09686b102362c2408b412d91f2097c480411b8d620c04480811792c2208441189a100d202bc3be8f2f00ee01a4938914f0236045c09687efa46a02722a4c21104ea39e2123d1e30c29054e4ef8153000215cc2b3824710da22ac63f81c7016e09f440e87890eda0ebc85381c7103a1e343e386bb057a229414fc10f06ca026a123c1530ace091c63f88790d760a7c80f90ab03a221c443d9091057a152443787c30e3317e41894549857a18542fc886e853f1a7c2e385c90fde21ea123c0010a3a054c4ef90d1048e071c878901f215607441789091231e0af447b88c3119a1ad4097863d04ea49e425342478ae6131c2b390f1203e42ac0e882f121220af40e3881d0d761d843c4878b11761fe445b88c50e321ce43b687bd016e084431e85c706260ebc123866b059e0d342a4829ea1a321fc868927b111d43464348761123222024efc0010aea054c63f8893114221ac3b0889512330af4853415382a6096c00085730aea159c4ef89111232072c63f80b112461aec25387890f161db43de83af21a21c3479782370466407c855891524b62492386c36306ca1c32868c69f0b8e17244928bd51235277e000815304b615cc2ba90f1203e42ac0e882f12122463c15e89df032627cc1698a1e93bf01a412d810f229a27ac4ef819d05a531fe000851d24f5207635d84a682a70c842b3815311f6407c85581d111fe243c848918f21a2243447e85f90d62171c40dc31318fd17d639890f682a749dc057800102a614742b9927b04fa157c4bb80690ace1a9430886bb021e464c797877d12e21e34049836d057a04ec3bf9091166e45740d2897b0fba116c23390a9082a0e9a0a9d277015e43c480f90ab03a20bc4848918f057a054c4e789910be71ad48a8415380d200042b984c70ace1aec087926123263cbc62889931306206c40e89870f12046c31e83130efa1ce40a985f30bea14a48a9527b89ca48b293cc78d0f121ccc87bc739054208fc16744a1a1ee128293bc0010aea23e44ad857503a242448c782bd12da1d844ae527589b61672754cea906ce3a72939c13f05750b4e31e806903861ad4861919303321e243c787390dca0b4c11480d6a4e31aec62847d38abe0002338c7d30ce1037e2fc80de9a8b35148a35263931e043c4e5407ba1e242ac0e882f100f5497e35d81c70ec2129c52a8a7124be1e2a06fc63d0626037a92fc7bd24bd49860e38761094e1e2c3de901f2156260c4c9925f8b8e496e31e866aa4670c549195255a0ce272a923ca9d246f09741348892a463270435f82e29bef48c412d89e71bee27c2918c8c1119637de0978df69b8b19ac34a861483c3144c0f04c9f993e37141b38db2a45b1a9416186329a1b3434914c25d04d2228232cc659244709741348894a21b1ab435589e9017a0344886521da43a2642780c88f1e02264290ec12f2181485e90b89428edf1dbc1d7521784ca21da90acb09218a043c17a812914aa073c8bd5213839e2c4239dc73b059d41de098915d20ee0532902c4950d1535360e38d4ca3a31bd47b75115a1da44528aec13122b9473628981cd1a99467e52d8a25230f0bfc72f515d8692456e2fb8444a2b3071c39b514b8d7e129a89dc5131a9944d64b882f3130544ce48081c7120226144d586bf0e6d03667db80d89fdf144c7f751318dea3dbc4468d4f9a9e26a2000c4e1000143b687190eca237240447c82611215296652c911584ba099c48b4a59928609644904a2198a2430c094812f0262288452c811d08b2117452b510d837e04a486050ff8a262a42876c1c70ace3532871c26704ba144c5004d4d8d7e353425350d1857a2402862c6c32185430635f90c2a15b24044ba89a3135a04743598c50a13719a43328f80a0c7119c1ef8464a0c31aec0a6904b0c2912b603a84ad0429410e09f82b89b830d8c6e04fef8d72410a696cca51a5a373a3ebcdcf0fae36ea443c9a104d6221a7f4c26b134226941a48aca9aa3)) (q (ReplayFast.packedGroup 6 0x66e09f819b24011c2e1f28b688887159c80f90ab11fe0c4c48743ed8f8e04d42df9182856b20642624247823a1724123426d83d604fc82a819b8b760aea0cac06f03b903e607c81950af215f42bf80010d4a09b40cd8901039a452c3c6877f056a3c9c037880712064a0489b890708aa0fb42f781271cbe0bc40e780a102b6061a15ac1cd22961e343af85790afa15fc35292810e161c8c030890311fa241c0f582c122120ad428584428e4723f405e81eb05821e4c7f5470b859623f222ac45d08a9066e000819501f202f4136819b025e197c382c06121810eee861834d80c2197a0cdc1c722961e543a680bd0d7e15fc3528015219a066c16a865f00c2397c9428c5085ab02f42bc86a503d60b0477f82b90f260ad4094827f157a03b403090c283371e243b687390f1a1dfc4d0898503d60b041658eff05720ad44d2820f025209cc13f91131d4626540cd869505a9005600a81dc84db03e435f85790afa15fc00086a504da07348a5878d0ebe1f1c1a683bb0e0a24321ddd28111fa05341528903121a0184483851322110d3613681cd22961e343e380f90d7e0d341dd8e5f025e3c84382870b04f91c16289809a869b00042bf857d0af21afc07c826d039a452c3c6877f0f8e0d34352814d054a018491881cd22961e343e386bf0d3e159c28991cd1612413c30b854505e216fc332868913850eee0e6914b0f1a1f1c34f85671322397c28991cd05e2185c2a285bf0cca4a1a1a6c82724fe13148ae851301360cfc19d882b2402207a136c1951202000407c8195104a43344d5857f134215f4066823d0af21a940e3881d0f1a1dfc3e3915d134a09b4152c1eb029a04fc09082bb1a72480207cc1951b1615fc07c826b032a07348a586a50afa15d41e780010af24814152834d15061e543a686bf025e2c247908d8d05e21a7c8be811d1aaa42541dd434d910e0b04165835711160d247aa42a5832a03e40e6914b0f1a1f1c2bf8575079e1afc2bc857d00021a9429187230a263fcc04d8a8303d6362c232813f0e920aea07cc1950afe221c35f85670d4a20844118885039602c48c9877d0f1a1e243c786f30eda1b947f48acb069a0a946c5806901ae01dc1658a83062a04bc36a814701f200ac3f742cb83d60b0482142a5832a15fc44388850d7e464c3c4876d15960d1c7f480010afa15d41e785230e46144c7f98d8b032a1c8c000806908ce043c93c8a8284f707ac15d8eff04fe2af20a6c0bd03d642ec0ee80ed002206948a3827f057504662fc812f038a0c443c687890f2a1bcc39987c70f321d340a4814d054a0a8c04d8323023a046402382cb164a1c1413d528983d60b0410652878d12264a942c2f1022a25c489a811d22fe073c0ae818b131212544c952058fe609ac899c825098911561f0845708aa04f41ad50958bae4812385c11505e20c04179811d139e26740e7815d031612544dd426d8d7e09b44c291330e3a043c385809a9fd742ec0764d39867e16ec2624749838e221c6c6914b0f121db43a488850fe6397c13f82f311051d261358acb104a0d1c26285bb240106560ca819783a2463a0cac5750afa15fc0008523032a0d5c23281971206243448385131fd5065e2328d7723021afc8a790c1250e01847db9095072641f20cac5750afa000435f8d77064215e42bf823d0d3e159c35292851a72240c48688fd0a2617e404d8c7b0f9a1f0c0cb819503961d0439883af054a0d341a58748a50b42440d2928508b6116419f846707c2131269cc1c70d7e129c3c687c70a4635dc69c928703a60cb4944812f21820184945d0bb20f94a2640f899112e2131428983ed0c2e16fc2e485c71312264c1f08309050216f2943c88f11023c063b0887e9a73033403483cf1e02144c1028d389aef0af46bb81eb0f254a161ad9283801e07724edd159021e276c04d5281900e131293fc82f0989209e41384c4905320a4262527d8bee1afc63d8619032e1f343a09112888716c431941358bf604d434f86a50efe1ccc221527b8bb61a2a01bc131006e460c2028f20a4f3480419f83e12199186e1f084668887110c89183d104e616f230bc61b0d22185a3f9c7f3098949de2488ab8a0ef41dc5015275911e097c4b65261819606fa6a3c5c70d7649824fdc6bb24ea09946a38a030b8e464c3c68d870f8e1214240870f13f227ec4fe52759146399444c527184ea1cea40dc5f9103539762e48e5ca4c3127c6c3c78d0f161f1c3de86150d2a361a92dd17b246b021c11051e3879a16728a9cff31f820d847f35125835a116a87bca1f13ba1d844f550d1838e04bc250508f816e1dbe09a876ea0ef28042e289f89cf339e45068e958b9609f273cc5c70b8a275a732c3031cbd37164ea87c986061f2263fc3031611311e2e38dc493f72db44fd476f869217ec3b74bd5860238da510c6b5038e129c3ca874d0f1a1bcc0a68a21025e45fc4b84b278d6a430a4fbcf691eaa0d847a349df91f61f4e1808e5e88f3105422d41538b8e17144bc414f822a196c0c340018fa6000493a814f079a00020a7c0010aea054c23c814f115221fc12c88928ff3071c62385c50d2a19b20a7c47902a600043fc857511a214742b9855f029d2346435825910e5053e0a7870d85fe2c220a7c69f0ace234444c80b7029e23745ea88d30e1a399446d470d823a071c40e85c924e2) (ReplayFast.packedGroup 6 0x5240008117111a221416287df90fe2c2417882f3003a220a08bc26d022e0b12207c1c7103a1e343798c3f12b9045e07c8037a3da03e40a48d4f000200dc20782f11612209408b90e7023617d62b0871c881f03e40a48d4f00020074207825f1cbe0bcc4af440f806e03e40a48d4f00021a7c41290e7022e046c24a927a822f03e40a48d4f0ae6159c08b403781f205246a785730002159c2fa803705e2007201bc0f90292353c2b986bb038e1a7c2b3881d0f1a1e243bd87c70eda17d466187df04be02bc4d189a1023a172401b877d075e26941b68347240222ec1e88999081d1f7e4af82f312c117d60e3881d0f121db43c687c70d762c244b089a3134202bc08e85c9075e31441b28616803b15bc34f815d22d20bac110827f003909b613687ef111e429c48680f912da1a7c2b382bd132209f409790ab21e2407c4e782f1133a1ad431e8275055617d44e0878916da1f7c4e347ef8fde429a40cc6bb13b51fbe13688190fde23ea40cd0f105e2407c85586bb0d3e159c40c890f11fe0af431e88fd055617e4483923316da242240cd0f105e2407c85586bb0d3e0af44c647ef8d760af44b8915110fd007600e90e68f27158434345a78ec2264a136d0ab21e2407c178826d12c62432136c1d1212243c4178901f2156159c1368869120a243c47f81cb090a18f447d85c907cd09b635d82bd1035052607c81490b4e1e4c13681492322074c19682f10d3e159c855901f07da23f448688fb121e23fc35f85f90c7a48cc155890916da241a3c9c26d029246442b390ab203e0fb447e8905121e243447d88ff0d7e0c542fc85c90c7a321a2c4c8191341052607c8ea304da073c0e386bf0b121a7c2b386a5094e1e343bf81490f2612542ef90810d0e0bc42a28d4d0e32142c31986310582117442d88b70fde44dc4d0479381f23a8c22280f91d461e4c0e386bf094e1e543a6826d039e45fc38c80f91d4625840a481c70d7e129c3c4876d0b1209b42b386a5134202dc89c9113068e1fbc22e84590fba06d41a68a2082933a8c07c84451fd203e47518659023a071c35f84a70f1a1bcc2c4826d0d5a1a7c35586a518a205240308129025e04c445b87ef058204ec15b82b90a02435455387e906b648027f4c0f91d46196408e8793090a071c35f84a70f1a1dec2e5840f07a21e543a6917f04da073c2c486a51b0e42b4937812f00c21fbc45b9201058204ec59b83b7225d3a8e2c4919104d9397605090389b0f071c08e848524d935560e38f2095fb073c38c471d8d3e12542ed86868e3302fc05483cb01e1162607c871d0e32162445b80f90ec2111245bc95d04c226120a9c1531cba260238cc26d03a60cb4178871d01f21a7c2b388b72156407c38c896d1322273c4ce827d0d7e071c09784a58c7a09d415585f513821e245b684a5138d1c6635c826d03a60cb480f90ab05e21a7c2b381c7094e26343c4897113021c644b9498d838e129c3b0878d132626343e385c716da1c3c4c5498d9326260c4c685c7159718f424083e6950714c42b248b784da074c19682f10e3a159c855901f116e258e4dd89cf133a09f42e5863d0cd922de35c881b838e206c4de89931046260240dc1530ff2262440d8996904704bc2fc8246903309844b147238926063a38ec1c701f2208c2c487230e3a12540e38819116e2ae238ec0f9088a16243c985c70e3920662b3881892cf14ec32d48b78b7e1c7635c871c910f439430b482387da09b2410cd87094520662a2913a8fdf259c13089a48f2726b4130896e8e9313dc291472384da03e41f685890cb2071c35f84a70f1a1f1c22285c90cb91c76253878d0f8e197628986168cb3259413089a2888b25d4130895a87db0af47e3426d8b0603e48e8819701f234342c191d10cba09b43b0924685ab15ec57e426d9232196207cc001047a15fc2be857501f220b4866826d019a09bc38e87030e460fb422a89bf121615d48c889a9038a15fc4d886c3094e1e343bf82d5226e263a1f6c575121615d44e586bb105a43340e38445137e1d244c783ed0f1a20723a4c1c70aea1e4a222c1c70aea272c35d882d219a15fc2bc857d047a1a94222472381f209b43918575121615d48c889a90d861d244df80bd02620eea3a4c575017a1a94165890b131e04bc8c889a912161cde36183ba8e4715d407c8723121615d44e589b9137e04c42fb8575038e1aec3a447238aea03e4485857501f208f413680cd04de1c743818001105a43342bc857d0afe1a944e5823d038e1aec222c2a5131e1cdc08785f9241231ea136c57501f20004136844512151a4e0e188b6888b15d444681c3105a43342bf89b10afa159c3918455137e04c405883490d260ebc222876d0d220c9222ac6a508a91c8e2ba888d038620b486689cb0d7620743c68723137e1e4c1f6898e8f2704c440e878d0f8e1bcc6bb89a912fa2c240a482910e1d1c8e2bf85751362223405885670386272c40e87890eda0ebc1a392790e451d26123897c84db15d407c890b0e9203e42ba857f136215f413689bf06920f3c1ab8fe68e9303e42ba890b08c209b600080f904da15d444686a50596263c07c85750be61d244e64147a1ea051a3a4c12f229e1b0c85589a884db15d44dc882d219a119c4858575111a272c0e586bb094e1e343e386a504da00dc4df426d911a09b4391c06924c5))) (q (q (ReplayFast.packedGroup 6 0x9a43fd87ed0ec21fda07cc5751aee433407c885704ca200207cc26704d21ffa070c0e124020cec86640e1867e433201bc1c70d6a1214251878d0e5e0c1408e8d26803b000400e8149006e14842b885730ade03e42b386a501c218dc319845d0bb2177c39b9281104e0a643ef81c70d6a1f2a070c56701f205242b88573003a00dc00081970582038422a85d9100e1b0c0e6814f08861b0c0e68151026a442a0a8c97b0fa6270a0a7c98712ba1f2c4c540e19736077201bc00101f200740a481970a4215c42b786a5006e0ad431980e1250224042eb89df121d03862b785730ae20ad429086a50c6e11841888197029e0564070815086231a9409d86c7027e2cdc69c845a829f1a9431b84610c6620a42d886c7029d0ad60cb82c10ade053c0ac869f056a23ec4808e5f07c20bcc178890f11fe073c2eb8689215e164486b42b5832e0b042b9856f029e0564290857102a203841ab8461230243140308b6b1f6d05464c28975056a04bc40985d7135903863618311038e130c29085730ade1ab4355856710b6129c178878d0f121bcc3b684a1161e431408a811d00c225dc4ad81cf016e44e436a834702a220940c380e1014a3972250c2f10d3e1aac094812f226a073c92d9168856b071c4c28975025e047440984a10f2626b20acc5710ade4a0440d82b5025e204c4c687de829f24144d1898912f2071c361885b025e0bc417983011e42265c4de81cf215e05740a7403781f200740a481970a421a94096811b038e05643f9863323de175c08e80370d6a121425187950e9a45fc8cd88848fe7007407c82c1105604bc3f98984905703e400e91ef023a05640e38149102600dc2eb8793094105660a485710ade00040ac913290271ad46c347379056439a14cc81321cd052607c814912d60074485829912122bf48c889a9136207142b386a50d861f2c25389bf0f1211743b69139068e116409481b50e6d0a660a4890b121226644d48299131e04bc4dc81c50d86346c7904299829224244cc89a901f2007400082988e5313fc3944299858226e448581c5105a25ac2b386a50d860a644df84610c6a18dc27b87cb136215dc26285d712fa0f844e647cb869220bc2534299858220b4356869f0d561a9482186c70a020a642bb80bf098a34e42d892010c661ca410187ca85331ab4355869f0d4a0b0482185010d8e04ec59b85810fba4804260853b0a6204441fa89b9038a1b0c253878d0e5e0b0414c86291cbe1a7c1788689243631e214cc2730d4a18cc2df897d023a0a624ccd191003924260a4801d01f222340cb8d4e905f29b489c482596d62c62403c9611342269484789848f271a7c3c947f392ba097c440479388fa1e4a1f0c48517a90a7e25e84c10b0105662b8856f01f200043f990e704be204a08dc9a312ca097c44440378236224200ec14901f2000434f8567006e0a7c00e890b11f2201c48689010ae6439c0e6890302b210cc35d8317121e129c3c4876d22720d1c1a4890707c22db4900890911fa18ec6064159921a24140ac898d121d056648081cd090a1f6c3ca874d22fa23ea00ec29f006e0524000869f003a272c41789ab21ce056441284950bb634743454825935609f425289ce82b326ec4c689ab0d86071c4e7848509461e543a6917f04f9054e05484970ee2056c0ac85ef197d007601b829f003a054c4128999086712540e783cd0152158422183a9176e10cc0c44999806e0a7c00e8153104a26361e680a9092e15842ce83a9234203ba412c14912fa43544cd82f31611054e0a48001135220944ba90e702a61aec0e385c9023a47944d283eb134e11fc25188318f1a1bcc3bd87c7029610441b3861687d70fac5b947c3892e158455c461b83be08320a9c5f51345007601b81cf003a054c14f8149058a1f0c30d883116120c042078970917711f4385483192ea1d844c2401d806e073c0a9829f02921f0c00e861b9062258a00ec149006e0a7c3e180f90002186c00e830f19162c2200ec99f0039186e4ba88bb1986186a45dc01d05e2186a3e1c9a9139a25f4252c3011611054e14f84a5058a17a40a9898c894b052414f84a501f200043e1898111760bc400e8c8a931b119c7bd47c382a617a43e182f111762c244d648bb8ff21fbe72f89a28f87007466184671f5112964d489cd1372396c3fc429fa1560a7a221c69f11750a7e14f890f0fde243447e85f90d7623ec2e3861508861f0a14fc29f094a42ac4e744a5853e00dc3f78991025e26344dd86b5038e03e44b681d3065a0bc434f856704fa407c252899c931b1ad46c3827c92c70f343d7481f836a03ca14fc0370fde0a7a40dc81f21cd0a7e0a481d3065a258c2b986bb05e203e434f881b053e42ac80f898c853f071c40e87890eda1e343e386bb0ace256c4bb8971053e44e240dc6bb0ace42ac80f881a92c7263c3b0897c8f5f02a424980ef01e22edc3d781890066466245dc5611f311fbe1f680368c37071c40e878b0f7a1e343e3861a8fbf20c4262461b8d76171c62386170a8a0f34285859c84db186c22c4117879a03ba01bc14901f2000413687ef025a045c01b888d110a1f7c45bc40f110120668bf85c723f5103e0e3881d21ca206201bc0f904da1fbc0968117038e20743c687c7006e103c40c825f130900de07c8037025b04b443447efa4ea26aa08bc0f904da) (ReplayFast.packedGroup 6 0x210a123c6bb144628b40f0c5f906260c9200fc06702ae071c00e80010d3e171c0ca847d0902067c4b1833f003e130c5b482890bce21342a48852833f007400085e908ce3aac11490bb1b99066e033811900c6053c2b785730ae20fb405b41958b8e1aec41040b78d76071c00e825b00021a7c2b3901f214e0af405b8805116a233c46284c505f217e40979233048e23c422a88e6816f1aec0e3825b062e065445388a511561fdc31e85f9025e0eb405b84c50f3a22b40d0845502aa22ba0cac6bb038e096c18b8305006e171c41086bb038e11f4240819b0bf20cec3cd863d118e1ff40ca88c883371fec45e88bf032b1c2c262414f8d760c5c0ca81d3065a0bc480f83ed029e29443b08a70829f1aec0e38567029e28bc512863d0bf21e643c4881c829f1fe40e385c70ec22954565800114c6053c5354195803a096c18b8567164623d40e8901f2122232c15e863d1bee067c460414d890e4672031d0ab00c505263b089e280c7019c08c8063032a074c19682f10d7607840a6814903a6066c4b141e187da018a0cdc33d0672124c05483cd074106560e9832d05e2000450e81c7203e1fe44f889d9141618f42e383e7090228540a7c15f17e20772031c11900ce0074000856700c624640a790f70d76071c34f81950fea224c44a90e7060a0cec80f84550e7a225c532889c832b1aec2b3901f21e20bc40ca85f90ec2274c8c983130f11065634f883313a2439c22a8d47090227920a7ca1d13ce071c35d901f062a17e44f8863d16460cec3cd40638232019c2b38919029e15cc03190f105e21aec0a64063913620dc41c8a0f13c6281418a85f9025e018c4eb414f943a282c67889e68233019c0ca814f023200742c18001015243540ab874921c643b411b822b1ae90656855814f80ce046400e825d0d3e159c0a78d3d04fa0fb44f4812f03a60cb41788a1f10262834359901f13e618f41558a1316da285c8a1901d14c9055e29d821e829f019c00e825d04ce053c501854b2229053e00e81c704ba159c0ab814f13b9055e08c83ed003a097487b81c70d7200741f0881c829f152c89d414d838e1fe44f5882313b905264f1876113ad0466686858323a242ac00e825d04d2228c0e386b922960f8492340f9802e03148a340e1826217dc123407b860a22a2033c575003a019c03d80e112ae099c4a240e180f6019c2ba801d01c2250c8c3892c81c301ec03380010aea1d2400e826704d2202c43990cd01c224cc16285130ace07847bb85450a96119c38e894681c3144c40590cd0afe24f42bc857d0d4a0a9493e894080f7000403d8fc7040a4a2a03dc0670aea007403d895704d221e203dc57f0aea019c00085670d4a1aec03d881110ee203c4a4880d219a072c058859f094e1df46bb878d0f121e5449b87330f8e1db418a85f90ede0ebc3cc8953068e0d2c296810f0252026c5bf8615125a1bec28882750b8e11b4320407b80ce00742b382691aee21bc0f0854b0569019e2ba801d00ce038403d8a99230e09f203dc0670aea038403d81d304fa0cb46bb8a6f025e3c9c03090c3230a2c9c34886f115761cc418482a304ea29f203dc57500f503862ba80670002007413380e1029e039407c90cc821f09b422d40f98d7e03e452e812f017a0eea07cc57f0af215f4352814d054a01841718a9081c3019c6bb80e103a63f1c19680f90d7e08f403081ff218604bc88640f99e4e03860338d77003a09a434f80f911860c4413e4067803a00040ab80e1033605242ba80bd047a1aac2b3827b00ce167c8664067819a019c0ca8a5a80cf071c40e878d0f8e1aec2fc8761021e456404d861500ce2c9428882710e1231fc08c86ce84f7215c0cac34d242905262ba815700021d243528195053208140a640e18292000400e81570336071c40e878d0f8e099c2ba87490af215f42bf86a501c209ec28982c51ed109ee13d82a500c211948a68ff3026243fa0cac1eb032a08320a4c575038e00740cd881d0f1a1f1c13386bb00021d242b381490a2644ec30b809b0a8a152c11b85bf14be128455c4149800200740ab819b038e20743c687c701c21a940ca814c81c3099c35d90cd0a26052404d80e1109512861cb849108ce37220cdc15703a60cb47e380bd00024a2c35686ab00c207fc8a680d12255055e0e380010aea1d242bf801d0ace1a941e784a101f2128c43a8761230e467c46c8a8103d61a4c0ab8a8f068e066a251c01d0ace099c134851322763fcc2a2854b08ce1c7446e44a18afe15d400e84a11aee071c40e878f0dca128c4608a61144a01a405880d72156407c11b823324bd128e3b0810f00d222c2250c57f0aea0f3c0008749003a09a46bb81c7103a1e343e386bb0ace354c3b083e1118a144c89d8ff30c2e151423385bf24ed12262448235044e3a22244ce7b04563cfa22ac4890e150f863c587bd0f1a1f1c18283e084f702f407980ef034a09ea221c1c7103a1e343978cee87c3152c623407b864201ea19dc12f0bf2149a188c12f038e1afc2538f210f160474855901f21e21ef447288f7119a0bc42a591430cde22ec47742b5a15621ea14cc00102b300548664151800207720a7c85904ce219a0a4c6bb04ce202c42a81c7026b20742fb925c81f315d400e800101f243340a4801d0aea04d20a4c86704d2200a09ac135109e20443b08846826b)) (q (ReplayFast.packedGroup 6 0x101c6f4472b881610247744715817a03b2297c52f0e2a1c9238ec5290a563a0238cc4ff076e1602387c3950d151c36763870b9d720d9c66b4709880e0d0a37dcc9d06c2328a378c07d239d1b4620383fb1a85012e02586d08dab37ec70684011c051b3e367840d08063dca367cf53080a3d22349c693196232d42008cba8d271a4c20684031a851a4e69584051a411a46787840d1bdd19be8708405081a3b7a336ceed1dc20d8c67246499dda33941b28f0a8347338477e83671db900de0d1803701e62c4402b46418c8233a466e836119b519068c5836506ce3b6231dcea9199d185e6878fa106ce3e322ddc24b01bd0ef61de9092822316ec08845f59d723aec1b18cd68b3f3b7477583611df915be73682311da9152611690131ced11e623c84648a5b452c28991048a4f38e42008e288a233bb478583611dc10c9e36083268987411c6f644a3a27a4222250c3631b7d11b635f911088ab0734361913e85a713d416944438d76348a21bc6bb0f621c3a168cb7f033306641684433889605021f5cc4116650f9e6cb80d319f90f863f4920084bf4784544825f14150f3646988e304c2226a1ddc1cd094d04d635d8134875f171c30b411182220fd21d6cd0706c63d4a155c5f9055500c6018807086d3171c2e488e68697072c0a1433d8d7a423219cc33911250cee8e3826b04c6275219cc8b104c222a2192c6bb00d2453c0ce8f2e862f0c5c8fe887304c221aa18bc94310ee097c4904315820e10d2189c18d084a061a188cf6d1c020a4479b42d3809647fa167c1651a65093e1278368856b071c83042ab8d7a34ea02fc0bb00bd0a967bc85851eed0a861f1845685333e9c7c883671a250a5669b8fc106c63f9a13dcd371f820d9c7f9427189ae1d22136c4d90e91091e00d8286848313fc1ab4211834a408a0f8c017001e07c409b805e821f1a9422d810f067e0b520d1c1a5103d0686082919909860a120aacfed06c63f6a0a9c7e7074d053e2d890bc8103020403f81be823337341148eaa80af015c1ad40df8a76088203dc2752245019e04581be80c74a0c0fb401f803a007c033814f14b201ec855806280f7255c12e892280c701ec00e801f00ce053c52c83ed03a60cb41788567203e018c4908911124a245448986b90b8e152c06f4063862e097449b892d12b224ec2fc82750d76084431e873a806f068c324401f803e053c00e806304b2046403d90ab1532215c01b8153003a42ac12c830b14ee084417881c70d76073c34f85670e322a043e5881d151e1e245b68739225a2a4a01bc14f003a018c12c8119003e42ac42b807b02a604640a7801f2156007403182591532019c3b48a8905e2110a00fc14f003a018c12c811900f6019c34f8567003e2a6c54c87690d620c140e78037038e0654240871915262a045b687cb151d00de3b48a9b060a2a643fc8a88803f053c0318317023201ec00e869f0ace074c19683ed05e2407c01b801f157629bc53e827d038e1ad431e812f04ea084415582cf15661cf439f8b6d0e662adc15081550482068201bc14f0232007400f8abb04fa00dc55641e1886e10fc2d785e6829f01ec1e6814e83270d9c650414f80f600040ee90bb00de03ba031c07b029e019c08c883b1436007403189ff18fe287468e8152829f0784855814f00f60784033801d143e20f40e9901f12c627cc73c81931419053e0a781e183c201ec033801d048e10cc2b083cd08ce2c2411a8ff4848f091c4c641e180ce00740f08a1f1cca28020f0c07b079a15bc033801d03c220fc50181cf21ae1ebc2338e5f044e3a9a0f0c07b00ce00740f08c7f048f20d40e7896283c301ec033801d18fe0f342b7869f20ee27e40e790d7032627b48b482f10ff1064e31e82fd0cd901ee033801d00f60384855819300f6007412d887900ce038443d86b1062e159c80f90f110e20bc443689190c7a084443785f924e1064e033807b1246000400e886b04d2248407090ab0d7620248738567124a407c878891505e2244448c863d12260aac2fc891d24662d8c48f40e191a2096c132891680f70004070806700f6053c00e819304b6046492a880321ce23dc2b988df0ace071c35a901f21e22334178827d123218f410888c3055604bc13a88eb059e2d8c39f88ef02aa2fd20c9c0670232038403d814f24aa228403385730326287c00e901f21e227cc17882d280f700740cd81e1003a096c12c88dd038e01ec12387f911a5091e34f801d00021bd43ff90e700f6115446b863b09023ab41f341e1803a1bd40cd80010d3e07843fa88991146439c18187f91c6e226c24084551139078600e819b04ca280c35881c30d3e464c3ca874d13f63712070c067003a000485586f5033603840f08265106a439c4ea82650d3e158424b868d0e3a0bc422189f883c3038400e80672156224c386889881c3007403390ab01c2066a0cfc01706b50386000801d04b2096c37a87ff21ce22a40cf81c70d76172408e80e111aa0fac46b847f10621f6a0cfc5f511a5066e0cd88a104ca28020cdc25b04b2236a0a7d0ab003d02de3958294803f1aec0e380630232019c2b3814f0ade15cc2b880b703a6428c178901f02ae066c00f819f145229042fc812f18f6430c2538365105d067e0cf89630ec221420cfc19f0b921d84533401f838e159c3fc801f048e258c35d884103c2) (ReplayFast.packedGroup 6 0x115a469c257208a000454148c98a6e2322468c1b504ad233672b823f1d0521d643a893e842f0b248ec821691932eac10f808704ad231e05e8256918b45048a547e18ac2376a2a4c2f11ace1f842a4471f803a165a388c60d24e509be388871f04dd230e1d885c4917f12f425b852283cf08fc0f348bd87620d6a45dc1eb04ad0f861f086c6915f12d426085ec915708fc59448a7885a2d5a0dbc1b70cc2082a13cc407186d06de0db81bb035206c441a8205040e2bcc1b38c7483c703d40ea85a301f61c0436281e304f10f7e24d9166829b0f7c0a648a5827e18340f582ba9143040c093489d9cd63ac41648eb6904b13740ee4619904a186244cc5730792166a43dc1d310f30814848487799da3c641b38ee890eb074443a918f129d21d685589511252246449a80b7203e24e205bc2fb016d019e10e808700cd1b56131856b0d7e441441346cf8d9e1b52438c111240121be28d851f098921b65278096903f0e8440f83a890b3134426684d3201d215e25d84b50a451cc6873859683cf480c0f346ff863a0c7c4ad827512b90a26069809884ef00ac04e420b97ba081c42b8ba70416098418d831f0dfe087c260831d043a006c1448bcb0e6230ac5ad8b1b046e36b460c83350a4a2b240ea86ad184e165c27891bf0992263c4cd82770f45082e5d3873118561bfc5ad8b1b046e06ec0d4831f063221642c28f6f184e082c076485986322e9c3988c2b0dfe2d6c58d82370d5a46dc4d44857863e2e9c3988c2b0dfe2d6c58d8237063a257418d821f0982087400d8289179621b44af46ff8e6230ac5d3831b063a0c7c5c486ff0456257c4ae885712b6281c13a8bca90af215c5fe831d063e257418d895f167a21645e5886d84ea256a42cc6a306360c7418f831916ea2c7c60f8c2f061e1014343849512c9215e18f831b12be0c644b086a305e20bdc164896f17962c7c3444731974e0c6c18f83190e622cd45c486ff044e1ce64b0895f05e6256a398cbfd0d0b0c6c0d481b10632488418791bb0d091bfe564823f17111b260818b8e8adb390c7eb84031ff901262b6908e801b317c0068c25009201e439c885715f119c60eb80750d89012e21e846080930034612820910b100361c9837f07222cac6268c81066a01dc294800d00f2012c01280488097010c0258c8323ee31ca025c867187a133c39881fd16de13d4025867116962dc4639404984122be2006c39119020dfc626852907262cac03b83350a1613bc26480070ce200ac0068af924d630f40248c830e62012c0fd8b6e809707540254049a34a31ca006c3931656142c003802b0ce20e4464084c909de0dfc626852900ee0cd424d8499093a01241b28c3d07b207541ab83590d92003425e8019205a1bfc1fb81e918d60a742d4828517a1219e24d849d02cd216e1ce859890b31ce457c485786c230a2024c49b093a011c0248b968e73126c24e836706c601e40b38c3c8ce303f407d86708e63168c2d0867197a24944635463d8d56165c1c8859a87bb1ad433842d18b420f7205bc2750c7a171c05b87310e720b42193c82721160c9a42ac1a5212117862f085d90989214e873859a82cf13ec1ab416382ce058a428c62908cd213e2d685af16d105a60b4865305d521363298bc28bcb135c2f2416382c6008223dc16908f5192e325864f0989212e2b987488c0b13e430284c4807b00f4814421384660b2411f8212908f14a41b9452f83ae14ba421c5d70bba0b522e2c05d0b8921063008632907f40540fb483d9d363a7c1b28cca8b8b141c1ad44598c12116219fc33f07c6398a2c5c2df0b1516de2e28e948b6716dc2d986ae9077181435785b708b520e627984fb00ae017482248378b5a16ac357449f89ca17b21c6c6b5090a172c31e838d093d20d65f78bed037d20ce26a85228d831b0425148318bfe17f4262482fa1de17f42eb8632905b180422e86309057483c8299206864f09ac19348298262456a34dc1c30d35209e35f9192904b1a642c648238952291c0014821839e1a1463447878c021162376c4d30f0e168c37643f5897613041fa801906b50f366728f0b06ce3b8212fc25f0799207e29a837c903b0d5c120881b8a061aba408cb870a450eb61d68f5e901f0d8c774433b9d8a3b243318eca86730cec19c480d9762095c2bf824090170fec203900480a30084731805104ad20267c78fa306ce3442403cd8d12f9201626b8523097a46ba3ffc5af07dd0f063ff83c104d609944dc47ff8ffe234a401c8f304ca272a400c801100625e4179899690070bfc17a8a2c9003268c5398a368fff238c13388888783268c1e08a888cdf19bc7f147fd9356039454c46918d223b82309c613147209a4454461384ce184a3fdc4bd00ad1cae3958ee31e2a10346f847f7896612ec2b247f5998625cc64489808e873b8c1b38ce6854714cc2b241998e8e1d0c399873903320a8a3f9c69f0b2d1d0634f87ed0b2d14b635c852c89470734251424384863b3c3a0871a8fdb146428e90968fbf001403c47db8a42166a3e5d091034e41123d8c4f723e51e7635f86b515351e6e7888eef06c23b8a3a2c1cd0e890b2e30182ca8f3315b489c47938c1a410a3b7c30b21091cfe7638eb906c23aea39ec0531e59051e0e381468e77014c59b4737880a36d2337d0050806392a261c66f09864382395c72b1bea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed456b463d80f206f40d5849d0c7a1b9c577839324711b9e23e86a1037a06ac31f8393073a03cc3438c6717663194331858511ea01a44ac46c3840e106c92b863f88fa06cc0d581888bf7133401783428b83308c263c36715e90fc60d98834865b0d9c03c418b831618fc1f88c55065a11f435586a117ca4964103868718a601e45d785970cc6161455743f188fa06cc0d58b29031202ac020830d896a07720c5c47d036606ac594818924ae11f40d981ab16520624055849b09320fc4361847d036606ac59481890152024c0c586ab0d42126424e925921761a1c26d830d08d22a7c4708aab03961ad42fd859715510c3623e81b303562ca40c490bb09b601e427784c70d4249643438b930d860cd418680a9031631c46378c210cc614a482c885d1492239c3a987590dfa2ed43d085c104d21452361c47d036606ac594818924ae0cb6186832d0e4d18fe23e92428bf702c42b4854b20f50c3623e81b303562ca40c49257165217ec5a3830d08fa06cc0d581890d4212645a9863f168611a45a2839916a21a1c86c463f965211f40d981ab03120e145a245fb88fa06cc0d58b29031202ac24d849907e30fbc1f5c4b703b90c3623e81b303562ca40c480ab093612641f58b470ffe0c345a443eb800e0ff41fd8b53169247dc59f432d96520c3420583ff081231c41f88c30861b2d4c1fe8407168e0fc459f41998c52436a0c5c19903161264242847f065a272418689a6865b34740c54199893206644db41c9839a17dc1f54199890226f40c582f108fa06f424d81ab03661274185830d12f2265c4d789b5134618fc0e686c3033226241968189012602a444480b10dce07244dc8a1b12c90cb60c582f1061a268c08a849b136a1d3c3a386f312a6241213ac2070835062e24c827503160c8e19189bd090226da191c48508fe27220c5c1b308fa06ac0c6818b015609d419185fb090a11fc0d58499149a0bfc1968a968bf706cc23e81ab031a062c0558275064617ec2408a4905fe0cb454645fb89322aac1828a428647489c6028c0307260e141cc8bff180230441fd84690eee477486f8bc884eb11f40d581b303161a848b7868a833317ec13a819906452ca68b284db08352c9e0988d54963f16842d18b1b984249445e64b0f8d6a453a57cc5590abe1312579c55b0ac620c2565c3190b652ade2d184cf0cca14ac2e987bb206603d410b4ab389ce4592549c0fd08060f6a474c4d70c5623a2323c6471d5d2a46300863495031c441624a6f891a057c5374a7d89ae17b253bc4d50ac9016e02d8b3094e7023c2a0822094df073c8594a6d818e0082137c22904de2ca2535ca650b2d11ee8ce838b08f5299e1f085c50f2529963528632903713f426b9051106e14fc262480389fe206a1f5c3eb22f9005600a8802922f005448b45d7802a175a28bc0150a2d255600a895490df005443745e1802a1782325c0150c95181600a860482c700540b14853802a214a028c01500a11d0600a874094c700548b6492f802a24ba3f6c0150fd920be00a882e906300544184843802a210a167c015059d298600a917283e300540f842d5802a0b523d7c0150f5d297e00a8b5494bb00548ab4a55802a421a0fac01503e9212600a88488fcb00543f24a4f802a4282520c0152131064600a8190945f005484b4a2d802a40f209bc015026d28a600a90248bdf00542f74021802a0082262c01509892896914906694470054828853f0bc112a633184a8944311dc40f4a1f8d3e166a193c1cd064d1ec626b87b08543117415043bb8d860eea50dc575117509e626982788f3b1b0c3ce4a17802a398a40cc6b7103128562b48d4c8167294c059454d89a21532509c0bf206d277e35f89de93ff00b48da4855834e4242159c85505651dce3b9919493f71aec04d4931888e2ec2496c92d0a9624c24f9c61f0d5d27b68f3804f009a41aa4f5c591106d24fe35286308fc7376449f87e293d304fc30690a90fb927964f28d0906ca3e524f2c36306c2345a4efc1cb1891276e35f8d548627073c18944a38d86128a4e8c36315b5271e361914e93833d0c7a7836519ed267e67c83611a0526761b183671eb5266666b8ec706ca3aea4c6c3c7079d262e2908632930f0d9c7524773a04e1dca4bdc603057125de183832a92e71a74345496b8d72144c6a44963880a38824adc6a508b5255e24a843c92a704c4587494f839642fa297c23f0a5d25260ae82e8928f1b6c81a8ae4928b124c21a49418d3a18d249fce4508063ffa49ec69d0d1124ee1cc80f28973125c1d340158972005249cc1ad034a062a49bcffb1fa61004803493586ca3ee2499c0c920751cc68dd818e865f384c70d84691c2d0afe15f8603056e06941974517896612f428b87308917122c19649298792171248fcb410311247654a8b3704ad19e633c86ae922f137440142e182be0b84858424f8d7e144c12742258a7e0b7c112491192560aea484c5310a661aba47fc12f23090206040926091e715d42cd43dd8b960f72401d0cd098a14dc12a43dd890a0f723fec5310a6e4462383c4b523bd122e2c586ae88af122c82041398272115a150c6010541175e2eb85dd098907960f28fc281cb1ff440180e50e0d23c692b8ff691df390c206900a91d7088410e853f05d5237e6bd863891b70d7c25d837c91ab124421f44578c02) (ReplayFast.packedGroup 6 0x427a0d9c005149d06ae002905083330014328418b800a1552081c005145901f6002810280f300143574041800a06fa013c1cf0f5d003641886348017001402d835a800f29cc88e4005833201f424d8461004e01e424e849b0016487c1b08007005e01f40028041001a0fe421184130bf6311461c875b0dde415a03ec0270682127424d800b243e30ec1e9820900f1009e013807d0c7e316a03ec38b004f002c611926b182e0ccc0c58c31163e0014020800d0936127423284610c220fe42128413167e308407e819900f2132c2e88c1d0f76009c3ba8b1d07b601f40158349069e211436241998412002a0c5c8e109360bb40c5407d80ee01d4361402780820e5c006400b8016009c03e8adb0082003424d86a707e21194210863317be219c1b18be280fb126c23081aa804f009c03e8079033206ae00583f0804f01f403c8041001a108c216802680fb01f4176807d09362d5c0c5c461184501f624d818b06ce01f20c5c041001a108c263400b840e062c03c800b06ce217a03ec46115e9002e103818b00f20d9c57a818b040e01e40fc800b000e06ac01784ef06ce0d040de86ab04ae0104006849b093a104c57880fd0dce2cbc57386a106b2493c2cb8045002e2bac87c807d159d06ae2758078831719840c5407d866a075403e81e683172ea40de86ab03f2095c103800b00f200140c591bb0b2e0b444ec823f171645dc32d418b840e0104006818b072a30720c5cae3163a01e400286ab037a06ac0768ba90b2e0b4406988b080471684011402790ce1c9c61d4005804e19840c5800518460d9c1038078804f00140c5820515e900160dc818b0082003435581bd035606cc0c28275004e13840fc8207040a19840ee8257001610bc00890f9000a2b4c5678229047e2fc44b240058316081c03c8367004e062c0dc81f9037a1aac12b84e103ba004487c820700f213bc020800d030a1984217800b07120cb40028c3117522c6c60d8b8b0996168419b82290a5d0cce1988333182d0e2e020800d08422d5a013c02704eb19840c58275065a001424d849907162f5c9128fa48717062c3a98005080a103458d40278c7a062c10382050cc201e41ec850f0d56062c103859700f2198410281bd0356009c57182d1185a0e2c0768b1d046e034c446438b865a198461880051636168419b818b040e01e426584ef008200342e0838b1716306c115852e804f06f435581df04ae062c103807904ea081433080270b2e01040068367160216143ff85c107162b3c575822b24311ffe0c5820700f2161410281bd035603b45619131046e463c15e89cb0ecf242c3b0898e8c7b062c31e87670a160d1c0c582050fbf198458c47678ece142c0c586ab0b2e0814350476780820e5400646a1808200340de81ab093a3e4c1e7463f80820e3c006432d8082003445381b900820034341818b216e00145e78c2311d20814263807885db01040068423085a308a0dcc18b000a0bb41028ad7037201e41b3866117990bb60c582070d4206cc3b382ed065a198431f8205031518fe03c87df0c7e2c123efc18b008200342d884e505060b047d6849521791d9e0c58275035606cc0c385c18076062c35581bd03ba12d40fc82570cb50cb60dc800705220cb43308bfe865b062c0dc800705220cb41028ade865b0cb40dcc2070317062c5fd81b917b60a4459d8777000d06e60dc8005178e1aac0de84db0b820b5c0ee81fd0022095c10e45c18372136c85d8b83162a082456d86ab037a06ac0fe8b5f04ae2e84076823f0452106e069887c8373062c35386330936010400681bd037206ac0d9849308c620d20c5c005178e16c435381b903161f7c0ef82b910b5062e0d981bd037206ac4234005800a0a34145818b0ea645bc59d418b96a6062c20d40058ffe0a3c0028bdb18261d9c60340058ffe0a3c0de81b9035606cc2e08bfb000a01e4423c847106900161478bfb000a1394235897e8b8308143ff82070082003446d90b700f21704470c041114e003218bc317023a097a46dc20700f20a3c58283670cc230c242ec23f0b0a09ba3ffcb2916761d4e10380068317081c5fd40418082062c5ef87ff00f20d9c42e418b8ffe01040c5849b0d4e1d4c213923e90bb0d8456d926b17c5216e5a782848fff1ffc42d839100822fa242dc04117f221743ff88db10b601045f2837f17d1236e3a9818b0ffe109c0208bf90cc62fea42ec75303161ffc020841517d5216e3a9818b0ffe109c350847d0a8a1a1c43380410936126424e846915462ac41a48be28fff082442d87ff0082274242dc04117bd009e013802f00522b1a013cb3f004e2b8a423c62918c51ffe433804117c51dde26d91648ea701041f8474f815244c21f8c1bd037206ac1f8472795ea0d8c61146ed8726216a020c1f900811b9e1b2836115c518f631e807885a330b42c28ba88013211c00482d08d87306c9328b8a8c7b126c31784648083081c020863c8c7f0d9c618463d883618fa020c207040a1b0c20d81bd0d56095c31e86e70d4e06e40c5847d087a494415d80790d4201041cc86870b2e1bb41b38ba90b0a1c9c3318c308e4f126c24e8ab5154a28740248a708ddb0d9c6164085851e1bb2020c41b031611f421e91bb08fa126c24c849d073e010404284c107ee006446d8b188dcf106c0c5847d087a49440038b0515c6)) (q (ReplayFast.packedGroup 6 0x43e40f3822712a62474469836312c623a42638846844f03a40b084e103ba004487c81e7006a003c330822704662c346498d6d06c635c46b78d73098f165427d8da51066062c299885e83cf058427081dd002243e401a80e90cc2079c48e88d306ce23fa0f3c16109c2077400890f9006a03a433082270466250a0b0c0e90cc205840f3897b098e136c10481fd03ba236c54a800f09e60d8c4bf44c782c203a433081e712f6131c01a81fb03ba2a54259812112fe0d8441b82371f5d131e0f380e902c21984244c90911b5079e0f384e103ba003c0fe8a9509e6122401a81610cc225620f3c48909c2077401a800f02c2198410681ef03ce20ec30b83c906b5079e24484e103ba00d410681ef001e48840b0831f0cc220fc19582991076185c498835b1762202452980c9089a219c26381e70796240a244c0e903f212240fc8a95040e13840ee803502c203a4330870f079e185a0b0c0e90cc208d411986e71b76058426d820903fa07746528a95001e13cc6e04161846608d407486e71b9e058433085cd041a2a5401a81dd096604843eb45cd81d21b9c11a82330cc236ec0fd85cc8dcf1b9c27081dd001e07f454a84f302c200d411980e90cc203ca387c0bd01de1ff438746e782c213840ee8035046603a4330904c82c308cc11a80e90cc2081c1028d2d01d207e40b08489914241120b0c66101d208d4119820703f208140b08a95079e327a0b0c8c7017a03bc2bc870f1a5903a685d91bb096a03a432d8489217612d4074865b09b646ec33082051036089c11a8cd281d342ec00084db2376165c85d800101d21b9c07490bb000219848dd84b309b60584390832b063e495c5bd881b0c2e20ec14c824900b20e5c49889b3887a1b3c1e0472183f2081454a825700ae20ea0b0c2352176000407481610dcf07ec3734161a176058426d91bb0cc21c820b0d0bb0002136c25991bb0cc207e41028a9504ae015c48b40e9a17600045bb831f09b612d4259803b0cc2231c88c80bd03f607b455e802102c226cc30b883b053203a44768040936700ec85d800116ee231c0f6802103f207ec11a90bb096a000488c8abd02c202f45bb831f09b646ec01d8661122e2034514804101d23daa4d7c44d0c1d261e4f0825b117125fe7ce82371b4525ee7cb82371b41258e74882291b4d256667a8f3306c63cd2079cc971b220d8c6c9403781e606ec01b44bf86b2048422784bf0081254e58b82291709250e6498d6d06ce35d248ecda104523a3247fcdab04523a5a474cda304523a3a470c6ad0b2d206e47488e110360d9c47f49179aa23eec69483611a6120f641e8917130e333248bc36106c6334241bc8371b55242640d82371d3236aa40dc81b1f5d241e41886329077279441d8f88920710f41e089630a4d064e6e481931b6d23fe1158e9687bb099c13488dd1152071c2a583dc91d334641158cc891c33a341158f96810f095c4aa81b5010e44a411148db9a3208dc64c4847908e3a4a41fc57d107d234e66482291931229e910818e914306bc0d39221030d219e2708bbc9093212411a82331b39217e417856490b7216c133921690b721cc13489428563077c564834f056213ac26248499b1e08dc79f4847845236a21ecc1df1592010409b83d8908b000485d41f59f0e3dfc2058e0a80a3006402841418d3a18ca052c0bd063e02940ae876f065a07d402a8a29028120fe3528001003e14c454185d70c6511ee04185411b5a11ec1be470f91a6095c34f801f0afa175c38742ed80a6171448e41e7863e0fc448b405983ce05d402c82ec8b0f161c460483b9f360d9c685483798ae36823d7c55d0a1e19cc3d74835863e092c27e8523105f20c40d9481d889e0d6240dc3671f2d204614f8a5e900706f40fb47ff80a600c23e8c571105d1eee500825d15311ebe0de84c48f2f041401047798cc619a476b47659ad6475a3a9c1cf02ba0622222c44512f9192e32586c28e7723f447c89030092241a23bc16308ed1c9e0d481bb01e11bbe28c8af88dcf095c0268030828304240a044f992f60ae427c852280133aec7278ec903aa13d476580091d891b2600d89548ce3475c33886da8d8b0d3c14246ab89ea1aaa361c53d06f91abe4e189b312de01244c946ab8a520cd426785a120da1d8a004cebd00123b02258c7e9223a4892004c4cf0a520cd423485a10f2e12c43b2877900110a2601282888d4f167c39d81a28d430bd422a45fd858614844c5922d0bfe17f457c91628cf3437429b83a282cb08640b28ef704a9015602c8055008119462d08a928c7f109c5ab463d82d60102293c5270c7a38f42038e248c7b0fec1fe8e2e8a4f149c72345d1a3920b0436343c38ae60f2481b83c32469026e35d809b209623fa2e0c1d102ba0c1c0c345b3925e0102002c0051595016e002805a8aab001440d4551800a200a297c00513d9143e00289ea8a03001451144ef800a27ca040c005010113ae0028908898f001433c448b800a122a24ec0051141126e002855080cf00140334499800a1b22217c005107510b60028810884300142d943f1800a20da1edc00510390f66002883e87a70014590438b800a2e1a1c4c00524190d3e00291448667001488b432d800a45ea176c00514a9042e002810a85a300144244275800a420a0f3c00520d506fe00287d0837b001428041b9800a) (ReplayFast.packedGroup 6 0x1d3a0d0c03f034109662c38a8904b2282a2dec67d00f1089e3b48267044d161e133825d13f115f641e8229022515e62ab855d0cf615b630580788a972be413fc30f04fe2e92028c01700a11286259800a8227044c37d8367094110ce02d83588483111c12041139b6236e41b28c9a816702cc21981130fd6440c0d381f9212110ce0598ddb086602cc0748561061d12e620485268917149c206900288bf069c0d79252886710cc6ed80b28893198406c4433822602cc3f581eb03de440c0d78575063e13840ee842f00261b14177442f8a660fa632684c480a3003c02843e387be18242624113822602cc2ba803503f6255487583d1803241ba19fc8dd1886235a150c4c10445099647f8466822702cc07481130aea166c2cb922109c20c7c1c883950792099484887cb034a069c0f785c5002a0014287842f087a17f422f80d884cb15d42cd859707920e541cc839124420c7c16183290b9a312c245858b1036054428790b882a3054421f843d08921192089c0b30fc2044a115c36706ca3ed47de83fd1f71044e05980e9022615d418f916309c214dc418807905be0c3a089c0b30226376a10cc4532175044e0598575063e03a427092210a6e198418782d705be044c10681ef0492005447983950792143c21080790b8a10f40a8d20b01b1044e0fc82c511a213846ed40f9838e21ca068c31f04320b7c010807902260f8c1f4860e816703a441b80d102a219841e880f91aee234c0cb8307215608340f7905b003e09540da81af0cc203a401d9257217605fc50b84b70506044c0fa8431067e02cc11d41f59d1608ac7c340f981a205441e8883701d20994869820d03be07bc2c381f504aa1a7c0008a6502b203e42d88bac83eb198482d81b50b0e184c3308a5301d200ec92b818502fe285c42d81f507820a841e780b3163107d608e81f5045637721e8c151017a44644228c8e84cb1984068815114a620dc0fc825304a2031459b823b907a08ac48b4151806a07ec0a8825281f3007c2bc85d714c90346074823b060e034401a81fb04c9034611d80e9060e1984387883720b608ec07483070e1e41f433081972156074441b81f9152a034413280f9002200fc111818909761c1c1ad8917046e124c21883d087cb171406c43dd9b5a0e9a1e8cdc31b7a0d8c65342dd9ac632441b38d5c8537105c430423b8cc220dc074823b061636b414d90bb09710a6e074830b1b5a12d455e84b884cb077425a80010d92088a11dc16110b6184c3308837063e03a418782d704360b7c2ec823b001e004c01f80350076076c10688d1058a099431686f70afa05641e085af023a15b411b8d6084cb0b1454a80e9061e0b7410c826510b6184c14d893f1206095c1e081a714b90a6e074830f04360b1441882df05ba086416b885b063e079c12681590b7a10cc132861301d20bc41d38b5907ca2d8c1e0881307ba29a211dc5d901d20c3c16f82dd04320b5c0b08265106e07740008955003208ec8378b7a847707740008257036a255400c84b3152a216c3098661041e03a417882050b920b1407288a505761ac42e3835f0be218543e2872d0536045408983d1047608dc48b423b8b8e1ac430a88190f9a1f143c187170f3e08ec2a58a8e8b9307740008257034e255400c84e5152a216c3098661063e079c39a88f10b92240e08e90ce91e303a40c18107074e2da491d473583ba139442d86130cc203a40c2817f11e20f0408e85cb090a391a2ecc0e9061e0b7c10d82d702c2099442d8613106e077c0fc81ef03d607b41248903007e00ec0ed8735098a04741e08587106217642de88e51b3e104c1478f1f0cc63c8a481c21901d20b5c3098661063e077401084e5066624244818d9e921303a4199817b030a042c4d948d1a512182c00f88d1057510ce0be84330081240e39a828f1e4608dc6c4470f8e1e42ea47fc84108c1058605e8f27006a07ec0b081dc91eb100c2068dc691df35746b284011abd23a624883a691cb366411b8f788e6b356411b8e0a84cb1cd4132826711e9236e46d840908163d4a46dcf4d081a3e0246cc4071c0d232627092411191234e0fc82c3003e094a464c86706122eaa45ccde30452358a456cd5d04523782450cd91045239f2424ce870452366a423c40d08163f4a41fce830452366241bca3f2442138485d8661106e294c423883f041a09542e281af034e2c641ca8188908f20dc52984e103ba003c3308a3f03f23bfc1298b37198120de27081dd002203a4433830b1755206e2a8835a901320247158cb706c638c2404c80906ce0d84659480999620d94711460b8c16181c262457d8afa15e42f0893e8ffb14f403c473591ba09a454d4147828e205a390c8ef1fad1c3e25a8abc8def188403c458781ca161c42d45c994ba0f022c3c5870b923fbc8c4812f11b21cd437b869a8dcf232412946178a6e13122e4c8b904d2296a2c3c0e905e209941338586886317241b488e504d22ab21b4c36904d210c4522436986d222b22e4c5b70b9223dc1348aba8b9b0ca40ad81888b9317242db8a5104d222d2263c2dd01162eaa244c2dd008108d633d807883cf189c03c41618002095a074c0e902c2079c10388488467113403c41e783ce03a410281611091089e12e89d483cf05840748661091208d41198d2c82c30584074866109c207740078011006a))) (q (q (ReplayFast.packedGroup 6 0x3842c78521030a053c28c84d501d211941ef867b085e0c3a0c2c0010a32038491081b7061a038402f8001030a081c41f41858b1e165426a853721f248d453984c50022005c82f903707e21084279829509be0e6c21c414f81c21bbc0004005863200141f8843c81c30004103819b01c200040fe8a95029e147c10481dd0cc2003c0c241f5882a2d5a0cdc00104ce053e0008207029d06162798228829f000410480e1003e07f412b80c5152a053c279819a829f0004104833e81c3038402f9131032e000410380e100be2894898800101d207f48558307030a185411d82590b8e02dc0fa8227029e0aca19fc1fd07d1038600082090002081c000833f01c214640fe9045152a015c0cdc6610451038619f8001040e23940008207214e017c07080010a42066c0fe80e9040e0bc4232840f16121e4c4c3449f841203ba244c4d5086111e626b867708590fa65bd90ba867f000428e90ba80bf0004104805e84cb135419f405f80be09942e6433f90661fdc33d842c84cb017c000806789aa42ea02fc00104120c34077806700020cfc28d83cb06ae32fc10881fd00be099423081cf191e0d4e05c8a5c84cb0994000433f861a019c000846504cb081c47242378d4a18d2033c0010412019c00080a904ba32fc10883d3039e03b405c8a5d08ce18bc57e84f316ae08a2033c0010412019c000851f061a03bc10883cb0f0e4a0c2794067861a019c132846700ce0844000823710ae081c26d85230c0a13ec23c822884cb08dc000821104c90c366c0800085c32ae40d942678a3e42ea132c26509b6148a132c4fb08b1066618d807903320fa211bc0a900ce045a114c0f3046e02ce7a88d0506c63d72033c2090001018e244806680030b840318001040a00d46bd8a6b0325000613380b3000244c403182c3067e0c32000c26700c601bc1a988df00c60004170835304ce46440598a5908d613940a082290d0e1244132422980c6038c075806101d21e74187832d0252430a000c33f05c20d4c031846b0cc212cc0008228886313ac2b243bf8a0a18cc30181f686d30284531426784ce018c19f8353061b41bc03180530166198424f830c84cf0d4c031806f00da0cfc1708fc7003e018c03080b314b20da41df846b0cc2099c2598d410d7608a407580e3218604a42d9422980c602cc6cb89f7045208dc0908e8914e6284a1dfcd9b046e3e0a1b4cb13046e2fda13fc53f04fd099e13385130f750cfe1a9833f00c6039c2358661096627dc57e812086a70814031433f80c602cc074913102e200c418c817b04e90ca63298dd0861b228442483611b2608a473f42e1947e018a16fc4dd0a1e17b216ec4dd0e0e159215fc5630ab6182a040c3f11e55018e0408063057e145c2cb80010ae6198485d81dd001e0d6c2ec42bf8102018c0c9c01f0b2d04660bb811882a31b1c5d840638102064c059855f00c60e641c88151061a08320a8c0810166064c03183c9072a15841c885910abe0c64161922103ba0efc00782bf00f2206c0a842bf816603a4040819300c615849108329072a0e6415f82e103110afe05980810abe077400890f9001e064c03183c907220e641ad857c84ff0b7c10f40638abe214c2cd84bd003e0b0c2fe80630b620afa0c9c0810ac2064a12dc4210b49064e8dd80b301d213840ee801121f219842be830f0102064c1068507239210bc2a5419381660b7407480810ab246ec27081dd002243e4187815d24421514178819307060e540c4911d0382397c19f825b1406310c4fe419381d20204330857d061e05740ee8011143e18ec1148369058209fc262819308ce1194249844706a628821b4c0e9061e2e9430985730fb60b12186c0810b22077c56480b301d215641e485c50afa43e410f801705be06f403c860b03ed06560e3819485bb0204134c0a9022d09760d481bb01d9096612c88cb04b627c212cc26904ba225a11dc21d043e00441864227a446161a0c2cf8b04d209744514081844e24640404119a2ca05b42504081847602cc1138197144a03a418390ab0102061433085d90632007c1df861505e204641e782590762183c7c5411987460ea453984930862119c08c4185816608ec113864d032e289430a90ab01020c6433084e12442219c2be8565030a0b74383811d0232406c1b4464d98ee09a412e886a8c2b48dc591460f874e11f46a345879182096c4f34063841a138403143bf87e242f216ec4e10fee159426089af09d508ee1139191003e0c640e980b301020844074830700ce42ac07783cb01da19842be8057096612ec25e850322ca01e45378654830b183c16e8229195102065c980b301d242ec25a865b096646ec01d80a902e2089c18c81d10146061411d858700b6002c5148a4101020ee41cf425984d2097444a88930ec20962040c05b00820efc040458780b60d7212cc9231226249405b8914844f198405986f50b0e32fc11382590bb232fc07783cb191e125c02b83d70b91184e30981dd001e004c934835a8c2712cc25b86d706b5127e007801720d2077212cd2211041089e2c380b30dea03a4187831b0b9a176465f80ef191e0ee40e7800b096645940ee8013017212ec11084bd04220f4c1138a5d123e127c12c86930c1e047452c460f915a0d9c45c45d9922e08dc08945cd997e03bc1ca92210b93073c0c445878166) (ReplayFast.packedGroup 6 0x2b6464b84a9005a30542a0852b198d035606a806911fa243415589008467038467f8f4b1d8636641b180d307923d5c2a4854e844b02cc169859307d200047618b9f08ca09fc11940b387d2089c28c8b7b05a6164c28580f301c2160c19e855d08ce11941fc8793075a124c1d380b3033236b42a78cb9044a45bc0c7454f90d222dc44744a999ee325c6d78cfa875b335c3d780690dad0cf61138cff1ef23b0c6cc8f3901a6153c37d83811ee90b4e1f4850b01c20f9c16980011d7d0b4e4478869075211f492285f70bf2222c3c98880816717c422680b312b2161c33489ad067a273a13fca95107217d2079c0f30bb21c32112c22504fe33dc72a871d1cf909fe5df879f0eaa14ac3d38e8509523a2a112cc971b2235a4014878681e716643e2846508ce0fe42c99091034e411419583190b060fa41198b7b0a32459413f822514e60e0400284c50a4a14e422680f301661e7c67b80d305a50896824846707f211942cc85932122069c82281a506560c642c183a723e2104c11280f3215202cc1d686050a4a1e7c72a8f431e923d140ea86aa844b13cc2268045002e01e4112867119ee3d4472a8e7d1b221c76069826e8ce30cc42e787bb0e3a382c7b88e89197203f4338471d8e3a30523ddcd9d2432365213fceb91d9235e432a879f24321eea119c001010e09fc11985f48f8b42440d3904519fe3b0c00080e10b0608646cc80d30a9e21f453988cc8b33166400e8ebe8f7714ac75e8a731cd51ece223833f15f11ebe25188848f3f00b460a47878a5630523c1d171031d142628481988bb7048c0b5805b0041153682e854c8a831504047864b07c510862ed85e309890fbe21083ee8ed315d44aa476580020f3215cc5c50571089e00082268a030d744068c60836714040d9470180f20e2c2c043e787ce3afa281c38b09890ae63c9835716ce140c15c45d58c020d722e7c029005e32b2255c5d50956173a2e1c5c30e0106ce30e81b307e229f21a2c00105fe0d12236c56b08d919e60008ec28c9b02f491a457d82120a1a09cc28520fe04e2293c4a3135112462608678835b12441d4417d835a19320b9c17d02e60102245c17b02e20102205c4b321e50426084857c87ff122c293840b07fd1d8626e84eb0ce615923a9c5851fad0c366f98f19051e3ad2086c10d02120c34141453d9bca3b2c1478eb0823f047c735429f853e0fc229cc5390ff9079e29c853d03cd195632a802f005a355a39ac52b0ec91cb631690b48bbb17740d9471f863a180c275456d863a15b238bca531b5a24ca2d9c4bb096a16ca383d23b029a474a37dc66910451bd603c88c704491bbe7ea8e41081a402236bc4a312011b260298da48d7b1a7431842b58bf204bc15a46a187f63ffa346cecb1bca103475c44039d7237942018ec08cfb3c3c77084071e1119e625b85648cab35f40158de8826700b40994653a36a027403b8e708c9b06940c34059a38a016231dc28d156d18560e387b28c1f0004808460980021a822fec58f102117b635e8e668bb3000438f4085881a021208fc02d023d141600091be871b16e4282416581820592123c2d7096e12d41238222837b077c0de42fb85f60e3200ec001003917367e98fd90816389a2d9c4c10cf112e601f901687ff0ffc25c8fd08b4b182c15c42d385a639f22c3cf4d1eb20d8c68042d39e860b4c72a454f8a9e41e47bc457d821a01022b7d20f148e1d8a2a7cf4b1b323de47b084d1005a153c523920e84df08fc137455d8fda15722b3c06f0bde28a4085845a8917400c2458fcb0a4d157634691f10d11152e29085670aba152c287455d91c215722b3c59b0fa216722aec7810a2e29ac0df85d68a97077c564855d0aae1ebc48345498b8a13ec3c9835685a708fc169451d81d6038c020450f947e083208bc1df1592045a1f1c3e300f1141616d828289bf1194233841924010e6e1cd86a6898f0fc48d741bd959206f225ec753061d12867378367198900ce0c6818f006624ba21dc3d306a510e64a5848112a10e1e7888ce706ca3bba19fc6090a110c3618d804082c701f4085843a811b02340b1837c856713cc1ab800f08ba40a2134c05b103a0102133c113107a08c448b425986ce33aa114ced319b20d9c76642279af23b2411c8eb6843f1524000856f1acd087600b84f2822f07cc08b419f843e087425d819e843736146be83611afd06de0008d8504723c5a08bc5570aba28bc2b640e184d203840738209160d038608b8a3f01c1066e1c386a681c3038408b41859cde35f41188ee6829f13342648ee681d3000481040e18412478a043c00100bf39ac76482311af100060008209030a00040fe8207010e017c070825304a2159c0d39091029e216a070c0e101d20004043805f22620c640cb8264830b03a402f80e10002135429b8087177a2cd433d838b1192216c419885f0ace053e043805f000207f437a8a9501c2081c2a2850b079e35340a7806919f9053e02f808701d20bc43f840d18a6a40da043c001040e429c0709221029e000404381fd0fd5021e074800101c2053c0c2858f063e135428c8537098a0d3c2638521040e07f40218b570dce411404381b5018a03420c2c0010a3214840a780e10b1e135410481fd0dce1fac54a821b033220e4302846501c200042ca8294829f053c07080010b2a081c5f3414f8002)) (q (ReplayFast.packedGroup 6 0x20ca2a9c4fb117914ee0fe820900cd01661248058893319a42a943c38a762cd41e185cb046a18ec29b90f9246a005c24c83c68c770314499453b8afe490406f43c38a6e0f0c5de43d7952a0f3a19fc497031d08ae223833e83431b44115853a80c70f5c10380a901de18ec34c80a9039e1c54553835305824644031803f197e323c0c680b903420e3c0ee88eb0966087c174800b0fea20ea34cc4970d1d18ee103835300c6060c55380a90d3239a4318803f02320d7c31d84608d33018c0c18aa701520d4c8c8830f007e2acc0ee835f234e0e9c25a85b924210d4e103835288771aec34c43d7a442018a1afc211197e073c21d8c8e86a7018c1af80a903a603b405f835307ae119c55980d887af0f5c02b435381520d7c0e980ed017632fc1a9425984b23b9a099c133177d0f4e2128429074d0d7e054806301de08441e581f9007e0b141e9846716ae476c86f835f01b10f4e03180a9042232fc1e945278a4e144c2e0469d8a7e08821e9c3d3191e02e440642ad80f20ab440146998d7e272a349c5290e69018e1038062826f04dc16246278d32050a2e5c67b10410ef627f83bc8b83128c4d545b792de26b413089cc896310fc21e84470961166607086c280c702a403144cb8cce1de478d44339e26199478a43f5901237a21f7c2eb0d3a1af492642678002038488d406380c632fc24985c8849b133c2648f188467111c3204063997e03bc2e4839516ae018c85585c1032e0af42338765016e20642db8d2e80c708cc65f85c918d20bc410881cf16221c545ab81f9092e0c3c1e68a6f00021fbc3f180d902220fd4219871100c61d541624233997e172423e8c6905e2323c05c81cf16ae07e4435830f058e119c308862714de08cc12686f48467118465f82111622099c119860f01d20d9c0c242338fde1bec11984c30b96111c3f04267819a000400e87ef04ce0fbc00585991bae1a4c30284e90006011c1b386db0dba132c38187a10a2a2c942c2823f1d4121ae65f84970b91196600086588d87000400e89a31372231c13089648c8f191c361868690c7038472448058c522012430c69f0d11111600084448aa315441ae435f8e22465c1af485f8a561cd242dc8710d8d196632c89b887d70a04141801307d521661be84c1157d214e338845a907b2164265c4cb1fc6133c7f044cb8992132c7f247538ea63f52404cdf306ce32aa39ac4cf1719121e6d2864086f7121c1bd83a684cf044c404802b04ce20f40898735122d1d8634e87609093277452882611479193e8ce8dad0446193c23940f9839a03e2422c6b5094d20fe4bc8001104520e600e88bb226120de362888e9047218c51b48218ab60f8a40ec01d22620c7c03c46c5800245244e540f9839603e22dac5b50d89201e00091ee8237000408d471d880e0fec78346fb90c625d205bc989137626f44bc80b7132d1a8601c81268c77049c8d3880688033c0c2008f148a771c7437d447f88fe1a82117c22f0c750be617c8cc2897f028c883424d8a7609320f1c053097d029614781e28143028405242b389f60aca40cc981060b0c144874811935a34d44e6480f800225bc4488263139903ce00080f28b4f1fdc2488014860b169c4e742f985fe0be41828a78901b049409180209017000454e897c900f040422d47fd803a1b9c89847fb803a094c89847f18002201a126c24d24691fb60f587928f97128c3e589d48fd7072c45446d18da234923f2ceb71d960a34758415b9d6e3b2c1488de48123056c04846ab82ee05b413a42a985520b6c03c45b586360a0224cc6ab0b69061e24c81868fc33bcc4078cec88672c442194145828a35f23d3c0a7239111d6232906308e90c5621a831507ed029e52980a6818b203406280c906b11d0e3a18f10814f1e9c2e284b3014d176e0ba85da8fa319cc2164315862a10fa3e6ca1704a10ff676f8ee907fa3b8a3e5c46d147117ae06381f6853f0a7c2f547c5976241548e447bb9cbe28da3d3ca530b8a1f943fd82508f3300fc86f47879502118a3aac6bd05dd1c662dc8127026e041415d40c3818629b20bcc4eb0e3201e20b7c17902de01022dcc011236515f65038a750b7245a2173c04105ce15f239bc13705750fbe22383ee88eb449423a471d90161c72337c66f126d1c767e683fd1fc51bee8068fdb08024002368c6d11a420ff469546a194921204521466f8d42101c33746a18d423f6223fc47f090a293236bc38313191aae34e86a507c519c634e86a50d520f8a086c10d050919be1fe8fc8881f09f44b8840f11f5181633790e91c76100471545ff830639a22eac4970311166647788f50e6e36f22c3c9610f3226822aec0011af11536069882a8a9300648d445418772002a28cc363192912a6517868880c748d403143e9a0ca36621f3c9c1133a267a1d6c7ed0d0d0cf61b38e0880cf019c10642d38bfe1752155cf3319ea0d9c79e427f80d2072c85f88168467128c4d6422da1363e1c3338f7e80cf148403342259dae3b543318ed0828b36141b38c94816715343e04067841a02cc2ca806707ce142c0708f6708ca1e4c75f8001111e21a40a2888080cf019c05940f39af239ac1168eb6816702cc10640d591b637ec46c8e0c8167142c07980e107d20b4c2c980b305e208945bd85190466119c23283f90f26153c070858307920eb465c80d519ee) (ReplayFast.packedGroup 6 0x1a1464785971039132e5dd800115920c6c18f8ac1165a2f4c5ad8b95047e1bfc4af449589262d5a18bce43062e3c3210ac525042903ee20680fb0b1d123e220865084ef08e429480772062291c13b447f80023b4a23dc58501a615ba219c5cd108e10248034217842e12bc39a4217899e174c3df8bbe81eb1994267852b23aa1e8c81980f50b46085a1fbc529241e1b8c3d586cb1c2a0e3c70d43ef87f22de426143df899e15ba088c495091e0442050c1cf01410f0620485fa80fb0cdc03e43a189a21d8a159c4d9056505d60ba822f0c790da60e783688367135c0d943158bae1a1a175c7790b350ba633083a085cf28fc29b864d039e0ac649d80ec855f111c06242ab8ce220c423242a78a62160212fc2f1031d08b6837820c82430ec4090421d84be383410e8cbb1c5e081c116425f9c1a081c12f821d1975097e6fa82a704be3592153ce4b054e39341c88e34854f161426480d3004a00042b78e3306fe38d212fc3931c6908b61b38e4a844b0e74380421d840a38320f8c53b0b3906862b98388830326b44b78773112105ae356859a82d3166c2b986a6827b06bc0d38188820f087432541058d8e0ac43c9410189ba0174283835d089a0d6c8e584eb098a16b42d883df0afe1742041c42b013d01fe34f8b6916b101f60ec91e880b308942658432807345bc01c866123761ddc8b284b500fe196c0c08059020e081454a8083054211ec1cf807d0ed20f3a03ed1bb0cc201fc0c09165096a196c02c8107152a08bc8b78777040a020c01c82a102ea2af4259812300fa407c6ed80570c8206841e0408382ea05fc0b58abd010608bc01c813d020a040480f83ee827b285c0108955231a016c49f8644820f01fc8b284b50cb605d40bf816b03022af404184b70eee46ec330916f045e00e4116810705a2285c3508021008225142ed81f1027a0fdc53a8168820f1a3c082810702460bac0b4866f06561fcc1e087e508fd08b68b284b500fe05fc0b58abd0eee45bc116810502460bac0a08466845b01fc0419165096a196c02c817502d61ddc11782d1041901fe0bf90f104be45bc8dd818102fe1a3c3bb8661062a08b40fc807f020a048c4a482f50452007412986d10f0d01fe12f8039045a07e418a916f237606040bf868f02ea05ac8b284b30eee198411787cd00fe0104155913104520bd44a482a705d10aae34787f322d223b417a883a80ff097c11686a103f200e43e682a1062a45bc8dd818102fe1a3c3bb8661045e06d403f85db05561fcc3c0916908b619a423242ab845e08b4350803900fe176c0fc87cd062a1ddc33091310c8108b68b7866123761ddc8b284b7030205fc18a8b7b045a08bc0b5817500aa05fc01c894905d245a43cb82af00fe0b9a116c22d0d1e2afc31180010fea0aaa18ac0a323761ddc117852f007205ac0ba8275040a05fc0c0916f0f2e25242ce868f045a188c0008fdf1399097e8b2825f040a114a12fd16508a607e438c80a322de46ec0c0817f0d1e459425b87770cc200e418a91a70dd619bc87887770cc20b2440086a50f0208a4129825e8e33028c3bb8661045e00e42ed80d88dd7198449f863903f2081416182530cd31b4417a8228862b05fc0c0822f0072252490d82e921be0c542ed87dc8ccf060434746238fca227451942c9858a07e438c428d917e42f2117c18101261bac560820b0c4645bc18f831916b605fc14691310d461a2c18d831f17822e745dc8b7d1746101c33382c9045e233c53f89df13e90a360bf8b5b01261bac560862322de1ed46c086a30d160c6c3348bc1173a2df45d1828d0cce46e2334c20b0cd22f4c5e28367040a2b52334c20b0d461a2c3f187e10cce19a49108c8c8fc7302c5ec8367040a2b723f0c31f06321f845cc828d10911f86564831b063e08fc16489f48f6b1bac1058d810f691f4616489d28f6b31f41b38af701ce3172376c42908cd1bae339839318b119ce2148b568c471ab45b086ad0dda14ea116c22d1e823cec3318f3e8b1f00bc375448989ba19cc3e842fd89aa1fdc311852285f31ab4352858f09110bd617c82fd147a260417a8a3285fb195c3fa82fd060628aa3d0ceb31bd20a3c774457d8ec601dc8de42e982ba15f417446238c461222202cfcf1fca1014716427ba2a6048413d47798cc214ea15bc2b1056d1d5627d871d89ae47ca38ac68105b91bde26e82a315061bdc16e46338c0618ca37dc6fb1e491c061c9859c8df71bec1038f308df7081467983670cc23ca230bc20500c515060bd8541091515461f185508bcb10bc30b82b105dd140e26b86290846140c2f2467580ee3024523915e8953146c28f84a88673221c51d4317862e0ce2281c6750a0514ee103853a8c8b07c416246438d0e1bec322864310dd100652389fe87fb0ff438e8400823f3b246bc811f1d711bee0a0868688ff11fc41f46f5a14e0c3a339c4d70ce6155c2c7850387e2140a011c3370045162e347858b0d0d1b4600e9163226117760ef8ac90bb91b0e6f28eb91d621ed476546158a260eba2f4c06901b71ad4587819d01b504c635a81c7094e04c43c6454b825e185220cc2c30a9504c637981310d350d4e35d86b5139d0a8620c91a685070c648c885e906a50a064ed8e4880370a04141801b05411af629c8700809326844b089850092269231dc5930356131a2e5c4d5105e)))) (q (q (q (ReplayFast.packedGroup 6 0x44644c482e70212077c0008905003a3fbc4dd824b0bba187c31082a48213042472f420186d2323a0c3c18706420384100828303de0b2c5ab870c8597135c29186291d850a0e07088c7041a09463d88ec28403094410088c70d4a139492b8fad058a084415d42018402027c32483cd0b8a138c1e5803d01dd0946315862d16ae0f320c3c2052346082405e873f1d7e0f2c17640a181da05240508e5e81230b9c1c1809082cb073c53080e7030d028617880a104a20422050c32110020bc40b280a10213042417f8303149104264de830112f102860e780bd01421dbc64781090bdd094605e88c704a20b9c4304149829203b419080e10cb105264b280ed08aa182418189ef21aa283a076c28301da28344eb82cb10ea0fb40a44283a3220b2a076c2cb01da21ec1418fc681db3f1c8518309017a074c10280ed03f23512165c9f90596268c54580e1151221d400081c705350b2e0708a8910ea1afc05e834d05c6205454282cb14ad160606987d48af326ac48089a912d6261205ac0b52425068605a81a085fb02d417e4489816a12222b3c0b50d55150605a85408aab02d430b4551816a1542281c0b50a05018e05a80628a7702d42e542ad816a0ab21afc0b506bd14e605a863a853f02d414f42e1816a0b82154c0b5055114be05a8578830f02d40c3416f816a05ba0bcc0b502f1131e05a84c684b702d412d41b3816a06ca0b1c0b502c5042605a810882e702d40b94431816a10c21b4c0b506d1079e05a81e68a3b02d43b0448b816a122a277c0b50a7108d605a823489d702d42b344d5816a147216fc0b505bd0f8e05a83e284d302d413444cb816a16f223cc0b508f1020605a8080823302d408c4265816a099224ec0b51035015605a805483c702d40f1400b816a002a02dc0b500b5126e05a84ee885b02d4275441d816a12721fbc0b509350fc605a842c87bb02d41f843db816a0f6a1e0c0b516210e2e05a838a871302d41c4434f816a0d3a199c0b50665042e05a810a85a302d41684275816a09d21bac0b5219106e605a81b886e702d452041ab816a06aa0c5c0b50315040e05a810280f302d403c4041816a0102197c26b08a906fe05a8687037e1082125c0b504961552117c409045d0c7e486851312150c7655e83dc8637070c8aa431986ea24ca158c0b50d790a6e29685130c4d0a2e22e885a84e3144c19c41bd816a0e2c0de820c84df0e041e3425d853a41fa10bc2910cca085a109c5af0535083e05a84d50c3a146c27585d70861082e70a820b1c1e084c70e8209195e379c000820f1c3e0e4c1c78d5b06fe2d5c70d80d3004a384c29483f7241e087436d841d206a2b9470b42139bce084c70a421f883a0872109c20b1c1e084c1c98d5a8427084c657820f1c3e1324000820b1c1e00941bf847b1c25084e1078e1f0b0a1324000820b1c1e139c1bf8393071e384c6ad85290ec601dc3d1903506e60cbc9338e188417084c657820b1c3a0d84708803500a6087c038420b8426082a117c4070439087e6f3801d0002083c70f86611c1e134470a80cd043e32bc10480e703f638746ad88c71baa1614016826f0ade377c5398e12843f1984707821386ce38741038df8841f083c1ca8e14841f38541cc818e8417082465741bb816a1bda0d8c3c121fa28620d4c62b04e1067e05a8617041905ae03b852922c1033e19a8077019d03d61bf83c6816b198407a8b9f040a03d405a820b06ce2b4207ac6ad016a142c07a8093045e05ac8dd8597040a2b04105831f0632111492b836715aa2b141478b0282d703d405a850b0d461ab43548319033e20742cb839902d5067e07a80b50a162b240ef820d01ce2f9a07ac0b504160c6c18f80f5035206c439383610796067c5f041b1863e03d459a86ad016a142c2cb8319226106a6102831d06320b1418f831b01ea474c05a8ac9000213c410584cd0c222cd41b38aff15d216141d087a50a2903d60d480cd01ea02d4564820b17022c4c01681b10d0a21745fb41b1962601d4564800117b2470457d8bc504261c4c3708094835303d40d480b504160d84837805317c106a605a850b0c362b2207ac0b50416081407a8367159903d6564823f01ea02d4285820b0a5e081461a40f580020c6c18f83190e7102d6265820b0d460c6c35686a9063e0c6405a820f000206a46058b9523a6313c5ad8b2d005a289c642859709a203d440e80cd04ce09742b7812f0e0906a618f83190a7603843a7858081eb08e418d831d0632260c4c282f70ce902d6107821f09962b2418d81a903620c7c18c8001047e03d44af896105ee02d44b740f581ea132c6058c0f037606a429d82090561087e265820f000208bc351916f0b46125c345420f8b1e2eea07ac20f09961a8c2a2828b045e087c8b78afb0d12168c5dd8ba317822e7410387e501e9168e2658ac906360c7c18c823f12c2257c4b782f70b450a2e2658ac906360c7c2e982071776302c5a6823f0ba2024c560828b17a5174e2658b9f0ba2024c5608bd9159208fc18d831f16722f14145c28b0fa1174626591c08b47174c60544cb8996168c2e885d38b0214ee18f83190a7644c22e8c4cb040e168c1788b5b06320c7c0008ac9170208fc72f89608b47132c2c7c207173d10062688231080230ca2c0c20904b9132e265809317762fcc297c6a30d5a06ec3548319040a) (ReplayFast.packedGroup 6 0x15fc35290ab09ca11ac0ee800f010a0dd4926409182fa1a0c5b24085809601fc2bf857b0d4a005c042820d0d0605f41ba407f802e495c03f8497010b005c272916f003a1a7c3528fdd16ca11bc6bd8661037a08340078011002616ec495837502b216bc201811e80ff1a9400b90ab0096125c7ee807f0bbe0b148b781f91af62d94009891080ff005c6bd849700963f7400b80131256004435290ab22de19840fc8b65074e0aec277807f058a175c8fc821309fe1162025d257002d00c613a8030802f125c0558091002e00cc85586570176031c3478e6915721984185804b07d644c475c8ecb1bca021475840c78cc2024405580f10176005c06383eb0d85031e04880332156158489840bb8156024400b8033215602ec270866101e2031c898801d022e155c29789390b4903c6857830b21f6063a063c0ab017613840488017237622cc5b2800f00261b0c14384c10b4a07f41df80171d723b147658d791bca1b0c13c87e90ea2255c7608ec30eea123c23140bb8156024400b80332156195c3478e6915721984185804b047644c405d8d811d723b147658de51d8e021475887e91d7e3b041c285a103623af205dc72b023d02ae0488033215602ac910868f017619848b284db22620f3c08c859e81774884347817702da0c2c0bf8091002e19848b281db04760ea41d384b3097e0ed419983d905a22dea05cc053041902ae3bc87c31a7d02460488017003a00cc75f857f0aea0f3a048c4970156024405c87410d0d02e60558561012102ae24b8017220207ac734897306161b9a048c017092e00cc855809105e20c2c05c80bb0156215c06383cf1d7e00042a78e4904d615e2063ca53152a0c7426c883481570bc4063917914a61c5c6d68661152a2ec41d381ef05062ddc0558a28818f0f3c7b58f691d7e16140008e48817702441858017006619ec11a86e703da158c2ad82ab0aa21c5c1e78f668173024400b84970c862bcc11a4091892e1a3c00b8033215602441cc88a681233afc3f88f1d07aa0c4202dc57505d501560d38c6d04ad012e26583ad0b2d00fe2338308802f00fc00b820700961f0c2cb404b80660f2491e403f802e19842b081f0802f19840fc8207040a42ac02584970d322ae41858017073e0ea46d682530e9e068a00bc04b0d320c2c24b8e6903f200fc00b90ab00aa2d9402d8661058a0aec3f4895708cd016e01990ab0096125c55c81f90d320c2c33083a71b5a094c898801711aa0c5c7398f0f1dc2360c20f8f0880ab012c34c830b092e2ae4103866103f2081401f90ab00761c3c85d817104a612cc3a78091014604da025c033215619848dd81f9040e081400b833f06161ff40d18033007e42ac3308497002e07e48dd833f06161ff4459801108be451c33d8207040a0b1415f8054807f005c160803f0cc208148dd820709c207e445992410026012c2b0849715e60cfc22f830b0cf6451c0d1805582f21902025c033215600742da876f0ac21ff201fc03f0a3e146c312849705c100fe330803f002e00cc855820503f2125c3478ab922c6015436880b9034619041e783b1074e05c4025817b00b502e634781af034e06d40c490bb0966068c048c5410c81015655c825304ae03042c5403f8c62125c7344017a44202ec00b803f017218c201fc01724421a641858497017605fc8558ab3058a00fc8b281f9059212dc21a8abf0e221cdc1bd922a802f02443769221092e42ac04882c50d3205b40bb830b017605fc01983a701e20844007801700b6015432282a10e6e031c5b98858842300cc910849702fe0ea41d390ab01220b1455c80bb0422165c01f82c9101a0de41e742118aa6137a048d2210d3200cc0789221092e1a6401980b9061605fc8558ab31572458c1d383a91b5a024436883cf024f0ec432040919572024412a40f18ace1a5a05dc5ff127902e6254851f0a3618940c182e08123294c060864680930d9c66a40338152198424b81cf006640640c68a61191d00ce57e803301c242ac1858049074e36b400e911904ce00041a6816d05e204540e792490cee191c05c804102520a02024c01d05e20004173867b0ab6158c88c856d07c60122019c34d01c200cc64780bf017a02ec05c90190616024433d855b093a19041c585fd0a750246108803f0eee35ec8b284b9033e39a42598374806701b40e7803300de0d3407880e30666049c1fc816d06160b441028091074e36b408f434d892e17245308cbe81e3073c0548bb70baa125c0e780a901e202e4077806f176e09d433080bf101a469c5b9881e82ff05fc33340498e762c2402443098b9a10cc1178e3e85ff3c0443442e3803a0baa165c399073a0b2a025c0ab014605ec01083730216012a165c5210b3600740b442a580020a22141c1710a81093e4488069121d05460a887a68357297c26b883303561312125c41723d506ae29981aa829300042a64109a40e40bc1d040db8292128c4fc80a11136246c084806901b6283c0c388270832282a0c3c06903861e343c786f30dca443a00fc01f05d50426506891b0142226c0348109140a1aec27681498002259209ac05b09e504260768a0b141a028444d81cb1236119c034824f068e04244b58a090fba278a084c0a11136144c0e5813481db0f242b982ea814303b419080e1029202840c380010b3200744dc81ef03d6)) (q (ReplayFast.packedGroup 6 0x592035c00102ce2202025c61102c2012c0b0801d058a20e40f588a50c1a030412980790a7e01aa025c6110002171c02581c9111609ac4df404b910a072c025416d8002362c485416b94760ce43c685c70f8e27ec4b84167930a09ac4c7416580022042061ca290042030c1aa895b078d0566102855524ae03bc1e584e520fa0b0c070835f053d055e0ab921d1395055e15a8271131d02e602980b881eb030c07a4153804a13240b54149825a3afa0a1c1a3040a3afa09bc4fb11d904b63308205040e068a046c4db09f60232095c0c5246a1402090c6d70789047e0e98a61060e0f0453340d580c2430c0948a6109a9025653080e301ce0c4c0b2407f80fe33fc229846a80ff086433c8f6700fe3ddc06a8f791b32009403083e91d8607f43bc845307063d8403b8095002e1b6c5de8a7720663a0c466821481ab366403083e90cc23d2c03f8f771d86009406a8f6706c63a0c7ab811f07560ec40a48f60823f3b0c00e8f5709f6114c04681b31522059a06ac02500fe3ddc8eb86db206607f44558e5680ff3d9c08f8f7909923b0c000836700fe3d2c7b0839301aa366208fcf670a8a047c83a407f86ce01fa08fc3911ef1046618c83ce808305b40bb8040822f12ec25a808c800f12340038328820f071c35d84a70f1a1dfc41486f30bee449c1b2814281ef242c43486d511f102ee25e818e811b1de42914019800204b2004c0091c0200641c78dfa8033002400c8e0b072a380200cc0091c0200641cb8d58803315147008019011a0cf400cc779041232b40168341001238041b18dfd1c0a13ec1c0871d1bfe00645df87510eb640d43719207075602ec0668de50002483a035c2e5044500266f2811f1ab2381c7008001001201ac705837f1bfe01dc29480f704122d5c65682890db61b8c81a87ab15ca1b2c10f8e0281ef046470040d5804a11ea035c137001337ec0048a3f195a0d9c70481fd023e35640008009147e32b46fd8e01070637fc03b82890dba1b6436d87032066034c1b38e090dbe00b41988dd303aa011c08b86cd00d6377409582e7024100266fd811f074e35640a98e0901ee32b40698cad09b6382c6fd8e071c020d8c6fe8e0509f6230c1d8803d020e019c0b3821d01aa148c0c5845d0cc6190c00488e681ef03dc0a9c11f1ab238042858367011b023465641378722380208fce010732381409b8dfb1c0e382c7008de500020e146ff8153023e14a46fd84d1207e12643318df90222087208fc7a90eb2082465685cf0f820d8c117811f1bf9054e7008e0906ce32b407383610ffe37f209bc3931c0104864ed80010242158444641218ef2219a08fc4fb007903de1048e08811b04646fd802d1c1638240fd80351bca00042c283611c0a37f402986c9023e0e041d881211c0e0d6425d822b0882113c0468e0309aa0fec82f8bbf182a00843a884af01ee284208fc1191bf63824705802d1bca16141b08dfd0d9200042648dff021215bc1d580cd0b2e0f3a08cce091c160dfc1c78dff1c0e14a45ab8de50a0a1e8c81a8ae51c0610547024117800248bc11f84ac822318a401e877908f2102a01ec7790e39006627d83f90d9e111c01e91ab088e006412d40bb879e171405d41058f2607cc0824103881a3b92078c8ed050502f63bc859c80c700042c0403386c637aa004c0a901c2002426d8748801302f41e580630c5e00cc00484f70d3e1a9410480e101e200747658d7919ae3ae4012810307020ac4762823d080e028422e803d0be9040e75c8d791d9603341d38ebd0206060c1138eb70cca19d2081cd7900ee3b2c6f2886d20b103c605e80630c5e007476440bd8796038427b82e7054e07f477f4063841200cc0318236806702f41048033017f02a41af4033806622ba05ec20909ae13dc352865f01c202fc05e810280130074070800903520942004c39106fe00741e586a501c209b410480630c6a0e3c1598b5703fa07d41fc8008818f112c23040bb8a8e019a05cc04d078d02ae3bc80e1017208b2051c24f03010246447808585fe220203fc37f1e9500c60b8817b0061017e31487b110ae22fc281405589a61c22025c9a5086e26aa01ec3b706ad005e00b803d0cfe1a048b78730807b005c92b808500aa01fc0258497007a024401983cf002e177c2f190ab0cc21e0c474830b0cee0ddc6d6856d058a017a048c6610359021602a807f002e012c2ef80332156128c07c89a9053626aa02ad0ab002e012c2ef800100fe00cc07285bf00aa26a4138890080ab01fc85580330002005c02585df01ca1aec3f89131092e00f42df8e5f07760bc4179878d14961f1c32e85ed111a266c485898f23360c940ae9101022a024c02a818880ff00f43bc8596809700f400b804b22c6131c2cb404b892e00f400b803324ae139433087830cee01e40c883a707520ddc1e7403d809600cc03f803d0b260f3a01ec03d092e19841d4403d892e012c27b801709ae1a7c352803d0bbe06fc1f8403d892e01fc02584f7002e135c34f86a50066028c042803d073e13bc5ac884f098900f626b803c810b14e41e7407f802e012c26b88431095012e00b807f0af615dc210804b010a16e424b809116e645ac0a94091802e16bc16a857f01221dbc0ab84e3097e431c0a9409182223f743f44085802e01fc04285b109ca0b52042c0170096024403f857b1086) (ReplayFast.packedGroup 6 0x1194119843d097e049409180c28257005c4334041816e012c00b80b7079e00fc1d5838307220e641ca804119be32540b88751206a1bc44338cc4808302dc00b83cf0082219c529404187220e640a28041206a02dc00b87f7079e0eac1c18391072a069432083cd0e860d9c77a80770de20dc41b78e750a4a11a409584471e09069605b80170fee0f3c1d5838307220e5476d8ee300ee1bc41b8836f0c820f34737852508d204ac2238ede808302dc00b87f7079e00fc1c1839107320e542a286db0ea206940d3864107720f3447688a71db601dc7718025025e010488e832d0e56025c0e080690f9610e425887a0834f0d9c78c82791e2106966c283671af905c66768ce704f2336a05bc555007f005c0dd400d801a0b0c00680670ef215842af817107220e542c8901f0102081491082bd03c200fc3b280b682e3019c1718ef880cf00340ac8017001a19840d48205057a03cc1e640158cc20f32006ca3f0cc242440d38fc709c2005400681710a62156421686d725060b4a00ad091034e3f1c2708067097613042988559022e10b40d680150dae083402e835d08a21f12033d091034a3f1c19584e11ece0e0c03382650aca0f3c106867b037a07741e184c5001e294c76181f7003a181c15b40678ef20f241f28066835b12ec29a8531022e40dc13d4171a122069c270800d097614d4298842d206e18041ab8294801b05c40ca800c83531de453b82f90a6606e408b419589ae1de40ca828d0c3a10c20cac779041e12220c8c3c5070a0f1a0c5c5690d7e1df20c4c9f7040a2c6201fc3f9007d061e10283cc8303000403585851f09037e0e88878817329cc06f80b882ff08147c3417d8b0a05ee000811882f3119403f4119921625f401b817a818b067485f406b8232429c06289a9032e01aa08cc9a9018b0c840be847d002e273424089c502be03148988fbf0ee1031600b89cd02f2058444680c50fda263c2f9890a818b26fc06281190fb23d541a489b082fb25f471b80171cb105ee00b89cc82e320c431b40c7818e1352081cf19020637ca0b6c3b1074d00c64af896f05ee2582005c03100161de45ae40318ef22c1a005c779044a1a7c005857512ce45a400b90f1003a1de417a8eb7040a08a2005c17b003a15cc2b8877901c205c400580310c8105ae15e80f280d70af40354157829605b200cc14b00310536213885082970584133413f8df6281c10e413b86061152098c039041504be00b830e823f0f3c0a4411d890e068a083c0010b6d012e025913081ab1844000897501aa26b207ac001106d03ce000816a81cb0ddc1e34087839e107203dc0f5079d010e0bd817104e9004e03d855d010e00040798e6b1d8a13848b2804307223ae433c80e51d961b0c13c875103ba28fc81a8013020e2a0c24887f70546062c16c8287050a179428741078cf606f41c1855b1a723af45708ec081cb138428e87150d022a0c24d4043810e00042ca8ec701ca209423780430e1503960438561147e021c2c880f309c2459400083910d860d3c37a8af905b606f203dc395010d00de01b8919006e01ec05dc1591f8d01ee01386b5016a0214440888f004e1ad405a812f1026222401b88170f1a1ccc161807f12ee1174441807b111500de35a8027016a009c07287af038e452c3c4876d0f1a1bcc01b80270b821b0435a8657020e269c24080bb02962c9c8688061134a261455382c105720a2c03f40bb8152045408e80bb0926268a083c15f091a29bc3b88115061e355488f911d033a44844d040e58fa6039201bc6b5004e171c13880b5006e03964d480e1110900de1808036816b061c8c9403790c61eba013c001006e02d407280271cbe2212013c02701ca065424087f9016a0004358865723360c940988e5f0fde045404989a5134e1c8c0a6830e81cb02d40008027006e1ac41788301110a466c1928115023a024c39189a2816b000401385c7038e00dc35880b512320214034919302ae110c3c5877921e2064c34a87bd05e21514335403781c2009c05a8001039e03940e38a3b020e01ac2218795137e17c43a6813f22fe26a40ac90a3060e1e4c09d811f07c2299c0f98201077200da072c0270b8e09c2013c0b5000205f44e580d50d66009c4c88d770d8a0fb444740278002205c3c686f3053a152c0b380271375035605a817d0002272c07289ab02c20eca05ac19702fe060435a8027032e195c06a82f502ba071c000817f0302038425289a922961e243b6878d0ef61bcc0b0865907e6047424288130822052c0948363016a161a06ac197038e00040bf818101c212944d4914b0f161ef43c6872f02c2035432c83f3023a0bec2418297132a269c139800681ab065c0bf81810d6a009e01380a901aa0d7a0c0c001094a22120bfc6b5032e00740008657019a45448c987950e9a45fc4c282c10c06440489886d10ef21f6c4c5871f0a1e0b7c0f985e082fb0004070888f0cae0d4c8a8919313221e543a6917f123226aa0bcc1610002012c16182bd02d701ac0b3851300020214000834b0bf223f40b580171325059e4478991121a10ec8a8406b93961d9c4be404b82ce058402580e502da0b04035812f000205e477d89a882f3058402580e502da0b04035812f138d059e0b087f1000222140b383010181059e0b08001110a2c240b6404b82c21fc402580c1802e))) (q (q (ReplayFast.packedGroup 6 0x2ee82c8130816f091c0ee40ab80020612054c173074d028e051800b00be03843bc878120be00d40fd80ab00e2064c2cb8661009e144423290a90e7a0e9c83187e68147017c3bc846f14d5006600c814881432a5408f409f8ef2376a04dc05f0b39025e05e805f947e017c0028779012e0e441f3409982aa0d9c49a409780be1de43ef40958ef2083202fc77901da00142e2850e806f0a1409c85488033058405d801900be009c00b8036811719840c440218f0a004e00b80bb0026017c0b080208027022c1e586610026081c32083cd0b8a067c05f809e811702a41e58661002632fc2fa870d039e04d2044c44f08c1021e2948947241d01ce7be8ec50b0a3dfa007c069001d01be330806f00e63f140028f46810b017c3f8406f83fa01ba040c481101d01be03780731f8a0014287406f8ef2082426d80811b0201bc2d98fc5002e1592040cd1f09b639840a4801d1d3a094c11f90bb029200046d9849f083501ce2a281491f8616740be406f9e8e05242a2800103e2081c0f2811880db103410b4067851e03ea030c2c3057a206201bc0e102c2041a009c46f0aaa004a010c0e10002052c01b81068027004c23782090c7246440308021025e0252010c0e3004211bc104814101d60b3c177810d096e11aa030c46f041218cc009c0e1002600040358161079602ec0338d1500c1019e000858880c3038400981610176000403586bf0296071c253878d0ebe01841b58341118a0d1c3c4876d040a00840738209019a28541a4854500ce25b462882711b363a1c206813280cf00041308ecf135626941b6809b074e27a44c240138176038410480e70042081400985271d8d016e14d85c080431984010805b040a3ae202dc02104120b9c070800100d61d4c070800100d6008410480eb01c601bc23783cb05ce0184045805b07f2119c230920b0112464422d814b02521afc0a381150c0a05f4202405b80b6058407084672322196202dc0eb01c6039c037806d0926019a010c081041211bc173883d019a00b4042800100420b341a1402181d6038c03783cb0042022c0708085000201ac104846f05ce01841fc846708c2482c044919108b6052c09486bf028e0454206860502fa05fa010c0e1010a020410480eb01c601bc036846f05ce20f401083f900e6016c390407380de038c043402182c2000401680e1019a0d0c3ad86e3013201cc010816301761962042c209010a3c2c04283cb06c23bb4839846a81170bb40f1408581d6038c073806f00da019c2498081005a11bc1738209107a02141a1875b0dc603ac071806f079603340508461241608f40f184eb00e6025a042c0e300de11bc1fc80850112021c261408981c603ac08580c7011617ba042c3f901c601bc23780870d2102061e5806f01ce038c07582090102086c17681e31b05020610480e705ce038410280eb01c601bc1e581611b3605f43eb81e31b95019e1e582e7074e019c047923b08e2193a033c3cb074e023c91d8021021611da02fc0e102c2111202dc17d0ddd0106161816a807b18a43bc805b00ce00f404080f4807b00f412587790c5213f402d805f09ae1d2408b814d032a010412b83cf035e02241cf837d08ae0a32040c62908ca1aec285862900b61de43aa846700ce00045858085023203dc36a8d4912b9019e0338093022218a4233842b0e45019e033824b0ef21d54314805b00be135c3a48117029a06541cf83cf078e06d4429846480cf1de43aa814d02920e146be8d7f0412146202dc05b01c2201202dc19500b6082431484d70846109c20b925703ba32fc07783a70022410408b83cb06f9016e0708629051900fe35f80b4803f45fc3a587912325001e0bd894d002e2abc00385e911c5003e0e58817018a051a003c00702b23f1c003c017039e02a4007815f091a063408c894d1512071455787c9061e1d1c39781cf0152057c246818d05e229bc08a80a1047a001c1498a44801f2aa408c8a89001e29ec86a8aaf148a12041a2400f8e8a0282002c661001e001401f8779003d003e01f8779000a0bac8ba801d00b6066c007405b807e0014175801d0ef245d41cd400f807e0b2c1748005807e157c02d801701c21de42c883c907220e541c1800f016e0bc4002901f223a019c0ff85c5055a10bc0f982c50102028c22e8641000200641918e3701a9020601f8067072207fc1e485c50ef20362033c005016e00fc00783c90b22157c2ac877900ce0aa4305871106b21422033c05b007e03841e48399001e157c3bc92410196001480f815d016e0e5400b8559072216442c182c5106201e40cc850905b60d64040818700ce201a061c367040a3392040c4e9058a184417891b108ba08ac134817707fe046c3dd86550f420c34266834314621452002c0b7007e003c1c18395002e15641c883c90b22157c02d812f05860af4006808108ca119c15583e3018649044068004818717140fb8475216102de1cc8395114d028e32080010032201c01386ae80cf000400c80370145016e02d8395073200fc2ba81f9244204f412b405b80b600fa007c00f116501060f78a94800b0b0c01f85910ef20e54006846708ca00143d9843c803f007c0b4403f808200fc05b804b0259010616182bd007e02dc0798148807f081410380b7007e0e0c1c8839500820b0c095806705860af407983cf08ce) (ReplayFast.packedGroup 6 0x37a001c779113200b40018779011e02542e286610016044a016c0030ef2038400185c501461de404d8779089200b41c780030ef20f9a016c03b0b061de40168d4b01320e1c01280d306fe18fc0008ff107be4032016c0030076160c3bc8ec71a060f9c000837f03ea18fc7b180870059023e05180038cc2000a043c025099e093480280d3010d00b6012857c8007002c3bc800300e63b92001c05f011e000c03980bb005a160c3bc8f171dea13442be4003816202ec016858300be023c1d183c9074e1de40008f171dea06dc294803500060f343208183216e37cc78c8103005e02cc75a86570c260af492540bb8ef201cc6c240b18ef201cc6c2805f00e6160c3bc8f17080239d2047c779113208143bc809b070201cc772803b0b060f3432080b11cea48ec0478a73055e193a058c4011b0900ee3bc805f00763c5a054c1d90b521bf2045c02b2139006e16b801b047635dc09740838106249c0458a39002e28f435980850169027e28986b9013e1ee43e78618813f1ba437c831b033a1a6a045c08b124e020c03480a9013e02ec25380830f1e1b9405880d701260eac0038a390026062c1b683a5092a0e8a054c09701060f2451a809f09da00044ba409f8d6a005c51e408b81da28d2039c779007501be24580a880db017c04f406b80be1fca033c05f0a2d00ce0ea8152805f133c033401d847201b200cccab006637a2006c94f104d001e00b805f003229dc29b801d01aa294c33082fd001a12443fb81ab02920e5433e802f017e017c2a2800708da036a017c01d0292005c330805f09221fdc00c81ab05fa0e54910843e803b005c02f801914ee14dc17e800d0172031452980a7040601ba00cc017000a007400c802f01c22ec442085c500be13740808bbd001a294c05c402f806a005c00c805f005e1374541851d09360052017d221006a005c0a4839907060e5400e8005003218e40a08661005e24c4070402f8e5610f4239819704be11545438a8d09021d0a00cc01d00e6017c00b87f700ae0ee4064802f01ca017c000806b019a144c7fc8019017901ce00e8017000a03842e28073000a038402f872909c2169c071407389c2017c2b28a8301a100be02f82dc803b005c045839900be0e5400984910fee001400e802f01b201cc26e8a64805f488409e401d811600741c8851100be022c009800501c200bc1ca8017073212443fb84df027a1384039401d80be0072017c01700be1fdc01784e1150500be02f802f0bd6036200ec01d0026022a00ec01d00be001401780d910aa02e2071c00501c2038c8e440e58cc2050a071c00501c204145d8406f802601bc1a0829481c300d4106402f8afe032401740df905a0f6a039c4c505aa039200cc01900e500be00c802e81430064050409180320242020c0190081036600c81208097006402540d58032047a066c01901e9032e00c8166818f00640b240c580321fea060c01907ad00e600c8038817f006407c40bd8032202a05dc0190fd502e600c9130816f006445a4083803222a2040c01910fd01ee00c886880e300644474053803221f2028c0191161013e00c88f6809b006444f40458032237201ac46f009a00d400c807100a6020410480b71de207ec72984f51e3202ec10280a3008a047c2328467075611041a8875d0ea2013c772905900a237cc2128f10809f013405d808300320814051803500e2014c1e884e7009e01ea028d05904f237cc01c8d84809b00d400c807100a6020410480b71e32020c10280a3009a0f4482f8a650182014405e879b1dca047c0c886d704363c5c20f80b91ce902de01a801900e2014c1028081016e3aea027c08100320814051803500e2014c027811f021e119205bc0830102006410280a3006a01c4029820907a202dc05f80c194ca01ea05fc3611d7102f60418019040a028c01a8071009a014c13783ce816f0d840408205016e3ae205dc0810032081401a807100a608242888639016f020c00c820509ce0204051803500e2014c02783d1023e01ec08781788107006401a807100a608240454081806a006403880530412022c00c8205014607ec1eb82050146006406f913080e703d42e3880e80c7017c8b1401380260f3a02ac60f01d20d9c0554043840a19842729283023900ee02f85d8805f017c09040218c82068c07883cc801342ec25a86611b0246ec00c80390016495c0048021000201ac7ef8397070a01cc031803b01023d447b2802f00aa1d44819903501063a2400b80428107002c00c8fb301810206000817d1e9e1a4c7b1406383023e1a01dc657003236048dd8021001600040358fdf072e198401d838500e600e400490bb096a198c7a88f65005e01543a89033206a010c7448fb3016e1fc41478f228087000439291ad047a0202010c6611b021c34021886502910066009801880073cf41028f3d00063eac0028faf017619847ca8fa11a2e0e047cf807708fe008437180bc800719847ca80bb00c63ec413c875b0dc63cf41028ed31a2e0004069800280c7018c1058f3d0cc2020c102829880c73cf40028faf017619847ca8409177e1d6c371820500c6345a05dc0bb1b55018e0318ed2804313443b587ab004102ee7d0866101763e5205ec2a51da502ee1cc8faf09a2004c76992571f6202f482e80ba817b00041cb838507323eac7cf91f51f5d)) (q (ReplayFast.packedGroup 6 0x1c2968070800f003403a4005800a005c01340058012081c00280350029001600086610036001c00480110c5a0012004c011001601fc0038008801700d4330870c801300f400440038006002a00ecd770015006e05f805b00e9006641387910031002e00e800b0035007600f81cd0046007485287950e9a0044180917f1722008200ec0230642000400b801d0902017c4b4884d0065008e190801700ce128a00fc01f002e00da00fc0510d6e012c00f8010803b002c007803100a60cbc00d400b8016005c00e400b83a2463c005401d800225ba005c00b0002014a005c00b000225b200dc00112c1002e00581cb053617a4028400b80ee209c3c687c70a260ebc0084007a442002c212803908520ea41e980070036230c3bb803507cd002e0058007003700d45bd9164800f004c003400b83f207f43cc80350ce60f9c0a8805d1762141c476844d06ea09240154007807200d400387770ce6008c3204007829210943cc8039006a001c005877700020e3c0a2864100660e041d58025003633a47728eb51e0a3bd401481d901fe20ac03280ce80371ddc01a8425071e1904019802507560e0401c81450f32001c0058001029e007400d83350a52481c08483670da6143467180a919a900962128b78803700cc1d58007007200d400580011db6336c6be9207004a006c3b5402b82ea05bc011c00700460ea2006c0af0019008e0b6803a8043000403d401b8dc640aa00cc2630ad61c6c3db824500fa1632008c011010607448c7800111f60064040800f013e09f200cc01101060004009806b032e35dc2074011801e00041938080801f01d4000c035001e001c01c80110cc20004011800a8023003c00886610072001c000800b005608e411440118eee003e0038035007e00040a480110726001400782070bea1a3404686111d723b2c0a4800b09a2173c1a18757072e1eb419d84aa801f005c000800b007e05240088393000a0e5c031802100b2003c024809f016d0046000800b006a00fc008804106820064021814510ee08e41188229005a0d9c250801b005e3352016c0010016183c017802c8087000401a8207011a17d2020c0110002002c02082070cc23ae2020c017006a00fc00086611dca001466d806304fa01a4289804c807f001c01f803d0cc211bc000870d09ca005c92b80110bce16ac2d6803f000200f4021807880570004330802a805b006c75a401980020fd404680188047060c0114011807e010401e866108de0154272803d0c5a11bc0ee820d002216ec24d83dd0a7e00b434e4041802e065c01a803f0002002c3308149008200ac3208231047208a402384b30976141c0369241044212843074041800219843088777000a018c04180010276003a01fc03f040e01fa01fc03500020052015c0350289008e00080231dc21ddc78580c300fd008e3bb8545075200048b280350966011c320400f802e003c022804e801f005c01983ab000e002c034803f0046065c02b8041001e09fc06e8115005602b4049814908aa0bc411c818f013a0e0436d9035240e00d466f4045802e021425181970089021600b819700ae02d203ec50b03be0382001c003014101de001817a80eb000c08c40738006032a037c003063d01b600180c080d7000c05e40678006041a031c0031259017e00180b880af000c3ce405180062482026c00300a1012e001804c8093000c528404180062a6a01bc0031439008e0018aba8027000c020804a80131984002c0050012081c29e4009800a0824103815b004617d4001801b001207f426d808d014e04dc27c838d07ee0ef400980070745004e00183b70025008e0028209040e056c00d80071df219b40468941046e0d3c43780370a860ec415c400580ae00d41fa81a305221c341148005001620f40108655028a012400d81f900be336c7378ee51ca202ac01186db0f462bb43a183810ca5008e2788703004607a412e8ede80bf0514386800520b21d6c371805f0c1e46d473a405fa0b21d44198800b06ce128465e80e903ae217c29584f10b85012602b83f5051e0c3402487a0808f000c47680470006004c1dc806e804300d485d84b30041015e3308057006a21da02bc2071d95011e1d880d48077000c009403380060352016c1ef0989009e00180c702ae009c042400b9d92002c1038f168017198401a82588007002c0368002803b3b6c1b38cde8007198401d8073006a1de403580970006017c2c1814f003a0db401983810e86051432083cd04b2230c02b806300ce079c3168315005a21dc1fe80db0cc6011c1218aa080c7119c23283f9008e1c1c2504047846201d429590710f3e1e8c3d48cdb1dbe394481987030dc2009402381e900fa13c4865808b053a3acc01182c7238604fa02bc241088e018c2324033812e1de4093401d80e600d43bc83cd00be0e9c00b807300be000c01a82590ef205140a7803b0b061cb443b805707f2104c21283f50caa0074114803306620d9c5df8cdf0ea207e403b8529243232f405280e919aa0b5c11d403399b63b7c76d83370b4203f401981f91ca1007613b801d1db5015e0438073006a1de401d80170e5a21dc23e806b00be068423380890712019c916835b00ae476c1fa83ef104601bc1488228810f01cc01a87790c8100ee01a8095012e24a401a80730ef22662016c77900d6) (q (ReplayFast.packedGroup 2 0x242001c0050002000c003801700c1001e00780050002003400180110d7e006400e80170609000e0048013000e07e40014007800a000400482c30026001a004c0050022002400e81cb108a1e343e3800d0002002c007400d832e0012005c61500e5002600786b30031001e03a86d500de070c03480750ad6) (ReplayFast.packedGroup 0 0xa0004001800d1232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30055 : (runProg 6 (evenMask 217) (s30055,get4 s30055 0) p30055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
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
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h40 h44 h48 h76 h78 h82 h84 h86 h88 h90 h100 h102 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,Z7837,(R u1 Z3 1)⟩,⟨(R u84 Z1005 84),Z5462,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2144,Z6504,Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R (R Z7111 u28 28) u40 40),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4786 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5729,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u48 Z2351 48),Z6696,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3221,(R Z7426 u28 28),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4941 u76 76) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,Z6024,Z1513,Z1513⟩,⟨(R u113 Z2633 113),(R Z6825 u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R (R Z7551 u40 40) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z5339 u86 86) u90 90),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u102 Z1952 102),(R Z6302 u28 28),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2855,(R (R Z6952 u40 40) u88 88),Z2855,Z2855⟩,⟨Z3721,(R Z7684 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4269 u86 86),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5510 u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2173,Z6548,Z2173,Z2173⟩,⟨Z3101,Z7127,Z3101,Z3101⟩⟩,⟨⟨(R u78 Z275 78),Z4811,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1362 u28 28),Z5822,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6726 u44 44),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3255 127),Z7451,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4963 u76 76),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1606,Z6068,Z1606,Z1606⟩,⟨(R u84 Z2691 84),Z6842,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3547,(R Z7575 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5365 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1972 102),(R (R Z6356 u28 28) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2920 49),Z6982,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3794,(R Z7715 u40 40),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4372 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1135,(R Z5565 u90 90),Z1135,Z1135⟩,⟨Z2189,Z6594,Z2189,Z2189⟩,⟨Z3149,(R Z7164 u44 44),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z340 79),Z4835,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u84 Z1429 84),Z5954,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2534 113),Z6776,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R (R Z7506 u28 28) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5006 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,Z6136,Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z6872,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7642 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z758,(R Z5406 u86 86),Z758,Z758⟩,⟨Z2025,(R Z6398 u88 88),Z2025,Z2025⟩,⟨Z2969,Z7007,Z2969,Z2969⟩,⟨Z3854,(R (R Z7749 u40 40) u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4689,Z141,Z141⟩,⟨Z1191,Z5629,Z1191,Z1191⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6642 u40 40),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3189,(R Z7355 u40 40),Z3189,Z3189⟩⟩,⟨⟨Z383,Z4884,Z383,Z383⟩,⟨Z1483,Z5990,Z1483,Z1483⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6799 u40 40) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3378,(R (R Z7526 u44 44) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z656 79),(R Z5316 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1821 36),Z6250,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2793 102),(R Z6896 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3656,(R (R Z7662 u28 28) u44 44),Z3656,Z3656⟩⟩,⟨⟨Z935,Z5432,Z935,Z935⟩,⟨Z2112,(R Z6458 u28 28),Z2112,Z2112⟩,⟨Z3005,Z7072,Z3005,Z3005⟩,⟨Z3880,Z7766,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4064 u76 76),(R Z7847 u44 44),(R u1 Z12 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z5488,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2154,Z6520,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R Z7115 u28 28),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4792 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1287 u81 81),Z5735,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u78 Z2381 78),Z6706,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R Z3225 u128 128),(R Z7432 u28 28),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4947 u76 76) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1530,Z6038,Z1530,Z1530⟩,⟨Z2645,Z6829,Z2645,Z2645⟩,⟨Z3503,(R (R Z7557 u44 44) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z719 78),(R Z5345 u86 86),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u102 Z1958 102),Z6310,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2880 u40 40),(R Z6959 u28 28),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3758,Z7688,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4288 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z5520 u90 90),Z1079,Z1079⟩,⟨Z2177,Z6560,Z2177,Z2177⟩,⟨Z3111,Z7133,Z3111,Z3111⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4815 u90 90),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1371,Z5844,Z1371,Z1371⟩,⟨(R u49 Z2510 49),Z6733,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R Z7471 u40 40),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,(R (R Z4972 u76 76) u90 90),Z512,Z512⟩,⟨Z1644,(R Z6084 u44 44),Z1644,Z1644⟩,⟨(R u49 Z2706 49),Z6846,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,Z7596,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z745 79),(R Z5370 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1976 102),(R Z6364 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2932 49),(R Z6987 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3816,(R Z7726 u44 44),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4416 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R Z5571 u90 90),Z1167,Z1167⟩,⟨Z2218,Z6608,Z2218,Z2218⟩,⟨(R u127 Z3154 127),Z7170,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4844,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,Z5966,Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6782,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R (R Z7510 u28 28) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z5033 u76 76),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u36 Z1770 36),(R Z6152 u44 44),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2762,(R Z6877 u44 44),Z2762,Z2762⟩,⟨Z3617,(R Z7646 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z766 15),(R Z5411 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2059 102),Z6408,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2981,(R Z7028 u44 44),Z2981,Z2981⟩,⟨Z3861,(R Z7754 u44 44),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4735 u76 76) u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1198,Z5640,Z1198,Z1198⟩,⟨Z2300,(R Z6656 u44 44),Z2300,Z2300⟩,⟨Z3197,Z7387,Z3197,Z3197⟩⟩,⟨⟨Z394,Z4891,Z394,Z394⟩,⟨Z1494,Z5998,Z1494,Z1494⟩,⟨Z2594,(R Z6803 u88 88),Z2594,Z2594⟩,⟨Z3399,(R Z7530 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z660 79),(R Z5322 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6268 u40 40),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u63 Z2814 63),(R Z6934 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,(R (R Z7670 u28 28) u40 40),Z3668,Z3668⟩⟩,⟨⟨(R Z941 u20 20),Z5441,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2119,(R (R Z6468 u28 28) u40 40),Z2119,Z2119⟩,⟨(R Z3014 u90 90),(R Z7085 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩,⟨Z3885,(R Z7779 u40 40),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4112 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5496,Z1025,Z1025⟩,⟨(R Z2162 u44 44),Z6528,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3071,Z7119,Z3071,Z3071⟩⟩,⟨⟨Z244,(R Z4798 u86 86),Z244,Z244⟩,⟨Z1307,Z5741,Z1307,Z1307⟩,⟨(R u102 Z2391 102),Z6713,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3233 63),(R Z7437 u40 40),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4952 u76 76) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2661 36),Z6833,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3519,(R Z7561 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z723 78),(R Z5350 u86 86),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u102 Z1962 102),Z6328,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2888,(R Z6972 u28 28),Z2888,Z2888⟩,⟨Z3762,(R Z7692 u44 44),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4312 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,(R Z5530 u90 90),Z1086,Z1086⟩,⟨Z2181,Z6568,Z2181,Z2181⟩,⟨(R Z3118 u128 128),Z7142,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4823 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,Z5856,Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R (R Z7489 u28 28) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4978 u76 76) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6096,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6854,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,Z7631,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R Z5394 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2004,(R (R Z6374 u40 40) u88 88),Z2004,Z2004⟩,⟨(R u113 Z2947 113),Z6992,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3828,Z7731,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4468,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1176 u88 88),(R Z5585 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2229,Z6620,Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z7310 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z359,Z4851,Z359,Z359⟩,⟨Z1470,(R Z5974 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2547 49),Z6790,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R Z7518 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z5041 u76 76),Z618,Z618⟩,⟨Z1791,Z6164,Z1791,Z1791⟩,⟨(R Z2777 u38 38),Z6881,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3632,(R Z7650 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z5418 u90 90),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z2083,Z6436,Z2083,Z2083⟩,⟨Z2989,Z7035,Z2989,Z2989⟩,⟨Z3866,Z7758,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4739 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1207 u20 20),Z5651,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2338,Z6672,Z2338,Z2338⟩,⟨Z3203,(R Z7403 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z403 u88 88),Z4897,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1500,Z6008,Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z6816,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R Z7536 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z5327 u86 86) u90 90),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R Z1894 u38 38),Z6282,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6939 u40 40),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3684,(R Z7676 u28 28),Z3684,Z3684⟩⟩,⟨⟨(R u84 Z951 84),Z5451,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2131,(R Z6480 u28 28),Z2131,Z2131⟩,⟨Z3018,(R Z7091 u88 88),Z3018,Z3018⟩,⟨(R Z3987 u86 86),Z7812,(R Z3987 u86 86),(R Z3987 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4260 u86 86) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,Z5502,Z1063,Z1063⟩,⟨Z2166,Z6538,Z2166,Z2166⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7123 u44 44),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z270 u38 38),Z4802,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1312 u18 18) u28 28),Z5750,(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6720,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z7443,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z463,(R Z4958 u76 76),Z463,Z463⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6060,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u84 Z2680 84),Z6837,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3536,(R Z7565 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),(R Z5358 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1966 102),Z6346,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z6977 u28 28) u44 44),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z3769,Z7696,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4343,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R Z5539 u90 90),Z1096,Z1096⟩,⟨Z2185,Z6580,Z2185,Z2185⟩,⟨(R Z3123 u128 128),Z7159,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u79 Z328 79),Z4827,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1392,Z5867,Z1392,Z1392⟩,⟨(R u113 Z2528 113),Z6746,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R (R Z7502 u28 28) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4995 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6122 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6866 u40 40),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R (R Z7638 u28 28) u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),(R Z5400 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2010,(R Z6386 u88 88),Z2010,Z2010⟩,⟨(R u113 Z2956 113),Z6998,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3832,Z7737,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4548,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,Z5602,Z1184,Z1184⟩,⟨Z2240,(R (R Z6634 u40 40) u44 44),Z2240,Z2240⟩,⟨Z3182,Z7343,Z3182,Z3182⟩⟩,⟨⟨(R Z377 u40 40),Z4856,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1479,(R Z5982 u28 28),Z1479,Z1479⟩,⟨(R u113 Z2570 113),(R Z6795 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R Z7522 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z5055 u76 76),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1813 u100 100),(R Z6240 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2782 102),(R Z6889 u28 28),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3639,(R Z7656 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5428 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,(R Z6450 u28 28),Z2104,Z2104⟩,⟨Z2994,Z7062,Z2994,Z2994⟩,⟨Z3874,(R Z7762 u44 44),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4749 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1259,Z5662,Z1259,Z1259⟩,⟨Z2345,(R Z6684 u44 44),Z2345,Z2345⟩,⟨Z3211,Z7422,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4937 u76 76) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1505,Z6016,Z1505,Z1505⟩,⟨(R u113 Z2622 113),(R Z6820 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3439,(R (R (R Z7547 u40 40) u44 44) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z5333 u86 86) u90 90),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u102 Z1901 102),Z6290,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),(R (R Z6947 u28 28) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,(R (R Z7680 u28 28) u44 44),Z3703,Z3703⟩⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z5457,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2136,(R Z6488 u28 28),Z2136,Z2136⟩,⟨(R u63 Z3025 63),(R Z7107 u28 28),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3999,(R Z7831 u40 40),Z3999,Z3999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4044,Z7839,(R u1 Z4 1)⟩,⟨(R u84 Z1006 84),Z5463,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2145,(R Z6508 u40 40),Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R Z7112 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4787 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5730,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2354,Z6700,Z2354,Z2354⟩,⟨Z3222,(R (R Z7429 u28 28) u44 44),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4944 u76 76) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1515,Z6026,Z1515,Z1515⟩,⟨(R u113 Z2634 113),(R Z6826 u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z7553 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z716 78),(R Z5340 u86 86),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u102 Z1953 102),(R Z6304 u28 28),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2859,(R (R Z6954 u44 44) u88 88),Z2859,Z2859⟩,⟨Z3722,(R Z7685 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R Z4271 u86 86),Z35,Z35⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5514 u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2174,(R Z6552 u44 44),Z2174,Z2174⟩,⟨Z3105,Z7128,Z3105,Z3105⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z4812,(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨(R Z1364 u28 28),Z5831,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6728,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3256 127),Z7452,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4964 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1629 u28 28),Z6070,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2694 u100 100),(R Z6843 u44 44),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3551,(R Z7576 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z742 79),(R Z5366 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1973 102),(R Z6358 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2921 49),Z6983,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3810,Z7720,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4376 u90 90),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1153,(R Z5567 u90 90),Z1153,Z1153⟩,⟨(R (R Z2212 u44 44) u47 47),Z6596,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3151 127),(R Z7165 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4836,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1438 84),Z5956,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2537 113),Z6777,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7507 u28 28) u44 44) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z567,(R Z5009 u76 76),Z567,Z567⟩,⟨(R Z1737 u38 38),Z6140,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2750,Z6873,Z2750,Z2750⟩,⟨Z3614,(R Z7643 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z763 15),(R Z5407 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2027,(R Z6400 u88 88),Z2027,Z2027⟩,⟨Z2972,Z7008,Z2972,Z2972⟩,⟨Z3858,(R Z7751 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z146,Z4701,Z146,Z146⟩,⟨Z1192,Z5635,Z1192,Z1192⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6644 u40 40),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3194,Z7356,Z3194,Z3194⟩⟩,⟨⟨Z386,Z4886,Z386,Z386⟩,⟨Z1490,Z5992,Z1490,Z1490⟩,⟨(R u113 Z2575 113),(R Z6800 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R Z7527 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z657 79),(R Z5319 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1822 36),Z6256,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2796 102),Z6898,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3661,(R Z7664 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z937,Z5436,Z937,Z937⟩,⟨Z2113,(R Z6460 u28 28),Z2113,Z2113⟩,⟨Z3008,Z7079,Z3008,Z3008⟩,⟨Z3881,Z7767,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4080 u76 76),(R Z7848 u44 44),(R u1 Z15 1)⟩,⟨(R u84 Z1016 84),Z5491,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2155,Z6522,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z7116 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4793 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1294,Z5736,Z1294,Z1294⟩,⟨(R u102 Z2382 102),Z6708,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3226 u128 128),(R Z7433 u28 28),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4949 u76 76) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u78 Z1536 78),Z6040,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2647,Z6830,Z2647,Z2647⟩,⟨Z3505,(R (R Z7558 u44 44) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z720 78),(R Z5346 u86 86),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u102 Z1959 102),Z6312,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2883 u40 40),Z6968,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3759,Z7689,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4292 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1080,(R Z5521 u90 90),Z1080,Z1080⟩,⟨Z2178,Z6562,Z2178,Z2178⟩,⟨Z3112,Z7134,Z3112,Z3112⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4818 u90 90),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1375,Z5846,Z1375,Z1375⟩,⟨(R u49 Z2511 49),(R Z6734 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z7482 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4974 u76 76) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1653 u88 88),Z6088,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2707 49),Z6847,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3563,(R Z7616 u40 40),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z746 79),(R Z5371 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z6366 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6989,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3817,Z7727,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4428,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,(R Z5579 u90 90),Z1168,Z1168⟩,⟨Z2219,(R Z6612 u44 44),Z2219,Z2219⟩,⟨(R u127 Z3162 127),Z7171,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z349,Z4846,Z349,Z349⟩,⟨Z1454,Z5968,Z1454,Z1454⟩,⟨(R u49 Z2543 49),Z6783,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z7511 u28 28) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5037 u76 76),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u36 Z1771 36),Z6156,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2768,Z6878,Z2768,Z2768⟩,⟨Z3618,(R (R Z7647 u28 28) u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5415 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z2060 102),Z6410,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2984,(R Z7029 u44 44),Z2984,Z2984⟩,⟨Z3862,Z7755,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4736 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1202,Z5644,Z1202,Z1202⟩,⟨Z2313,Z6660,Z2313,Z2313⟩,⟨Z3199,(R (R Z7399 u28 28) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z397,Z4892,Z397,Z397⟩,⟨Z1496,Z6000,Z1496,Z1496⟩,⟨(R u49 Z2595 49),(R Z6804 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R (R Z7532 u40 40) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z702 78),(R Z5324 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6272,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u63 Z2815 63),Z6935,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,(R (R Z7671 u28 28) u40 40),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z948 84),Z5442,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2121,(R Z6472 u28 28),Z2121,Z2121⟩,⟨(R Z3015 u90 90),(R Z7086 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩,⟨Z3886,(R Z7788 u44 44),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4256 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z5497,Z1044,Z1044⟩,⟨Z2163,Z6532,Z2163,Z2163⟩,⟨(R Z3093 u28 28),Z7120,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z247,(R Z4799 u90 90),Z247,Z247⟩,⟨(R (R Z1309 u18 18) u28 28),Z5744,(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨(R u102 (R u78 Z2392 78) 102),Z6716,(R u102 (R u78 Z2392 78) 102),(R u102 (R u78 Z2392 78) 102)⟩,⟨(R u63 Z3234 63),(R Z7439 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z455,(R Z4953 u76 76),Z455,Z455⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6054 u28 28),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2664 36),(R Z6834 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3524,(R Z7562 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z726 15),(R Z5351 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1963 102),(R Z6332 u44 44),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2891,(R Z6973 u28 28),Z2891,Z2891⟩,⟨Z3763,Z7693,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4320,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1090,(R Z5531 u90 90),Z1090,Z1090⟩,⟨Z2182,Z6570,Z2182,Z2182⟩,⟨(R Z3119 u128 128),Z7151,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4824 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1388,Z5860,Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z6739,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7491 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4980 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z6860,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R Z7633 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R Z5396 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2006,(R (R Z6376 u40 40) u88 88),Z2006,Z2006⟩,⟨(R u113 Z2952 113),(R Z6994 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3829,(R Z7734 u40 40),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1177 u88 88),(R Z5586 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2230,Z6624,Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R Z7317 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z365,Z4852,Z365,Z365⟩,⟨Z1471,(R Z5976 u88 88),Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z6791,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R Z7519 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z632 15),(R Z5044 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1808,Z6168,Z1808,Z1808⟩,⟨(R Z2778 u38 38),Z6882,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3633,(R Z7651 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z792 79),(R Z5419 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,Z6438,Z2084,Z2084⟩,⟨Z2990,(R Z7056 u28 28),Z2990,Z2990⟩,⟨Z3868,(R Z7759 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z194,(R Z4740 u76 76),Z194,Z194⟩,⟨Z1235,Z5656,Z1235,Z1235⟩,⟨Z2342,(R Z6676 u44 44),Z2342,Z2342⟩,⟨Z3208,(R (R Z7406 u44 44) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z404 u88 88),Z4901,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1501,(R Z6010 u44 44),Z1501,Z1501⟩,⟨(R u49 Z2609 49),Z6817,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3434,(R Z7538 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z5328 u86 86) u90 90),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R Z1896 u38 38),Z6284,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z6941 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3686,(R Z7677 u28 28),Z3686,Z3686⟩⟩,⟨⟨(R u84 Z952 84),Z5452,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2133,(R Z6482 u28 28),Z2133,Z2133⟩,⟨(R u63 Z3019 63),(R Z7092 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z3988 u86 86),(R (R Z7824 u40 40) u44 44),(R Z3988 u86 86),(R Z3988 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4261 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,Z5506,Z1064,Z1064⟩,⟨Z2169,Z6540,Z2169,Z2169⟩,⟨(R (R Z3097 u28 28) u44 44),Z7124,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4806,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R (R Z1314 u18 18) u28 28),Z5751,(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6721,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7444,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z473,(R Z4959 u76 76),Z473,Z473⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6062,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2682 84),Z6838,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3542,(R Z7566 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z732 15),(R Z5360 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1967 102),Z6348,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6979 u28 28),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,⟨Z3771,Z7702,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4360,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1101 u18 18),(R Z5540 u90 90),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2186,(R Z6584 u44 44),Z2186,Z2186⟩,⟨(R u63 Z3127 63),Z7160,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4830,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,Z5872,Z1393,Z1393⟩,⟨(R u113 Z2530 113),Z6747,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7503 u28 28) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4999 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6124 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6867 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,(R Z7639 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),(R Z5401 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2013,(R Z6390 u88 88),Z2013,Z2013⟩,⟨(R u113 Z2958 113),Z6999,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3842,Z7739,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1185,Z5605,Z1185,Z1185⟩,⟨Z2241,(R (R Z6636 u40 40) u44 44),Z2241,Z2241⟩,⟨Z3183,Z7349,Z3183,Z3183⟩⟩,⟨⟨(R Z378 u40 40),Z4857,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1480,(R Z5984 u28 28),Z1480,Z1480⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6796 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3372,(R Z7523 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R (R Z5313 u86 86) u90 90),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1814 u100 100),Z6242,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2787 102),Z6890,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3641,(R Z7657 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R Z5429 u90 90),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2107,(R Z6452 u28 28),Z2107,Z2107⟩,⟨Z2997,Z7067,Z2997,Z2997⟩,⟨Z3875,Z7763,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4750 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1260,Z5690,Z1260,Z1260⟩,⟨Z2347,(R Z6688 u44 44),Z2347,Z2347⟩,⟨Z3212,(R Z7423 u28 28),Z3212,Z3212⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,Z6018,Z1507,Z1507⟩,⟨(R u113 Z2623 113),(R Z6821 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3445,(R (R Z7548 u40 40) u88 88),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z711 78),(R (R Z5334 u86 86) u90 90),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u102 Z1906 102),Z6292,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),(R Z6948 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3710,(R (R Z7681 u28 28) u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z5458,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2141,(R Z6492 u28 28),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z7108 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4000,(R Z7833 u44 44),Z4000,Z4000⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4048,Z7841,(R u1 Z6 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5481,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z2146,Z6512,Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R Z7113 u28 28) u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4788 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5732,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u48 Z2360 48),Z6702,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3223,(R Z7430 u28 28),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4945 u76 76) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,Z6028,Z1518,Z1518⟩,⟨(R u113 Z2635 113),(R Z6827 u28 28),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z7554 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z717 78),(R Z5341 u86 86),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u102 Z1954 102),Z6306,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2872,(R Z6956 u88 88),Z2872,Z2872⟩,⟨Z3733,(R Z7686 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4272 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u81 81),(R Z5518 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2175,Z6556,Z2175,Z2175⟩,⟨Z3106,Z7131,Z3106,Z3106⟩⟩,⟨⟨(R u78 Z284 78),(R Z4813 u90 90),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1366 u28 28),Z5836,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6729,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3257 127),Z7458,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4965 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1630,Z6072,Z1630,Z1630⟩,⟨Z2700,Z6844,Z2700,Z2700⟩,⟨Z3553,(R Z7577 u28 28),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z743 79),(R Z5367 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1974 102),(R Z6360 u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u49 Z2927 49),Z6984,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3811,Z7722,Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z88,(R Z4389 u90 90),Z88,Z88⟩,⟨Z1154,(R Z5569 u90 90),Z1154,Z1154⟩,⟨(R (R Z2214 u44 44) u47 47),Z6600,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3152 127),(R Z7166 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4837,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5958,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6779 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3317,(R (R Z7508 u28 28) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z576,(R Z5010 u76 76),Z576,Z576⟩,⟨(R Z1762 u100 100),(R Z6144 u40 40),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2753,(R Z6875 u44 44),Z2753,Z2753⟩,⟨Z3615,(R Z7644 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z764 15),(R Z5409 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2028,(R Z6402 u28 28),Z2028,Z2028⟩,⟨Z2977,(R Z7019 u40 40),Z2977,Z2977⟩,⟨Z3859,(R Z7752 u40 40),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4705,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1196,Z5636,Z1196,Z1196⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6648 u40 40),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3195,Z7360,Z3195,Z3195⟩⟩,⟨⟨Z390,Z4887,Z390,Z390⟩,⟨Z1491,Z5994,Z1491,Z1491⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6801 u44 44) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3395,(R Z7528 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),(R Z5320 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1828 36),Z6260,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2801 u86 86),Z6900,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3665,(R Z7665 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R Z939 u20 20),Z5438,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2115,(R Z6464 u28 28),Z2115,Z2115⟩,⟨Z3012,(R (R Z7083 u28 28) u88 88),Z3012,Z3012⟩,⟨Z3882,Z7768,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4109 u76 76),Z7850,(R u1 Z18 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5492,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2156,Z6524,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z7117 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4796 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,Z5737,Z1295,Z1295⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6710,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R Z3227 u128 128),Z7434,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4950 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u78 Z1542 78),Z6042,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u36 Z2653 36),Z6831,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3506,(R (R Z7559 u44 44) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z721 78),(R Z5347 u86 86),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u102 Z1960 102),Z6314,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2884 u40 40),Z6969,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3760,(R Z7690 u40 40),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4304 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1084,(R Z5525 u90 90),Z1084,Z1084⟩,⟨Z2179,Z6564,Z2179,Z2179⟩,⟨Z3113,Z7135,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z302 15),(R Z4819 u90 90),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1376,Z5850,Z1376,Z1376⟩,⟨(R u49 Z2514 49),(R Z6736 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z7486,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4976 u76 76) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6090,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2717 49),(R Z6849 u40 40),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3564,(R Z7624 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z747 79),(R Z5372 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6370 u88 88),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2943 113),Z6990,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3823,Z7729,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1171,(R Z5580 u90 90),Z1171,Z1171⟩,⟨Z2223,Z6616,Z2223,Z2223⟩,⟨(R u127 Z3163 127),Z7172,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,Z4847,Z353,Z353⟩,⟨Z1466,Z5970,Z1466,Z1466⟩,⟨(R u49 Z2544 49),Z6784,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R Z7512 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5039 u76 76),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u36 Z1772 36),Z6158,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2774 u38 38),Z6879,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3619,(R Z7648 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5416 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z2072 102),Z6412,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2986,(R Z7030 u44 44),Z2986,Z2986⟩,⟨Z3863,Z7756,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4737 u76 76) u90 90),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1203 u20 20),Z5645,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2315,Z6664,Z2315,Z2315⟩,⟨Z3200,(R Z7400 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z400 u88 88),Z4895,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1497,(R Z6002 u40 40),Z1497,Z1497⟩,⟨(R u49 Z2596 49),(R Z6805 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,(R (R Z7534 u44 44) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z703 78),(R Z5325 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1871,(R Z6276 u44 44),Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6936,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,(R (R Z7672 u28 28) u40 40),Z3680,Z3680⟩⟩,⟨⟨(R u84 Z949 84),Z5443,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2125,(R (R Z6474 u28 28) u44 44),Z2125,Z2125⟩,⟨(R Z3016 u90 90),(R Z7089 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,⟨(R Z3976 u76 76),Z7791,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4257 u86 86) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z5500,Z1046,Z1046⟩,⟨Z2164,Z6534,Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7121 u40 40),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R Z268 u14 14),Z4800,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1310 u18 18) u28 28),Z5745,(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨(R u78 Z2393 78),(R Z6717 u88 88),(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u63 Z3237 63),Z7440,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z459,(R Z4954 u76 76),Z459,Z459⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6056 u28 28),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z6835,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3525,(R Z7563 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z727 15),(R Z5352 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1964 102),Z6338,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2897,(R Z6974 u28 28),Z2897,Z2897⟩,⟨Z3764,Z7694,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4328,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1091,(R Z5534 u90 90),Z1091,Z1091⟩,⟨Z2183,(R Z6574 u40 40),Z2183,Z2183⟩,⟨(R Z3120 u128 128),(R Z7157 u40 40),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4825 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1389,Z5861,Z1389,Z1389⟩,⟨(R u113 Z2526 113),Z6742,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7498 u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4984 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),Z6861,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,(R Z7634 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),(R Z5397 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2007,(R Z6380 u88 88),Z2007,Z2007⟩,⟨(R u113 Z2953 113),Z6995,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3830,Z7735,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4532,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1179 u88 88),Z5595,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2236,Z6628,Z2236,Z2236⟩,⟨Z3175,(R Z7333 u28 28),Z3175,Z3175⟩⟩,⟨⟨Z370,Z4853,Z370,Z370⟩,⟨Z1473,Z5978,Z1473,Z1473⟩,⟨(R u113 Z2568 113),(R Z6793 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,(R Z7520 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z634 15),(R Z5049 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,Z6234,Z1809,Z1809⟩,⟨(R Z2779 u38 38),Z6883,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3635,(R (R Z7653 u28 28) u40 40),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5420 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2089,Z6440,Z2089,Z2089⟩,⟨Z2991,Z7057,Z2991,Z2991⟩,⟨Z3869,(R Z7760 u44 44),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4744 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,Z5658,Z1236,Z1236⟩,⟨Z2343,(R Z6678 u44 44),Z2343,Z2343⟩,⟨Z3209,(R Z7408 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z405 u88 88),Z4902,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1502,(R Z6012 u44 44),Z1502,Z1502⟩,⟨(R u49 Z2610 49),(R Z6818 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,(R Z7543 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z5329 u86 86) u90 90),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u102 Z1899 102),Z6286,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),Z6943,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,(R (R Z7678 u28 28) u44 44),Z3697,Z3697⟩⟩,⟨⟨Z960,Z5453,Z960,Z960⟩,⟨Z2134,(R Z6484 u28 28),Z2134,Z2134⟩,⟨(R u63 Z3023 63),(R Z7094 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3992,(R (R Z7825 u40 40) u44 44),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4263 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5507,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2170,(R Z6544 u40 40),Z2170,Z2170⟩,⟨Z3099,Z7125,Z3099,Z3099⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4808,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1341,Z5752,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6722,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7446 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z475,(R Z4960 u76 76),Z475,Z475⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6064,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2686 84),Z6839,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3545,(R (R Z7571 u28 28) u40 40),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z735 15),(R Z5361 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1969 102),(R Z6350 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6980 u28 28),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,⟨Z3773,Z7703,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5541 u90 90),Z1129,Z1129⟩,⟨Z2187,Z6588,Z2187,Z2187⟩,⟨(R u63 Z3128 63),Z7162,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4831,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u84 Z1425 84),(R Z5934 u44 44),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2531 113),(R Z6765 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R (R Z7504 u28 28) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5004 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6130,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6868 u40 40),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,(R Z7640 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z755 79),(R Z5402 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,(R Z6392 u88 88),Z2015,Z2015⟩,⟨Z2961,Z7000,Z2961,Z2961⟩,⟨Z3847,Z7740,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4669,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,Z5606,Z1186,Z1186⟩,⟨Z2271,(R Z6638 u40 40),Z2271,Z2271⟩,⟨Z3185,Z7350,Z3185,Z3185⟩⟩,⟨⟨(R Z379 u40 40),Z4858,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1481,Z5986,Z1481,Z1481⟩,⟨(R u113 Z2572 113),(R Z6797 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3373,(R (R Z7524 u40 40) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z5314 u86 86),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1815 u100 100),(R Z6246 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2790,Z6891,Z2790,Z2790⟩,⟨Z3642,(R Z7658 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5430 u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2108,(R Z6454 u28 28),Z2108,Z2108⟩,⟨Z3002,(R Z7070 u28 28),Z3002,Z3002⟩,⟨Z3877,Z7764,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4784 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,Z5705,Z1273,Z1273⟩,⟨Z2348,Z6690,Z2348,Z2348⟩,⟨Z3213,(R Z7424 u28 28),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4939 u76 76) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1509,Z6020,Z1509,Z1509⟩,⟨(R u113 Z2624 113),(R (R Z6822 u28 28) u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R (R Z7549 u40 40) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z5337 u86 86) u90 90),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1923,(R Z6294 u88 88),Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6949 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3716,(R Z7682 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z5459,(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2142,Z6494,Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z7109 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4004,(R Z7835 u44 44),Z4004,Z4004⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4060 u76 76) u86 86),(R Z7845 u44 44),(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z5486,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z2153,(R Z6516 u44 44),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z7114 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4791 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5733,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u102 Z2379 102),Z6704,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3224 u128 128),(R Z7431 u28 28),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4946 u76 76) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u78 Z1529 78),Z6032,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2636 113),(R Z6828 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,(R Z7556 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z718 78),(R Z5344 u86 86),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u102 Z1956 102),Z6308,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2874,(R Z6957 u88 88),Z2874,Z2874⟩,⟨Z3756,(R Z7687 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4284 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1078,(R Z5519 u90 90),Z1078,Z1078⟩,⟨Z2176,Z6558,Z2176,Z2176⟩,⟨Z3107,(R Z7132 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u102 Z286 102),(R Z4814 u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1370,Z5840,Z1370,Z1370⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6730,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3258 127),(R (R Z7469 u40 40) u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4968 u76 76) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1631 u28 28),Z6080,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2705 49),Z6845,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3555,Z7595,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z744 79),(R Z5368 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1975 102),(R Z6362 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2930 49),(R Z6985 u40 40),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3813,(R Z7724 u44 44),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4412 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,(R Z5570 u90 90),Z1155,Z1155⟩,⟨Z2217,(R Z6604 u40 40),Z2217,Z2217⟩,⟨(R u127 Z3153 127),Z7169,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4842,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,Z5960,Z1447,Z1447⟩,⟨Z2541,(R Z6781 u28 28),Z2541,Z2541⟩,⟨Z3318,(R (R Z7509 u28 28) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z587 u44 44),(R Z5011 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨Z2755,(R Z6876 u44 44),Z2755,Z2755⟩,⟨Z3616,(R (R Z7645 u28 28) u40 40),Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5410 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2029,(R Z6404 u28 28),Z2029,Z2029⟩,⟨Z2978,Z7026,Z2978,Z2978⟩,⟨Z3860,(R Z7753 u40 40),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4724,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1197,Z5637,Z1197,Z1197⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6652 u40 40),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3196,Z7361,Z3196,Z3196⟩⟩,⟨⟨Z392,Z4888,Z392,Z392⟩,⟨Z1492,Z5996,Z1492,Z1492⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6802 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3397,(R Z7529 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),(R Z5321 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1834 36),Z6264,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2806,(R Z6932 u88 88),Z2806,Z2806⟩,⟨Z3666,(R (R (R Z7668 u28 28) u40 40) u44 44),Z3666,Z3666⟩⟩,⟨⟨(R Z940 u20 20),Z5440,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2116,(R (R Z6466 u28 28) u40 40),Z2116,Z2116⟩,⟨(R Z3013 u90 90),(R Z7084 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3883,(R (R Z7777 u40 40) u44 44),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4111 u76 76),Z7852,(R u65 Z19 65)⟩,⟨Z1023,Z5493,Z1023,Z1023⟩,⟨(R Z2159 u44 44),Z6526,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3068,Z7118,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z239 65),(R Z4797 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,Z5740,Z1298,Z1298⟩,⟨(R u78 Z2384 78),Z6712,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3229 u128 128),Z7435,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4951 u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6044,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u36 Z2655 36),(R Z6832 u40 40),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3517,(R (R Z7560 u44 44) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z722 78),(R Z5349 u86 86),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u102 Z1961 102),Z6316,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2886,(R Z6971 u28 28),Z2886,Z2886⟩,⟨Z3761,Z7691,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1085,(R Z5529 u90 90),Z1085,Z1085⟩,⟨Z2180,Z6566,Z2180,Z2180⟩,⟨Z3117,Z7136,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z308 15),(R Z4821 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,Z5851,Z1381,Z1381⟩,⟨(R u49 Z2518 49),Z6737,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R u127 Z3263 127) u128 128),Z7487,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4977 u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6092,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u49 Z2719 49),(R Z6851 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7630,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z748 79),(R Z5390 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6372 u88 88),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2946 113),Z6991,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3826,Z7730,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1174,(R Z5584 u90 90),Z1174,Z1174⟩,⟨Z2224,Z6618,Z2224,Z2224⟩,⟨(R u127 Z3164 127),(R (R Z7308 u28 28) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z354,Z4848,Z354,Z354⟩,⟨Z1469,Z5972,Z1469,Z1469⟩,⟨(R u49 Z2546 49),(R Z6786 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R (R Z7515 u40 40) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5040 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u36 Z1774 36),Z6160,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2776 u38 38),Z6880,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3620,(R Z7649 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5417 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6432 u44 44),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2988,Z7034,Z2988,Z2988⟩,⟨Z3864,Z7757,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4738 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1205 u20 20),Z5650,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2319 u47 47),Z6668,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3201,(R Z7401 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z402 u88 88),Z4896,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1499,(R Z6004 u40 40),Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z6815,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z7535 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z704 78),(R Z5326 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1893 u38 38),Z6280,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),Z6937,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3683,(R (R Z7673 u28 28) u44 44),Z3683,Z3683⟩⟩,⟨⟨(R u84 Z950 84),Z5447,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2130,(R (R Z6476 u28 28) u44 44),Z2130,Z2130⟩,⟨(R Z3017 u90 90),(R (R Z7090 u44 44) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,⟨(R Z3985 u86 86),Z7794,(R Z3985 u86 86),(R Z3985 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4259 u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1048,Z5501,Z1048,Z1048⟩,⟨Z2165,Z6536,Z2165,Z2165⟩,⟨(R (R Z3095 u28 28) u44 44),Z7122,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4801,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1311 u28 28),Z5746,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u102 (R u78 Z2394 78) 102),(R Z6719 u28 28),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R u63 Z3238 63),Z7441,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z462,(R Z4955 u76 76),Z462,Z462⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6058,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2678,Z6836,Z2678,Z2678⟩,⟨Z3528,(R Z7564 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z728 15),(R Z5356 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1965 102),Z6340,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z6975 u28 28) u40 40),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3765,Z7695,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4341,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1092,(R Z5535 u90 90),Z1092,Z1092⟩,⟨Z2184,(R Z6576 u40 40),Z2184,Z2184⟩,⟨(R Z3122 u128 128),(R Z7158 u44 44),(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨(R u15 Z320 15),Z4826,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,Z5866,Z1390,Z1390⟩,⟨(R u113 Z2527 113),Z6745,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R (R Z7501 u28 28) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4988 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6116 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z6864 u40 40) u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,(R (R Z7636 u28 28) u40 40),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z752 79),(R Z5398 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2009,(R (R Z6384 u44 44) u88 88),Z2009,Z2009⟩,⟨(R u113 Z2955 113),(R Z6996 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3831,(R Z7736 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4544,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1180 u88 88),Z5601,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2238,(R Z6632 u40 40),Z2238,Z2238⟩,⟨Z3177,(R (R Z7338 u28 28) u44 44),Z3177,Z3177⟩⟩,⟨⟨(R Z375 u40 40),Z4854,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1478,Z5980,Z1478,Z1478⟩,⟨(R u113 Z2569 113),(R (R Z6794 u28 28) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,(R Z7521 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z643 u14 14),(R Z5054 u76 76),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R Z1812 u100 100),(R Z6238 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2781,(R Z6887 u88 88),Z2781,Z2781⟩,⟨Z3637,(R (R Z7655 u28 28) u44 44),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5424 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,Z6448,Z2095,Z2095⟩,⟨Z2992,Z7058,Z2992,Z2992⟩,⟨Z3873,(R Z7761 u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4748 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1248,Z5660,Z1248,Z1248⟩,⟨Z2344,(R Z6680 u44 44),Z2344,Z2344⟩,⟨Z3210,(R Z7409 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z406,Z4903,Z406,Z406⟩,⟨Z1504,Z6014,Z1504,Z1504⟩,⟨(R u113 Z2621 113),(R Z6819 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,(R (R Z7546 u40 40) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z5332 u86 86) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u102 Z1900 102),Z6288,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),Z6944,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,(R (R Z7679 u28 28) u44 44),Z3701,Z3701⟩⟩,⟨⟨(R Z969 u81 81),Z5456,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2135,(R Z6486 u28 28),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z7104,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z3996 u90 90),(R Z7830 u40 40),(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4264 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5508,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2171,Z6546,Z2171,Z2171⟩,⟨Z3100,Z7126,Z3100,Z3100⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z4810,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1356,Z5818,Z1356,Z1356⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6724 u40 40),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),Z7450,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4961 u76 76),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6066,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2688 84),(R Z6841 u40 40),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3546,(R Z7574 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z738 15),(R Z5362 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1971 102),(R (R Z6354 u28 28) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2912,(R Z6981 u28 28),Z2912,Z2912⟩,⟨Z3774,Z7709,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4368,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1130,(R Z5564 u90 90),Z1130,Z1130⟩,⟨Z2188,Z6590,Z2188,Z2188⟩,⟨(R u63 Z3140 63),(R Z7163 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4833,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1427,Z5942,Z1427,Z1427⟩,⟨(R u113 Z2532 113),Z6768,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7505 u28 28) u40 40) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5005 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6132,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6870,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3595,(R Z7641 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z757 79),(R Z5405 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,(R Z6396 u88 88),Z2016,Z2016⟩,⟨Z2965,Z7006,Z2965,Z2965⟩,⟨Z3848,Z7746,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z139,Z4681,Z139,Z139⟩,⟨Z1190,Z5607,Z1190,Z1190⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z6640 u40 40),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3188,Z7352,Z3188,Z3188⟩⟩,⟨⟨Z380,Z4881,Z380,Z380⟩,⟨Z1482,Z5988,Z1482,Z1482⟩,⟨(R u113 Z2573 113),(R Z6798 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R Z7525 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z5315 u86 86),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1817,(R Z6248 u28 28),Z1817,Z1817⟩,⟨(R u102 Z2791 102),Z6895,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3654,(R Z7659 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z917,Z5431,Z917,Z917⟩,⟨Z2110,(R Z6456 u28 28),Z2110,Z2110⟩,⟨Z3003,Z7071,Z3003,Z3003⟩,⟨Z3878,Z7765,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4785 u86 86) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,Z5706,Z1274,Z1274⟩,⟨(R u48 Z2349 48),Z6692,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3220,(R Z7425 u28 28),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4940 u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1511,Z6022,Z1511,Z1511⟩,⟨(R u113 Z2632 113),(R (R Z6824 u28 28) u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R (R Z7550 u40 40) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z5338 u86 86) u90 90),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u102 Z1951 102),(R Z6296 u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2852 127),(R Z6950 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,(R Z7683 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z1004 84),Z5461,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2143,Z6496,Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z7110 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4008,(R Z7836 u44 44),Z4008,Z4008⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30055 ok30055)
